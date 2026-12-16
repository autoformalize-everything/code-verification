/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Proofs.Scan.ScanIntPure
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms

set_option autoImplicit false
set_option maxHeartbeats 600000

/-!
# Epilogue, Clamping, and Overflow-Drain Lemmas for Musl `__intscan`

Verifies the shared exit paths of `__intscan` (`intscanAtom`, 96B stack frame):
- `intscan_ret_5a4_ok` (`+05a4`): `ldp x29, x30, [sp], #0x60; ret`
- `intscan_ret_598_ok` (`+0598`): restore `x19..x24`, fall into `+05a4`
- `intscan_finish_570_ok` (`+0570..+05f8`): `shunget(f)` + `lim` range check + optional `ERANGE`
- `intscan_ovf_drain_ok` (`+0510..+0564`, `+0614..+0624`): overflow digit drain loop + `ERANGE`
-/

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Pure

namespace VerifiedLibraries.MuslRust

public section

/-- Base address of musl's `__intscan` code atom. -/
@[expose] def intscanAddr (pl : LinkPlacement) : BitVec 64 := pl.atomAddr intscanAtom.id

/-- Persistent code + rodata context for `__intscan`. -/
@[expose] def scanIntCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded intscanAtom pl ∗
  RODataAtomLoaded tableAtom pl ∗
  RODataAtomLoaded intscan_rodata_s4Atom pl

instance instSepPersistentScanIntCodeCtx (pl : LinkPlacement) :
    SepPersistent (scanIntCodeCtx pl) := by
  unfold scanIntCodeCtx; infer_instance

/-- Placement obligations for `__intscan` (no veneers on internal `bl` sites). -/
@[expose] def ScanIntPlacement (pl : LinkPlacement) : Prop :=
  pl.symAddr "__intscan" = pl.atomAddr intscanAtom.id ∧
  pl.veneerAt intscanAtom.id 56 = none ∧
  pl.veneerAt intscanAtom.id 512 = none ∧
  pl.veneerAt intscanAtom.id 628 = none ∧
  pl.veneerAt intscanAtom.id 632 = none ∧
  pl.veneerAt intscanAtom.id 1344 = none ∧
  pl.veneerAt intscanAtom.id 1480 = none ∧
  pl.veneerAt intscanAtom.id 1516 = none

end

/-! ## 1. Private Helpers -/

private theorem leBytes64_pair_len_si (a b : BitVec 64) :
    (leBytes64 a ++ leBytes64 b).length = 16 := by
  simp [AtomSep.Pure.leBytes64_length]

private theorem word64_pair_lo_si (a b : BitVec 64) :
    word64OfBytesLE (readSlice (leBytes64 a ++ leBytes64 b) 0 16) 0 = a := by
  have htake : readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := by
    simp only [readSlice, List.drop_zero]
    exact List.take_of_length_le (by simp [AtomSep.Pure.leBytes64_length])
  rw [htake]
  exact word64OfBytesLE_append_leBytes64_zero a (leBytes64 b)

private theorem word64_pair_hi_si (a b : BitVec 64) :
    word64OfBytesLE (readSlice (leBytes64 a ++ leBytes64 b) 0 16) 8 = b := by
  have htake : readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := by
    simp only [readSlice, List.drop_zero]
    exact List.take_of_length_le (by simp [AtomSep.Pure.leBytes64_length])
  rw [htake, word64OfBytesLE_append_leBytes64_eight a (leBytes64 b),
    AtomSep.Pure.word64OfBytesLE_leBytes64]

private theorem sxtw_neg_mask (neg : Bool) :
    let w : BitVec 64 := if neg then 0xffffffff#64 else 0#64
    (w &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
      (if w.getLsbD 31 = true then 18446744073709551615#64 else 0#64) &&&
        ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1)) =
      if neg then 0xffffffffffffffff#64 else 0#64 := by
  cases neg <;> decide

private def scanIntRodataCtx (pl : LinkPlacement) : SepProp :=
  RODataAtomLoaded tableAtom pl ∗ RODataAtomLoaded intscan_rodata_s4Atom pl

private instance instSepPersistentScanIntRodataCtx (pl : LinkPlacement) :
    SepPersistent (scanIntRodataCtx pl) := by
  unfold scanIntRodataCtx; infer_instance

private def intscanAtomCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded intscanAtom pl ∗ scanIntRodataCtx pl

private theorem tableAtom_ro_meta :
    tableAtom.relocs = [] ∧ tableAtom.bytes.length = tableAtom.size ∧ tableAtom.size = 257 := by
  decide +kernel

private theorem shiftAtom_ro_meta :
    intscan_rodata_s4Atom.relocs = [] ∧ intscan_rodata_s4Atom.bytes.length = intscan_rodata_s4Atom.size ∧
    intscan_rodata_s4Atom.size = 9 := by
  decide +kernel

private theorem tableAtom_ro_lookup (b : BitVec 8) :
    ((tableAtom.bytes.drop (b.toNat + 1)).take 1) = [BitVec.ofNat 8 (intscanDigitVal b)] := by
  revert b; decide +kernel

private theorem shiftAtom_ro_lookup (base : Nat)
    (hPow : base = 2 ∨ base = 4 ∨ base = 8 ∨ base = 16 ∨ base = 32) :
    ((intscan_rodata_s4Atom.bytes.drop (((23 * base) >>> 5) &&& 7)).take 1) =
      [BitVec.ofNat 8 (intscanPow2Shift base)] := by
  rcases hPow with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem local_rodata_table_byte (pl : LinkPlacement) (b : BitVec 8) :
    scanIntRodataCtx pl ⊢
      scanIntRodataCtx pl ∗
      ptsTo (pl.atomAddr tableAtomId + BitVec.ofNat 64 (b.toNat + 1)) .discarded
        [BitVec.ofNat 8 (intscanDigitVal b)] := by
  have ⟨hrel, hlen, hsz⟩ := tableAtom_ro_meta
  have hslice := RODataAtomLoaded.to_ptsTo_slice (atom := tableAtom) (pl := pl)
    (off := b.toNat + 1) (len := 1) hrel hlen (by omega)
  rw [tableAtom_ro_lookup b] at hslice
  have hdup : scanIntRodataCtx pl ⊢ scanIntRodataCtx pl ∗ scanIntRodataCtx pl := by sep_frame
  refine Entails.trans hdup (sepConj_mono (Entails.refl _) ?_)
  unfold scanIntRodataCtx
  exact Entails.trans (sepConj_elim_left _ _) hslice

private theorem local_rodata_shift_byte (pl : LinkPlacement) (base : Nat)
    (hPow : base = 2 ∨ base = 4 ∨ base = 8 ∨ base = 16 ∨ base = 32) :
    scanIntRodataCtx pl ⊢
      scanIntRodataCtx pl ∗
      ptsTo (pl.atomAddr intscan_rodata_s4AtomId + BitVec.ofNat 64 (((23 * base) >>> 5) &&& 7)) .discarded
        [BitVec.ofNat 8 (intscanPow2Shift base)] := by
  have ⟨hrel, hlen, hsz⟩ := shiftAtom_ro_meta
  have hsub : (((23 * base) >>> 5) &&& 7) + 1 ≤ intscan_rodata_s4Atom.size := by
    rw [hsz]; rcases hPow with rfl | rfl | rfl | rfl | rfl <;> decide
  have hslice := RODataAtomLoaded.to_ptsTo_slice (atom := intscan_rodata_s4Atom) (pl := pl)
    (off := ((23 * base) >>> 5) &&& 7) (len := 1) hrel hlen hsub
  rw [shiftAtom_ro_lookup base hPow] at hslice
  have hdup : scanIntRodataCtx pl ⊢ scanIntRodataCtx pl ∗ scanIntRodataCtx pl := by sep_frame
  refine Entails.trans hdup (sepConj_mono (Entails.refl _) ?_)
  unfold scanIntRodataCtx
  exact Entails.trans (sepConj_elim_right _ _) hslice

private theorem intscanFinish_ovf_errno (val : Nat) (neg : Bool) (lim : BitVec 64) :
    (intscanFinish val true neg lim).2 = some 34#32 := by
  unfold intscanFinish
  by_cases hodd : lim.getLsbD 0 = true
  · simp [hodd]
  · simp only [↓reduceIte, hodd]
    cases neg <;> rfl

private theorem eor_sub_neg_mask (neg : Bool) (v : BitVec 64) :
    ((if neg then 0xffffffffffffffff#64 else 0#64) ^^^ v) -
      (if neg then 0xffffffffffffffff#64 else 0#64) =
      if neg then -v else v := by
  cases neg
  · simp
  · simp only [↓reduceIte]
    have h1 : (0xffffffffffffffff#64 : BitVec 64) ^^^ v = ~~~v := by
      have hall : (0xffffffffffffffff#64 : BitVec 64) = BitVec.allOnes 64 := rfl
      rw [hall, BitVec.allOnes_xor]
    have h2 : ~~~v - 0xffffffffffffffff#64 = ~~~v + 1#64 := by bv_omega
    rw [h1, h2]
    exact (BitVec.neg_eq_not_add v).symm

private theorem sxtw_u8_to_u64 (b : BitVec 8) :
    let x : BitVec 64 := BitVec.zeroExtend 64 b
    (x &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
      (if x.getLsbD 31 = true then 18446744073709551615#64 else 0#64) &&&
        ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1)) = BitVec.ofNat 64 b.toNat := by
  revert b; decide

private theorem mem_zero_drop_lt (bs : List (BitVec 8)) (i : Nat)
    (hZero : 0#8 ∈ bs.drop i) : i < bs.length := by
  by_cases h : i < bs.length
  · exact h
  · rw [List.drop_eq_nil_of_le (by omega)] at hZero; cases hZero

private theorem mem_zero_drop_succ (bs : List (BitVec 8)) (i : Nat) (hi : i < bs.length)
    (hNe : bs[i] ≠ 0#8) (hZero : 0#8 ∈ bs.drop i) : 0#8 ∈ bs.drop (i + 1) := by
  rw [List.drop_eq_getElem_cons hi] at hZero
  rcases List.mem_cons.mp hZero with h0 | hmem
  · exact absurd h0.symm hNe
  · exact hmem

/-! ## 2. Shared Epilogue Lemmas (`+05a4`, `+0598`, `+058c`) -/

/-- Return epilogue from `+05a4`: `ldp x29, x30, [sp], #0x60; ret`. -/
private theorem intscan_ret_5a4_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb0 rbE : MachineRegs) (retVal : BitVec 64)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hspE : rbE.sp = rb0.sp - 0x60#64)
    (hsp_bd : 0x60 ≤ rb0.sp.toNat) (hx0 : rbE.x0 = retVal)
    (hcs : CalleeSavedPreserved rb0 { rbE with x29 := rb0.x29, sp := rb0.sp })
    (cap : Nat) (P : SepProp) :
    Reaches onExit (intscanAddr pl + 0x5a4#64)
      (intscanAtomCtx pl ∗ regsOwn rbE ∗
        StackBelow (rb0.sp - 0x60#64) cap ∗
        ptsTo (rb0.sp - 0x60#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsToUninit (rb0.sp - 0x50#64) 0x50 ∗ P)
      fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗
        sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.x0 = retVal⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (cap + 0x60) ∗ P := by
  unfold intscanAddr intscanAtomCtx
  have hrbE : rbE = { rbE with x0 := retVal, sp := rb0.sp - 0x60#64 } := by
    cases rbE; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx0, hspE⟩
  rw [hrbE]
  have hsp16 : (rb0.sp - 0x60#64).toNat % 16 = 0 := by bv_omega
  sym_steps 1
  sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x60#64)
    (bs := leBytes64 rb0.x29 ++ leBytes64 rb0.x30) (len := 16) (leBytes64_pair_len_si _ _))
  stack_frame join (rb0.sp - 0x60#64)
  sym_stack_free
  sym_steps 1
  sym_bind_regs rbRet
  refine Reaches.mono_post (fun pc' => by
    refine pure_sepConj_elim_left fun hpc => ?_
    refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _) (sepConj_mono (pure_intro hpc) ?_)
    refine Entails.trans ?_ (sepExists_intro _ rbRet)
    refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
      (sepConj_mono (pure_intro ⟨{
        x19_eq := hcs.x19_eq, x20_eq := hcs.x20_eq, x21_eq := hcs.x21_eq,
        x22_eq := hcs.x22_eq, x23_eq := hcs.x23_eq, x24_eq := hcs.x24_eq,
        x25_eq := hcs.x25_eq, x26_eq := hcs.x26_eq, x27_eq := hcs.x27_eq,
        x28_eq := hcs.x28_eq, x29_eq := rfl, sp_eq := rfl,
        d8_eq := hcs.d8_eq, d9_eq := hcs.d9_eq, d10_eq := hcs.d10_eq, d11_eq := hcs.d11_eq,
        d12_eq := hcs.d12_eq, d13_eq := hcs.d13_eq, d14_eq := hcs.d14_eq, d15_eq := hcs.d15_eq },
        rfl⟩) (by sep_perm)))
    (Reaches.refl _ _ _)

/-- Return epilogue from `+0598`: restore `x19..x24`, then fall through to `+05a4`. -/
private theorem intscan_ret_598_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb0 rbE : MachineRegs) (retVal : BitVec 64)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hspE : rbE.sp = rb0.sp - 0x60#64)
    (hsp_bd : 0x60 ≤ rb0.sp.toNat) (hx0 : rbE.x0 = retVal)
    (hcs : CalleeSavedPreserved rb0 { rbE with
      x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
      x23 := rb0.x23, x24 := rb0.x24, x29 := rb0.x29, sp := rb0.sp })
    (cap : Nat) (P : SepProp) :
    Reaches onExit (intscanAddr pl + 0x598#64)
      (intscanAtomCtx pl ∗ regsOwn rbE ∗
        StackBelow (rb0.sp - 0x60#64) cap ∗
        ptsTo (rb0.sp - 0x60#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (rb0.sp - 0x50#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
        ptsTo (rb0.sp - 0x40#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
        ptsTo (rb0.sp - 0x30#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
        ptsToUninit (rb0.sp - 0x20#64) 0x20 ∗ P)
      fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗
        sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.x0 = retVal⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (cap + 0x60) ∗ P := by
  unfold intscanAddr intscanAtomCtx
  have hrbE : rbE = { rbE with x0 := retVal, sp := rb0.sp - 0x60#64 } := by
    cases rbE; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx0, hspE⟩
  rw [hrbE]
  sym_steps 3
  simp only [word64_pair_lo_si, word64_pair_hi_si]
  sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x50#64)
    (bs := leBytes64 rb0.x19 ++ leBytes64 rb0.x20) (len := 16) (leBytes64_pair_len_si _ _))
  sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x40#64)
    (bs := leBytes64 rb0.x21 ++ leBytes64 rb0.x22) (len := 16) (leBytes64_pair_len_si _ _))
  sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x30#64)
    (bs := leBytes64 rb0.x23 ++ leBytes64 rb0.x24) (len := 16) (leBytes64_pair_len_si _ _))
  stack_frame join (rb0.sp - 0x50#64)
  sym_bind_regs rb5a4
  exact Reaches.mono_pre (by unfold intscanAtomCtx; sep_frame)
    (intscan_ret_5a4_ok onExit pl rb0 rb5a4 retVal hsp0 rfl hsp_bd rfl
      { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
        x23_eq := rfl, x24_eq := rfl,
        x25_eq := hcs.x25_eq, x26_eq := hcs.x26_eq, x27_eq := hcs.x27_eq, x28_eq := hcs.x28_eq,
        d8_eq := hcs.d8_eq, d9_eq := hcs.d9_eq, d10_eq := hcs.d10_eq, d11_eq := hcs.d11_eq,
        d12_eq := hcs.d12_eq, d13_eq := hcs.d13_eq, d14_eq := hcs.d14_eq, d15_eq := hcs.d15_eq }
      cap P)

/-- Return epilogue from `+058c`: negate `x20` using mask `w23` (`0` or `-1`), then `+0598`. -/
private theorem intscan_ret_58c_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb0 rbE : MachineRegs) (val : BitVec 64) (neg : Bool)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hspE : rbE.sp = rb0.sp - 0x60#64)
    (hsp_bd : 0x60 ≤ rb0.sp.toNat) (hx20 : rbE.x20 = val)
    (hx23 : BitVec.truncate 32 rbE.x23 = if neg then 0xffffffff#32 else 0#32)
    (hcs : CalleeSavedPreserved rb0 { rbE with
      x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
      x23 := rb0.x23, x24 := rb0.x24, x29 := rb0.x29, sp := rb0.sp })
    (cap : Nat) (P : SepProp) :
    Reaches onExit (intscanAddr pl + 0x58c#64)
      (intscanAtomCtx pl ∗ regsOwn rbE ∗
        StackBelow (rb0.sp - 0x60#64) cap ∗
        ptsTo (rb0.sp - 0x60#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (rb0.sp - 0x50#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
        ptsTo (rb0.sp - 0x40#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
        ptsTo (rb0.sp - 0x30#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
        ptsToUninit (rb0.sp - 0x20#64) 0x20 ∗ P)
      fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗
        sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.x0 = (if neg then -val else val)⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (cap + 0x60) ∗ P := by
  unfold intscanAddr intscanAtomCtx
  have hrbE : rbE = { rbE with x20 := val, sp := rb0.sp - 0x60#64 } := by
    cases rbE; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx20, hspE⟩
  rw [hrbE]
  sym_steps 3
  sym_bind_regs rb598
  have hx0Eq : rb598.x0 = (if neg then -val else val) := by
    dsimp only [rb598]
    have hmask : (rbE.x23 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
        (if rbE.x23.getLsbD 31 = true then 18446744073709551615#64 else 0#64) &&&
          ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1)) =
        if neg then 0xffffffffffffffff#64 else 0#64 := by
      have h1 : rbE.x23 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) =
          if neg then 0xffffffff#64 else 0#64 := by
        have hmask32 : BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) = BitVec.ofNat 64 (2 ^ 32 - 1) := rfl
        rw [hmask32]
        have hmod : rbE.x23.toNat % 2 ^ 32 = (if neg then 0xffffffff#32 else 0#32).toNat := by
          rw [← hx23]; bv_omega
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide),
            Nat.and_two_pow_sub_one_eq_mod, hmod]
        cases neg <;> decide
      have hbit : rbE.x23.getLsbD 31 = neg := by
        rw [BitVec.getLsbD_eq_getElem (by omega)]
        change (rbE.x23.toNat.testBit 31) = neg
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hmod : rbE.x23.toNat % 2 ^ 32 = (if neg then 0xffffffff#32 else 0#32).toNat := by
          rw [← hx23]; bv_omega
        have hdiv : rbE.x23.toNat / 2 ^ 31 % 2 = (rbE.x23.toNat % 2 ^ 32) / 2 ^ 31 := by omega
        rw [hdiv, hmod]
        cases neg <;> decide
      rw [h1, hbit]
      cases neg <;> decide
    rw [hmask]
    exact eor_sub_neg_mask neg val
  exact Reaches.mono_pre (by unfold intscanAtomCtx; sep_frame)
    (intscan_ret_598_ok onExit pl rb0 rb598 (if neg then -val else val) hsp0 rfl hsp_bd hx0Eq
      { x25_eq := hcs.x25_eq, x26_eq := hcs.x26_eq, x27_eq := hcs.x27_eq, x28_eq := hcs.x28_eq,
        d8_eq := hcs.d8_eq, d9_eq := hcs.d9_eq, d10_eq := hcs.d10_eq, d11_eq := hcs.d11_eq,
        d12_eq := hcs.d12_eq, d13_eq := hcs.d13_eq, d14_eq := hcs.d14_eq, d15_eq := hcs.d15_eq }
      cap P)

/-- Normal loop finish from `+0570`: `shunget(f)` + range check against `lim` + optional `ERANGE`. -/
private theorem intscan_finish_570_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxErr : SepProp} [SepPersistent ctxErr]
    (hPl : ScanIntPlacement pl)
    (tp : BitVec 64)
    (hErrno : AbiCallOk onExit (pl.symAddr "___errno_location") ctxErr (errnoLocationSpec tp))
    (f rpos shend shlim lim : BitVec 64) (dqShend dqShlim : Dfrac)
    (hshlim : shlim.msb = false)
    (oldErrno : BitVec 32)
    (rb0 rbF : MachineRegs) (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bd : 0x60 ≤ rb0.sp.toNat)
    (cap : Nat) (val : Nat) (neg : Bool) (idx : Nat)
    (hsp : rbF.sp = rb0.sp - 0x60#64)
    (hx19 : rbF.x19 = f)
    (hx20 : rbF.x20 = BitVec.ofNat 64 val)
    (hx22 : rbF.x22 = lim)
    (hx23 : BitVec.truncate 32 rbF.x23 = if neg then 0xffffffff#32 else 0#32)
    (hcsF : CalleeSavedPreserved rb0 { rbF with
      x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
      x23 := rb0.x23, x24 := rb0.x24, x29 := rb0.x29, sp := rb0.sp })
    (P : SepProp) :
    let finRes := intscanFinish val false neg lim
    Reaches onExit (intscanAddr pl + 0x570#64)
      (intscanAtomCtx pl ∗ ctxErr ∗ regsOwn rbF ∗
        StackBelow (rb0.sp - 0x60#64) cap ∗
        ptsTo (rb0.sp - 0x60#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (rb0.sp - 0x50#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
        ptsTo (rb0.sp - 0x40#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
        ptsTo (rb0.sp - 0x30#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
        ptsToUninit (rb0.sp - 0x20#64) 0x20 ∗
        ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 (idx + 1))) ∗
        ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
        ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
        tpidrOwn .discarded tp ∗
        ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ P)
      fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗
        sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.x0 = finRes.1⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (cap + 0x60) ∗
          ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 idx)) ∗
          ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
          ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
          tpidrOwn .discarded tp ∗
          ptsTo (tp - 0xa4#64) .full (leBytes32 (finRes.2.getD oldErrno)) ∗ P := by
  rcases hPl with ⟨_, _, _, _, _, _, hVen1480, hVen1516⟩
  dsimp only
  unfold intscanAddr intscanAtomCtx
  have hrbF : rbF = { rbF with
      sp := rb0.sp - 0x60#64, x19 := f, x20 := BitVec.ofNat 64 val,
      x22 := lim } := by
    cases rbF; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx19, hx20, hx22, hsp⟩
  rw [hrbF]
  have hsp16 : (rb0.sp - 0x60#64).toNat % 16 = 0 := by bv_omega
  sym_steps 1
  sym_branch hMsb
  · exfalso
    rw [← BitVec.msb_eq_getLsbD_last] at hMsb
    simp [hshlim] at hMsb
  · sym_steps 4
    have hSub : rpos + BitVec.ofNat 64 (idx + 1) - 1#64 = rpos + BitVec.ofNat 64 idx := by bv_omega
    rw [hSub]
    sym_branch hLe
    · -- `lim ≤ v`: jump to `+05b4`
      have hLimLe : lim ≤ BitVec.ofNat 64 val := of_decide_eq_true hLe
      sym_steps 2
      have hBit0 : (BitVec.zeroExtend 64 (BitVec.truncate 32 rbF.x23 + BitVec.truncate 32 1#64) &&& ~~~lim).getLsbD 0 =
          (!neg && !lim.getLsbD 0) := by
        rw [hx23]
        cases neg
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and]
          rw [BitVec.getLsbD_and, BitVec.getLsbD_not]
          have h1 : (BitVec.zeroExtend 64 ((0#32 : BitVec 32) + BitVec.truncate 32 1#64)).getLsbD 0 = true := by decide
          rw [h1, Bool.true_and]; simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_and]
          have h0 : BitVec.zeroExtend 64 ((0xffffffff#32 : BitVec 32) + BitVec.truncate 32 1#64) = 0#64 := by decide
          rw [h0, BitVec.zero_and]; decide
      sym_branch hTbnz
      · -- `!neg && !lim[0]`: jump to `+05ec` (`errno := 34`, return `lim - 1`)
        have hFinEq : intscanFinish val false neg lim = (lim - 1#64, some 34#32) := by
          unfold intscanFinish
          by_cases hlt : lim < BitVec.ofNat 64 val
          · simp only [Bool.false_eq_true, ↓reduceIte, hlt, hTbnz]
          · have heq : BitVec.ofNat 64 val = lim := by bv_omega
            have ⟨h1, h2⟩ : (!neg) = true ∧ (!lim.getLsbD 0) = true := (Bool.and_eq_true _ _).mp hTbnz
            simp only [Bool.false_eq_true, ↓reduceIte, hlt]
            simp only [heq, h1, h2, and_self, ↓reduceIte]
        rw [hFinEq]; dsimp only [Option.getD]
        have hErrCtx : AbiCallOk onExit (pl.symAddr "___errno_location")
            (CodeAtomLoaded intscanAtom pl ∗ scanIntRodataCtx pl ∗ ctxErr)
            (errnoLocationSpec tp) :=
          AbiCallOk.mono_ctx (by sep_perm) hErrno
        sym_call hErrCtx
        have hcsE : CalleeSavedPreserved _ rb_ret := hcs
        sym_open_inv as ⟨hErrRet⟩
        rw [hErrRet]
        sym_steps 9
        simp only [word64_pair_lo_si, word64_pair_hi_si]
        sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x50#64)
          (bs := leBytes64 rb0.x19 ++ leBytes64 rb0.x20) (len := 16) (leBytes64_pair_len_si _ _))
        sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x40#64)
          (bs := leBytes64 rb0.x21 ++ leBytes64 rb0.x22) (len := 16) (leBytes64_pair_len_si _ _))
        sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x30#64)
          (bs := leBytes64 rb0.x23 ++ leBytes64 rb0.x24) (len := 16) (leBytes64_pair_len_si _ _))
        stack_frame join (rb0.sp - 0x50#64)
        sym_bind_regs rb5a4
        exact Reaches.mono_pre (by unfold intscanAtomCtx; sep_frame)
          (intscan_ret_5a4_ok onExit pl rb0 rb5a4 (lim - 1#64) hsp0 rfl hsp_bd rfl
            { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
              x23_eq := rfl, x24_eq := rfl,
              x25_eq := hcsF.x25_eq, x26_eq := hcsF.x26_eq,
              x27_eq := hcsF.x27_eq, x28_eq := hcsF.x28_eq,
              d8_eq := hcsE.d8_eq.trans hcsF.d8_eq, d9_eq := hcsE.d9_eq.trans hcsF.d9_eq,
              d10_eq := hcsE.d10_eq.trans hcsF.d10_eq, d11_eq := hcsE.d11_eq.trans hcsF.d11_eq,
              d12_eq := hcsE.d12_eq.trans hcsF.d12_eq, d13_eq := hcsE.d13_eq.trans hcsF.d13_eq,
              d14_eq := hcsE.d14_eq.trans hcsF.d14_eq, d15_eq := hcsE.d15_eq.trans hcsF.d15_eq }
            cap _)
      · -- `neg || lim[0]`: `+05c0: cmp x22, x20; b.hs 0x58c`
        sym_steps 1
        sym_branch hHs
        · -- `lim ≥ v` (so `v = lim`): jump to `+058c` (no `ERANGE`!)
          have hLimGe : BitVec.ofNat 64 val ≤ lim := of_decide_eq_true hHs
          have hFinEq : intscanFinish val false neg lim =
              (if neg then -BitVec.ofNat 64 val else BitVec.ofNat 64 val, none) := by
            unfold intscanFinish
            have hNotLt : ¬ lim < BitVec.ofNat 64 val := by bv_omega
            have hNotBoth : ¬ (BitVec.ofNat 64 val = lim ∧ (!neg) = true ∧ (!lim.getLsbD 0) = true) := by
              rintro ⟨_, h1, h2⟩
              rw [h1, h2] at hTbnz
              cases hTbnz
            simp only [Bool.false_eq_true, ↓reduceIte, hNotLt, hNotBoth]
          rw [hFinEq]; dsimp only [Option.getD]
          sym_bind_regs rb58c
          exact Reaches.mono_pre (by unfold intscanAtomCtx; sep_frame)
            (intscan_ret_58c_ok onExit pl rb0 rb58c (BitVec.ofNat 64 val) neg hsp0 rfl hsp_bd rfl hx23
              { x25_eq := hcsF.x25_eq, x26_eq := hcsF.x26_eq, x27_eq := hcsF.x27_eq, x28_eq := hcsF.x28_eq,
                d8_eq := hcsF.d8_eq, d9_eq := hcsF.d9_eq, d10_eq := hcsF.d10_eq, d11_eq := hcsF.d11_eq,
                d12_eq := hcsF.d12_eq, d13_eq := hcsF.d13_eq, d14_eq := hcsF.d14_eq, d15_eq := hcsF.d15_eq }
              cap _)
        · -- `lim < v`: `+05c8`: `errno := 34`, return `lim`
          have hLt : lim < BitVec.ofNat 64 val := by
            have h1 := of_decide_eq_false hHs; bv_omega
          have hFinEq : intscanFinish val false neg lim = (lim, some 34#32) := by
            unfold intscanFinish; simp only [Bool.false_eq_true, ↓reduceIte, hLt, hTbnz]
          rw [hFinEq]; dsimp only [Option.getD]
          have hErrCtx : AbiCallOk onExit (pl.symAddr "___errno_location")
              (CodeAtomLoaded intscanAtom pl ∗ scanIntRodataCtx pl ∗ ctxErr)
              (errnoLocationSpec tp) :=
            AbiCallOk.mono_ctx (by sep_perm) hErrno
          sym_call hErrCtx
          have hcsE : CalleeSavedPreserved _ rb_ret := hcs
          sym_open_inv as ⟨hErrRet⟩
          rw [hErrRet]
          sym_steps 8
          simp only [word64_pair_lo_si, word64_pair_hi_si]
          sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x50#64)
            (bs := leBytes64 rb0.x19 ++ leBytes64 rb0.x20) (len := 16) (leBytes64_pair_len_si _ _))
          sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x40#64)
            (bs := leBytes64 rb0.x21 ++ leBytes64 rb0.x22) (len := 16) (leBytes64_pair_len_si _ _))
          sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x30#64)
            (bs := leBytes64 rb0.x23 ++ leBytes64 rb0.x24) (len := 16) (leBytes64_pair_len_si _ _))
          stack_frame join (rb0.sp - 0x50#64)
          sym_bind_regs rb5a4
          exact Reaches.mono_pre (by unfold intscanAtomCtx; sep_frame)
            (intscan_ret_5a4_ok onExit pl rb0 rb5a4 lim hsp0 rfl hsp_bd rfl
              { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
                x23_eq := rfl, x24_eq := rfl,
                x25_eq := hcsF.x25_eq, x26_eq := hcsF.x26_eq,
                x27_eq := hcsF.x27_eq, x28_eq := hcsF.x28_eq,
                d8_eq := hcsE.d8_eq.trans hcsF.d8_eq, d9_eq := hcsE.d9_eq.trans hcsF.d9_eq,
                d10_eq := hcsE.d10_eq.trans hcsF.d10_eq, d11_eq := hcsE.d11_eq.trans hcsF.d11_eq,
                d12_eq := hcsE.d12_eq.trans hcsF.d12_eq, d13_eq := hcsE.d13_eq.trans hcsF.d13_eq,
                d14_eq := hcsE.d14_eq.trans hcsF.d14_eq, d15_eq := hcsE.d15_eq.trans hcsF.d15_eq }
              cap _)
    · -- `v < lim`: fall through to `+058c` (no `ERANGE`)
      have hLt : BitVec.ofNat 64 val < lim := by
        have h1 := of_decide_eq_false hLe; bv_omega
      have hFinEq : intscanFinish val false neg lim =
          (if neg then -BitVec.ofNat 64 val else BitVec.ofNat 64 val, none) := by
        unfold intscanFinish
        have h1 : ¬ lim < BitVec.ofNat 64 val := by bv_omega
        have h2 : BitVec.ofNat 64 val ≠ lim := by bv_omega
        simp [h1, h2]
      rw [hFinEq]; dsimp only [Option.getD]
      sym_bind_regs rb58c
      exact Reaches.mono_pre (by unfold intscanAtomCtx; sep_frame)
        (intscan_ret_58c_ok onExit pl rb0 rb58c (BitVec.ofNat 64 val) neg hsp0 rfl hsp_bd rfl hx23
          { x25_eq := hcsF.x25_eq, x26_eq := hcsF.x26_eq, x27_eq := hcsF.x27_eq, x28_eq := hcsF.x28_eq,
            d8_eq := hcsF.d8_eq, d9_eq := hcsF.d9_eq, d10_eq := hcsF.d10_eq, d11_eq := hcsF.d11_eq,
            d12_eq := hcsF.d12_eq, d13_eq := hcsF.d13_eq, d14_eq := hcsF.d14_eq, d15_eq := hcsF.d15_eq }
          cap _)

/-- Overflow digit drain loop (`+0510..+0564`, `+0614..+0624`): drains all remaining digits
    `< effBase`, sets `errno = ERANGE (34)`, ungets terminating byte, and returns clamped value. -/
private theorem intscan_ovf_drain_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxErr : SepProp} [SepPersistent ctxErr]
    (hPl : ScanIntPlacement pl)
    (tp : BitVec 64)
    (hErrno : AbiCallOk onExit (pl.symAddr "___errno_location") ctxErr (errnoLocationSpec tp))
    (f rpos shend shlim lim : BitVec 64) (dqBuf dqShend dqShlim : Dfrac)
    (bs : List (BitVec 8)) (effBase : Nat) (hBaseLo : 2 ≤ effBase) (hBaseHi : effBase ≤ 36)
    (hshlim : shlim.msb = false)
    (hbd : rpos.toNat + bs.length ≤ 2 ^ 64)
    (hNoShend : ∀ i < bs.length, rpos + BitVec.ofNat 64 i ≠ shend)
    (oldErrno : BitVec 32)
    (rb0 : MachineRegs) (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bd : 0x60 ≤ rb0.sp.toNat)
    (cap : Nat) (acc : Nat) (neg : Bool) (P : SepProp) :
    ∀ (rem idx : Nat), idx + rem = bs.length →
      ∀ (rbL : MachineRegs) (hlt : idx < bs.length),
        0#8 ∈ bs.drop idx →
        rbL.sp = rb0.sp - 0x60#64 →
        BitVec.truncate 32 rbL.x4 = BitVec.ofNat 32 (intscanDigitVal bs[idx]) →
        rbL.x19 = f →
        BitVec.truncate 32 rbL.x21 = BitVec.ofNat 32 effBase →
        rbL.x22 = lim →
        BitVec.truncate 32 rbL.x23 = (if neg then 0xffffffff#32 else 0#32) →
        rbL.x24 = pl.atomAddr tableAtomId →
        CalleeSavedPreserved rb0 { rbL with
          x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
          x23 := rb0.x23, x24 := rb0.x24, x29 := rb0.x29, sp := rb0.sp } →
        Reaches onExit (intscanAddr pl + 0x510#64)
          (intscanAtomCtx pl ∗ ctxErr ∗ regsOwn rbL ∗
            StackBelow (rb0.sp - 0x60#64) cap ∗
            ptsTo (rb0.sp - 0x60#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
            ptsTo (rb0.sp - 0x50#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
            ptsTo (rb0.sp - 0x40#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
            ptsTo (rb0.sp - 0x30#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
            ptsToUninit (rb0.sp - 0x20#64) 0x20 ∗
            ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 (idx + 1))) ∗
            ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
            ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
            ptsTo rpos dqBuf bs ∗
            tpidrOwn .discarded tp ∗
            ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ P)
          fun pc' =>
            ⌜pc' = rb0.x30⌝ ∗
            sepExists fun rb' =>
              ⌜CalleeSavedPreserved rb0 rb' ∧
                rb'.x0 = (intscanFinish (intscanAccum effBase acc true (bs.drop idx)).1 true neg lim).1⌝ ∗
              regsOwn rb' ∗ StackBelow rb0.sp (cap + 0x60) ∗
              ptsTo (f + 0x08#64) .full
                (leBytes64 (rpos + BitVec.ofNat 64 (idx + (intscanAccum effBase acc true (bs.drop idx)).2.2))) ∗
              ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
              ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
              ptsTo rpos dqBuf bs ∗
              tpidrOwn .discarded tp ∗
              ptsTo (tp - 0xa4#64) .full (leBytes32 34#32) ∗ P := by
  intro rem
  induction rem with
  | zero => intro idx hlen _ hlt; omega
  | succ rem' ih =>
    intro idx hlen rbL hlt hZero hspL hx4 hx19 hx21 hx22 hx23 hx24 hcsL
    rcases hPl with ⟨hSym, hv56, hv512, hv628, hv632, hVen1344, hv1480, hv1516⟩
    have hPlFull : ScanIntPlacement pl :=
      ⟨hSym, hv56, hv512, hv628, hv632, hVen1344, hv1480, hv1516⟩
    unfold intscanAddr intscanAtomCtx
    have hrbL : rbL = { rbL with
        sp := rb0.sp - 0x60#64, x19 := f, x22 := lim,
        x24 := pl.atomAddr tableAtomId } := by
      cases rbL; simp only [MachineRegs.mk.injEq, true_and, and_true]
      exact ⟨hx19, hx22, hx24, hspL⟩
    rw [hrbL]
    have hsp16 : (rb0.sp - 0x60#64).toNat % 16 = 0 := by bv_omega
    sym_steps 1
    sym_branch hStopDig
    · -- `w4 ≥ effBase`: exit drain loop to `+0540` (`errno := 34`, clamp, `shunget`, return)
      have hGe : ¬ intscanDigitVal bs[idx] < effBase := by
        have h1 : BitVec.truncate 32 rbL.x21 ≤ BitVec.truncate 32 rbL.x4 := of_decide_eq_true hStopDig
        rw [hx4, hx21] at h1
        have hle255 := intscanDigitVal_le_255 bs[idx]
        bv_omega
      have hAccEq : intscanAccum effBase acc true (bs.drop idx) = (acc, true, 0) := by
        rw [List.drop_eq_getElem_cons hlt, intscanAccum_cons_stop _ _ _ _ _ hGe]
      rw [hAccEq]; simp only [Nat.add_zero]
      have hErrCtx : AbiCallOk onExit (pl.symAddr "___errno_location")
          (CodeAtomLoaded intscanAtom pl ∗ scanIntRodataCtx pl ∗ ctxErr)
          (errnoLocationSpec tp) :=
        AbiCallOk.mono_ctx (by sep_perm) hErrno
      sym_call hErrCtx
      have hcsE : CalleeSavedPreserved _ rb_ret := hcs
      sym_open_inv as ⟨hErrRet⟩
      rw [hErrRet]
      sym_steps 3
      sym_branch hLimOdd
      · -- `lim` is odd (`lim[0] = true`): jump to `+0614` -> `x20 := lim, w23 := 0`, `shunget` -> `+058c` (returns `lim`)
        have hOdd : lim.getLsbD 0 = true := by simpa using hLimOdd
        have hFinEq : (intscanFinish acc true neg lim).1 = lim := by
          unfold intscanFinish; simp [hOdd]
        rw [hFinEq]
        sym_steps 3
        sym_branch hTbz
        · -- `shlim[63] = false` -> jump to `+0578` (`rpos--`) -> `+0584` (`cmp lim, lim`, `b.ls 0x5b4` -> `w0 = 0+1`, `bic x0, x0, lim` has bit 0 = 0 since `lim` odd! -> `+05c0`: `b.hs 0x58c` -> returns `lim`!)
          sym_steps 4
          have hSub : rpos + BitVec.ofNat 64 (idx + 1) - 1#64 = rpos + BitVec.ofNat 64 idx := by bv_omega
          rw [hSub]
          sym_branch hLeSelf
          · sym_steps 2
            have hBit0 : (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64 + BitVec.truncate 32 1#64) &&& ~~~lim).getLsbD 0 = false := by
              rw [BitVec.getLsbD_and, BitVec.getLsbD_not, hOdd]; decide
            sym_branch hTbnz0
            sym_steps 1
            sym_branch hHsSelf
            sym_bind_regs rb58c
            exact Reaches.mono_pre (by unfold intscanAtomCtx; sep_frame)
              (intscan_ret_58c_ok onExit pl rb0 rb58c lim false hsp0 rfl hsp_bd rfl rfl
                { x25_eq := hcsL.x25_eq, x26_eq := hcsL.x26_eq,
                  x27_eq := hcsL.x27_eq, x28_eq := hcsL.x28_eq,
                  d8_eq := hcsE.d8_eq.trans hcsL.d8_eq, d9_eq := hcsE.d9_eq.trans hcsL.d9_eq,
                  d10_eq := hcsE.d10_eq.trans hcsL.d10_eq, d11_eq := hcsE.d11_eq.trans hcsL.d11_eq,
                  d12_eq := hcsE.d12_eq.trans hcsL.d12_eq, d13_eq := hcsE.d13_eq.trans hcsL.d13_eq,
                  d14_eq := hcsE.d14_eq.trans hcsL.d14_eq, d15_eq := hcsE.d15_eq.trans hcsL.d15_eq }
                cap _)
          · exfalso; exact of_decide_eq_false hLeSelf (by bv_omega)
        · exfalso
          have h1 : shlim.getLsbD 63 = true := by simpa using hTbz
          rw [← BitVec.msb_eq_getLsbD_last] at h1; simp [hshlim] at h1
      · -- `lim` is even (`lim[0] = false`): `+0554` -> `x20 := lim`, `shunget` (`+0578`), then `+0584`
        have hEven : lim.getLsbD 0 = false := by simpa using hLimOdd
        sym_steps 2
        sym_branch hTbz
        · -- `shlim[63] = false` -> jump to `+0578` (`rpos--`) -> `+0584` (`cmp lim, lim` -> `+05b4`)
          sym_steps 4
          have hSub : rpos + BitVec.ofNat 64 (idx + 1) - 1#64 = rpos + BitVec.ofNat 64 idx := by bv_omega
          rw [hSub]
          sym_branch hLeSelf
          · sym_steps 2
            have hBit0 : (BitVec.zeroExtend 64 (BitVec.truncate 32 rbL.x23 + BitVec.truncate 32 1#64) &&& ~~~lim).getLsbD 0 = !neg := by
              rw [hx23]
              cases neg
              · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
                rw [BitVec.getLsbD_and, BitVec.getLsbD_not, hEven]; decide
              · simp only [↓reduceIte, Bool.not_true]
                have h0 : BitVec.zeroExtend 64 ((0xffffffff#32 : BitVec 32) + BitVec.truncate 32 1#64) = 0#64 := by decide
                rw [h0, BitVec.zero_and]; decide
            sym_branch hTbnz
            · -- `!neg`: jump to `+05ec` (`errno := 34` again, return `lim - 1`)
              have hNotNeg : neg = false := by
                cases neg
                · rfl
                · cases hTbnz
              have hFinEq : (intscanFinish acc true neg lim).1 = lim - 1#64 := by
                unfold intscanFinish; simp only [↓reduceIte, hEven, Bool.false_eq_true, hNotNeg]
              rw [hFinEq]
              sym_call hErrCtx
              have hcsE2 : CalleeSavedPreserved _ rb_ret := hcs
              sym_open_inv as ⟨hErrRet2⟩
              rw [hErrRet2]
              sym_steps 9
              simp only [word64_pair_lo_si, word64_pair_hi_si]
              sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x50#64)
                (bs := leBytes64 rb0.x19 ++ leBytes64 rb0.x20) (len := 16) (leBytes64_pair_len_si _ _))
              sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x40#64)
                (bs := leBytes64 rb0.x21 ++ leBytes64 rb0.x22) (len := 16) (leBytes64_pair_len_si _ _))
              sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x30#64)
                (bs := leBytes64 rb0.x23 ++ leBytes64 rb0.x24) (len := 16) (leBytes64_pair_len_si _ _))
              stack_frame join (rb0.sp - 0x50#64)
              sym_bind_regs rb5a4
              exact Reaches.mono_pre (by unfold intscanAtomCtx; sep_frame)
                (intscan_ret_5a4_ok onExit pl rb0 rb5a4 (lim - 1#64) hsp0 rfl hsp_bd rfl
                  { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
                    x23_eq := rfl, x24_eq := rfl,
                    x25_eq := hcsL.x25_eq, x26_eq := hcsL.x26_eq,
                    x27_eq := hcsL.x27_eq, x28_eq := hcsL.x28_eq,
                    d8_eq := hcsE2.d8_eq.trans (hcsE.d8_eq.trans hcsL.d8_eq),
                    d9_eq := hcsE2.d9_eq.trans (hcsE.d9_eq.trans hcsL.d9_eq),
                    d10_eq := hcsE2.d10_eq.trans (hcsE.d10_eq.trans hcsL.d10_eq),
                    d11_eq := hcsE2.d11_eq.trans (hcsE.d11_eq.trans hcsL.d11_eq),
                    d12_eq := hcsE2.d12_eq.trans (hcsE.d12_eq.trans hcsL.d12_eq),
                    d13_eq := hcsE2.d13_eq.trans (hcsE.d13_eq.trans hcsL.d13_eq),
                    d14_eq := hcsE2.d14_eq.trans (hcsE.d14_eq.trans hcsL.d14_eq),
                    d15_eq := hcsE2.d15_eq.trans (hcsE.d15_eq.trans hcsL.d15_eq) }
                  cap _)
            · -- `neg = true`: `+05c0`: `cmp lim, lim; b.hs 0x58c` -> returns `-lim`
              have hNegT : neg = true := by
                cases neg
                · cases hTbnz
                · rfl
              have hFinEq : (intscanFinish acc true neg lim).1 = (if neg then -lim else lim) := by
                unfold intscanFinish; simp only [↓reduceIte, hEven, Bool.false_eq_true, hNegT]
              rw [hFinEq]
              sym_steps 1
              sym_branch hHsSelf
              sym_bind_regs rb58c
              exact Reaches.mono_pre (by unfold intscanAtomCtx; sep_frame)
                (intscan_ret_58c_ok onExit pl rb0 rb58c lim neg hsp0 rfl hsp_bd rfl hx23
                  { x25_eq := hcsL.x25_eq, x26_eq := hcsL.x26_eq,
                    x27_eq := hcsL.x27_eq, x28_eq := hcsL.x28_eq,
                    d8_eq := hcsE.d8_eq.trans hcsL.d8_eq, d9_eq := hcsE.d9_eq.trans hcsL.d9_eq,
                    d10_eq := hcsE.d10_eq.trans hcsL.d10_eq, d11_eq := hcsE.d11_eq.trans hcsL.d11_eq,
                    d12_eq := hcsE.d12_eq.trans hcsL.d12_eq, d13_eq := hcsE.d13_eq.trans hcsL.d13_eq,
                    d14_eq := hcsE.d14_eq.trans hcsL.d14_eq, d15_eq := hcsE.d15_eq.trans hcsL.d15_eq }
                  cap _)
          · exfalso; exact of_decide_eq_false hLeSelf (by bv_omega)
        · exfalso
          have h1 : shlim.getLsbD 63 = true := by simpa using hTbz
          rw [← BitVec.msb_eq_getLsbD_last] at h1; simp [hshlim] at h1
    · -- `w4 < effBase`: drain digit, read next byte `bs[idx + 1]`, lookup in `table`, loop to `+0510`
      have hLt : intscanDigitVal bs[idx] < effBase := by
        have h1 : ¬ (BitVec.truncate 32 rbL.x21 ≤ BitVec.truncate 32 rbL.x4) := of_decide_eq_false hStopDig
        rw [hx4, hx21] at h1
        have hle255 := intscanDigitVal_le_255 bs[idx]
        bv_omega
      have hNe0 : bs[idx] ≠ 0#8 := by
        intro h0; rw [h0, intscanDigitVal_zero] at hLt; omega
      have hZero' := mem_zero_drop_succ bs idx hlt hNe0 hZero
      have hlt' : idx + 1 < bs.length := mem_zero_drop_lt bs (idx + 1) hZero'
      sym_steps 4
      sym_branch hEqShend
      · exfalso
        have hEq : rpos + BitVec.ofNat 64 (idx + 1) = shend := by
          have h1 := beq_iff_eq.mp hEqShend
          simpa [AtomSep.Pure.word64OfBytesLE_leBytes64] using h1
        exact hNoShend (idx + 1) hlt' hEq
      · sep_apply (ptsTo_focus_byte_at rpos dqBuf bs (idx + 1) hlt' hbd)
        sym_open_inv as ⟨Rbuf, hBufBack⟩
        sym_steps 4
        sep_apply hBufBack
        sep_apply (local_rodata_table_byte pl bs[idx + 1])
        have hTblAddr : pl.atomAddr tableAtomId + BitVec.ofNat 64 (bs[idx + 1].toNat + 1) =
            pl.atomAddr tableAtomId + BitVec.zeroExtend 64 bs[idx + 1] + 1#64 := by bv_omega
        rw [hTblAddr]
        sym_steps 1
        have hDropEq : intscanAccum effBase acc true (bs.drop idx) =
            ((intscanAccum effBase acc true (bs.drop (idx + 1))).1,
             (intscanAccum effBase acc true (bs.drop (idx + 1))).2.1,
             (intscanAccum effBase acc true (bs.drop (idx + 1))).2.2 + 1) := by
          rw [List.drop_eq_getElem_cons hlt, intscanAccum_cons_digit _ _ _ _ _ hLt]
          simp only [Bool.not_true, Bool.false_eq_true, false_and, ↓reduceIte]
        rw [hDropEq]
        have hIdxAdd : idx + ((intscanAccum effBase acc true (bs.drop (idx + 1))).2.2 + 1) =
            (idx + 1) + (intscanAccum effBase acc true (bs.drop (idx + 1))).2.2 := by omega
        rw [hIdxAdd]
        sym_bind_regs rbNext
        exact Reaches.mono_pre (by unfold intscanAtomCtx; sep_frame)
          (ih (idx + 1) (by omega) rbNext hlt' hZero' rfl
            (by dsimp only [rbNext]; have := intscanDigitVal_le_255 bs[idx + 1]; bv_omega)
            rfl hx21 rfl hx23 rfl
            { x25_eq := hcsL.x25_eq, x26_eq := hcsL.x26_eq, x27_eq := hcsL.x27_eq, x28_eq := hcsL.x28_eq,
              d8_eq := hcsL.d8_eq, d9_eq := hcsL.d9_eq, d10_eq := hcsL.d10_eq, d11_eq := hcsL.d11_eq,
              d12_eq := hcsL.d12_eq, d13_eq := hcsL.d13_eq, d14_eq := hcsL.d14_eq, d15_eq := hcsL.d15_eq })

/-! ## 3. Pure Loop Arithmetic Helpers -/

private theorem intscanAccum_ovf_step (base acc : Nat) (b : BitVec 8) (rest : List (BitVec 8))
    (hDig : intscanDigitVal b < base) (hOvf : ¬ acc * base + intscanDigitVal b < 2 ^ 64) :
    intscanAccum base acc false (b :: rest) = intscanAccum base acc true (b :: rest) := by
  simp only [intscanAccum, hDig, ↓reduceIte, Bool.not_false, true_and, hOvf,
    Bool.not_true, Bool.false_eq_true, false_and]

private theorem intscanAccum_true_ovf (base acc : Nat) (bs : List (BitVec 8)) :
    (intscanAccum base acc true bs).2.1 = true := by
  induction bs generalizing acc with
  | nil => rfl
  | cons b rest ih =>
    by_cases hDig : intscanDigitVal b < base
    · simp only [intscanAccum, hDig, ↓reduceIte, Bool.not_true, Bool.false_eq_true, false_and]
      exact ih acc
    · simp only [intscanAccum, hDig, ↓reduceIte]

private theorem base10_digit_le_iff (b : BitVec 8) :
    (BitVec.zeroExtend 32 b - 0x30#32 ≤ 9#32) ↔ intscanDigitVal b < 10 := by
  revert b; decide +kernel

private theorem base10_digit_val_eq (b : BitVec 8) (h : intscanDigitVal b < 10) :
    (BitVec.zeroExtend 32 b - 0x30#32).toNat = intscanDigitVal b := by
  revert b h; decide +kernel

private theorem nat_mul_pow2_or_eq_add (a d k : Nat) (hd : d < 2 ^ k) :
    (a * 2 ^ k) ||| d = a * 2 ^ k + d := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  by_cases hi : i < k
  · have h1 : (a * 2 ^ k).testBit i = false := by
      rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
      simp [Nat.not_le.mpr hi]
    have h2 : (a * 2 ^ k + d).testBit i = d.testBit i := by
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hpow : 2 ^ k = 2 ^ (k - i) * 2 ^ i := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
      have hdiv : (a * 2 ^ k + d) / 2 ^ i = a * 2 ^ (k - i) + d / 2 ^ i := by
        rw [hpow, ← Nat.mul_assoc, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega : 0 < 2)), Nat.add_comm]
      rw [hdiv]
      have heven : 2 ∣ 2 ^ (k - i) := by
        rw [show k - i = (k - i - 1) + 1 by omega, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
      obtain ⟨m, hm⟩ := heven
      rw [hm, ← Nat.mul_assoc]
      have hmod : (1 &&& (a * 2 * m + d / 2 ^ i)) = (1 &&& (d / 2 ^ i)) := by
        simp only [Nat.one_and_eq_mod_two]
        rw [show a * 2 * m = 2 * (a * m) by rw [Nat.mul_comm a 2, Nat.mul_assoc]]
        omega
      rw [hmod]
    rw [h1, Bool.false_or, h2]
  · have hge : k ≤ i := Nat.le_of_not_lt hi
    have hpowlt : d < 2 ^ i := Nat.lt_of_lt_of_le hd (Nat.pow_le_pow_right (by omega) hge)
    have h1 : d.testBit i = false := Nat.testBit_lt_two_pow hpowlt
    have h2 : (a * 2 ^ k).testBit i = (a * 2 ^ k + d).testBit i := by
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hpow : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by rw [← Nat.pow_add, Nat.add_sub_cancel' hge]
      have hdiv1 : (a * 2 ^ k + d) / 2 ^ i = (a * 2 ^ k + d) / 2 ^ k / 2 ^ (i - k) := by
        rw [hpow, Nat.div_div_eq_div_mul]
      have hdiv2 : (a * 2 ^ k) / 2 ^ i = a / 2 ^ (i - k) := by
        rw [hpow, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (Nat.pow_pos (by omega : 0 < 2))]
      have hdiv3 : (a * 2 ^ k + d) / 2 ^ k = a := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega : 0 < 2)), Nat.div_eq_of_lt hd, Nat.zero_add]
      rw [hdiv1, hdiv2, hdiv3]
    rw [h1, Bool.or_false, h2]

private theorem pow2_orr_eq_mul_add_32 (base acc d : Nat)
    (hPow : base = 2 ∨ base = 4 ∨ base = 8 ∨ base = 16 ∨ base = 32)
    (hd : d < base) (hacc : acc ≤ 0x7ffffff) :
    BitVec.zeroExtend 64
      (((BitVec.ofNat 32 acc) <<< ((BitVec.ofNat 32 (intscanPow2Shift base)).toNat % 32)) |||
        BitVec.ofNat 32 d) = BitVec.ofNat 64 (acc * base + d) := by
  rcases hPow with rfl | rfl | rfl | rfl | rfl
  · have h1 := nat_mul_pow2_or_eq_add acc d 1 hd
    apply BitVec.eq_of_toNat_eq
    simp only [intscanPow2Shift, BitVec.toNat_setWidth, BitVec.toNat_or, BitVec.toNat_shiftLeft,
      BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega : acc < 2 ^ 32), Nat.mod_eq_of_lt (by omega : d < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : acc * 2 ^ 1 < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : acc * 2 + d < 2 ^ 64)]
    have hlt64 : (acc * 2 ^ 1) ||| d < 2 ^ 64 := by rw [h1]; omega
    rw [Nat.mod_eq_of_lt hlt64]; exact h1
  · have h1 := nat_mul_pow2_or_eq_add acc d 2 hd
    apply BitVec.eq_of_toNat_eq
    simp only [intscanPow2Shift, BitVec.toNat_setWidth, BitVec.toNat_or, BitVec.toNat_shiftLeft,
      BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega : acc < 2 ^ 32), Nat.mod_eq_of_lt (by omega : d < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : acc * 2 ^ 2 < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : acc * 4 + d < 2 ^ 64)]
    have hlt64 : (acc * 2 ^ 2) ||| d < 2 ^ 64 := by rw [h1]; omega
    rw [Nat.mod_eq_of_lt hlt64]; exact h1
  · have h1 := nat_mul_pow2_or_eq_add acc d 3 hd
    apply BitVec.eq_of_toNat_eq
    simp only [intscanPow2Shift, BitVec.toNat_setWidth, BitVec.toNat_or, BitVec.toNat_shiftLeft,
      BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega : acc < 2 ^ 32), Nat.mod_eq_of_lt (by omega : d < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : acc * 2 ^ 3 < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : acc * 8 + d < 2 ^ 64)]
    have hlt64 : (acc * 2 ^ 3) ||| d < 2 ^ 64 := by rw [h1]; omega
    rw [Nat.mod_eq_of_lt hlt64]; exact h1
  · have h1 := nat_mul_pow2_or_eq_add acc d 4 hd
    apply BitVec.eq_of_toNat_eq
    simp only [intscanPow2Shift, BitVec.toNat_setWidth, BitVec.toNat_or, BitVec.toNat_shiftLeft,
      BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega : acc < 2 ^ 32), Nat.mod_eq_of_lt (by omega : d < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : acc * 2 ^ 4 < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : acc * 16 + d < 2 ^ 64)]
    have hlt64 : (acc * 2 ^ 4) ||| d < 2 ^ 64 := by rw [h1]; omega
    rw [Nat.mod_eq_of_lt hlt64]; exact h1
  · have h1 := nat_mul_pow2_or_eq_add acc d 5 hd
    apply BitVec.eq_of_toNat_eq
    simp only [intscanPow2Shift, BitVec.toNat_setWidth, BitVec.toNat_or, BitVec.toNat_shiftLeft,
      BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega : acc < 2 ^ 32), Nat.mod_eq_of_lt (by omega : d < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : acc * 2 ^ 5 < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : acc * 32 + d < 2 ^ 64)]
    have hlt64 : (acc * 2 ^ 5) ||| d < 2 ^ 64 := by rw [h1]; omega
    rw [Nat.mod_eq_of_lt hlt64]; exact h1

private theorem pow2_orr_eq_mul_add_64 (base acc d : Nat)
    (hPow : base = 2 ∨ base = 4 ∨ base = 8 ∨ base = 16 ∨ base = 32)
    (hd : d < base)
    (hacc : acc ≤ ((0xffffffffffffffff#64 : BitVec 64) >>> intscanPow2Shift base).toNat) :
    (BitVec.ofNat 64 d ||| ((BitVec.ofNat 64 acc) <<< intscanPow2Shift base)) =
      BitVec.ofNat 64 (acc * base + d) ∧ acc * base + d < 2 ^ 64 := by
  rcases hPow with rfl | rfl | rfl | rfl | rfl
  · simp only [intscanPow2Shift] at hacc ⊢
    have hlt64 : acc * 2 + d < 2 ^ 64 := by bv_omega
    refine ⟨?_, hlt64⟩
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by bv_omega : acc < 2 ^ 64), Nat.mod_eq_of_lt (by omega : d < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : acc * 2 ^ 1 < 2 ^ 64), Nat.mod_eq_of_lt hlt64, Nat.or_comm]
    exact nat_mul_pow2_or_eq_add acc d 1 hd
  · simp only [intscanPow2Shift] at hacc ⊢
    have hlt64 : acc * 4 + d < 2 ^ 64 := by bv_omega
    refine ⟨?_, hlt64⟩
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by bv_omega : acc < 2 ^ 64), Nat.mod_eq_of_lt (by omega : d < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : acc * 2 ^ 2 < 2 ^ 64), Nat.mod_eq_of_lt hlt64, Nat.or_comm]
    exact nat_mul_pow2_or_eq_add acc d 2 hd
  · simp only [intscanPow2Shift] at hacc ⊢
    have hlt64 : acc * 8 + d < 2 ^ 64 := by bv_omega
    refine ⟨?_, hlt64⟩
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by bv_omega : acc < 2 ^ 64), Nat.mod_eq_of_lt (by omega : d < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : acc * 2 ^ 3 < 2 ^ 64), Nat.mod_eq_of_lt hlt64, Nat.or_comm]
    exact nat_mul_pow2_or_eq_add acc d 3 hd
  · simp only [intscanPow2Shift] at hacc ⊢
    have hlt64 : acc * 16 + d < 2 ^ 64 := by bv_omega
    refine ⟨?_, hlt64⟩
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by bv_omega : acc < 2 ^ 64), Nat.mod_eq_of_lt (by omega : d < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : acc * 2 ^ 4 < 2 ^ 64), Nat.mod_eq_of_lt hlt64, Nat.or_comm]
    exact nat_mul_pow2_or_eq_add acc d 4 hd
  · simp only [intscanPow2Shift] at hacc ⊢
    have hlt64 : acc * 32 + d < 2 ^ 64 := by bv_omega
    refine ⟨?_, hlt64⟩
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by bv_omega : acc < 2 ^ 64), Nat.mod_eq_of_lt (by omega : d < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : acc * 2 ^ 5 < 2 ^ 64), Nat.mod_eq_of_lt hlt64, Nat.or_comm]
    exact nat_mul_pow2_or_eq_add acc d 5 hd

private theorem pow2_ovf_of_gt (base acc d : Nat)
    (hPow : base = 2 ∨ base = 4 ∨ base = 8 ∨ base = 16 ∨ base = 32)
    (hacc : ((0xffffffffffffffff#64 : BitVec 64) >>> intscanPow2Shift base).toNat < acc) :
    ¬ acc * base + d < 2 ^ 64 := by
  rcases hPow with rfl | rfl | rfl | rfl | rfl <;> (
    dsimp only [intscanPow2Shift] at hacc
    bv_omega)

/-! ## 4. Base-10 Accumulation Loops (`+02ac`, `+0300`) -/

/-- 64-bit base-10 accumulation loop (`+0300..+035c`, `+04e0..+04fc`). -/
private theorem umulh_toNat (acc base : Nat) (hacc : acc < 2 ^ 64) (hbase : base < 2 ^ 64) :
    (BitVec.truncate 64
      ((BitVec.zeroExtend 128 (BitVec.ofNat 64 acc) *
        BitVec.zeroExtend 128 (BitVec.ofNat 64 base)) >>> 64)).toNat =
      acc * base / 2 ^ 64 := by
  have hprod : acc * base < 2 ^ 128 := by
    have : acc * base < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' hacc hbase
    simpa using this
  have hdiv : acc * base / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' hacc hbase)
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_mul,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hacc, Nat.mod_eq_of_lt hbase,
    Nat.mod_eq_of_lt (by omega : acc < 2 ^ 128), Nat.mod_eq_of_lt (by omega : base < 2 ^ 128),
    Nat.mod_eq_of_lt hprod, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hdiv]

private theorem truncate32_zeroExtend64_or (a b : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 a ||| BitVec.zeroExtend 64 b) = a ||| b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi]

private theorem and_0xff_eq_of_truncate32 (x : BitVec 64) (n : Nat) (hn : n < 256)
    (ht : BitVec.truncate 32 x = BitVec.ofNat 32 n) :
    (x &&& 0xff#64) = BitVec.ofNat 64 n := by
  have h1 : x.toNat % 2 ^ 32 = n := by
    have := congrArg BitVec.toNat ht
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    rwa [Nat.mod_eq_of_lt (by omega : n < 2 ^ 32)] at this
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat,
    show (0xff#64 : BitVec 64).toNat = 2 ^ 8 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
  have : x.toNat % 2 ^ 8 = (x.toNat % 2 ^ 32) % 2 ^ 8 := by omega
  rw [this, h1, Nat.mod_eq_of_lt hn]

private theorem sxtw_reg_eq_of_truncate32 (x : BitVec 64) (n : Nat) (hn : n < 2 ^ 31)
    (ht : BitVec.truncate 32 x = BitVec.ofNat 32 n) :
    (x &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
      (if x.getLsbD 31 = true then 18446744073709551615#64 else 0#64) &&&
        ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1)) = BitVec.ofNat 64 n := by
  have hmod : x.toNat % 2 ^ 32 = n := by
    have := congrArg BitVec.toNat ht
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    rwa [Nat.mod_eq_of_lt (by omega : n < 2 ^ 32)] at this
  have hbit31 : x.getLsbD 31 = false := by
    rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat, Nat.testBit, Nat.shiftRight_eq_div_pow]
    have : (x.toNat / 2 ^ 31) % 2 = ((x.toNat % 2 ^ 32) / 2 ^ 31) % 2 := by omega
    rw [Nat.one_and_eq_mod_two, this, hmod, Nat.div_eq_of_lt hn]; decide
  rw [hbit31]; simp only [Bool.false_eq_true, ↓reduceIte, BitVec.zero_and, BitVec.or_zero]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat,
    show (Nat.shiftLeft 1 32 - 1) % 2 ^ 64 = 2 ^ 32 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
  exact hmod

private theorem signExtend64_zeroExtend32_u8 (b : BitVec 8) :
    BitVec.signExtend 64 (BitVec.zeroExtend 32 b) = BitVec.ofNat 64 b.toNat := by
  revert b; decide

private theorem intscan_base10_64_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxErr : SepProp} [SepPersistent ctxErr]
    (hPl : ScanIntPlacement pl)
    (tp : BitVec 64)
    (hErrno : AbiCallOk onExit (pl.symAddr "___errno_location") ctxErr (errnoLocationSpec tp))
    (f rpos shend shlim lim : BitVec 64) (dqBuf dqShend dqShlim : Dfrac)
    (bs : List (BitVec 8))
    (hshlim : shlim.msb = false)
    (hbd : rpos.toNat + bs.length ≤ 2 ^ 64)
    (hNoShend : ∀ i < bs.length, rpos + BitVec.ofNat 64 i ≠ shend)
    (oldErrno : BitVec 32)
    (rb0 : MachineRegs) (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bd : 0x60 ≤ rb0.sp.toNat)
    (cap : Nat) (neg : Bool) (P : SepProp) :
    ∀ (rem idx acc : Nat), idx + rem = bs.length → acc < 2 ^ 64 →
      ∀ (rbL : MachineRegs) (hlt : idx < bs.length),
        0#8 ∈ bs.drop idx →
        rbL.sp = rb0.sp - 0x60#64 →
        BitVec.truncate 32 rbL.x0 = BitVec.zeroExtend 32 bs[idx] →
        BitVec.truncate 32 rbL.x2 = BitVec.zeroExtend 32 bs[idx] - 0x30#32 →
        rbL.x19 = f →
        rbL.x20 = BitVec.ofNat 64 acc →
        rbL.x21 = 0x1999999999999999#64 →
        rbL.x22 = lim →
        BitVec.truncate 32 rbL.x23 = (if neg then 0xffffffff#32 else 0#32) →
        CalleeSavedPreserved rb0 { rbL with
          x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
          x23 := rb0.x23, x24 := rb0.x24, x29 := rb0.x29, sp := rb0.sp } →
        Reaches onExit (intscanAddr pl + 0x300#64)
          (intscanAtomCtx pl ∗ ctxErr ∗ regsOwn rbL ∗
            StackBelow (rb0.sp - 0x60#64) cap ∗
            ptsTo (rb0.sp - 0x60#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
            ptsTo (rb0.sp - 0x50#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
            ptsTo (rb0.sp - 0x40#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
            ptsTo (rb0.sp - 0x30#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
            ptsToUninit (rb0.sp - 0x20#64) 0x20 ∗
            ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 (idx + 1))) ∗
            ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
            ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
            ptsTo rpos dqBuf bs ∗
            tpidrOwn .discarded tp ∗
            ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ P)
          fun pc' =>
            let accRes := intscanAccum 10 acc false (bs.drop idx)
            let finRes := intscanFinish accRes.1 accRes.2.1 neg lim
            ⌜pc' = rb0.x30⌝ ∗
            sepExists fun rb' =>
              ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.x0 = finRes.1⌝ ∗
              regsOwn rb' ∗ StackBelow rb0.sp (cap + 0x60) ∗
              ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 (idx + accRes.2.2))) ∗
              ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
              ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
              ptsTo rpos dqBuf bs ∗
              tpidrOwn .discarded tp ∗
              ptsTo (tp - 0xa4#64) .full (leBytes32 (finRes.2.getD oldErrno)) ∗ P := by
  intro rem
  induction rem with
  | zero =>
    intro idx _ _ _ _ hlt; omega
  | succ rem ih =>
    intro idx acc hrem hacc rbL hlt hZero hsp hx0 hx2 hx19 hx20 hx21 hx22 hx23 hcsL
    unfold intscanAddr intscanAtomCtx
    have hrbL : rbL = { rbL with
        x19 := f, x20 := BitVec.ofNat 64 acc,
        x21 := 0x1999999999999999#64, x22 := lim, sp := rb0.sp - 0x60#64 } := by
      cases rbL; simp_all
    sep_apply (Entails.of_eq (congrArg regsOwn hrbL))
    sym_steps 4
    sym_branch hNonDig
    · -- `w2 > 9`: non-digit -> `+0570`
      have hNotDig : ¬ intscanDigitVal bs[idx] < 10 := by
        have h1 : 9#32 < BitVec.truncate 32 rbL.x2 := of_decide_eq_true hNonDig
        rw [hx2] at h1
        intro hd
        have h2 := (base10_digit_le_iff bs[idx]).mpr hd
        bv_omega
      have hAccEq : intscanAccum 10 acc false (bs.drop idx) = (acc, false, 0) := by
        rw [List.drop_eq_getElem_cons hlt]; simp only [intscanAccum, hNotDig, ↓reduceIte]
      dsimp only; rw [hAccEq]; simp only [Nat.add_zero]
      sym_bind_regs rb570
      exact Reaches.mono_pre (by unfold intscanAtomCtx; sep_frame)
        (Reaches.mono_post (fun _ => sepConj_mono (Entails.refl _) (sepExists_mono fun _ => by sep_perm))
        (intscan_finish_570_ok onExit pl hPl tp hErrno f rpos shend shlim lim dqShend dqShlim
          hshlim oldErrno rb0 rb570 hsp0 hsp_bd cap acc neg idx rfl rfl rfl rfl hx23
          { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl, x24_eq := rfl,
            x25_eq := hcsL.x25_eq, x26_eq := hcsL.x26_eq, x27_eq := hcsL.x27_eq, x28_eq := hcsL.x28_eq,
            x29_eq := rfl, sp_eq := rfl,
            d8_eq := hcsL.d8_eq, d9_eq := hcsL.d9_eq, d10_eq := hcsL.d10_eq, d11_eq := hcsL.d11_eq,
            d12_eq := hcsL.d12_eq, d13_eq := hcsL.d13_eq, d14_eq := hcsL.d14_eq, d15_eq := hcsL.d15_eq }
          (ptsTo rpos dqBuf bs ∗ P)))
    · -- `w2 ≤ 9`: valid base-10 digit `d < 10`
      have hDig : intscanDigitVal bs[idx] < 10 := by
        have h1 : ¬ (9#32 < BitVec.truncate 32 rbL.x2) := of_decide_eq_false hNonDig
        rw [hx2] at h1
        exact (base10_digit_le_iff bs[idx]).mp (by bv_omega)
      have hValEq : (BitVec.zeroExtend 32 bs[idx] - 0x30#32).toNat = intscanDigitVal bs[idx] :=
        base10_digit_val_eq bs[idx] hDig
      have hx2Nat : BitVec.truncate 32 rbL.x2 = BitVec.ofNat 32 (intscanDigitVal bs[idx]) := by
        rw [hx2]; apply BitVec.eq_of_toNat_eq
        rw [hValEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hSxtw : (rbL.x2 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
          (if rbL.x2.getLsbD 31 = true then 18446744073709551615#64 else 0#64) &&&
            ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1)) =
          BitVec.ofNat 64 (intscanDigitVal bs[idx]) :=
        sxtw_reg_eq_of_truncate32 rbL.x2 (intscanDigitVal bs[idx]) (by omega) hx2Nat
      have hSxtw0 : BitVec.signExtend 64 (BitVec.truncate 32 rbL.x0) =
          BitVec.ofNat 64 bs[idx].toNat := by
        rw [hx0]; exact signExtend64_zeroExtend32_u8 bs[idx]
      sym_steps 1
      sym_branch hOvf1
      · -- `acc > 0x1999999999999999`: jump to `+04e0` -> `+0434` -> `+0510`
        have hGt : 0x1999999999999999 < acc := by
          have h1 : (0x1999999999999999#64 : BitVec 64) < BitVec.ofNat 64 acc := of_decide_eq_true hOvf1
          bv_omega
        have hOvf : ¬ acc * 10 + intscanDigitVal bs[idx] < 2 ^ 64 := by omega
        sym_steps 3
        sep_apply (local_rodata_table_byte pl bs[idx])
        have hTblAddr : pl.atomAddr tableAtomId + BitVec.ofNat 64 (bs[idx].toNat + 1) =
            Add.add (Arm64.Obj.pageOf (pl.atomAddr tableAtomId)) (Arm64.Obj.lo12Of (pl.atomAddr tableAtomId)) +
            BitVec.signExtend 64 (BitVec.truncate 32 rbL.x0) + 1#64 := by
          rw [show Add.add (Arm64.Obj.pageOf (pl.atomAddr tableAtomId)) (Arm64.Obj.lo12Of (pl.atomAddr tableAtomId)) =
              pl.atomAddr tableAtomId from AtomSep.Pure.pageOf_add_lo12Of _, hSxtw0]
          bv_omega
        rw [hTblAddr]
        sym_steps 2
        sym_branch hNotDig4e0
        · exfalso
          have h1 : (9#32 : BitVec 32) < BitVec.zeroExtend 32 (BitVec.ofNat 8 (intscanDigitVal bs[idx])) :=
            of_decide_eq_true hNotDig4e0
          bv_omega
        · sym_steps 4
          have hOvfEq : intscanAccum 10 acc false (bs.drop idx) = intscanAccum 10 acc true (bs.drop idx) := by
            rw [List.drop_eq_getElem_cons hlt, intscanAccum_ovf_step 10 acc bs[idx] _ hDig hOvf]
          dsimp only; rw [hOvfEq, intscanAccum_true_ovf, intscanFinish_ovf_errno]
          sym_bind_regs rb510
          exact Reaches.mono_pre (by unfold intscanAtomCtx; sep_frame)
            (Reaches.mono_post (fun _ => sepConj_mono (Entails.refl _) (sepExists_mono fun _ => by dsimp only [Option.getD]; sep_perm))
            (intscan_ovf_drain_ok onExit pl hPl tp hErrno f rpos shend shlim lim dqBuf dqShend dqShlim
              bs 10 (by omega) (by omega) hshlim hbd hNoShend oldErrno rb0 hsp0 hsp_bd cap acc neg P
              (rem + 1) idx hrem rb510 hlt hZero rfl
              (by dsimp only [rb510]; bv_omega)
              rfl (by dsimp only [rb510]; decide) rfl hx23
              (by dsimp only [rb510]; exact AtomSep.Pure.pageOf_add_lo12Of _)
              { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl, x24_eq := rfl,
                x25_eq := hcsL.x25_eq, x26_eq := hcsL.x26_eq, x27_eq := hcsL.x27_eq, x28_eq := hcsL.x28_eq,
                x29_eq := rfl, sp_eq := rfl,
                d8_eq := hcsL.d8_eq, d9_eq := hcsL.d9_eq, d10_eq := hcsL.d10_eq, d11_eq := hcsL.d11_eq,
                d12_eq := hcsL.d12_eq, d13_eq := hcsL.d13_eq, d14_eq := hcsL.d14_eq, d15_eq := hcsL.d15_eq }))
      · -- `acc ≤ 0x1999999999999999`: check `~~~d < 10 * acc`
        have hLe : acc ≤ 0x1999999999999999 := by
          have h1 : ¬ ((0x1999999999999999#64 : BitVec 64) < BitVec.ofNat 64 acc) := of_decide_eq_false hOvf1
          bv_omega
        sym_steps 2
        sym_branch hOvf2
        · -- `~~~d < 10 * acc`: overflow -> `+034c` -> `+04f0` -> `+0434` -> `+0510`
          have hOvf : ¬ acc * 10 + intscanDigitVal bs[idx] < 2 ^ 64 := by
            have h1 := of_decide_eq_true hOvf2
            rw [hSxtw] at h1
            bv_omega
          sym_steps 3
          sep_apply (local_rodata_table_byte pl bs[idx])
          have hTblAddr : pl.atomAddr tableAtomId + BitVec.ofNat 64 (bs[idx].toNat + 1) =
              Add.add (Arm64.Obj.pageOf (pl.atomAddr tableAtomId)) (Arm64.Obj.lo12Of (pl.atomAddr tableAtomId)) +
              BitVec.signExtend 64 (BitVec.truncate 32 rbL.x0) + 1#64 := by
            rw [show Add.add (Arm64.Obj.pageOf (pl.atomAddr tableAtomId)) (Arm64.Obj.lo12Of (pl.atomAddr tableAtomId)) =
                pl.atomAddr tableAtomId from AtomSep.Pure.pageOf_add_lo12Of _, hSxtw0]
            bv_omega
          rw [hTblAddr]
          sym_steps 3
          sym_branch hNotDig34c
          · exfalso
            have h1 : (9#32 : BitVec 32) < BitVec.zeroExtend 32 (BitVec.ofNat 8 (intscanDigitVal bs[idx])) :=
              of_decide_eq_true hNotDig34c
            bv_omega
          · sym_steps 4
            have hOvfEq : intscanAccum 10 acc false (bs.drop idx) = intscanAccum 10 acc true (bs.drop idx) := by
              rw [List.drop_eq_getElem_cons hlt, intscanAccum_ovf_step 10 acc bs[idx] _ hDig hOvf]
            dsimp only; rw [hOvfEq, intscanAccum_true_ovf, intscanFinish_ovf_errno]
            sym_bind_regs rb510
            exact Reaches.mono_pre (by unfold intscanAtomCtx; sep_frame)
              (Reaches.mono_post (fun _ => sepConj_mono (Entails.refl _) (sepExists_mono fun _ => by dsimp only [Option.getD]; sep_perm))
              (intscan_ovf_drain_ok onExit pl hPl tp hErrno f rpos shend shlim lim dqBuf dqShend dqShlim
                bs 10 (by omega) (by omega) hshlim hbd hNoShend oldErrno rb0 hsp0 hsp_bd cap acc neg P
                (rem + 1) idx hrem rb510 hlt hZero rfl
                (by dsimp only [rb510]; bv_omega)
                rfl (by dsimp only [rb510]; decide) rfl hx23
                (by dsimp only [rb510]; exact AtomSep.Pure.pageOf_add_lo12Of _)
                { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl, x24_eq := rfl,
                  x25_eq := hcsL.x25_eq, x26_eq := hcsL.x26_eq, x27_eq := hcsL.x27_eq, x28_eq := hcsL.x28_eq,
                  x29_eq := rfl, sp_eq := rfl,
                  d8_eq := hcsL.d8_eq, d9_eq := hcsL.d9_eq, d10_eq := hcsL.d10_eq, d11_eq := hcsL.d11_eq,
                  d12_eq := hcsL.d12_eq, d13_eq := hcsL.d13_eq, d14_eq := hcsL.d14_eq, d15_eq := hcsL.d15_eq }))
        · -- No overflow: `acc * 10 + d < 2^64`
          have hNoOvf : acc * 10 + intscanDigitVal bs[idx] < 2 ^ 64 := by
            have h1 := of_decide_eq_false hOvf2
            rw [hSxtw] at h1
            bv_omega
          have hNe0 : bs[idx] ≠ 0#8 := by
            intro h0; rw [h0, intscanDigitVal_zero] at hDig; omega
          have hZero' := mem_zero_drop_succ bs idx hlt hNe0 hZero
          have hlt' : idx + 1 < bs.length := mem_zero_drop_lt bs (idx + 1) hZero'
          sym_steps 5
          sym_branch hNeShend
          · -- `rpos + (idx+1) ≠ shend`: jump to `+02f4`, load `bs[idx+1]`, loop to `+0300`
            sep_apply (ptsTo_focus_byte_at rpos dqBuf bs (idx + 1) hlt' hbd)
            sym_open_inv as ⟨Rbuf, hBufBack⟩
            sym_steps 3
            sep_apply hBufBack
            have hDropEq : intscanAccum 10 acc false (bs.drop idx) =
                ((intscanAccum 10 (acc * 10 + intscanDigitVal bs[idx]) false (bs.drop (idx + 1))).1,
                 (intscanAccum 10 (acc * 10 + intscanDigitVal bs[idx]) false (bs.drop (idx + 1))).2.1,
                 (intscanAccum 10 (acc * 10 + intscanDigitVal bs[idx]) false (bs.drop (idx + 1))).2.2 + 1) := by
              rw [List.drop_eq_getElem_cons hlt, intscanAccum_cons_digit _ _ _ _ _ hDig]
              simp only [Bool.not_false, true_and, hNoOvf, ↓reduceIte]
            dsimp only; rw [hDropEq]
            have hIdxAdd : idx + ((intscanAccum 10 (acc * 10 + intscanDigitVal bs[idx]) false (bs.drop (idx + 1))).2.2 + 1) =
                (idx + 1) + (intscanAccum 10 (acc * 10 + intscanDigitVal bs[idx]) false (bs.drop (idx + 1))).2.2 := by omega
            rw [hIdxAdd]
            sym_bind_regs rbNext
            exact Reaches.mono_pre (by unfold intscanAtomCtx; sep_frame)
              (ih (idx + 1) (acc * 10 + intscanDigitVal bs[idx]) (by omega) hNoOvf rbNext hlt' hZero' rfl
                (by dsimp only [rbNext]; bv_omega)
                (by dsimp only [rbNext]; bv_omega)
                rfl
                (by
                  dsimp only [rbNext]
                  have hC : (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true := rfl
                  rw [hC, hSxtw]
                  simp only [↓reduceIte]
                  bv_omega)
                rfl rfl hx23
                { x25_eq := hcsL.x25_eq, x26_eq := hcsL.x26_eq, x27_eq := hcsL.x27_eq, x28_eq := hcsL.x28_eq,
                  d8_eq := hcsL.d8_eq, d9_eq := hcsL.d9_eq, d10_eq := hcsL.d10_eq, d11_eq := hcsL.d11_eq,
                  d12_eq := hcsL.d12_eq, d13_eq := hcsL.d13_eq, d14_eq := hcsL.d14_eq, d15_eq := hcsL.d15_eq })
          · exfalso
            have hEq : rpos + BitVec.ofNat 64 (idx + 1) = shend := by
              simpa [AtomSep.Pure.word64OfBytesLE_leBytes64] using hNeShend
            exact hNoShend (idx + 1) hlt' hEq

/-- 32-bit fast base-10 accumulation loop (`+02ac..+02f0`). -/
private theorem intscan_base10_32_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxErr : SepProp} [SepPersistent ctxErr]
    (hPl : ScanIntPlacement pl)
    (tp : BitVec 64)
    (hErrno : AbiCallOk onExit (pl.symAddr "___errno_location") ctxErr (errnoLocationSpec tp))
    (f rpos shend shlim lim : BitVec 64) (dqBuf dqShend dqShlim : Dfrac)
    (bs : List (BitVec 8))
    (hshlim : shlim.msb = false)
    (hbd : rpos.toNat + bs.length ≤ 2 ^ 64)
    (hNoShend : ∀ i < bs.length, rpos + BitVec.ofNat 64 i ≠ shend)
    (oldErrno : BitVec 32)
    (rb0 : MachineRegs) (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bd : 0x60 ≤ rb0.sp.toNat)
    (cap : Nat) (neg : Bool) (P : SepProp) :
    ∀ (rem idx acc : Nat), idx + rem = bs.length → acc < 2 ^ 32 →
      ∀ (rbL : MachineRegs) (hlt : idx < bs.length),
        0#8 ∈ bs.drop idx →
        rbL.sp = rb0.sp - 0x60#64 →
        BitVec.truncate 32 rbL.x0 = BitVec.zeroExtend 32 bs[idx] →
        rbL.x19 = f →
        rbL.x20 = BitVec.ofNat 64 acc →
        BitVec.truncate 32 rbL.x21 = 0x19999998#32 →
        rbL.x22 = lim →
        BitVec.truncate 32 rbL.x23 = (if neg then 0xffffffff#32 else 0#32) →
        CalleeSavedPreserved rb0 { rbL with
          x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
          x23 := rb0.x23, x24 := rb0.x24, x29 := rb0.x29, sp := rb0.sp } →
        Reaches onExit (intscanAddr pl + 0x2ac#64)
          (intscanAtomCtx pl ∗ ctxErr ∗ regsOwn rbL ∗
            StackBelow (rb0.sp - 0x60#64) cap ∗
            ptsTo (rb0.sp - 0x60#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
            ptsTo (rb0.sp - 0x50#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
            ptsTo (rb0.sp - 0x40#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
            ptsTo (rb0.sp - 0x30#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
            ptsToUninit (rb0.sp - 0x20#64) 0x20 ∗
            ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 (idx + 1))) ∗
            ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
            ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
            ptsTo rpos dqBuf bs ∗
            tpidrOwn .discarded tp ∗
            ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ P)
          fun pc' =>
            let accRes := intscanAccum 10 acc false (bs.drop idx)
            let finRes := intscanFinish accRes.1 accRes.2.1 neg lim
            ⌜pc' = rb0.x30⌝ ∗
            sepExists fun rb' =>
              ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.x0 = finRes.1⌝ ∗
              regsOwn rb' ∗ StackBelow rb0.sp (cap + 0x60) ∗
              ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 (idx + accRes.2.2))) ∗
              ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
              ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
              ptsTo rpos dqBuf bs ∗
              tpidrOwn .discarded tp ∗
              ptsTo (tp - 0xa4#64) .full (leBytes32 (finRes.2.getD oldErrno)) ∗ P := by
  intro rem
  induction rem with
  | zero =>
    intro idx _ _ _ _ hlt; omega
  | succ rem ih =>
    intro idx acc hrem hacc rbL hlt hZero hsp hx0 hx19 hx20 hx21 hx22 hx23 hcsL
    unfold intscanAddr intscanAtomCtx
    have hrbL : rbL = { rbL with
        x19 := f, x20 := BitVec.ofNat 64 acc,
        x22 := lim, sp := rb0.sp - 0x60#64 } := by
      cases rbL; simp_all
    sep_apply (Entails.of_eq (congrArg regsOwn hrbL))
    sym_steps 4
    sym_steps 1
    by_cases hDig : intscanDigitVal bs[idx] < 10
    · have hCondLs : decide (BitVec.truncate 32 rbL.x0 - BitVec.truncate 32 48#64 ≤ BitVec.truncate 32 9#64) = true := by
        rw [hx0]; exact decide_eq_true ((base10_digit_le_iff bs[idx]).mpr hDig)
      rw [hCondLs]; simp only [↓reduceIte]
      sym_branch hHi
      · -- `acc > 0x19999998`: transition to 64-bit loop at `+02e8 -> +0300`
        sym_steps 3
        sym_bind_regs rb300
        exact Reaches.mono_pre (by unfold intscanAtomCtx; sep_frame)
          (intscan_base10_64_ok onExit pl hPl tp hErrno f rpos shend shlim lim dqBuf dqShend dqShlim
            bs hshlim hbd hNoShend oldErrno rb0 hsp0 hsp_bd cap neg P
            (rem + 1) idx acc hrem (by omega) rb300 hlt hZero rfl hx0
            (by dsimp only [rb300]; rw [hx0]; bv_omega)
            rfl rfl (by dsimp only [rb300]) rfl hx23
            { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl, x24_eq := rfl,
              x25_eq := hcsL.x25_eq, x26_eq := hcsL.x26_eq, x27_eq := hcsL.x27_eq, x28_eq := hcsL.x28_eq,
              x29_eq := rfl, sp_eq := rfl,
              d8_eq := hcsL.d8_eq, d9_eq := hcsL.d9_eq, d10_eq := hcsL.d10_eq, d11_eq := hcsL.d11_eq,
              d12_eq := hcsL.d12_eq, d13_eq := hcsL.d13_eq, d14_eq := hcsL.d14_eq, d15_eq := hcsL.d15_eq })
      · -- `acc ≤ 0x19999998`: update 32-bit `w20 := acc * 10 + d < 2^32`, read next byte
        have hAccLe : acc ≤ 0x19999998 := by
          have h1 := of_decide_eq_false hHi
          rw [hx21] at h1; bv_omega
        have hAcc32' : acc * 10 + intscanDigitVal bs[idx] < 2 ^ 32 := by omega
        have hAcc64' : acc * 10 + intscanDigitVal bs[idx] < 2 ^ 64 := by omega
        have hValEq := base10_digit_val_eq bs[idx] hDig
        have hNe0 : bs[idx] ≠ 0#8 := by
          intro h0; rw [h0, intscanDigitVal_zero] at hDig; omega
        have hZero' := mem_zero_drop_succ bs idx hlt hNe0 hZero
        have hlt' : idx + 1 < bs.length := mem_zero_drop_lt bs (idx + 1) hZero'
        sym_steps 5
        sym_branch hNeShend
        · sep_apply (ptsTo_focus_byte_at rpos dqBuf bs (idx + 1) hlt' hbd)
          sym_open_inv as ⟨Rbuf, hBufBack⟩
          sym_steps 2
          sep_apply hBufBack
          have hDropEq : intscanAccum 10 acc false (bs.drop idx) =
              ((intscanAccum 10 (acc * 10 + intscanDigitVal bs[idx]) false (bs.drop (idx + 1))).1,
               (intscanAccum 10 (acc * 10 + intscanDigitVal bs[idx]) false (bs.drop (idx + 1))).2.1,
               (intscanAccum 10 (acc * 10 + intscanDigitVal bs[idx]) false (bs.drop (idx + 1))).2.2 + 1) := by
            rw [List.drop_eq_getElem_cons hlt, intscanAccum_cons_digit _ _ _ _ _ hDig]
            simp only [Bool.not_false, true_and, hAcc64', ↓reduceIte]
          rw [hDropEq]
          have hIdxAdd : idx + ((intscanAccum 10 (acc * 10 + intscanDigitVal bs[idx]) false (bs.drop (idx + 1))).2.2 + 1) =
              (idx + 1) + (intscanAccum 10 (acc * 10 + intscanDigitVal bs[idx]) false (bs.drop (idx + 1))).2.2 := by omega
          rw [hIdxAdd]
          sym_bind_regs rbNext
          exact Reaches.mono_pre (by unfold intscanAtomCtx; sep_frame)
            (ih (idx + 1) (acc * 10 + intscanDigitVal bs[idx]) (by omega) hAcc32' rbNext hlt' hZero' rfl
              (by dsimp only [rbNext]; bv_omega)
              rfl
              (by
                dsimp only [rbNext]
                rw [hx0]
                have hB : bs[idx].toNat = intscanDigitVal bs[idx] + 48 := by
                  have h1 := intscanDigitVal_eq_sub30 bs[idx] hDig
                  have h2 := (base10_digit_le_iff bs[idx]).mpr hDig
                  bv_omega
                apply BitVec.eq_of_toNat_eq
                simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_add,
                  BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
                omega)
              hx21 rfl hx23
              { x25_eq := hcsL.x25_eq, x26_eq := hcsL.x26_eq, x27_eq := hcsL.x27_eq, x28_eq := hcsL.x28_eq,
                d8_eq := hcsL.d8_eq, d9_eq := hcsL.d9_eq, d10_eq := hcsL.d10_eq, d11_eq := hcsL.d11_eq,
                d12_eq := hcsL.d12_eq, d13_eq := hcsL.d13_eq, d14_eq := hcsL.d14_eq, d15_eq := hcsL.d15_eq })
        · exfalso
          have hEq : rpos + BitVec.ofNat 64 (idx + 1) = shend := by
            simpa [AtomSep.Pure.word64OfBytesLE_leBytes64] using hNeShend
          exact hNoShend (idx + 1) hlt' hEq
    · -- Non-digit: `ccmp` yields `PState.ofBits4 2#4` (`hi = true`), jumps to `+02e8 -> +0300`
      have hCondLs : decide (BitVec.truncate 32 rbL.x0 - BitVec.truncate 32 48#64 ≤ BitVec.truncate 32 9#64) = false := by
        rw [hx0]; exact decide_eq_false (fun h => hDig ((base10_digit_le_iff bs[idx]).mp h))
      rw [hCondLs]; simp only [Bool.false_eq_true, ↓reduceIte]
      sym_branch hHi
      sym_steps 3
      sym_bind_regs rb300
      exact Reaches.mono_pre (by unfold intscanAtomCtx; sep_frame)
        (intscan_base10_64_ok onExit pl hPl tp hErrno f rpos shend shlim lim dqBuf dqShend dqShlim
          bs hshlim hbd hNoShend oldErrno rb0 hsp0 hsp_bd cap neg P
          (rem + 1) idx acc hrem (by omega) rb300 hlt hZero rfl hx0
          (by dsimp only [rb300]; rw [hx0]; bv_omega)
          rfl rfl (by dsimp only [rb300]) rfl hx23
          { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl, x24_eq := rfl,
            x25_eq := hcsL.x25_eq, x26_eq := hcsL.x26_eq, x27_eq := hcsL.x27_eq, x28_eq := hcsL.x28_eq,
            x29_eq := rfl, sp_eq := rfl,
            d8_eq := hcsL.d8_eq, d9_eq := hcsL.d9_eq, d10_eq := hcsL.d10_eq, d11_eq := hcsL.d11_eq,
            d12_eq := hcsL.d12_eq, d13_eq := hcsL.d13_eq, d14_eq := hcsL.d14_eq, d15_eq := hcsL.d15_eq })

/-! ## 5. Power-of-2 Accumulation Loops (`+0370`, `+039c`, `+03f0`) -/

/-- 64-bit power-of-2 accumulation loop (`+03f0..+0438`, `+0568`). -/
private theorem intscan_pow2_64_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxErr : SepProp} [SepPersistent ctxErr]
    (hPl : ScanIntPlacement pl)
    (tp : BitVec 64)
    (hErrno : AbiCallOk onExit (pl.symAddr "___errno_location") ctxErr (errnoLocationSpec tp))
    (f rpos shend shlim lim : BitVec 64) (dqBuf dqShend dqShlim : Dfrac)
    (bs : List (BitVec 8))
    (base : Nat) (hPow : base = 2 ∨ base = 4 ∨ base = 8 ∨ base = 16 ∨ base = 32)
    (hshlim : shlim.msb = false)
    (hbd : rpos.toNat + bs.length ≤ 2 ^ 64)
    (hNoShend : ∀ i < bs.length, rpos + BitVec.ofNat 64 i ≠ shend)
    (oldErrno : BitVec 32)
    (rb0 : MachineRegs) (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bd : 0x60 ≤ rb0.sp.toNat)
    (cap : Nat) (neg : Bool) (P : SepProp) :
    ∀ (rem idx acc : Nat), idx + rem = bs.length → acc < 2 ^ 64 →
      ∀ (rbL : MachineRegs) (hlt : idx < bs.length),
        0#8 ∈ bs.drop idx →
        rbL.sp = rb0.sp - 0x60#64 →
        BitVec.truncate 32 rbL.x4 = BitVec.ofNat 32 (intscanDigitVal bs[idx]) →
        rbL.x19 = f →
        rbL.x20 = BitVec.ofNat 64 acc →
        BitVec.truncate 32 rbL.x21 = BitVec.ofNat 32 base →
        rbL.x22 = lim →
        BitVec.truncate 32 rbL.x23 = (if neg then 0xffffffff#32 else 0#32) →
        rbL.x24 = (Arm64.Obj.pageOf (pl.atomAddr tableAtomId)) →
        rbL.x25 = BitVec.ofNat 64 (intscanPow2Shift base) →
        rbL.x26 = ((0xffffffffffffffff#64 : BitVec 64) >>> intscanPow2Shift base) →
        rbL.x27 = pl.atomAddr tableAtomId →
        CalleeSavedPreserved rb0 { rbL with
          x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
          x23 := rb0.x23, x24 := rb0.x24, x25 := rb0.x25, x26 := rb0.x26,
          x27 := rb0.x27, x29 := rb0.x29, sp := rb0.sp } →
        Reaches onExit (intscanAddr pl + 0x3f0#64)
          (intscanAtomCtx pl ∗ ctxErr ∗ regsOwn rbL ∗
            StackBelow (rb0.sp - 0x60#64) cap ∗
            ptsTo (rb0.sp - 0x60#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
            ptsTo (rb0.sp - 0x50#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
            ptsTo (rb0.sp - 0x40#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
            ptsTo (rb0.sp - 0x30#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
            ptsTo (rb0.sp - 0x20#64) .full (leBytes64 rb0.x25 ++ leBytes64 rb0.x26) ∗
            ptsTo (rb0.sp - 0x10#64) .full (leBytes64 rb0.x27) ∗
            ptsToUninit (rb0.sp - 0x08#64) 0x08 ∗
            ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 (idx + 1))) ∗
            ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
            ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
            ptsTo rpos dqBuf bs ∗
            tpidrOwn .discarded tp ∗
            ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ P)
          fun pc' =>
            let accRes := intscanAccum base acc false (bs.drop idx)
            let finRes := intscanFinish accRes.1 accRes.2.1 neg lim
            ⌜pc' = rb0.x30⌝ ∗
            sepExists fun rb' =>
              ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.x0 = finRes.1⌝ ∗
              regsOwn rb' ∗ StackBelow rb0.sp (cap + 0x60) ∗
              ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 (idx + accRes.2.2))) ∗
              ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
              ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
              ptsTo rpos dqBuf bs ∗
              tpidrOwn .discarded tp ∗
              ptsTo (tp - 0xa4#64) .full (leBytes32 (finRes.2.getD oldErrno)) ∗ P := by
  have hBaseLo : 2 ≤ base := by rcases hPow with rfl | rfl | rfl | rfl | rfl <;> omega
  have hBaseHi : base ≤ 36 := by rcases hPow with rfl | rfl | rfl | rfl | rfl <;> omega
  intro rem
  induction rem with
  | zero =>
    intro idx _ _ _ _ hlt; omega
  | succ rem ih =>
    intro idx acc hrem hacc rbL hlt hZero hsp hx4 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hcsL
    unfold intscanAddr intscanAtomCtx
    have hrbL : rbL = { rbL with
        x19 := f, x20 := BitVec.ofNat 64 acc,
        x22 := lim, x24 := Arm64.Obj.pageOf (pl.atomAddr tableAtomId),
        x25 := BitVec.ofNat 64 (intscanPow2Shift base),
        x26 := (0xffffffffffffffff#64 : BitVec 64) >>> intscanPow2Shift base,
        x27 := pl.atomAddr tableAtomId, sp := rb0.sp - 0x60#64 } := by
      cases rbL; simp_all
    sep_apply (Entails.of_eq (congrArg regsOwn hrbL))
    sym_steps 2
    sym_branch hStopDig
    · -- `w4 ≥ base`: non-digit -> `+0568`: restore `x25,x26,x27` -> `+0570`
      have hNotDig : ¬ intscanDigitVal bs[idx] < base := by
        have h1 : BitVec.truncate 32 rbL.x21 ≤ BitVec.truncate 32 rbL.x4 := of_decide_eq_true hStopDig
        rw [hx4, hx21] at h1
        have := intscanDigitVal_le_255 bs[idx]
        bv_omega
      sym_steps 2
      simp only [word64_pair_lo_si, word64_pair_hi_si]
      sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x20#64)
        (bs := leBytes64 rb0.x25 ++ leBytes64 rb0.x26) (len := 16) (leBytes64_pair_len_si _ _))
      sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x10#64)
        (bs := leBytes64 rb0.x27) (len := 8) (AtomSep.Pure.leBytes64_length _))
      stack_frame join (rb0.sp - 0x20#64)
      have hAccEq : intscanAccum base acc false (bs.drop idx) = (acc, false, 0) := by
        rw [List.drop_eq_getElem_cons hlt]; simp only [intscanAccum, hNotDig, ↓reduceIte]
      rw [hAccEq]; simp only [Nat.add_zero]
      sym_bind_regs rb570
      exact Reaches.mono_pre (by unfold intscanAtomCtx; sep_frame)
        (Reaches.mono_post (fun _ => sepConj_mono (Entails.refl _) (sepExists_mono fun _ => by sep_perm))
        (intscan_finish_570_ok onExit pl hPl tp hErrno f rpos shend shlim lim dqShend dqShlim
          hshlim oldErrno rb0 rb570 hsp0 hsp_bd cap acc neg idx rfl rfl rfl rfl hx23
          { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl, x24_eq := rfl,
            x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := hcsL.x28_eq,
            x29_eq := rfl, sp_eq := rfl,
            d8_eq := hcsL.d8_eq, d9_eq := hcsL.d9_eq, d10_eq := hcsL.d10_eq, d11_eq := hcsL.d11_eq,
            d12_eq := hcsL.d12_eq, d13_eq := hcsL.d13_eq, d14_eq := hcsL.d14_eq, d15_eq := hcsL.d15_eq }
          (ptsTo rpos dqBuf bs ∗ P)))
    · -- `w4 < base`: valid digit
      have hDig : intscanDigitVal bs[idx] < base := by
        have h1 : ¬ (BitVec.truncate 32 rbL.x21 ≤ BitVec.truncate 32 rbL.x4) := of_decide_eq_false hStopDig
        rw [hx4, hx21] at h1
        have := intscanDigitVal_le_255 bs[idx]
        bv_omega
      sym_steps 1
      sym_branch hOvf
      · -- `x26 < x20`: overflow -> `+042c`: restore `x25,x26,x27`, `x24 := table`, `+0510`
        have hGt : ((0xffffffffffffffff#64 : BitVec 64) >>> intscanPow2Shift base).toNat < acc := by
          have h1 := of_decide_eq_true hOvf; bv_omega
        have hNotLt : ¬ acc * base + intscanDigitVal bs[idx] < 2 ^ 64 :=
          pow2_ovf_of_gt base acc (intscanDigitVal bs[idx]) hPow hGt
        sym_steps 4
        simp only [word64_pair_lo_si, word64_pair_hi_si]
        sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x20#64)
          (bs := leBytes64 rb0.x25 ++ leBytes64 rb0.x26) (len := 16) (leBytes64_pair_len_si _ _))
        sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x10#64)
          (bs := leBytes64 rb0.x27) (len := 8) (AtomSep.Pure.leBytes64_length _))
        stack_frame join (rb0.sp - 0x20#64)
        have hOvfEq : intscanAccum base acc false (bs.drop idx) = intscanAccum base acc true (bs.drop idx) := by
          rw [List.drop_eq_getElem_cons hlt, intscanAccum_ovf_step base acc bs[idx] _ hDig hNotLt]
        rw [hOvfEq, intscanAccum_true_ovf, intscanFinish_ovf_errno]
        sym_bind_regs rb510
        exact Reaches.mono_pre (by unfold intscanAtomCtx; sep_frame)
          (Reaches.mono_post (fun _ => sepConj_mono (Entails.refl _) (sepExists_mono fun _ => by dsimp only [Option.getD]; sep_perm))
          (intscan_ovf_drain_ok onExit pl hPl tp hErrno f rpos shend shlim lim dqBuf dqShend dqShlim
            bs base hBaseLo hBaseHi hshlim hbd hNoShend oldErrno rb0 hsp0 hsp_bd cap acc neg P
            (rem + 1) idx hrem rb510 hlt hZero rfl hx4 rfl hx21 rfl hx23
            (by dsimp only [rb510]; exact AtomSep.Pure.pageOf_add_lo12Of _)
            { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl, x24_eq := rfl,
              x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := hcsL.x28_eq,
              x29_eq := rfl, sp_eq := rfl,
              d8_eq := hcsL.d8_eq, d9_eq := hcsL.d9_eq, d10_eq := hcsL.d10_eq, d11_eq := hcsL.d11_eq,
              d12_eq := hcsL.d12_eq, d13_eq := hcsL.d13_eq, d14_eq := hcsL.d14_eq, d15_eq := hcsL.d15_eq }))
      · -- No overflow: shift-or, read next byte, table lookup, loop to `+03f0`
        have hAccLe : acc ≤ ((0xffffffffffffffff#64 : BitVec 64) >>> intscanPow2Shift base).toNat := by
          have h1 := of_decide_eq_false hOvf; bv_omega
        have ⟨hOrrEq, hNoOvf⟩ := pow2_orr_eq_mul_add_64 base acc (intscanDigitVal bs[idx]) hPow hDig hAccLe
        have hNe0 : bs[idx] ≠ 0#8 := by
          intro h0; rw [h0, intscanDigitVal_zero] at hDig; omega
        have hZero' := mem_zero_drop_succ bs idx hlt hNe0 hZero
        have hlt' : idx + 1 < bs.length := mem_zero_drop_lt bs (idx + 1) hZero'
        sym_steps 6
        sym_branch hEqShend
        · exfalso
          have hEq : rpos + BitVec.ofNat 64 (idx + 1) = shend := by
            have h1 := beq_iff_eq.mp hEqShend
            simpa [AtomSep.Pure.word64OfBytesLE_leBytes64] using h1
          exact hNoShend (idx + 1) hlt' hEq
        · sep_apply (ptsTo_focus_byte_at rpos dqBuf bs (idx + 1) hlt' hbd)
          sym_open_inv as ⟨Rbuf, hBufBack⟩
          sym_steps 4
          sep_apply hBufBack
          sep_apply (local_rodata_table_byte pl bs[idx + 1])
          have hTblAddr : pl.atomAddr tableAtomId + BitVec.ofNat 64 (bs[idx + 1].toNat + 1) =
              pl.atomAddr tableAtomId + BitVec.zeroExtend 64 bs[idx + 1] + 1#64 := by bv_omega
          rw [hTblAddr]
          sym_steps 1
          have hDropEq : intscanAccum base acc false (bs.drop idx) =
              ((intscanAccum base (acc * base + intscanDigitVal bs[idx]) false (bs.drop (idx + 1))).1,
               (intscanAccum base (acc * base + intscanDigitVal bs[idx]) false (bs.drop (idx + 1))).2.1,
               (intscanAccum base (acc * base + intscanDigitVal bs[idx]) false (bs.drop (idx + 1))).2.2 + 1) := by
            rw [List.drop_eq_getElem_cons hlt, intscanAccum_cons_digit _ _ _ _ _ hDig]
            simp only [Bool.not_false, true_and, hNoOvf, ↓reduceIte]
          dsimp only; rw [hDropEq]
          have hIdxAdd : idx + ((intscanAccum base (acc * base + intscanDigitVal bs[idx]) false (bs.drop (idx + 1))).2.2 + 1) =
              (idx + 1) + (intscanAccum base (acc * base + intscanDigitVal bs[idx]) false (bs.drop (idx + 1))).2.2 := by omega
          rw [hIdxAdd]
          sym_bind_regs rbNext
          exact Reaches.mono_pre (by unfold intscanAtomCtx; sep_frame)
            (ih (idx + 1) (acc * base + intscanDigitVal bs[idx]) (by omega) hNoOvf rbNext hlt' hZero' rfl
              (by dsimp only [rbNext]; have := intscanDigitVal_le_255 bs[idx + 1]; bv_omega)
              rfl
              (by
                dsimp only [rbNext]
                have hX4 : (rbL.x4 &&& 0xff#64) = BitVec.ofNat 64 (intscanDigitVal bs[idx]) :=
                  and_0xff_eq_of_truncate32 rbL.x4 (intscanDigitVal bs[idx])
                    (by have := intscanDigitVal_le_255 bs[idx]; omega) hx4
                have hSh : (BitVec.ofNat 64 (intscanPow2Shift base)).toNat % 64 = intscanPow2Shift base := by
                  rcases hPow with rfl | rfl | rfl | rfl | rfl <;> decide
                rw [hX4, hSh]; exact hOrrEq)
              hx21 rfl hx23 rfl rfl rfl rfl
              { x28_eq := hcsL.x28_eq, d8_eq := hcsL.d8_eq, d9_eq := hcsL.d9_eq,
                d10_eq := hcsL.d10_eq, d11_eq := hcsL.d11_eq, d12_eq := hcsL.d12_eq,
                d13_eq := hcsL.d13_eq, d14_eq := hcsL.d14_eq, d15_eq := hcsL.d15_eq })

/-- 32-bit fast power-of-2 accumulation loop (`+039c..+03dc`). -/
private theorem intscan_pow2_32_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxErr : SepProp} [SepPersistent ctxErr]
    (hPl : ScanIntPlacement pl)
    (tp : BitVec 64)
    (hErrno : AbiCallOk onExit (pl.symAddr "___errno_location") ctxErr (errnoLocationSpec tp))
    (f rpos shend shlim lim : BitVec 64) (dqBuf dqShend dqShlim : Dfrac)
    (bs : List (BitVec 8))
    (base : Nat) (hPow : base = 2 ∨ base = 4 ∨ base = 8 ∨ base = 16 ∨ base = 32)
    (hshlim : shlim.msb = false)
    (hbd : rpos.toNat + bs.length ≤ 2 ^ 64)
    (hNoShend : ∀ i < bs.length, rpos + BitVec.ofNat 64 i ≠ shend)
    (oldErrno : BitVec 32)
    (rb0 : MachineRegs) (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bd : 0x60 ≤ rb0.sp.toNat)
    (cap : Nat) (neg : Bool) (P : SepProp) :
    ∀ (rem idx acc : Nat), idx + rem = bs.length → acc < 2 ^ 32 →
      ∀ (rbL : MachineRegs) (hlt : idx < bs.length),
        0#8 ∈ bs.drop idx →
        rbL.sp = rb0.sp - 0x60#64 →
        BitVec.truncate 32 rbL.x4 = BitVec.ofNat 32 (intscanDigitVal bs[idx]) →
        rbL.x19 = f →
        rbL.x20 = BitVec.ofNat 64 acc →
        BitVec.truncate 32 rbL.x21 = BitVec.ofNat 32 base →
        rbL.x22 = lim →
        BitVec.truncate 32 rbL.x23 = (if neg then 0xffffffff#32 else 0#32) →
        rbL.x24 = (Arm64.Obj.pageOf (pl.atomAddr tableAtomId)) →
        rbL.x25 = BitVec.ofNat 64 (intscanPow2Shift base) →
        BitVec.truncate 32 rbL.x26 = 0x7ffffff#32 →
        rbL.x27 = pl.atomAddr tableAtomId →
        CalleeSavedPreserved rb0 { rbL with
          x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
          x23 := rb0.x23, x24 := rb0.x24, x25 := rb0.x25, x26 := rb0.x26,
          x27 := rb0.x27, x29 := rb0.x29, sp := rb0.sp } →
        Reaches onExit (intscanAddr pl + 0x39c#64)
          (intscanAtomCtx pl ∗ ctxErr ∗ regsOwn rbL ∗
            StackBelow (rb0.sp - 0x60#64) cap ∗
            ptsTo (rb0.sp - 0x60#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
            ptsTo (rb0.sp - 0x50#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
            ptsTo (rb0.sp - 0x40#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
            ptsTo (rb0.sp - 0x30#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
            ptsTo (rb0.sp - 0x20#64) .full (leBytes64 rb0.x25 ++ leBytes64 rb0.x26) ∗
            ptsTo (rb0.sp - 0x10#64) .full (leBytes64 rb0.x27) ∗
            ptsToUninit (rb0.sp - 0x08#64) 0x08 ∗
            ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 (idx + 1))) ∗
            ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
            ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
            ptsTo rpos dqBuf bs ∗
            tpidrOwn .discarded tp ∗
            ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ P)
          fun pc' =>
            let accRes := intscanAccum base acc false (bs.drop idx)
            let finRes := intscanFinish accRes.1 accRes.2.1 neg lim
            ⌜pc' = rb0.x30⌝ ∗
            sepExists fun rb' =>
              ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.x0 = finRes.1⌝ ∗
              regsOwn rb' ∗ StackBelow rb0.sp (cap + 0x60) ∗
              ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 (idx + accRes.2.2))) ∗
              ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
              ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
              ptsTo rpos dqBuf bs ∗
              tpidrOwn .discarded tp ∗
              ptsTo (tp - 0xa4#64) .full (leBytes32 (finRes.2.getD oldErrno)) ∗ P := by
  have hBaseHi : base ≤ 32 := by rcases hPow with rfl | rfl | rfl | rfl | rfl <;> omega
  intro rem
  induction rem with
  | zero =>
    intro idx _ _ _ _ hlt; omega
  | succ rem ih =>
    intro idx acc hrem hacc rbL hlt hZero hsp hx4 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hcsL
    unfold intscanAddr intscanAtomCtx
    have hrbL : rbL = { rbL with
        x19 := f, x20 := BitVec.ofNat 64 acc,
        x22 := lim, x24 := Arm64.Obj.pageOf (pl.atomAddr tableAtomId),
        x25 := BitVec.ofNat 64 (intscanPow2Shift base),
        x27 := pl.atomAddr tableAtomId, sp := rb0.sp - 0x60#64 } := by
      cases rbL; simp_all
    sep_apply (Entails.of_eq (congrArg regsOwn hrbL))
    sym_steps 2
    sym_steps 1
    by_cases hDig : intscanDigitVal bs[idx] < base
    · have hCondLo : decide (BitVec.truncate 32 rbL.x4 < BitVec.truncate 32 rbL.x21) = true := by
        rw [hx4, hx21]; have := intscanDigitVal_le_255 bs[idx]; exact decide_eq_true (by bv_omega)
      rw [hCondLo]; simp only [↓reduceIte]
      sym_branch hHi
      · -- `acc > 0x7ffffff`: transition to 64-bit pow2 loop at `+03d0 -> +03f0`
        sym_steps 4
        sym_bind_regs rb3f0
        exact Reaches.mono_pre (by unfold intscanAtomCtx; sep_frame)
          (intscan_pow2_64_ok onExit pl hPl tp hErrno f rpos shend shlim lim dqBuf dqShend dqShlim
            bs base hPow hshlim hbd hNoShend oldErrno rb0 hsp0 hsp_bd cap neg P
            (rem + 1) idx acc hrem (by omega) rb3f0 hlt hZero rfl hx4 rfl rfl hx21 rfl hx23 rfl rfl
            (by
              dsimp only [rb3f0]
              have hSh : (BitVec.ofNat 64 (intscanPow2Shift base)).toNat % 64 = intscanPow2Shift base := by
                rcases hPow with rfl | rfl | rfl | rfl | rfl <;> decide
              rw [hSh])
            (by dsimp only [rb3f0]; exact AtomSep.Pure.pageOf_add_lo12Of _)
            { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl, x24_eq := rfl,
              x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := hcsL.x28_eq,
              x29_eq := rfl, sp_eq := rfl,
              d8_eq := hcsL.d8_eq, d9_eq := hcsL.d9_eq,
              d10_eq := hcsL.d10_eq, d11_eq := hcsL.d11_eq, d12_eq := hcsL.d12_eq,
              d13_eq := hcsL.d13_eq, d14_eq := hcsL.d14_eq, d15_eq := hcsL.d15_eq })
      · -- `acc ≤ 0x7ffffff`: update 32-bit `w20`, load next byte, table lookup, loop to `+039c`
        have hAccLe : acc ≤ 0x7ffffff := by
          have h1 := of_decide_eq_false hHi
          rw [hx26] at h1; bv_omega
        have hAcc32' : acc * base + intscanDigitVal bs[idx] < 2 ^ 32 := by
          have : acc * base ≤ 0x7ffffff * 32 := Nat.mul_le_mul hAccLe hBaseHi
          omega
        have hAcc64' : acc * base + intscanDigitVal bs[idx] < 2 ^ 64 := by omega
        have hNe0 : bs[idx] ≠ 0#8 := by
          intro h0; rw [h0, intscanDigitVal_zero] at hDig; omega
        have hZero' := mem_zero_drop_succ bs idx hlt hNe0 hZero
        have hlt' : idx + 1 < bs.length := mem_zero_drop_lt bs (idx + 1) hZero'
        sym_steps 5
        sym_branch hEqShend
        · exfalso
          have hEq : rpos + BitVec.ofNat 64 (idx + 1) = shend := by
            have h1 := beq_iff_eq.mp hEqShend
            simpa [AtomSep.Pure.word64OfBytesLE_leBytes64] using h1
          exact hNoShend (idx + 1) hlt' hEq
        · sep_apply (ptsTo_focus_byte_at rpos dqBuf bs (idx + 1) hlt' hbd)
          sym_open_inv as ⟨Rbuf, hBufBack⟩
          sym_steps 4
          sep_apply hBufBack
          sep_apply (local_rodata_table_byte pl bs[idx + 1])
          have hTblAddr : pl.atomAddr tableAtomId + BitVec.ofNat 64 (bs[idx + 1].toNat + 1) =
              pl.atomAddr tableAtomId + BitVec.zeroExtend 64 bs[idx + 1] + 1#64 := by bv_omega
          rw [hTblAddr]
          sym_steps 1
          have hDropEq : intscanAccum base acc false (bs.drop idx) =
              ((intscanAccum base (acc * base + intscanDigitVal bs[idx]) false (bs.drop (idx + 1))).1,
               (intscanAccum base (acc * base + intscanDigitVal bs[idx]) false (bs.drop (idx + 1))).2.1,
               (intscanAccum base (acc * base + intscanDigitVal bs[idx]) false (bs.drop (idx + 1))).2.2 + 1) := by
            rw [List.drop_eq_getElem_cons hlt, intscanAccum_cons_digit _ _ _ _ _ hDig]
            simp only [Bool.not_false, true_and, hAcc64', ↓reduceIte]
          rw [hDropEq]
          have hIdxAdd : idx + ((intscanAccum base (acc * base + intscanDigitVal bs[idx]) false (bs.drop (idx + 1))).2.2 + 1) =
              (idx + 1) + (intscanAccum base (acc * base + intscanDigitVal bs[idx]) false (bs.drop (idx + 1))).2.2 := by omega
          rw [hIdxAdd]
          sym_bind_regs rbNext
          exact Reaches.mono_pre (by unfold intscanAtomCtx; sep_frame)
            (ih (idx + 1) (acc * base + intscanDigitVal bs[idx]) (by omega) hAcc32' rbNext hlt' hZero' rfl
              (by dsimp only [rbNext]; have := intscanDigitVal_le_255 bs[idx + 1]; bv_omega)
              rfl
              (by
                dsimp only [rbNext]
                rw [truncate32_zeroExtend64_or, hx4]
                have hTr1 : BitVec.truncate 32 (BitVec.ofNat 64 acc) = BitVec.ofNat 32 acc := by bv_omega
                have hTr2 : BitVec.truncate 32 (BitVec.ofNat 64 (intscanPow2Shift base)) =
                    BitVec.ofNat 32 (intscanPow2Shift base) := by bv_omega
                rw [hTr1, hTr2]
                exact pow2_orr_eq_mul_add_32 base acc (intscanDigitVal bs[idx]) hPow hDig hAccLe)
              hx21 rfl hx23 rfl rfl hx26 rfl
              { x28_eq := hcsL.x28_eq, d8_eq := hcsL.d8_eq, d9_eq := hcsL.d9_eq,
                d10_eq := hcsL.d10_eq, d11_eq := hcsL.d11_eq, d12_eq := hcsL.d12_eq,
                d13_eq := hcsL.d13_eq, d14_eq := hcsL.d14_eq, d15_eq := hcsL.d15_eq })
    · -- Non-digit: `ccmp` yields `PState.ofBits4 2#4` (`hi = true`), jumps to `+03d0 -> +03f0`
      have hCondLo : decide (BitVec.truncate 32 rbL.x4 < BitVec.truncate 32 rbL.x21) = false := by
        rw [hx4, hx21]; have := intscanDigitVal_le_255 bs[idx]; exact decide_eq_false (by bv_omega)
      rw [hCondLo]; simp only [Bool.false_eq_true, ↓reduceIte]
      sym_branch hHi
      sym_steps 4
      sym_bind_regs rb3f0
      exact Reaches.mono_pre (by unfold intscanAtomCtx; sep_frame)
        (intscan_pow2_64_ok onExit pl hPl tp hErrno f rpos shend shlim lim dqBuf dqShend dqShlim
          bs base hPow hshlim hbd hNoShend oldErrno rb0 hsp0 hsp_bd cap neg P
          (rem + 1) idx acc hrem (by omega) rb3f0 hlt hZero rfl hx4 rfl rfl hx21 rfl hx23 rfl rfl
          (by
            dsimp only [rb3f0]
            have hSh : (BitVec.ofNat 64 (intscanPow2Shift base)).toNat % 64 = intscanPow2Shift base := by
              rcases hPow with rfl | rfl | rfl | rfl | rfl <;> decide
            rw [hSh])
          (by dsimp only [rb3f0]; exact AtomSep.Pure.pageOf_add_lo12Of _)
          { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl, x24_eq := rfl,
            x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := hcsL.x28_eq,
            x29_eq := rfl, sp_eq := rfl,
            d8_eq := hcsL.d8_eq, d9_eq := hcsL.d9_eq,
            d10_eq := hcsL.d10_eq, d11_eq := hcsL.d11_eq, d12_eq := hcsL.d12_eq,
            d13_eq := hcsL.d13_eq, d14_eq := hcsL.d14_eq, d15_eq := hcsL.d15_eq })

/-- Power-of-2 shift table load and entry (`+0370..+0388`) into `intscan_pow2_32_ok`. -/
private theorem intscan_pow2_370_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxErr : SepProp} [SepPersistent ctxErr]
    (hPl : ScanIntPlacement pl)
    (tp : BitVec 64)
    (hErrno : AbiCallOk onExit (pl.symAddr "___errno_location") ctxErr (errnoLocationSpec tp))
    (f rpos shend shlim lim : BitVec 64) (dqBuf dqShend dqShlim : Dfrac)
    (bs : List (BitVec 8))
    (base : Nat) (hPow : base = 2 ∨ base = 4 ∨ base = 8 ∨ base = 16 ∨ base = 32)
    (hshlim : shlim.msb = false)
    (hbd : rpos.toNat + bs.length ≤ 2 ^ 64)
    (hNoShend : ∀ i < bs.length, rpos + BitVec.ofNat 64 i ≠ shend)
    (oldErrno : BitVec 32)
    (rb0 rbE : MachineRegs) (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bd : 0x60 ≤ rb0.sp.toNat)
    (cap : Nat) (neg : Bool) (idx : Nat) (hlt : idx < bs.length) (hZero : 0#8 ∈ bs.drop idx)
    (hsp : rbE.sp = rb0.sp - 0x60#64)
    (hx0 : BitVec.truncate 32 rbE.x0 = BitVec.ofNat 32 (((0x17 * base) >>> 5) &&& 7))
    (hx4 : BitVec.truncate 32 rbE.x4 = BitVec.ofNat 32 (intscanDigitVal bs[idx]))
    (hx19 : rbE.x19 = f)
    (hx21 : BitVec.truncate 32 rbE.x21 = BitVec.ofNat 32 base)
    (hx22 : rbE.x22 = lim)
    (hx23 : BitVec.truncate 32 rbE.x23 = (if neg then 0xffffffff#32 else 0#32))
    (hx24 : rbE.x24 = (Arm64.Obj.pageOf (pl.atomAddr tableAtomId)))
    (hcsE : CalleeSavedPreserved rb0 { rbE with
      x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
      x23 := rb0.x23, x24 := rb0.x24, x25 := rb0.x25, x26 := rb0.x26,
      x27 := rb0.x27, x29 := rb0.x29, sp := rb0.sp })
    (P : SepProp) :
    let accRes := intscanAccum base 0 false (bs.drop idx)
    let finRes := intscanFinish accRes.1 accRes.2.1 neg lim
    Reaches onExit (intscanAddr pl + 0x370#64)
      (intscanAtomCtx pl ∗ ctxErr ∗ regsOwn rbE ∗
        StackBelow (rb0.sp - 0x60#64) cap ∗
        ptsTo (rb0.sp - 0x60#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (rb0.sp - 0x50#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
        ptsTo (rb0.sp - 0x40#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
        ptsTo (rb0.sp - 0x30#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
        ptsTo (rb0.sp - 0x20#64) .full (leBytes64 rb0.x25 ++ leBytes64 rb0.x26) ∗
        ptsTo (rb0.sp - 0x10#64) .full (leBytes64 rb0.x27) ∗
        ptsToUninit (rb0.sp - 0x08#64) 0x08 ∗
        ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 (idx + 1))) ∗
        ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
        ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
        ptsTo rpos dqBuf bs ∗
        tpidrOwn .discarded tp ∗
        ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ P)
      fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗
        sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.x0 = finRes.1⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (cap + 0x60) ∗
          ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 (idx + accRes.2.2))) ∗
          ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
          ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
          ptsTo rpos dqBuf bs ∗
          tpidrOwn .discarded tp ∗
          ptsTo (tp - 0xa4#64) .full (leBytes32 (finRes.2.getD oldErrno)) ∗ P := by
  unfold intscanAddr intscanAtomCtx
  have hrbE : rbE = { rbE with
      x19 := f, x22 := lim,
      x24 := Arm64.Obj.pageOf (pl.atomAddr tableAtomId), sp := rb0.sp - 0x60#64 } := by
    cases rbE; simp_all
  sep_apply (Entails.of_eq (congrArg regsOwn hrbE))
  sym_steps 5
  sep_apply (local_rodata_shift_byte pl base hPow)
  have hShAddr : pl.atomAddr intscan_rodata_s4AtomId + BitVec.ofNat 64 (((23 * base) >>> 5) &&& 7) =
      pl.atomAddr intscan_rodata_s4AtomId +
      BitVec.zeroExtend 64 (BitVec.truncate 32 rbE.x0) :=
    congrArg (pl.atomAddr intscan_rodata_s4AtomId + ·)
      (by rw [hx0]; rcases hPow with rfl | rfl | rfl | rfl | rfl <;> decide)
  rw [hShAddr]
  sym_steps 2
  sym_bind_regs rb39c
  exact Reaches.mono_pre (by unfold intscanAtomCtx; sep_frame)
    (intscan_pow2_32_ok onExit pl hPl tp hErrno f rpos shend shlim lim dqBuf dqShend dqShlim
      bs base hPow hshlim hbd hNoShend oldErrno rb0 hsp0 hsp_bd cap neg P
      (bs.length - idx) idx 0 (by omega) (by omega) rb39c hlt hZero rfl hx4 rfl rfl hx21 rfl hx23 rfl
      (by dsimp only [rb39c]; rcases hPow with rfl | rfl | rfl | rfl | rfl <;> decide)
      (by dsimp only [rb39c]; decide)
      (by dsimp only [rb39c]; exact AtomSep.Pure.pageOf_add_lo12Of _)
      { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl, x24_eq := rfl,
        x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := hcsE.x28_eq,
        x29_eq := rfl, sp_eq := rfl,
        d8_eq := hcsE.d8_eq, d9_eq := hcsE.d9_eq,
        d10_eq := hcsE.d10_eq, d11_eq := hcsE.d11_eq, d12_eq := hcsE.d12_eq,
        d13_eq := hcsE.d13_eq, d14_eq := hcsE.d14_eq, d15_eq := hcsE.d15_eq })

/-! ## 6. General-Base Accumulation Loops (`+044c`, `+0498`) -/

/-- 64-bit general-base accumulation loop (`+0498..+04dc`, `+0538`, `+05ac`). -/
private theorem intscan_general_64_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxErr : SepProp} [SepPersistent ctxErr]
    (hPl : ScanIntPlacement pl)
    (tp : BitVec 64)
    (hErrno : AbiCallOk onExit (pl.symAddr "___errno_location") ctxErr (errnoLocationSpec tp))
    (f rpos shend shlim lim : BitVec 64) (dqBuf dqShend dqShlim : Dfrac)
    (bs : List (BitVec 8))
    (base : Nat) (hBaseLo : 2 ≤ base) (hBaseHi : base ≤ 36)
    (hshlim : shlim.msb = false)
    (hbd : rpos.toNat + bs.length ≤ 2 ^ 64)
    (hNoShend : ∀ i < bs.length, rpos + BitVec.ofNat 64 i ≠ shend)
    (oldErrno : BitVec 32)
    (rb0 : MachineRegs) (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bd : 0x60 ≤ rb0.sp.toNat)
    (cap : Nat) (neg : Bool) (P : SepProp) :
    ∀ (rem idx acc : Nat), idx + rem = bs.length → acc < 2 ^ 64 →
      ∀ (rbL : MachineRegs) (hlt : idx < bs.length),
        0#8 ∈ bs.drop idx →
        rbL.sp = rb0.sp - 0x60#64 →
        BitVec.truncate 32 rbL.x4 = BitVec.ofNat 32 (intscanDigitVal bs[idx]) →
        rbL.x19 = f →
        rbL.x20 = BitVec.ofNat 64 acc →
        BitVec.truncate 32 rbL.x21 = BitVec.ofNat 32 base →
        rbL.x22 = lim →
        BitVec.truncate 32 rbL.x23 = (if neg then 0xffffffff#32 else 0#32) →
        rbL.x24 = (Arm64.Obj.pageOf (pl.atomAddr tableAtomId)) →
        rbL.x25 = BitVec.ofNat 64 base →
        rbL.x26 = pl.atomAddr tableAtomId →
        CalleeSavedPreserved rb0 { rbL with
          x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
          x23 := rb0.x23, x24 := rb0.x24, x25 := rb0.x25, x26 := rb0.x26,
          x29 := rb0.x29, sp := rb0.sp } →
        Reaches onExit (intscanAddr pl + 0x498#64)
          (intscanAtomCtx pl ∗ ctxErr ∗ regsOwn rbL ∗
            StackBelow (rb0.sp - 0x60#64) cap ∗
            ptsTo (rb0.sp - 0x60#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
            ptsTo (rb0.sp - 0x50#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
            ptsTo (rb0.sp - 0x40#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
            ptsTo (rb0.sp - 0x30#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
            ptsTo (rb0.sp - 0x20#64) .full (leBytes64 rb0.x25 ++ leBytes64 rb0.x26) ∗
            ptsToUninit (rb0.sp - 0x10#64) 0x10 ∗
            ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 (idx + 1))) ∗
            ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
            ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
            ptsTo rpos dqBuf bs ∗
            tpidrOwn .discarded tp ∗
            ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ P)
          fun pc' =>
            let accRes := intscanAccum base acc false (bs.drop idx)
            let finRes := intscanFinish accRes.1 accRes.2.1 neg lim
            ⌜pc' = rb0.x30⌝ ∗
            sepExists fun rb' =>
              ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.x0 = finRes.1⌝ ∗
              regsOwn rb' ∗ StackBelow rb0.sp (cap + 0x60) ∗
              ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 (idx + accRes.2.2))) ∗
              ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
              ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
              ptsTo rpos dqBuf bs ∗
              tpidrOwn .discarded tp ∗
              ptsTo (tp - 0xa4#64) .full (leBytes32 (finRes.2.getD oldErrno)) ∗ P := by
  intro rem
  induction rem with
  | zero =>
    intro idx _ _ _ _ hlt; omega
  | succ rem ih =>
    intro idx acc hrem hacc rbL hlt hZero hsp hx4 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hcsL
    unfold intscanAddr intscanAtomCtx
    have hrbL : rbL = { rbL with
        x19 := f, x20 := BitVec.ofNat 64 acc,
        x22 := lim, x24 := Arm64.Obj.pageOf (pl.atomAddr tableAtomId),
        x25 := BitVec.ofNat 64 base, x26 := pl.atomAddr tableAtomId,
        sp := rb0.sp - 0x60#64 } := by
      cases rbL; simp_all
    sep_apply (Entails.of_eq (congrArg regsOwn hrbL))
    sym_steps 5
    sym_branch hStopDig
    · -- `w4 ≥ base`: restore `x25,x26` at `+05ac`, jump to `+0570`
      have hNotDig : ¬ intscanDigitVal bs[idx] < base := by
        have h1 : BitVec.truncate 32 rbL.x21 ≤ BitVec.truncate 32 rbL.x4 := of_decide_eq_true hStopDig
        rw [hx4, hx21] at h1; have := intscanDigitVal_le_255 bs[idx]; bv_omega
      sym_steps 2
      simp only [word64_pair_lo_si, word64_pair_hi_si]
      sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x20#64)
        (bs := leBytes64 rb0.x25 ++ leBytes64 rb0.x26) (len := 16) (leBytes64_pair_len_si _ _))
      stack_frame join (rb0.sp - 0x20#64)
      have hAccEq : intscanAccum base acc false (bs.drop idx) = (acc, false, 0) := by
        rw [List.drop_eq_getElem_cons hlt]; simp only [intscanAccum, hNotDig, ↓reduceIte]
      rw [hAccEq]; simp only [Nat.add_zero]
      sym_bind_regs rb570
      exact Reaches.mono_pre (by unfold intscanAtomCtx; sep_frame)
        (Reaches.mono_post (fun _ => sepConj_mono (Entails.refl _) (sepExists_mono fun _ => by sep_perm))
        (intscan_finish_570_ok onExit pl hPl tp hErrno f rpos shend shlim lim dqShend dqShlim
          hshlim oldErrno rb0 rb570 hsp0 hsp_bd cap acc neg idx rfl rfl rfl rfl hx23
          { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl, x24_eq := rfl,
            x25_eq := rfl, x26_eq := rfl, x27_eq := hcsL.x27_eq, x28_eq := hcsL.x28_eq,
            x29_eq := rfl, sp_eq := rfl,
            d8_eq := hcsL.d8_eq, d9_eq := hcsL.d9_eq, d10_eq := hcsL.d10_eq, d11_eq := hcsL.d11_eq,
            d12_eq := hcsL.d12_eq, d13_eq := hcsL.d13_eq, d14_eq := hcsL.d14_eq, d15_eq := hcsL.d15_eq }
          (ptsTo rpos dqBuf bs ∗ P)))
    · -- `w4 < base`: check `umulh ≠ 0` or `mul > ~~~d`
      have hDig : intscanDigitVal bs[idx] < base := by
        have h1 : ¬ (BitVec.truncate 32 rbL.x21 ≤ BitVec.truncate 32 rbL.x4) := of_decide_eq_false hStopDig
        rw [hx4, hx21] at h1; have := intscanDigitVal_le_255 bs[idx]; bv_omega
      have hX4 : (rbL.x4 &&& 0xff#64) = BitVec.ofNat 64 (intscanDigitVal bs[idx]) :=
        and_0xff_eq_of_truncate32 rbL.x4 (intscanDigitVal bs[idx])
          (by have := intscanDigitVal_le_255 bs[idx]; omega) hx4
      sym_steps 2
      sym_branch hUmulh
      · -- `umulh ≠ 0`: overflow -> `+0538` -> `+0434` -> `+0510`
        have hHiNe : (acc * base) / 2 ^ 64 ≠ 0 := by
          have h1 : BitVec.truncate 64
              ((BitVec.zeroExtend 128 (BitVec.ofNat 64 acc) *
                BitVec.zeroExtend 128 (BitVec.ofNat 64 base)) >>> 64) ≠ 0#64 := by
            simpa using hUmulh
          intro h0; apply h1
          apply BitVec.eq_of_toNat_eq
          rw [umulh_toNat acc base hacc (by omega), h0]; rfl
        have hNotLt : ¬ acc * base + intscanDigitVal bs[idx] < 2 ^ 64 := by
          intro hlt64; exact hHiNe (Nat.div_eq_of_lt (by omega))
        sym_steps 4
        simp only [word64_pair_lo_si, word64_pair_hi_si]
        sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x20#64)
          (bs := leBytes64 rb0.x25 ++ leBytes64 rb0.x26) (len := 16) (leBytes64_pair_len_si _ _))
        stack_frame join (rb0.sp - 0x20#64)
        have hOvfEq : intscanAccum base acc false (bs.drop idx) = intscanAccum base acc true (bs.drop idx) := by
          rw [List.drop_eq_getElem_cons hlt, intscanAccum_ovf_step base acc bs[idx] _ hDig hNotLt]
        rw [hOvfEq, intscanAccum_true_ovf, intscanFinish_ovf_errno]
        sym_bind_regs rb510
        exact Reaches.mono_pre (by unfold intscanAtomCtx; sep_frame)
          (Reaches.mono_post (fun _ => sepConj_mono (Entails.refl _) (sepExists_mono fun _ => by dsimp only [Option.getD]; sep_perm))
          (intscan_ovf_drain_ok onExit pl hPl tp hErrno f rpos shend shlim lim dqBuf dqShend dqShlim
            bs base hBaseLo hBaseHi hshlim hbd hNoShend oldErrno rb0 hsp0 hsp_bd cap acc neg P
            (rem + 1) idx hrem rb510 hlt hZero rfl hx4 rfl hx21 rfl hx23
            (by dsimp only [rb510]; exact AtomSep.Pure.pageOf_add_lo12Of _)
            { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl, x24_eq := rfl,
              x25_eq := rfl, x26_eq := rfl, x27_eq := hcsL.x27_eq, x28_eq := hcsL.x28_eq,
              x29_eq := rfl, sp_eq := rfl,
              d8_eq := hcsL.d8_eq, d9_eq := hcsL.d9_eq, d10_eq := hcsL.d10_eq, d11_eq := hcsL.d11_eq,
              d12_eq := hcsL.d12_eq, d13_eq := hcsL.d13_eq, d14_eq := hcsL.d14_eq, d15_eq := hcsL.d15_eq }))
      · -- `umulh = 0`: check `b.hi 0x538`
        have hHi0 : (acc * base) / 2 ^ 64 = 0 := by
          have h1 : BitVec.truncate 64
              ((BitVec.zeroExtend 128 (BitVec.ofNat 64 acc) *
                BitVec.zeroExtend 128 (BitVec.ofNat 64 base)) >>> 64) = 0#64 := by
            simpa using hUmulh
          have h2 := congrArg BitVec.toNat h1
          rw [umulh_toNat acc base hacc (by omega)] at h2
          exact h2
        have hMulLt : acc * base < 2 ^ 64 := by
          have := Nat.div_add_mod (acc * base) (2 ^ 64)
          rw [hHi0] at this; have := Nat.mod_lt (acc * base) (by omega : 0 < 2 ^ 64); omega
        sym_branch hAddOvf
        · -- `mul > ~~~d`: addition overflow -> `+0538` -> `+0434` -> `+0510`
          have hNotLt : ¬ acc * base + intscanDigitVal bs[idx] < 2 ^ 64 := by
            have h1 := of_decide_eq_true hAddOvf
            rw [hX4] at h1
            have hMulEq : BitVec.ofNat 64 base * BitVec.ofNat 64 acc = BitVec.ofNat 64 (acc * base) := by
              apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hacc,
                Nat.mod_eq_of_lt (by omega : base < 2 ^ 64), Nat.mul_comm]
            rw [hMulEq] at h1
            bv_omega
          sym_steps 4
          simp only [word64_pair_lo_si, word64_pair_hi_si]
          sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x20#64)
            (bs := leBytes64 rb0.x25 ++ leBytes64 rb0.x26) (len := 16) (leBytes64_pair_len_si _ _))
          stack_frame join (rb0.sp - 0x20#64)
          have hOvfEq : intscanAccum base acc false (bs.drop idx) = intscanAccum base acc true (bs.drop idx) := by
            rw [List.drop_eq_getElem_cons hlt, intscanAccum_ovf_step base acc bs[idx] _ hDig hNotLt]
          rw [hOvfEq, intscanAccum_true_ovf, intscanFinish_ovf_errno]
          sym_bind_regs rb510
          exact Reaches.mono_pre (by unfold intscanAtomCtx; sep_frame)
            (Reaches.mono_post (fun _ => sepConj_mono (Entails.refl _) (sepExists_mono fun _ => by dsimp only [Option.getD]; sep_perm))
            (intscan_ovf_drain_ok onExit pl hPl tp hErrno f rpos shend shlim lim dqBuf dqShend dqShlim
              bs base hBaseLo hBaseHi hshlim hbd hNoShend oldErrno rb0 hsp0 hsp_bd cap acc neg P
              (rem + 1) idx hrem rb510 hlt hZero rfl hx4 rfl hx21 rfl hx23
              (by dsimp only [rb510]; exact AtomSep.Pure.pageOf_add_lo12Of _)
              { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl, x24_eq := rfl,
                x25_eq := rfl, x26_eq := rfl, x27_eq := hcsL.x27_eq, x28_eq := hcsL.x28_eq,
                x29_eq := rfl, sp_eq := rfl,
                d8_eq := hcsL.d8_eq, d9_eq := hcsL.d9_eq, d10_eq := hcsL.d10_eq, d11_eq := hcsL.d11_eq,
                d12_eq := hcsL.d12_eq, d13_eq := hcsL.d13_eq, d14_eq := hcsL.d14_eq, d15_eq := hcsL.d15_eq }))
        · -- No overflow: `acc * base + d < 2^64`
          have hMulEq : BitVec.ofNat 64 base * BitVec.ofNat 64 acc = BitVec.ofNat 64 (acc * base) := by
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hacc,
              Nat.mod_eq_of_lt (by omega : base < 2 ^ 64), Nat.mul_comm]
          have hNoOvf : acc * base + intscanDigitVal bs[idx] < 2 ^ 64 := by
            have h1 := of_decide_eq_false hAddOvf
            rw [hX4, hMulEq] at h1
            bv_omega
          have hNe0 : bs[idx] ≠ 0#8 := by
            intro h0; rw [h0, intscanDigitVal_zero] at hDig; omega
          have hZero' := mem_zero_drop_succ bs idx hlt hNe0 hZero
          have hlt' : idx + 1 < bs.length := mem_zero_drop_lt bs (idx + 1) hZero'
          sym_steps 4
          sym_branch hEqShend
          · exfalso
            have hEq : rpos + BitVec.ofNat 64 (idx + 1) = shend := by
              have h1 := beq_iff_eq.mp hEqShend
              simpa [AtomSep.Pure.word64OfBytesLE_leBytes64] using h1
            exact hNoShend (idx + 1) hlt' hEq
          · sep_apply (ptsTo_focus_byte_at rpos dqBuf bs (idx + 1) hlt' hbd)
            sym_open_inv as ⟨Rbuf, hBufBack⟩
            sym_steps 4
            sep_apply hBufBack
            sep_apply (local_rodata_table_byte pl bs[idx + 1])
            have hTblAddr : pl.atomAddr tableAtomId + BitVec.ofNat 64 (bs[idx + 1].toNat + 1) =
                pl.atomAddr tableAtomId + BitVec.zeroExtend 64 bs[idx + 1] + 1#64 := by bv_omega
            rw [hTblAddr]
            sym_steps 1
            have hDropEq : intscanAccum base acc false (bs.drop idx) =
                ((intscanAccum base (acc * base + intscanDigitVal bs[idx]) false (bs.drop (idx + 1))).1,
                 (intscanAccum base (acc * base + intscanDigitVal bs[idx]) false (bs.drop (idx + 1))).2.1,
                 (intscanAccum base (acc * base + intscanDigitVal bs[idx]) false (bs.drop (idx + 1))).2.2 + 1) := by
              rw [List.drop_eq_getElem_cons hlt, intscanAccum_cons_digit _ _ _ _ _ hDig]
              simp only [Bool.not_false, true_and, hNoOvf, ↓reduceIte]
            dsimp only; rw [hDropEq]
            have hIdxAdd : idx + ((intscanAccum base (acc * base + intscanDigitVal bs[idx]) false (bs.drop (idx + 1))).2.2 + 1) =
                (idx + 1) + (intscanAccum base (acc * base + intscanDigitVal bs[idx]) false (bs.drop (idx + 1))).2.2 := by omega
            rw [hIdxAdd]
            sym_bind_regs rbNext
            exact Reaches.mono_pre (by unfold intscanAtomCtx; sep_frame)
              (ih (idx + 1) (acc * base + intscanDigitVal bs[idx]) (by omega) hNoOvf rbNext hlt' hZero' rfl
                (by dsimp only [rbNext]; have := intscanDigitVal_le_255 bs[idx + 1]; bv_omega)
                rfl
                (by dsimp only [rbNext]; rw [hX4, hMulEq]; apply BitVec.eq_of_toNat_eq; bv_omega)
                hx21 rfl hx23 rfl rfl rfl
                { x27_eq := hcsL.x27_eq, x28_eq := hcsL.x28_eq, d8_eq := hcsL.d8_eq,
                  d9_eq := hcsL.d9_eq, d10_eq := hcsL.d10_eq, d11_eq := hcsL.d11_eq,
                  d12_eq := hcsL.d12_eq, d13_eq := hcsL.d13_eq, d14_eq := hcsL.d14_eq,
                  d15_eq := hcsL.d15_eq })

/-- 32-bit fast general-base accumulation loop (`+044c..+0484`). -/
private theorem intscan_general_32_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxErr : SepProp} [SepPersistent ctxErr]
    (hPl : ScanIntPlacement pl)
    (tp : BitVec 64)
    (hErrno : AbiCallOk onExit (pl.symAddr "___errno_location") ctxErr (errnoLocationSpec tp))
    (f rpos shend shlim lim : BitVec 64) (dqBuf dqShend dqShlim : Dfrac)
    (bs : List (BitVec 8))
    (base : Nat) (hBaseLo : 2 ≤ base) (hBaseHi : base ≤ 36)
    (hshlim : shlim.msb = false)
    (hbd : rpos.toNat + bs.length ≤ 2 ^ 64)
    (hNoShend : ∀ i < bs.length, rpos + BitVec.ofNat 64 i ≠ shend)
    (oldErrno : BitVec 32)
    (rb0 : MachineRegs) (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bd : 0x60 ≤ rb0.sp.toNat)
    (cap : Nat) (neg : Bool) (P : SepProp) :
    ∀ (rem idx acc : Nat), idx + rem = bs.length → acc < 2 ^ 32 →
      ∀ (rbL : MachineRegs) (hlt : idx < bs.length),
        0#8 ∈ bs.drop idx →
        rbL.sp = rb0.sp - 0x60#64 →
        BitVec.truncate 32 rbL.x4 = BitVec.ofNat 32 (intscanDigitVal bs[idx]) →
        rbL.x19 = f →
        rbL.x20 = BitVec.ofNat 64 acc →
        BitVec.truncate 32 rbL.x21 = BitVec.ofNat 32 base →
        rbL.x22 = lim →
        BitVec.truncate 32 rbL.x23 = (if neg then 0xffffffff#32 else 0#32) →
        rbL.x24 = (Arm64.Obj.pageOf (pl.atomAddr tableAtomId)) →
        rbL.x25 = pl.atomAddr tableAtomId →
        BitVec.truncate 32 rbL.x26 = 0x71c71c6#32 →
        CalleeSavedPreserved rb0 { rbL with
          x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
          x23 := rb0.x23, x24 := rb0.x24, x25 := rb0.x25, x26 := rb0.x26,
          x29 := rb0.x29, sp := rb0.sp } →
        Reaches onExit (intscanAddr pl + 0x44c#64)
          (intscanAtomCtx pl ∗ ctxErr ∗ regsOwn rbL ∗
            StackBelow (rb0.sp - 0x60#64) cap ∗
            ptsTo (rb0.sp - 0x60#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
            ptsTo (rb0.sp - 0x50#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
            ptsTo (rb0.sp - 0x40#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
            ptsTo (rb0.sp - 0x30#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
            ptsTo (rb0.sp - 0x20#64) .full (leBytes64 rb0.x25 ++ leBytes64 rb0.x26) ∗
            ptsToUninit (rb0.sp - 0x10#64) 0x10 ∗
            ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 (idx + 1))) ∗
            ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
            ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
            ptsTo rpos dqBuf bs ∗
            tpidrOwn .discarded tp ∗
            ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ P)
          fun pc' =>
            let accRes := intscanAccum base acc false (bs.drop idx)
            let finRes := intscanFinish accRes.1 accRes.2.1 neg lim
            ⌜pc' = rb0.x30⌝ ∗
            sepExists fun rb' =>
              ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.x0 = finRes.1⌝ ∗
              regsOwn rb' ∗ StackBelow rb0.sp (cap + 0x60) ∗
              ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 (idx + accRes.2.2))) ∗
              ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
              ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
              ptsTo rpos dqBuf bs ∗
              tpidrOwn .discarded tp ∗
              ptsTo (tp - 0xa4#64) .full (leBytes32 (finRes.2.getD oldErrno)) ∗ P := by
  intro rem
  induction rem with
  | zero =>
    intro idx _ _ _ _ hlt; omega
  | succ rem ih =>
    intro idx acc hrem hacc rbL hlt hZero hsp hx4 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hcsL
    unfold intscanAddr intscanAtomCtx
    have hrbL : rbL = { rbL with
        x19 := f, x20 := BitVec.ofNat 64 acc,
        x22 := lim, x24 := Arm64.Obj.pageOf (pl.atomAddr tableAtomId),
        x25 := pl.atomAddr tableAtomId, sp := rb0.sp - 0x60#64 } := by
      cases rbL; simp_all
    sep_apply (Entails.of_eq (congrArg regsOwn hrbL))
    sym_steps 1
    sym_steps 1
    by_cases hDig : intscanDigitVal bs[idx] < base
    · have hCondLo : decide (BitVec.truncate 32 rbL.x4 < BitVec.truncate 32 rbL.x21) = true := by
        rw [hx4, hx21]; have := intscanDigitVal_le_255 bs[idx]; exact decide_eq_true (by bv_omega)
      rw [hCondLo]; simp only [↓reduceIte]
      sym_branch hHi
      · -- `acc > 0x71c71c6`: transition to 64-bit general loop at `+047c -> +0498`
        sym_steps 3
        sym_bind_regs rb498
        exact Reaches.mono_pre (by unfold intscanAtomCtx; sep_frame)
          (intscan_general_64_ok onExit pl hPl tp hErrno f rpos shend shlim lim dqBuf dqShend dqShlim
            bs base hBaseLo hBaseHi hshlim hbd hNoShend oldErrno rb0 hsp0 hsp_bd cap neg P
            (rem + 1) idx acc hrem (by omega) rb498 hlt hZero rfl hx4 rfl rfl hx21 rfl hx23 rfl
            (by dsimp only [rb498]; rw [hx21, truncate32_zeroExtend64_or]; apply BitVec.eq_of_toNat_eq; simp only [show BitVec.truncate 32 0#64 = 0#32 from rfl, BitVec.zero_or, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega)
            (by dsimp only [rb498]; exact AtomSep.Pure.pageOf_add_lo12Of _)
            { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl, x24_eq := rfl,
              x25_eq := rfl, x26_eq := rfl, x27_eq := hcsL.x27_eq, x28_eq := hcsL.x28_eq,
              x29_eq := rfl, sp_eq := rfl,
              d8_eq := hcsL.d8_eq,
              d9_eq := hcsL.d9_eq, d10_eq := hcsL.d10_eq, d11_eq := hcsL.d11_eq,
              d12_eq := hcsL.d12_eq, d13_eq := hcsL.d13_eq, d14_eq := hcsL.d14_eq,
              d15_eq := hcsL.d15_eq })
      · -- `acc ≤ 0x71c71c6`: `madd w20, w20, w21, w4`, load next byte, table lookup, loop to `+044c`
        have hAccLe : acc ≤ 0x71c71c6 := by
          have h1 := of_decide_eq_false hHi
          rw [hx26] at h1; bv_omega
        have hAcc32' : acc * base + intscanDigitVal bs[idx] < 2 ^ 32 := by
          have : acc * base ≤ 0x71c71c6 * 36 := Nat.mul_le_mul hAccLe hBaseHi
          omega
        have hAcc64' : acc * base + intscanDigitVal bs[idx] < 2 ^ 64 := by omega
        have hNe0 : bs[idx] ≠ 0#8 := by
          intro h0; rw [h0, intscanDigitVal_zero] at hDig; omega
        have hZero' := mem_zero_drop_succ bs idx hlt hNe0 hZero
        have hlt' : idx + 1 < bs.length := mem_zero_drop_lt bs (idx + 1) hZero'
        sym_steps 5
        sym_branch hEqShend
        · exfalso
          have hEq : rpos + BitVec.ofNat 64 (idx + 1) = shend := by
            have h1 := beq_iff_eq.mp hEqShend
            simpa [AtomSep.Pure.word64OfBytesLE_leBytes64] using h1
          exact hNoShend (idx + 1) hlt' hEq
        · sep_apply (ptsTo_focus_byte_at rpos dqBuf bs (idx + 1) hlt' hbd)
          sym_open_inv as ⟨Rbuf, hBufBack⟩
          sym_steps 4
          sep_apply hBufBack
          sep_apply (local_rodata_table_byte pl bs[idx + 1])
          have hTblAddr : pl.atomAddr tableAtomId + BitVec.ofNat 64 (bs[idx + 1].toNat + 1) =
              pl.atomAddr tableAtomId + BitVec.zeroExtend 64 bs[idx + 1] + 1#64 := by bv_omega
          rw [hTblAddr]
          sym_steps 1
          have hDropEq : intscanAccum base acc false (bs.drop idx) =
              ((intscanAccum base (acc * base + intscanDigitVal bs[idx]) false (bs.drop (idx + 1))).1,
               (intscanAccum base (acc * base + intscanDigitVal bs[idx]) false (bs.drop (idx + 1))).2.1,
               (intscanAccum base (acc * base + intscanDigitVal bs[idx]) false (bs.drop (idx + 1))).2.2 + 1) := by
            rw [List.drop_eq_getElem_cons hlt, intscanAccum_cons_digit _ _ _ _ _ hDig]
            simp only [Bool.not_false, true_and, hAcc64', ↓reduceIte]
          rw [hDropEq]
          have hIdxAdd : idx + ((intscanAccum base (acc * base + intscanDigitVal bs[idx]) false (bs.drop (idx + 1))).2.2 + 1) =
              (idx + 1) + (intscanAccum base (acc * base + intscanDigitVal bs[idx]) false (bs.drop (idx + 1))).2.2 := by omega
          rw [hIdxAdd]
          sym_bind_regs rbNext
          exact Reaches.mono_pre (by unfold intscanAtomCtx; sep_frame)
            (ih (idx + 1) (acc * base + intscanDigitVal bs[idx]) (by omega) hAcc32' rbNext hlt' hZero' rfl
              (by dsimp only [rbNext]; have := intscanDigitVal_le_255 bs[idx + 1]; bv_omega)
              rfl
              (by
                dsimp only [rbNext]
                rw [hx4, hx21]
                apply BitVec.eq_of_toNat_eq
                have hAcc64 : acc < 2 ^ 64 := by omega
                have hMul32 : acc * base < 2 ^ 32 := by omega
                simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_mul,
                  BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt hAcc64, Nat.mod_eq_of_lt hacc,
                  Nat.mod_eq_of_lt (by omega : base < 2 ^ 32),
                  Nat.mod_eq_of_lt (by omega : intscanDigitVal bs[idx] < 2 ^ 32),
                  Nat.mod_eq_of_lt hMul32, Nat.mod_eq_of_lt hAcc64']
                omega)
              hx21 rfl hx23 rfl rfl hx26
              { x27_eq := hcsL.x27_eq, x28_eq := hcsL.x28_eq, d8_eq := hcsL.d8_eq,
                d9_eq := hcsL.d9_eq, d10_eq := hcsL.d10_eq, d11_eq := hcsL.d11_eq,
                d12_eq := hcsL.d12_eq, d13_eq := hcsL.d13_eq, d14_eq := hcsL.d14_eq,
                d15_eq := hcsL.d15_eq })
    · -- Non-digit: `ccmp` yields `PState.ofBits4 2#4` (`hi = true`), jumps to `+047c -> +0498`
      have hCondLo : decide (BitVec.truncate 32 rbL.x4 < BitVec.truncate 32 rbL.x21) = false := by
        rw [hx4, hx21]; have := intscanDigitVal_le_255 bs[idx]; exact decide_eq_false (by bv_omega)
      rw [hCondLo]; simp only [Bool.false_eq_true, ↓reduceIte]
      sym_branch hHi
      sym_steps 3
      sym_bind_regs rb498
      exact Reaches.mono_pre (by unfold intscanAtomCtx; sep_frame)
        (intscan_general_64_ok onExit pl hPl tp hErrno f rpos shend shlim lim dqBuf dqShend dqShlim
          bs base hBaseLo hBaseHi hshlim hbd hNoShend oldErrno rb0 hsp0 hsp_bd cap neg P
          (rem + 1) idx acc hrem (by omega) rb498 hlt hZero rfl hx4 rfl rfl hx21 rfl hx23 rfl
          (by dsimp only [rb498]; rw [hx21, truncate32_zeroExtend64_or]; apply BitVec.eq_of_toNat_eq; simp only [show BitVec.truncate 32 0#64 = 0#32 from rfl, BitVec.zero_or, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega)
          (by dsimp only [rb498]; exact AtomSep.Pure.pageOf_add_lo12Of _)
          { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl, x24_eq := rfl,
            x25_eq := rfl, x26_eq := rfl, x27_eq := hcsL.x27_eq, x28_eq := hcsL.x28_eq,
            x29_eq := rfl, sp_eq := rfl,
            d8_eq := hcsL.d8_eq,
            d9_eq := hcsL.d9_eq, d10_eq := hcsL.d10_eq, d11_eq := hcsL.d11_eq,
            d12_eq := hcsL.d12_eq, d13_eq := hcsL.d13_eq, d14_eq := hcsL.d14_eq,
            d15_eq := hcsL.d15_eq })

/-! ## 7. Public Entry-Point Wrappers -/

private theorem intscan_invalid_258_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxErr ctxSh : SepProp} [SepPersistent ctxErr] [SepPersistent ctxSh]
    (hPl : ScanIntPlacement pl)
    (tp : BitVec 64)
    (hErrno : AbiCallOk onExit (pl.symAddr "___errno_location") ctxErr (errnoLocationSpec tp))
    (f rpos shend shlim : BitVec 64) (dqShend dqShlim : Dfrac)
    (hshlim : shlim.msb = false)
    (oldErrno : BitVec 32)
    (rb0 rbE : MachineRegs) (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bd : 0x60 ≤ rb0.sp.toNat)
    (cap shStk : Nat) (hShCap : shStk ≤ cap) (idx : Nat)
    (hsp : rbE.sp = rb0.sp - 0x60#64)
    (hx19 : rbE.x19 = f)
    (hcsE : CalleeSavedPreserved rb0 { rbE with
      x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
      x23 := rb0.x23, x24 := rb0.x24, x29 := rb0.x29, sp := rb0.sp })
    (PSh QSh P : SepProp)
    (hShlim : AbiCallOk onExit (pl.symAddr "__shlim") ctxSh
      { stackNeed := shStk,
        pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = 0#64⌝ ∗
          ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 idx)) ∗
          ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
          ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗ PSh,
        post := fun _ _ => QSh }) :
    Reaches onExit (intscanAddr pl + 0x258#64)
      (intscanAtomCtx pl ∗ ctxErr ∗ ctxSh ∗ regsOwn rbE ∗
        StackBelow (rb0.sp - 0x60#64) cap ∗
        ptsTo (rb0.sp - 0x60#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (rb0.sp - 0x50#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
        ptsTo (rb0.sp - 0x40#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
        ptsTo (rb0.sp - 0x30#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
        ptsToUninit (rb0.sp - 0x20#64) 0x20 ∗
        ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 (idx + 1))) ∗
        ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
        ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
        tpidrOwn .discarded tp ∗
        ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ PSh ∗ P)
      fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗
        sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.x0 = 0#64⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (cap + 0x60) ∗
          QSh ∗ tpidrOwn .discarded tp ∗
          ptsTo (tp - 0xa4#64) .full (leBytes32 22#32) ∗ P := by
  have ⟨_, _, _, hv628, hv632, _, _, _⟩ := hPl
  unfold intscanAddr intscanAtomCtx
  have hrbE : rbE = { rbE with sp := rb0.sp - 0x60#64, x19 := f } := by
    cases rbE; simp_all
  sep_apply (Entails.of_eq (congrArg regsOwn hrbE))
  have hsp16 : (rb0.sp - 0x60#64).toNat % 16 = 0 := by bv_omega
  sym_steps 1
  sym_branch hMsb
  · exfalso
    rw [← BitVec.msb_eq_getLsbD_last] at hMsb; simp [hshlim] at hMsb
  · sym_steps 5
    have hSub : rpos + BitVec.ofNat 64 (idx + 1) - 1#64 = rpos + BitVec.ofNat 64 idx := by bv_omega
    rw [hSub]
    have hShCtx := AbiCallOk.mono_ctx
      (by sep_perm : (CodeAtomLoaded intscanAtom pl ∗ scanIntRodataCtx pl ∗ ctxErr ∗ ctxSh) ⊢ ctxSh)
      hShlim
    sym_call hShCtx
    have hcs1 : CalleeSavedPreserved _ rb_ret := hcs
    clear hcs
    have hErrCtx := AbiCallOk.mono_ctx
      (by sep_perm : (CodeAtomLoaded intscanAtom pl ∗ scanIntRodataCtx pl ∗ ctxErr ∗ ctxSh) ⊢ ctxErr)
      hErrno
    sym_call hErrCtx
    have hcs2 : CalleeSavedPreserved _ rb_ret := hcs
    sym_open_inv as ⟨hErrRet⟩
    rw [hErrRet]
    sym_steps 8
    simp only [word64_pair_lo_si, word64_pair_hi_si]
    sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x50#64)
      (bs := leBytes64 rb0.x19 ++ leBytes64 rb0.x20) (len := 16) (leBytes64_pair_len_si _ _))
    sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x40#64)
      (bs := leBytes64 rb0.x21 ++ leBytes64 rb0.x22) (len := 16) (leBytes64_pair_len_si _ _))
    sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x30#64)
      (bs := leBytes64 rb0.x23 ++ leBytes64 rb0.x24) (len := 16) (leBytes64_pair_len_si _ _))
    stack_frame join (rb0.sp - 0x50#64)
    sym_bind_regs rb5a4
    exact Reaches.mono_pre (by unfold intscanAtomCtx; sep_frame)
      (intscan_ret_5a4_ok onExit pl rb0 rb5a4 0#64 hsp0 rfl hsp_bd rfl
        { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl, x24_eq := rfl,
          x25_eq := hcsE.x25_eq, x26_eq := hcsE.x26_eq,
          x27_eq := hcsE.x27_eq, x28_eq := hcsE.x28_eq,
          x29_eq := rfl, sp_eq := rfl,
          d8_eq := hcs2.d8_eq.trans (hcs1.d8_eq.trans hcsE.d8_eq),
          d9_eq := hcs2.d9_eq.trans (hcs1.d9_eq.trans hcsE.d9_eq),
          d10_eq := hcs2.d10_eq.trans (hcs1.d10_eq.trans hcsE.d10_eq),
          d11_eq := hcs2.d11_eq.trans (hcs1.d11_eq.trans hcsE.d11_eq),
          d12_eq := hcs2.d12_eq.trans (hcs1.d12_eq.trans hcsE.d12_eq),
          d13_eq := hcs2.d13_eq.trans (hcs1.d13_eq.trans hcsE.d13_eq),
          d14_eq := hcs2.d14_eq.trans (hcs1.d14_eq.trans hcsE.d14_eq),
          d15_eq := hcs2.d15_eq.trans (hcs1.d15_eq.trans hcsE.d15_eq) }
        cap (QSh ∗ tpidrOwn .discarded tp ∗ ptsTo (tp - 0xa4#64) .full (leBytes32 22#32) ∗ P))

public section

/-- Public wrapper for the `+05a4` epilogue (`ldp x29, x30, [sp], #0x60; ret`). -/
theorem intscan_ret_5a4_pub (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb0 rbE : MachineRegs) (retVal : BitVec 64)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hspE : rbE.sp = rb0.sp - 0x60#64)
    (hsp_bd : 0x60 ≤ rb0.sp.toNat) (hx0 : rbE.x0 = retVal)
    (hcs : CalleeSavedPreserved rb0 { rbE with x29 := rb0.x29, sp := rb0.sp })
    (cap : Nat) (P : SepProp) :
    Reaches onExit (intscanAddr pl + 0x5a4#64)
      (scanIntCodeCtx pl ∗ regsOwn rbE ∗
        StackBelow (rb0.sp - 0x60#64) cap ∗
        ptsTo (rb0.sp - 0x60#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsToUninit (rb0.sp - 0x50#64) 0x50 ∗ P)
      fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗
        sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.x0 = retVal⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (cap + 0x60) ∗ P :=
  Reaches.mono_pre (by unfold scanIntCodeCtx intscanAtomCtx scanIntRodataCtx; sep_perm)
    (intscan_ret_5a4_ok onExit pl rb0 rbE retVal hsp0 hspE hsp_bd hx0 hcs cap P)

/-- Public entry at `+0224`: explicit base `2 ≤ base ≤ 36` after `stp x25, x26, [sp, #0x40]`. -/
theorem intscan_enter_base_224_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxErr : SepProp} [SepPersistent ctxErr]
    (hPl : ScanIntPlacement pl)
    (tp : BitVec 64)
    (hErrno : AbiCallOk onExit (pl.symAddr "___errno_location") ctxErr (errnoLocationSpec tp))
    (f rpos shend shlim lim : BitVec 64) (dqBuf dqShend dqShlim : Dfrac)
    (bs : List (BitVec 8))
    (base : Nat) (hBaseLo : 2 ≤ base) (hBaseHi : base ≤ 36)
    (hshlim : shlim.msb = false)
    (hbd : rpos.toNat + bs.length ≤ 2 ^ 64)
    (hNoShend : ∀ i < bs.length, rpos + BitVec.ofNat 64 i ≠ shend)
    (oldErrno : BitVec 32)
    (rb0 rbE : MachineRegs) (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bd : 0x60 ≤ rb0.sp.toNat)
    (cap : Nat) (neg : Bool) (idx : Nat) (hlt : idx < bs.length) (hZero : 0#8 ∈ bs.drop idx)
    (hsp : rbE.sp = rb0.sp - 0x60#64)
    (hx0 : BitVec.truncate 32 rbE.x0 = BitVec.zeroExtend 32 bs[idx])
    (hx19 : rbE.x19 = f)
    (hx21 : BitVec.truncate 32 rbE.x21 = BitVec.ofNat 32 base)
    (hx22 : rbE.x22 = lim)
    (hx23 : BitVec.truncate 32 rbE.x23 = (if neg then 0xffffffff#32 else 0#32))
    (hcsE : CalleeSavedPreserved rb0 { rbE with
      x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
      x23 := rb0.x23, x24 := rb0.x24, x25 := rb0.x25, x26 := rb0.x26,
      x29 := rb0.x29, sp := rb0.sp })
    (P : SepProp) :
    let accRes := intscanAccum base 0 false (bs.drop idx)
    let finRes := intscanFinish accRes.1 accRes.2.1 neg lim
    Reaches onExit (intscanAddr pl + 0x224#64)
      (scanIntCodeCtx pl ∗ ctxErr ∗ regsOwn rbE ∗
        StackBelow (rb0.sp - 0x60#64) cap ∗
        ptsTo (rb0.sp - 0x60#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (rb0.sp - 0x50#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
        ptsTo (rb0.sp - 0x40#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
        ptsTo (rb0.sp - 0x30#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
        ptsTo (rb0.sp - 0x20#64) .full (leBytes64 rb0.x25 ++ leBytes64 rb0.x26) ∗
        ptsToUninit (rb0.sp - 0x10#64) 0x10 ∗
        ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 (idx + 1))) ∗
        ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
        ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
        ptsTo rpos dqBuf bs ∗
        tpidrOwn .discarded tp ∗
        ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ P)
      fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗
        sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.x0 = finRes.1⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (cap + 0x60) ∗
          ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 (idx + accRes.2.2))) ∗
          ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
          ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
          ptsTo rpos dqBuf bs ∗
          tpidrOwn .discarded tp ∗
          ptsTo (tp - 0xa4#64) .full (leBytes32 (finRes.2.getD oldErrno)) ∗ P := by
  unfold intscanAddr scanIntCodeCtx
  have hrbE : rbE = { rbE with x19 := f, x22 := lim, sp := rb0.sp - 0x60#64 } := by
    cases rbE; simp_all
  sep_apply (Entails.of_eq (congrArg regsOwn hrbE))
  sym_steps 1
  sym_branch hEq10
  · -- `base = 10` -> `+029c` -> `+00f4` -> `+02ac`
    have hBase10 : base = 10 := by
      have h1 : BitVec.truncate 32 rbE.x21 = 10#32 := beq_iff_eq.mp hEq10
      rw [hx21] at h1; bv_omega
    subst hBase10
    sym_steps 6
    simp only [word64_pair_lo_si, word64_pair_hi_si]
    sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x20#64)
      (bs := leBytes64 rb0.x25 ++ leBytes64 rb0.x26) (len := 16) (leBytes64_pair_len_si _ _))
    stack_frame join (rb0.sp - 0x20#64)
    sym_bind_regs rb2ac
    exact Reaches.mono_pre (by unfold intscanAtomCtx scanIntRodataCtx; sep_frame)
      (intscan_base10_32_ok onExit pl hPl tp hErrno f rpos shend shlim lim dqBuf dqShend dqShlim
        bs hshlim hbd hNoShend oldErrno rb0 hsp0 hsp_bd cap neg P
        (bs.length - idx) idx 0 (by omega) (by omega) rb2ac hlt hZero rfl hx0 rfl rfl
        (by dsimp only [rb2ac]; decide) rfl hx23
        { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl, x24_eq := rfl,
          x25_eq := rfl, x26_eq := rfl, x27_eq := hcsE.x27_eq, x28_eq := hcsE.x28_eq,
          x29_eq := rfl, sp_eq := rfl,
          d8_eq := hcsE.d8_eq, d9_eq := hcsE.d9_eq, d10_eq := hcsE.d10_eq, d11_eq := hcsE.d11_eq,
          d12_eq := hcsE.d12_eq, d13_eq := hcsE.d13_eq, d14_eq := hcsE.d14_eq, d15_eq := hcsE.d15_eq })
  · -- `base ≠ 10` -> table load -> pow2 (`+0360`) or general (`+024c`)
    sym_steps 6
    have hRo : RODataAtomLoaded tableAtom pl ∗ RODataAtomLoaded intscan_rodata_s4Atom pl ⊢
        scanIntRodataCtx pl := by unfold scanIntRodataCtx; sep_perm
    sep_apply hRo
    sep_apply (local_rodata_table_byte pl bs[idx])
    have hSxtw0 : BitVec.signExtend 64 (BitVec.truncate 32 rbE.x0) = BitVec.ofNat 64 bs[idx].toNat := by
      rw [hx0]; exact signExtend64_zeroExtend32_u8 bs[idx]
    have hTblAddr : pl.atomAddr tableAtomId + BitVec.ofNat 64 (bs[idx].toNat + 1) =
        Add.add (Arm64.Obj.pageOf (pl.atomAddr tableAtomId)) (Arm64.Obj.lo12Of (pl.atomAddr tableAtomId)) +
        BitVec.signExtend 64 (BitVec.truncate 32 rbE.x0) + 1#64 := by
      rw [show Add.add (Arm64.Obj.pageOf (pl.atomAddr tableAtomId)) (Arm64.Obj.lo12Of (pl.atomAddr tableAtomId)) =
          pl.atomAddr tableAtomId from AtomSep.Pure.pageOf_add_lo12Of _, hSxtw0]
      bv_omega
    rw [hTblAddr]
    sym_steps 1
    sym_branch hPow2
    · -- Power-of-2 base -> `+0360..+0370`
      have hPow : base = 2 ∨ base = 4 ∨ base = 8 ∨ base = 16 ∨ base = 32 := by
        have h1 : ((BitVec.truncate 32 rbE.x21 - 1#32) &&& BitVec.truncate 32 rbE.x21) = 0#32 := by
          simpa using hPow2
        rw [hx21] at h1
        have h2 := pow2_base_cases (BitVec.ofNat 32 base)
          (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hBaseLo)
          (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hBaseHi) h1
        simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : base < 2 ^ 32)] using h2
      stack_frame split (rb0.sp - 0x10#64) [8, 8]
      sym_steps 4
      rw [hcsE.x27_eq]
      sym_bind_regs rb370
      exact Reaches.mono_pre (by unfold intscanAtomCtx; sep_frame)
        (intscan_pow2_370_ok onExit pl hPl tp hErrno f rpos shend shlim lim dqBuf dqShend dqShlim
          bs base hPow hshlim hbd hNoShend oldErrno rb0 rb370 hsp0 hsp_bd cap neg idx hlt hZero rfl
          (by dsimp only [rb370]; rw [hx21]; rcases hPow with rfl | rfl | rfl | rfl | rfl <;> decide)
          (by dsimp only [rb370]; have := intscanDigitVal_le_255 bs[idx]; bv_omega)
          rfl hx21 rfl hx23 rfl
          { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl, x24_eq := rfl,
            x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := hcsE.x28_eq,
            x29_eq := rfl, sp_eq := rfl,
            d8_eq := hcsE.d8_eq, d9_eq := hcsE.d9_eq, d10_eq := hcsE.d10_eq, d11_eq := hcsE.d11_eq,
            d12_eq := hcsE.d12_eq, d13_eq := hcsE.d13_eq, d14_eq := hcsE.d14_eq, d15_eq := hcsE.d15_eq }
          P)
    · -- General base -> `+024c..+0254` -> `+044c`
      sym_steps 3
      sym_bind_regs rb44c
      exact Reaches.mono_pre (by unfold intscanAtomCtx; sep_frame)
        (intscan_general_32_ok onExit pl hPl tp hErrno f rpos shend shlim lim dqBuf dqShend dqShlim
          bs base hBaseLo hBaseHi hshlim hbd hNoShend oldErrno rb0 hsp0 hsp_bd cap neg P
          (bs.length - idx) idx 0 (by omega) (by omega) rb44c hlt hZero rfl
          (by dsimp only [rb44c]; have := intscanDigitVal_le_255 bs[idx]; bv_omega)
          rfl rfl hx21 rfl hx23 rfl
          (by dsimp only [rb44c]; exact AtomSep.Pure.pageOf_add_lo12Of _)
          (by dsimp only [rb44c]; decide)
          { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl, x24_eq := rfl,
            x25_eq := rfl, x26_eq := rfl, x27_eq := hcsE.x27_eq, x28_eq := hcsE.x28_eq,
            x29_eq := rfl, sp_eq := rfl,
            d8_eq := hcsE.d8_eq, d9_eq := hcsE.d9_eq, d10_eq := hcsE.d10_eq, d11_eq := hcsE.d11_eq,
            d12_eq := hcsE.d12_eq, d13_eq := hcsE.d13_eq, d14_eq := hcsE.d14_eq, d15_eq := hcsE.d15_eq })

/-- Public entry at `+0140`: base-0 leading `'0'` followed by non-`'x'` (octal base 8). -/
theorem intscan_enter_oct_140_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxErr : SepProp} [SepPersistent ctxErr]
    (hPl : ScanIntPlacement pl)
    (tp : BitVec 64)
    (hErrno : AbiCallOk onExit (pl.symAddr "___errno_location") ctxErr (errnoLocationSpec tp))
    (f rpos shend shlim lim : BitVec 64) (dqBuf dqShend dqShlim : Dfrac)
    (bs : List (BitVec 8))
    (hshlim : shlim.msb = false)
    (hbd : rpos.toNat + bs.length ≤ 2 ^ 64)
    (hNoShend : ∀ i < bs.length, rpos + BitVec.ofNat 64 i ≠ shend)
    (oldErrno : BitVec 32)
    (rb0 rbE : MachineRegs) (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bd : 0x60 ≤ rb0.sp.toNat)
    (cap : Nat) (neg : Bool) (idx : Nat) (hlt : idx < bs.length) (hZero : 0#8 ∈ bs.drop idx)
    (hsp : rbE.sp = rb0.sp - 0x60#64)
    (hx0 : BitVec.truncate 32 rbE.x0 = BitVec.zeroExtend 32 bs[idx])
    (hx19 : rbE.x19 = f)
    (hx22 : rbE.x22 = lim)
    (hx23 : BitVec.truncate 32 rbE.x23 = (if neg then 0xffffffff#32 else 0#32))
    (hcsE : CalleeSavedPreserved rb0 { rbE with
      x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
      x23 := rb0.x23, x24 := rb0.x24, x25 := rb0.x25, x26 := rb0.x26,
      x29 := rb0.x29, sp := rb0.sp })
    (P : SepProp) :
    let accRes := intscanAccum 8 0 false (bs.drop idx)
    let finRes := intscanFinish accRes.1 accRes.2.1 neg lim
    Reaches onExit (intscanAddr pl + 0x140#64)
      (scanIntCodeCtx pl ∗ ctxErr ∗ regsOwn rbE ∗
        StackBelow (rb0.sp - 0x60#64) cap ∗
        ptsTo (rb0.sp - 0x60#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (rb0.sp - 0x50#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
        ptsTo (rb0.sp - 0x40#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
        ptsTo (rb0.sp - 0x30#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
        ptsTo (rb0.sp - 0x20#64) .full (leBytes64 rb0.x25 ++ leBytes64 rb0.x26) ∗
        ptsToUninit (rb0.sp - 0x10#64) 0x10 ∗
        ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 (idx + 1))) ∗
        ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
        ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
        ptsTo rpos dqBuf bs ∗
        tpidrOwn .discarded tp ∗
        ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ P)
      fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗
        sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.x0 = finRes.1⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (cap + 0x60) ∗
          ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 (idx + accRes.2.2))) ∗
          ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
          ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
          ptsTo rpos dqBuf bs ∗
          tpidrOwn .discarded tp ∗
          ptsTo (tp - 0xa4#64) .full (leBytes32 (finRes.2.getD oldErrno)) ∗ P := by
  unfold intscanAddr scanIntCodeCtx
  have hrbE : rbE = { rbE with x19 := f, x22 := lim, sp := rb0.sp - 0x60#64 } := by
    cases rbE; simp_all
  sep_apply (Entails.of_eq (congrArg regsOwn hrbE))
  stack_frame split (rb0.sp - 0x10#64) [8, 8]
  sym_steps 6
  rw [hcsE.x27_eq]
  have hRo : RODataAtomLoaded tableAtom pl ∗ RODataAtomLoaded intscan_rodata_s4Atom pl ⊢
      scanIntRodataCtx pl := by unfold scanIntRodataCtx; sep_perm
  sep_apply hRo
  sep_apply (local_rodata_table_byte pl bs[idx])
  have hSxtw0 : BitVec.signExtend 64 (BitVec.truncate 32 rbE.x0) = BitVec.ofNat 64 bs[idx].toNat := by
    rw [hx0]; exact signExtend64_zeroExtend32_u8 bs[idx]
  have hTblAddr : pl.atomAddr tableAtomId + BitVec.ofNat 64 (bs[idx].toNat + 1) =
      Add.add (Arm64.Obj.pageOf (pl.atomAddr tableAtomId)) (Arm64.Obj.lo12Of (pl.atomAddr tableAtomId)) +
      BitVec.signExtend 64 (BitVec.truncate 32 rbE.x0) + 1#64 := by
    rw [show Add.add (Arm64.Obj.pageOf (pl.atomAddr tableAtomId)) (Arm64.Obj.lo12Of (pl.atomAddr tableAtomId)) =
        pl.atomAddr tableAtomId from AtomSep.Pure.pageOf_add_lo12Of _, hSxtw0]
    bv_omega
  rw [hTblAddr]
  sym_steps 2
  sym_bind_regs rb370
  exact Reaches.mono_pre (by unfold intscanAtomCtx; sep_frame)
    (intscan_pow2_370_ok onExit pl hPl tp hErrno f rpos shend shlim lim dqBuf dqShend dqShlim
      bs 8 (by omega) hshlim hbd hNoShend oldErrno rb0 rb370 hsp0 hsp_bd cap neg idx hlt hZero rfl
      (by dsimp only [rb370]; decide)
      (by dsimp only [rb370]; have := intscanDigitVal_le_255 bs[idx]; bv_omega)
      rfl (by dsimp only [rb370]; decide) rfl hx23 rfl
      { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl, x24_eq := rfl,
        x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := hcsE.x28_eq,
        x29_eq := rfl, sp_eq := rfl,
        d8_eq := hcsE.d8_eq, d9_eq := hcsE.d9_eq, d10_eq := hcsE.d10_eq, d11_eq := hcsE.d11_eq,
        d12_eq := hcsE.d12_eq, d13_eq := hcsE.d13_eq, d14_eq := hcsE.d14_eq, d15_eq := hcsE.d15_eq }
      P)

/-- Public entry at `+0188`: after `'0'` + `'x'`/`'X'` prefix (`idx ≥ 2`). -/
theorem intscan_enter_hex_188_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxErr ctxSh : SepProp} [SepPersistent ctxErr] [SepPersistent ctxSh]
    (hPl : ScanIntPlacement pl)
    (tp : BitVec 64)
    (hErrno : AbiCallOk onExit (pl.symAddr "___errno_location") ctxErr (errnoLocationSpec tp))
    (f rpos shend shlim lim : BitVec 64) (dqBuf dqShend dqShlim : Dfrac)
    (bs : List (BitVec 8)) (pok : BitVec 32)
    (hshlim : shlim.msb = false)
    (hbd : rpos.toNat + bs.length ≤ 2 ^ 64)
    (hNoShend : ∀ i < bs.length, rpos + BitVec.ofNat 64 i ≠ shend)
    (oldErrno : BitVec 32)
    (rb0 rbE : MachineRegs) (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bd : 0x60 ≤ rb0.sp.toNat)
    (cap shStk : Nat) (hShCap : shStk ≤ cap) (neg : Bool)
    (idx : Nat) (hidx1 : 1 ≤ idx) (hlt : idx < bs.length) (hZero : 0#8 ∈ bs.drop idx)
    (hsp : rbE.sp = rb0.sp - 0x60#64)
    (hx1 : BitVec.truncate 32 rbE.x1 = BitVec.zeroExtend 32 bs[idx])
    (hx19 : rbE.x19 = f)
    (hx20 : BitVec.truncate 32 rbE.x20 = pok)
    (hx22 : rbE.x22 = lim)
    (hx23 : BitVec.truncate 32 rbE.x23 = (if neg then 0xffffffff#32 else 0#32))
    (hcsE : CalleeSavedPreserved rb0 { rbE with
      x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
      x23 := rb0.x23, x24 := rb0.x24, x29 := rb0.x29, sp := rb0.sp })
    (PSh QSh P : SepProp)
    (hShlim : AbiCallOk onExit (pl.symAddr "__shlim") ctxSh
      { stackNeed := shStk,
        pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = 0#64⌝ ∗
          ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 idx)) ∗
          ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
          ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗ PSh,
        post := fun _ _ => QSh }) :
    let res : IntscanResult :=
      if intscanDigitVal bs[idx] ≤ 15 then
        let accRes := intscanAccum 16 0 false (bs.drop idx)
        let finRes := intscanFinish accRes.1 accRes.2.1 neg lim
        { retVal := finRes.1, consumed := idx + accRes.2.2, errnoOpt := finRes.2, didResetShlim := false }
      else if pok ≠ 0#32 then
        { retVal := 0#64, consumed := idx - 1, errnoOpt := none, didResetShlim := false }
      else
        { retVal := 0#64, consumed := idx, errnoOpt := none, didResetShlim := true }
    Reaches onExit (intscanAddr pl + 0x188#64)
      (scanIntCodeCtx pl ∗ ctxErr ∗ ctxSh ∗ regsOwn rbE ∗
        StackBelow (rb0.sp - 0x60#64) cap ∗
        ptsTo (rb0.sp - 0x60#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (rb0.sp - 0x50#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
        ptsTo (rb0.sp - 0x40#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
        ptsTo (rb0.sp - 0x30#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
        ptsToUninit (rb0.sp - 0x20#64) 0x20 ∗
        ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 (idx + 1))) ∗
        ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
        ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
        ptsTo rpos dqBuf bs ∗
        tpidrOwn .discarded tp ∗
        ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ PSh ∗ P)
      fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗
        sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.x0 = res.retVal⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (cap + 0x60) ∗
          (if res.didResetShlim then QSh
           else ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 res.consumed)) ∗
                ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
                ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗ PSh) ∗
          ptsTo rpos dqBuf bs ∗
          tpidrOwn .discarded tp ∗
          ptsTo (tp - 0xa4#64) .full (leBytes32 (res.errnoOpt.getD oldErrno)) ∗ P := by
  have ⟨_, _, hv512, _, _, _, _, _⟩ := hPl
  unfold intscanAddr scanIntCodeCtx
  have hrbE : rbE = { rbE with x19 := f, x22 := lim, sp := rb0.sp - 0x60#64 } := by
    cases rbE; simp_all
  sep_apply (Entails.of_eq (congrArg regsOwn hrbE))
  have hsp16 : (rb0.sp - 0x60#64).toNat % 16 = 0 := by bv_omega
  sym_steps 5
  have hRo : RODataAtomLoaded tableAtom pl ∗ RODataAtomLoaded intscan_rodata_s4Atom pl ⊢
      scanIntRodataCtx pl := by unfold scanIntRodataCtx; sep_perm
  sep_apply hRo
  sep_apply (local_rodata_table_byte pl bs[idx])
  have hSxtw1 : BitVec.signExtend 64 (BitVec.truncate 32 rbE.x1) = BitVec.ofNat 64 bs[idx].toNat := by
    rw [hx1]; exact signExtend64_zeroExtend32_u8 bs[idx]
  have hTblAddr : pl.atomAddr tableAtomId + BitVec.ofNat 64 (bs[idx].toNat + 1) =
      Add.add (Arm64.Obj.pageOf (pl.atomAddr tableAtomId)) (Arm64.Obj.lo12Of (pl.atomAddr tableAtomId)) +
      BitVec.signExtend 64 (BitVec.truncate 32 rbE.x1) + 1#64 := by
    rw [show Add.add (Arm64.Obj.pageOf (pl.atomAddr tableAtomId)) (Arm64.Obj.lo12Of (pl.atomAddr tableAtomId)) =
        pl.atomAddr tableAtomId from AtomSep.Pure.pageOf_add_lo12Of _, hSxtw1]
    bv_omega
  rw [hTblAddr]
  sym_steps 2
  sym_branch hNotHex
  · -- `w4 > 15`: non-hex digit after `0x` -> `+01c4`
    have hGt15 : ¬ intscanDigitVal bs[idx] ≤ 15 := by
      have h1 : (15#32 : BitVec 32) < BitVec.zeroExtend 32 (BitVec.ofNat 8 (intscanDigitVal bs[idx])) :=
        of_decide_eq_true hNotHex
      have := intscanDigitVal_le_255 bs[idx]; bv_omega
    sym_steps 1
    sym_branch hMsb
    · exfalso; rw [← BitVec.msb_eq_getLsbD_last] at hMsb; simp [hshlim] at hMsb
    · sym_steps 1
      sym_branch hPok0
      · -- `pok = 0` -> `+01f0`: `rpos -= 1`, `bl __shlim(f, 0)`, return `0`
        have hP0 : pok = 0#32 := by rw [← hx20]; simpa using hPok0
        have hNotNe : ¬ pok ≠ 0#32 := fun h => h hP0
        dsimp only; simp only [hGt15, hNotNe, ↓reduceIte]
        sym_steps 4
        have hSub : rpos + BitVec.ofNat 64 (idx + 1) - 1#64 = rpos + BitVec.ofNat 64 idx := by bv_omega
        rw [hSub]
        have hShCtx := AbiCallOk.mono_ctx
          (by sep_perm : (CodeAtomLoaded intscanAtom pl ∗ scanIntRodataCtx pl ∗ ctxErr ∗ ctxSh) ⊢ ctxSh)
          hShlim
        sym_call hShCtx
        have hcs1 : CalleeSavedPreserved _ rb_ret := hcs
        sym_steps 5
        simp only [word64_pair_lo_si, word64_pair_hi_si]
        sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x50#64)
          (bs := leBytes64 rb0.x19 ++ leBytes64 rb0.x20) (len := 16) (leBytes64_pair_len_si _ _))
        sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x40#64)
          (bs := leBytes64 rb0.x21 ++ leBytes64 rb0.x22) (len := 16) (leBytes64_pair_len_si _ _))
        sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x30#64)
          (bs := leBytes64 rb0.x23 ++ leBytes64 rb0.x24) (len := 16) (leBytes64_pair_len_si _ _))
        stack_frame join (rb0.sp - 0x50#64)
        sym_bind_regs rb5a4
        exact Reaches.mono_pre (by unfold intscanAtomCtx; sep_frame)
          (Reaches.mono_post (fun _ => sepConj_mono (Entails.refl _) (sepExists_mono fun _ => by dsimp only [Option.getD]; sep_perm))
          (intscan_ret_5a4_ok onExit pl rb0 rb5a4 0#64 hsp0 rfl hsp_bd rfl
            { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl, x24_eq := rfl,
              x25_eq := hcsE.x25_eq, x26_eq := hcsE.x26_eq,
              x27_eq := hcsE.x27_eq, x28_eq := hcsE.x28_eq,
              x29_eq := rfl, sp_eq := rfl,
              d8_eq := hcs1.d8_eq.trans hcsE.d8_eq, d9_eq := hcs1.d9_eq.trans hcsE.d9_eq,
              d10_eq := hcs1.d10_eq.trans hcsE.d10_eq, d11_eq := hcs1.d11_eq.trans hcsE.d11_eq,
              d12_eq := hcs1.d12_eq.trans hcsE.d12_eq, d13_eq := hcs1.d13_eq.trans hcsE.d13_eq,
              d14_eq := hcs1.d14_eq.trans hcsE.d14_eq, d15_eq := hcs1.d15_eq.trans hcsE.d15_eq }
            cap (QSh ∗ ptsTo rpos dqBuf bs ∗ tpidrOwn .discarded tp ∗ ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ P)))
      · -- `pok ≠ 0` -> `+01d4`: `rpos -= 2`, return `0`
        have hPNz : (pok ≠ 0#32) = True := eq_true (by rw [← hx20]; simpa using hPok0)
        dsimp only; simp only [hGt15, hPNz, ↓reduceIte]
        sym_steps 7
        have hSub : rpos + BitVec.ofNat 64 (idx + 1) - 2#64 = rpos + BitVec.ofNat 64 (idx - 1) := by bv_omega
        rw [hSub]
        simp only [word64_pair_lo_si, word64_pair_hi_si]
        sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x50#64)
          (bs := leBytes64 rb0.x19 ++ leBytes64 rb0.x20) (len := 16) (leBytes64_pair_len_si _ _))
        sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x40#64)
          (bs := leBytes64 rb0.x21 ++ leBytes64 rb0.x22) (len := 16) (leBytes64_pair_len_si _ _))
        sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x30#64)
          (bs := leBytes64 rb0.x23 ++ leBytes64 rb0.x24) (len := 16) (leBytes64_pair_len_si _ _))
        stack_frame join (rb0.sp - 0x50#64)
        sym_bind_regs rb5a4
        exact Reaches.mono_pre (by unfold intscanAtomCtx; sep_frame)
          (Reaches.mono_post (fun _ => sepConj_mono (Entails.refl _) (sepExists_mono fun _ => by simp only [Bool.false_eq_true, ↓reduceIte, Option.getD]; sep_perm))
          (intscan_ret_5a4_ok onExit pl rb0 rb5a4 0#64 hsp0 rfl hsp_bd rfl
            { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl, x24_eq := rfl,
              x25_eq := hcsE.x25_eq, x26_eq := hcsE.x26_eq, x27_eq := hcsE.x27_eq, x28_eq := hcsE.x28_eq,
              x29_eq := rfl, sp_eq := rfl,
              d8_eq := hcsE.d8_eq, d9_eq := hcsE.d9_eq, d10_eq := hcsE.d10_eq, d11_eq := hcsE.d11_eq,
              d12_eq := hcsE.d12_eq, d13_eq := hcsE.d13_eq, d14_eq := hcsE.d14_eq, d15_eq := hcsE.d15_eq }
            cap ((ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 (idx - 1))) ∗
                  ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
                  ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗ PSh) ∗
                 ptsTo rpos dqBuf bs ∗ tpidrOwn .discarded tp ∗
                 ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ P)))
  · -- `w4 ≤ 15`: valid hex digit -> `+01a8..+01b0` -> `+0370` (`base = 16`)
    have hLe15 : intscanDigitVal bs[idx] ≤ 15 := by
      have h1 : ¬ ((15#32 : BitVec 32) < BitVec.zeroExtend 32 (BitVec.ofNat 8 (intscanDigitVal bs[idx]))) :=
        of_decide_eq_false hNotHex
      have := intscanDigitVal_le_255 bs[idx]; bv_omega
    dsimp only; simp only [hLe15, ↓reduceIte]
    stack_frame split (rb0.sp - 0x20#64) [16, 8, 8]
    sym_steps 3
    rw [hcsE.x25_eq, hcsE.x26_eq, hcsE.x27_eq]
    sym_bind_regs rb370
    exact Reaches.mono_pre (by unfold intscanAtomCtx; sep_frame)
      (Reaches.mono_post (fun _ => sepConj_mono (Entails.refl _) (sepExists_mono fun _ => by simp only [Bool.false_eq_true, ↓reduceIte]; sep_perm))
      (intscan_pow2_370_ok onExit pl hPl tp hErrno f rpos shend shlim lim dqBuf dqShend dqShlim
        bs 16 (by omega) hshlim hbd hNoShend oldErrno rb0 rb370 hsp0 hsp_bd cap neg idx hlt hZero rfl
        (by dsimp only [rb370]; decide)
        (by dsimp only [rb370]; have := intscanDigitVal_le_255 bs[idx]; bv_omega)
        rfl (by dsimp only [rb370]; decide) rfl hx23 rfl
        { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl, x24_eq := rfl,
          x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := hcsE.x28_eq,
          x29_eq := rfl, sp_eq := rfl,
          d8_eq := hcsE.d8_eq, d9_eq := hcsE.d9_eq, d10_eq := hcsE.d10_eq, d11_eq := hcsE.d11_eq,
          d12_eq := hcsE.d12_eq, d13_eq := hcsE.d13_eq, d14_eq := hcsE.d14_eq, d15_eq := hcsE.d15_eq }
        (PSh ∗ P)))

/-- Public entry at `+00d8`: general dispatch (non-`'0'` or `base ∉ {0, 16}`). -/
theorem intscan_dispatch_d8_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxErr ctxSh : SepProp} [SepPersistent ctxErr] [SepPersistent ctxSh]
    (hPl : ScanIntPlacement pl)
    (tp : BitVec 64)
    (hErrno : AbiCallOk onExit (pl.symAddr "___errno_location") ctxErr (errnoLocationSpec tp))
    (f rpos shend shlim lim : BitVec 64) (dqBuf dqShend dqShlim : Dfrac)
    (bs : List (BitVec 8))
    (base : Nat) (hBaseOk : base = 0 ∨ (2 ≤ base ∧ base ≤ 36))
    (hshlim : shlim.msb = false)
    (hbd : rpos.toNat + bs.length ≤ 2 ^ 64)
    (hNoShend : ∀ i < bs.length, rpos + BitVec.ofNat 64 i ≠ shend)
    (oldErrno : BitVec 32)
    (rb0 rbE : MachineRegs) (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bd : 0x60 ≤ rb0.sp.toNat)
    (cap shStk : Nat) (hShCap : shStk ≤ cap) (neg : Bool)
    (idx : Nat) (hlt : idx < bs.length) (hZero : 0#8 ∈ bs.drop idx)
    (hsp : rbE.sp = rb0.sp - 0x60#64)
    (hx0 : BitVec.truncate 32 rbE.x0 = BitVec.zeroExtend 32 bs[idx])
    (hx19 : rbE.x19 = f)
    (hx21 : BitVec.truncate 32 rbE.x21 = BitVec.ofNat 32 base)
    (hx22 : rbE.x22 = lim)
    (hx23 : BitVec.truncate 32 rbE.x23 = (if neg then 0xffffffff#32 else 0#32))
    (hcsE : CalleeSavedPreserved rb0 { rbE with
      x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
      x23 := rb0.x23, x24 := rb0.x24, x29 := rb0.x29, sp := rb0.sp })
    (PSh QSh P : SepProp)
    (hShlim : AbiCallOk onExit (pl.symAddr "__shlim") ctxSh
      { stackNeed := shStk,
        pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = 0#64⌝ ∗
          ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 idx)) ∗
          ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
          ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗ PSh,
        post := fun _ _ => QSh }) :
    let effBase := if base = 0 then 10 else base
    let res : IntscanResult :=
      if intscanDigitVal bs[idx] < effBase then
        let accRes := intscanAccum effBase 0 false (bs.drop idx)
        let finRes := intscanFinish accRes.1 accRes.2.1 neg lim
        { retVal := finRes.1, consumed := idx + accRes.2.2, errnoOpt := finRes.2, didResetShlim := false }
      else
        { retVal := 0#64, consumed := idx, errnoOpt := some 22#32, didResetShlim := true }
    Reaches onExit (intscanAddr pl + 0xd8#64)
      (scanIntCodeCtx pl ∗ ctxErr ∗ ctxSh ∗ regsOwn rbE ∗
        StackBelow (rb0.sp - 0x60#64) cap ∗
        ptsTo (rb0.sp - 0x60#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (rb0.sp - 0x50#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
        ptsTo (rb0.sp - 0x40#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
        ptsTo (rb0.sp - 0x30#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
        ptsToUninit (rb0.sp - 0x20#64) 0x20 ∗
        ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 (idx + 1))) ∗
        ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
        ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
        ptsTo rpos dqBuf bs ∗
        tpidrOwn .discarded tp ∗
        ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ PSh ∗ P)
      fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗
        sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.x0 = res.retVal⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (cap + 0x60) ∗
          (if res.didResetShlim then QSh
           else ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 res.consumed)) ∗
                ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
                ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗ PSh) ∗
          ptsTo rpos dqBuf bs ∗
          tpidrOwn .discarded tp ∗
          ptsTo (tp - 0xa4#64) .full (leBytes32 (res.errnoOpt.getD oldErrno)) ∗ P := by
  unfold intscanAddr scanIntCodeCtx
  have hrbE : rbE = { rbE with x19 := f, x22 := lim, sp := rb0.sp - 0x60#64 } := by
    cases rbE; simp_all
  sep_apply (Entails.of_eq (congrArg regsOwn hrbE))
  sym_steps 3
  have hRo : RODataAtomLoaded tableAtom pl ∗ RODataAtomLoaded intscan_rodata_s4Atom pl ⊢
      scanIntRodataCtx pl := by unfold scanIntRodataCtx; sep_perm
  sep_apply hRo
  sep_apply (local_rodata_table_byte pl bs[idx])
  have hSxtw0 : BitVec.signExtend 64 (BitVec.truncate 32 rbE.x0) = BitVec.ofNat 64 bs[idx].toNat := by
    rw [hx0]; exact signExtend64_zeroExtend32_u8 bs[idx]
  have hTblAddr : pl.atomAddr tableAtomId + BitVec.ofNat 64 (bs[idx].toNat + 1) =
      pl.atomAddr tableAtomId +
      BitVec.signExtend 64 (BitVec.truncate 32 rbE.x0) + 1#64 := by
    rw [hSxtw0]; bv_omega
  rw [hTblAddr]
  sym_steps 1
  sym_branch hBaseNz
  · -- `base ≠ 0` -> `+0218`
    have hBNz : base ≠ 0 := by
      have h1 : BitVec.truncate 32 rbE.x21 ≠ 0#32 := by simpa using hBaseNz
      rw [hx21] at h1; intro h0; apply h1; subst h0; rfl
    have ⟨hBaseLo, hBaseHi⟩ : 2 ≤ base ∧ base ≤ 36 := by rcases hBaseOk with h0 | h; exact absurd h0 hBNz; exact h
    sym_steps 1
    sym_branch hInvalid
    · -- `base ≤ digit` -> `+0258` (`EINVAL`)
      have hNotDig : ¬ intscanDigitVal bs[idx] < base := by
        have h1 : BitVec.truncate 32 rbE.x21 ≤ BitVec.zeroExtend 32 (BitVec.ofNat 8 (intscanDigitVal bs[idx])) :=
          of_decide_eq_true hInvalid
        rw [hx21] at h1; have := intscanDigitVal_le_255 bs[idx]; bv_omega
      dsimp only; simp only [hBNz, ↓reduceIte, hNotDig]
      sym_bind_regs rb258
      exact Reaches.mono_pre (by unfold intscanAtomCtx; sep_frame)
        (Reaches.mono_post (fun _ => sepConj_mono (Entails.refl _) (sepExists_mono fun _ => by sep_perm))
        (intscan_invalid_258_ok onExit pl hPl tp hErrno f rpos shend shlim dqShend dqShlim hshlim
          oldErrno rb0 rb258 hsp0 hsp_bd cap shStk hShCap idx rfl rfl
          { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl, x24_eq := rfl,
            x25_eq := hcsE.x25_eq, x26_eq := hcsE.x26_eq, x27_eq := hcsE.x27_eq, x28_eq := hcsE.x28_eq,
            x29_eq := rfl, sp_eq := rfl,
            d8_eq := hcsE.d8_eq, d9_eq := hcsE.d9_eq, d10_eq := hcsE.d10_eq, d11_eq := hcsE.d11_eq,
            d12_eq := hcsE.d12_eq, d13_eq := hcsE.d13_eq, d14_eq := hcsE.d14_eq, d15_eq := hcsE.d15_eq }
          PSh QSh (ptsTo rpos dqBuf bs ∗ P) hShlim))
    · -- `digit < base` -> `+0220` (`stp x25, x26`) -> `+0224`
      have hDig : intscanDigitVal bs[idx] < base := by
        have h1 : ¬ (BitVec.truncate 32 rbE.x21 ≤ BitVec.zeroExtend 32 (BitVec.ofNat 8 (intscanDigitVal bs[idx]))) :=
          of_decide_eq_false hInvalid
        rw [hx21] at h1; have := intscanDigitVal_le_255 bs[idx]; bv_omega
      dsimp only; simp only [hBNz, ↓reduceIte, hDig]
      stack_frame split (rb0.sp - 0x20#64) [16, 16]
      sym_steps 1
      rw [hcsE.x25_eq, hcsE.x26_eq]
      sym_bind_regs rb224
      exact Reaches.mono_pre (by unfold scanIntCodeCtx scanIntRodataCtx; sep_frame)
        (Reaches.mono_post (fun _ => sepConj_mono (Entails.refl _) (sepExists_mono fun _ => by simp only [Bool.false_eq_true, ↓reduceIte]; sep_perm))
        (intscan_enter_base_224_ok onExit pl hPl tp hErrno f rpos shend shlim lim dqBuf dqShend dqShlim
          bs base hBaseLo hBaseHi hshlim hbd hNoShend oldErrno rb0 rb224 hsp0 hsp_bd cap neg idx hlt hZero
          rfl hx0 rfl hx21 rfl hx23
          { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl, x24_eq := rfl,
            x25_eq := rfl, x26_eq := rfl, x27_eq := hcsE.x27_eq, x28_eq := hcsE.x28_eq,
            x29_eq := rfl, sp_eq := rfl,
            d8_eq := hcsE.d8_eq, d9_eq := hcsE.d9_eq, d10_eq := hcsE.d10_eq, d11_eq := hcsE.d11_eq,
            d12_eq := hcsE.d12_eq, d13_eq := hcsE.d13_eq, d14_eq := hcsE.d14_eq, d15_eq := hcsE.d15_eq }
          (PSh ∗ P)))
  · -- `base = 0` -> `+00ec` (effBase = 10)
    have hB0 : base = 0 := by
      have h1 : BitVec.truncate 32 rbE.x21 = 0#32 := by simpa using hBaseNz
      rw [hx21] at h1; rcases hBaseOk with h0 | ⟨hlo, hhi⟩; exact h0; bv_omega
    subst hB0
    sym_steps 1
    sym_branch hGt9
    · -- `digit > 9` -> `+0258` (`EINVAL`)
      have hNotDig : ¬ intscanDigitVal bs[idx] < 10 := by
        have h1 : (9#32 : BitVec 32) < BitVec.zeroExtend 32 (BitVec.ofNat 8 (intscanDigitVal bs[idx])) :=
          of_decide_eq_true hGt9
        have := intscanDigitVal_le_255 bs[idx]; bv_omega
      dsimp only; simp only [↓reduceIte, hNotDig]
      sym_bind_regs rb258
      exact Reaches.mono_pre (by unfold intscanAtomCtx; sep_frame)
        (Reaches.mono_post (fun _ => sepConj_mono (Entails.refl _) (sepExists_mono fun _ => by sep_perm))
        (intscan_invalid_258_ok onExit pl hPl tp hErrno f rpos shend shlim dqShend dqShlim hshlim
          oldErrno rb0 rb258 hsp0 hsp_bd cap shStk hShCap idx rfl rfl
          { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl, x24_eq := rfl,
            x25_eq := hcsE.x25_eq, x26_eq := hcsE.x26_eq, x27_eq := hcsE.x27_eq, x28_eq := hcsE.x28_eq,
            x29_eq := rfl, sp_eq := rfl,
            d8_eq := hcsE.d8_eq, d9_eq := hcsE.d9_eq, d10_eq := hcsE.d10_eq, d11_eq := hcsE.d11_eq,
            d12_eq := hcsE.d12_eq, d13_eq := hcsE.d13_eq, d14_eq := hcsE.d14_eq, d15_eq := hcsE.d15_eq }
          PSh QSh (ptsTo rpos dqBuf bs ∗ P) hShlim))
    · -- `digit ≤ 9` -> `+00f4..+0100` -> `+02ac`
      have hDig : intscanDigitVal bs[idx] < 10 := by
        have h1 : ¬ ((9#32 : BitVec 32) < BitVec.zeroExtend 32 (BitVec.ofNat 8 (intscanDigitVal bs[idx]))) :=
          of_decide_eq_false hGt9
        have := intscanDigitVal_le_255 bs[idx]; bv_omega
      dsimp only; simp only [↓reduceIte, hDig]
      sym_steps 4
      sym_bind_regs rb2ac
      exact Reaches.mono_pre (by unfold intscanAtomCtx; sep_frame)
        (Reaches.mono_post (fun _ => sepConj_mono (Entails.refl _) (sepExists_mono fun _ => by simp only [Bool.false_eq_true, ↓reduceIte]; sep_perm))
        (intscan_base10_32_ok onExit pl hPl tp hErrno f rpos shend shlim lim dqBuf dqShend dqShlim
          bs hshlim hbd hNoShend oldErrno rb0 hsp0 hsp_bd cap neg (PSh ∗ P)
          (bs.length - idx) idx 0 (by omega) (by omega) rb2ac hlt hZero rfl hx0 rfl rfl
          (by dsimp only [rb2ac]; decide) rfl hx23
          { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl, x24_eq := rfl,
            x25_eq := hcsE.x25_eq, x26_eq := hcsE.x26_eq, x27_eq := hcsE.x27_eq, x28_eq := hcsE.x28_eq,
            x29_eq := rfl, sp_eq := rfl,
            d8_eq := hcsE.d8_eq, d9_eq := hcsE.d9_eq, d10_eq := hcsE.d10_eq, d11_eq := hcsE.d11_eq,
            d12_eq := hcsE.d12_eq, d13_eq := hcsE.d13_eq, d14_eq := hcsE.d14_eq, d15_eq := hcsE.d15_eq }))

end

/-! ## 8. Entry, Whitespace/Sign/Prefix Parsing, and Top-Level `ScanIntIface` -/

private theorem sign_tst_iff_si (b : BitVec 8) :
    ((BitVec.zeroExtend 32 b - 0x2b#32) &&& 0xfffffffd#32 = 0#32) ↔
      (b = 0x2b#8 ∨ b = 0x2d#8) := by
  revert b; decide

private theorem base_0_or_16_iff_si (base : BitVec 32)
    (hOk : base.toNat = 0 ∨ (2 ≤ base.toNat ∧ base.toNat ≤ 36)) :
    (base &&& 0xffffffef#32 = 0#32) ↔ (base.toNat = 0 ∨ base.toNat = 16) := by
  have h : ∀ n : Fin 37, ((BitVec.ofNat 32 n.val &&& 0xffffffef#32) = 0#32) ↔ (n.val = 0 ∨ n.val = 16) := by
    decide
  have hlt : base.toNat < 37 := by omega
  have hEq : BitVec.ofNat 32 base.toNat = base := by apply BitVec.eq_of_toNat_eq; bv_omega
  simpa [hEq] using h ⟨base.toNat, hlt⟩

private theorem truncate32_and_base_mask (x : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 x &&& 18446744004990074863#64) = x &&& 0xffffffef#32 := by
  have h : ∀ j : Fin 32, (18446744004990074863#64 : BitVec 64).getLsbD j.val = (0xffffffef#32 : BitVec 32).getLsbD j.val := by
    decide
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, hi, show i < 64 by omega, decide_true, Bool.true_and, BitVec.getLsbD_and]
  rw [h ⟨i, hi⟩]

private theorem or_0x20_eq_0x78_iff_si (b : BitVec 8) :
    (BitVec.zeroExtend 32 b ||| 0x20#32 = 0x78#32) ↔ (b ||| 0x20#8) = 0x78#8 := by
  revert b; decide

private theorem or_0x20_64_iff_si (b : BitVec 8) :
    (BitVec.truncate 32 (BitVec.zeroExtend 64 b ||| 137438953504#64) == BitVec.truncate 32 120#64) =
      ((b ||| 0x20#8) == 0x78#8) := by
  revert b; decide

private theorem space_not_zero_si (b : BitVec 8) (h : isAsciiSpaceByte b = true) : b ≠ 0#8 := by
  intro h0; rw [h0, isAsciiSpaceByte_zero] at h; cases h

private theorem countSpaces_cons_true_si (b : BitVec 8) (rest : List (BitVec 8))
    (h : isAsciiSpaceByte b = true) :
    countSpaces (b :: rest) = countSpaces rest + 1 := by
  simp only [countSpaces, h, ↓reduceIte]

private theorem countSpaces_cons_false_si (b : BitVec 8) (rest : List (BitVec 8))
    (h : isAsciiSpaceByte b = false) :
    countSpaces (b :: rest) = 0 := by
  simp only [countSpaces, h, Bool.false_eq_true, ↓reduceIte]

private theorem intscan_ccmp_invalid_base_si (base : BitVec 32) :
    (if decide (base ≤ 36#32) then decide (base = 1#32) else true) =
      decide (base.toNat > 36 ∨ base.toNat = 1) := by
  by_cases hle : base ≤ 36#32
  · have h1 : base.toNat ≤ 36 := by bv_omega
    by_cases h1eq : base = 1#32
    · subst h1eq; decide
    · have h1ne : base.toNat ≠ 1 := by intro h; apply h1eq; apply BitVec.eq_of_toNat_eq; bv_omega
      simp only [decide_eq_true hle, ↓reduceIte, decide_eq_false h1eq]
      exact (decide_eq_false (by omega)).symm
  · have hgt : base.toNat > 36 := by bv_omega
    simp only [decide_eq_false hle, Bool.false_eq_true, ↓reduceIte]
    exact (decide_eq_true (Or.inl hgt)).symm

private theorem isSpace_ccmp_ls_si (b : BitVec 8) :
    (if decide (BitVec.zeroExtend 32 b ≠ 0x20#32) then
       decide (BitVec.zeroExtend 32 b - 0x09#32 ≤ 0x04#32)
     else true) = isAsciiSpaceByte b := by
  revert b; decide

private theorem intscan_after_sign_c8_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxErr ctxSh : SepProp} [SepPersistent ctxErr] [SepPersistent ctxSh]
    (hPl : ScanIntPlacement pl)
    (tp : BitVec 64)
    (hErrno : AbiCallOk onExit (pl.symAddr "___errno_location") ctxErr (errnoLocationSpec tp))
    (f rpos shend shlim lim : BitVec 64) (dqBuf dqShend dqShlim : Dfrac)
    (bs : List (BitVec 8))
    (base pok : BitVec 32)
    (hBaseOk : base.toNat = 0 ∨ (2 ≤ base.toNat ∧ base.toNat ≤ 36))
    (hshlim : shlim.msb = false)
    (hbd : rpos.toNat + bs.length ≤ 2 ^ 64)
    (hNoShend : ∀ i < bs.length, rpos + BitVec.ofNat 64 i ≠ shend)
    (oldErrno : BitVec 32)
    (rb0 rbC : MachineRegs) (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bd : 0x60 ≤ rb0.sp.toNat)
    (cap shStk : Nat) (hShCap : shStk ≤ cap) (neg : Bool)
    (cIdx : Nat) (hlt : cIdx < bs.length) (hZero : 0#8 ∈ bs.drop cIdx)
    (hsp : rbC.sp = rb0.sp - 0x60#64)
    (hx0 : BitVec.truncate 32 rbC.x0 = BitVec.zeroExtend 32 bs[cIdx])
    (hx19 : rbC.x19 = f)
    (hx20 : BitVec.truncate 32 rbC.x20 = pok)
    (hx21 : BitVec.truncate 32 rbC.x21 = base)
    (hx22 : rbC.x22 = lim)
    (hx23 : BitVec.truncate 32 rbC.x23 = (if neg then 0xffffffff#32 else 0#32))
    (hcsC : CalleeSavedPreserved rb0 { rbC with
      x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
      x23 := rb0.x23, x24 := rb0.x24, x29 := rb0.x29, sp := rb0.sp })
    (PSh QSh P : SepProp)
    (hShlim : ∀ idx, AbiCallOk onExit (pl.symAddr "__shlim") ctxSh
      { stackNeed := shStk,
        pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = 0#64⌝ ∗
          ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 idx)) ∗
          ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
          ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗ PSh,
        post := fun _ _ => QSh }) :
    let res : IntscanResult :=
      match bs.drop cIdx with
      | [] => { retVal := 0#64, consumed := cIdx, errnoOpt := some 22#32, didResetShlim := true }
      | c0 :: rest1 =>
        if c0 = 0x30#8 ∧ (base.toNat = 0 ∨ base.toNat = 16) then
          match rest1 with
          | [] =>
            let effBase := if base.toNat = 0 then 8 else 16
            let (v, o, cnt) := intscanAccum effBase 0 false []
            let (rv, eo) := intscanFinish v o neg lim
            { retVal := rv, consumed := cIdx + 1 + cnt, errnoOpt := eo, didResetShlim := false }
          | c1 :: rest2 =>
            if (c1 ||| 0x20#8) = 0x78#8 then
              match rest2 with
              | [] =>
                if pok ≠ 0#32 then
                  { retVal := 0#64, consumed := cIdx + 1, errnoOpt := none, didResetShlim := false }
                else
                  { retVal := 0#64, consumed := cIdx + 2, errnoOpt := none, didResetShlim := true }
              | c2 :: rest3 =>
                if intscanDigitVal c2 ≤ 15 then
                  let (v, o, cnt) := intscanAccum 16 0 false (c2 :: rest3)
                  let (rv, eo) := intscanFinish v o neg lim
                  { retVal := rv, consumed := cIdx + 2 + cnt, errnoOpt := eo, didResetShlim := false }
                else if pok ≠ 0#32 then
                  { retVal := 0#64, consumed := cIdx + 1, errnoOpt := none, didResetShlim := false }
                else
                  { retVal := 0#64, consumed := cIdx + 2, errnoOpt := none, didResetShlim := true }
            else
              let effBase := if base.toNat = 0 then 8 else 16
              let (v, o, cnt) := intscanAccum effBase 0 false (c1 :: rest2)
              let (rv, eo) := intscanFinish v o neg lim
              { retVal := rv, consumed := cIdx + 1 + cnt, errnoOpt := eo, didResetShlim := false }
        else
          let effBase := if base.toNat = 0 then 10 else base.toNat
          if intscanDigitVal c0 < effBase then
            let (v, o, cnt) := intscanAccum effBase 0 false (c0 :: rest1)
            let (rv, eo) := intscanFinish v o neg lim
            { retVal := rv, consumed := cIdx + cnt, errnoOpt := eo, didResetShlim := false }
          else
            { retVal := 0#64, consumed := cIdx, errnoOpt := some 22#32, didResetShlim := true }
    Reaches onExit (intscanAddr pl + 0xc8#64)
      (scanIntCodeCtx pl ∗ ctxErr ∗ ctxSh ∗ regsOwn rbC ∗
        StackBelow (rb0.sp - 0x60#64) cap ∗
        ptsTo (rb0.sp - 0x60#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (rb0.sp - 0x50#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
        ptsTo (rb0.sp - 0x40#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
        ptsTo (rb0.sp - 0x30#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
        ptsToUninit (rb0.sp - 0x20#64) 0x20 ∗
        ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 (cIdx + 1))) ∗
        ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
        ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
        ptsTo rpos dqBuf bs ∗
        tpidrOwn .discarded tp ∗
        ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ PSh ∗ P)
      fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗
        sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.x0 = res.retVal⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (cap + 0x60) ∗
          (if res.didResetShlim then QSh
           else ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 res.consumed)) ∗
                ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
                ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗ PSh) ∗
          ptsTo rpos dqBuf bs ∗
          tpidrOwn .discarded tp ∗
          ptsTo (tp - 0xa4#64) .full (leBytes32 (res.errnoOpt.getD oldErrno)) ∗ P := by
  dsimp only
  rw [List.drop_eq_getElem_cons hlt]
  unfold intscanAddr scanIntCodeCtx
  have hrbC : rbC = { rbC with x19 := f, x22 := lim, sp := rb0.sp - 0x60#64 } := by
    cases rbC; simp_all
  sep_apply (Entails.of_eq (congrArg regsOwn hrbC))
  sym_steps 2
  sym_steps 1
  by_cases hPrefix : bs[cIdx] = 0x30#8 ∧ (base.toNat = 0 ∨ base.toNat = 16)
  · have ⟨hc0, hb016⟩ := hPrefix
    have hEq30 : (BitVec.truncate 32 rbC.x0 == BitVec.truncate 32 48#64) = true := by
      rw [hx0, hc0]; decide
    rw [hEq30]; simp only [↓reduceIte]
    sym_branch hB16
    · have hZero1 : 0#8 ∈ bs.drop (cIdx + 1) :=
        mem_zero_drop_succ bs cIdx hlt (by rw [hc0]; decide) hZero
      have hlt1 : cIdx + 1 < bs.length := mem_zero_drop_lt bs (cIdx + 1) hZero1
      sym_steps 3
      sym_branch hEqShend1
      · exfalso
        have hEq : rpos + BitVec.ofNat 64 (cIdx + 1) = shend := by
          have h1 := beq_iff_eq.mp hEqShend1
          simpa [AtomSep.Pure.word64OfBytesLE_leBytes64] using h1
        exact hNoShend (cIdx + 1) hlt1 hEq
      · sep_apply (ptsTo_focus_byte_at rpos dqBuf bs (cIdx + 1) hlt1 hbd)
        sym_open_inv as ⟨Rbuf1, hBufBack1⟩
        sym_steps 5
        sep_apply hBufBack1
        sym_branch hIsX
        · have hc1X : (bs[cIdx + 1] ||| 0x20#8) = 0x78#8 := by
            rw [or_0x20_64_iff_si] at hIsX
            exact beq_iff_eq.mp hIsX
          have hZero2 : 0#8 ∈ bs.drop (cIdx + 2) :=
            mem_zero_drop_succ bs (cIdx + 1) hlt1 (by intro h0; rw [h0] at hc1X; revert hc1X; decide) hZero1
          have hlt2 : cIdx + 2 < bs.length := mem_zero_drop_lt bs (cIdx + 2) hZero2
          sym_steps 3
          sym_branch hEqShend2
          · exfalso
            have hEq : rpos + BitVec.ofNat 64 (cIdx + 2) = shend := by
              have h1 := beq_iff_eq.mp hEqShend2
              simpa [AtomSep.Pure.word64OfBytesLE_leBytes64] using h1
            exact hNoShend (cIdx + 2) hlt2 hEq
          · sep_apply (ptsTo_focus_byte_at rpos dqBuf bs (cIdx + 2) hlt2 hbd)
            sym_open_inv as ⟨Rbuf2, hBufBack2⟩
            sym_steps 3
            sep_apply hBufBack2
            simp only [hPrefix, ↓reduceIte, List.drop_eq_getElem_cons hlt1, hc1X, List.drop_eq_getElem_cons hlt2]
            have hSubIdx : cIdx + 2 - 1 = cIdx + 1 := by omega
            sym_bind_regs rb188
            exact Reaches.mono_pre (by unfold scanIntCodeCtx; sep_frame)
              (Reaches.mono_post (fun _ => sepConj_mono (Entails.refl _) (sepExists_mono fun _ => by
                rw [List.drop_eq_getElem_cons hlt2, hSubIdx]; sep_perm))
              (intscan_enter_hex_188_ok onExit pl hPl tp hErrno f rpos shend shlim lim dqBuf dqShend dqShlim
                bs pok hshlim hbd hNoShend oldErrno rb0 rb188 hsp0 hsp_bd cap shStk hShCap neg
                (cIdx + 2) (by omega) hlt2 hZero2 rfl
                (by dsimp only [rb188]; bv_omega)
                rfl hx20 rfl hx23
                { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl, x24_eq := rfl,
                  x25_eq := hcsC.x25_eq, x26_eq := hcsC.x26_eq, x27_eq := hcsC.x27_eq, x28_eq := hcsC.x28_eq,
                  x29_eq := rfl, sp_eq := rfl,
                  d8_eq := hcsC.d8_eq, d9_eq := hcsC.d9_eq, d10_eq := hcsC.d10_eq, d11_eq := hcsC.d11_eq,
                  d12_eq := hcsC.d12_eq, d13_eq := hcsC.d13_eq, d14_eq := hcsC.d14_eq, d15_eq := hcsC.d15_eq }
                PSh QSh P (hShlim (cIdx + 2))))
        · have hc1NotX : (bs[cIdx + 1] ||| 0x20#8) ≠ 0x78#8 := by
            rw [or_0x20_64_iff_si] at hIsX
            exact ne_of_beq_false hIsX
          stack_frame split (rb0.sp - 0x20#64) [16, 16]
          sym_steps 1
          rw [hcsC.x25_eq, hcsC.x26_eq]
          sym_branch hBaseNz
          · have hB16Eq : base.toNat = 16 := by
              rcases hb016 with h0 | h16
              · exfalso
                have h1 : BitVec.truncate 32 rbC.x21 ≠ 0#32 := by simpa using hBaseNz
                rw [hx21] at h1; apply h1; apply BitVec.eq_of_toNat_eq; simpa using h0
              · exact h16
            simp only [hPrefix, ↓reduceIte, true_and, or_true, Bool.false_eq_true,
              List.drop_eq_getElem_cons hlt1, hc1NotX, hB16Eq, show ¬ (16 = 0) by omega]
            sym_bind_regs rb224
            exact Reaches.mono_pre (by unfold scanIntCodeCtx; sep_frame)
              (Reaches.mono_post (fun _ => sepConj_mono (Entails.refl _) (sepExists_mono fun _ => by
                rw [List.drop_eq_getElem_cons hlt1]; sep_perm))
              (intscan_enter_base_224_ok onExit pl hPl tp hErrno f rpos shend shlim lim dqBuf dqShend dqShlim
                bs 16 (by omega) (by omega) hshlim hbd hNoShend oldErrno rb0 rb224 hsp0 hsp_bd cap neg
                (cIdx + 1) hlt1 hZero1 rfl (by dsimp only [rb224]; bv_omega) rfl
                (by dsimp only [rb224]; rw [hx21]; apply BitVec.eq_of_toNat_eq; simpa using hB16Eq)
                rfl hx23
                { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl, x24_eq := rfl,
                  x25_eq := rfl, x26_eq := rfl, x27_eq := hcsC.x27_eq, x28_eq := hcsC.x28_eq,
                  x29_eq := rfl, sp_eq := rfl,
                  d8_eq := hcsC.d8_eq, d9_eq := hcsC.d9_eq, d10_eq := hcsC.d10_eq, d11_eq := hcsC.d11_eq,
                  d12_eq := hcsC.d12_eq, d13_eq := hcsC.d13_eq, d14_eq := hcsC.d14_eq, d15_eq := hcsC.d15_eq }
                (PSh ∗ P)))
          · have hB0Eq : base.toNat = 0 := by
              have h1 : BitVec.truncate 32 rbC.x21 = 0#32 := by simpa using hBaseNz
              rw [hx21] at h1; simpa using congrArg BitVec.toNat h1
            simp only [hPrefix, ↓reduceIte, true_and, true_or, Bool.false_eq_true,
              List.drop_eq_getElem_cons hlt1, hc1NotX, hB0Eq]
            sym_bind_regs rb140
            exact Reaches.mono_pre (by unfold scanIntCodeCtx; sep_frame)
              (Reaches.mono_post (fun _ => sepConj_mono (Entails.refl _) (sepExists_mono fun _ => by
                rw [List.drop_eq_getElem_cons hlt1]; sep_perm))
              (intscan_enter_oct_140_ok onExit pl hPl tp hErrno f rpos shend shlim lim dqBuf dqShend dqShlim
                bs hshlim hbd hNoShend oldErrno rb0 rb140 hsp0 hsp_bd cap neg
                (cIdx + 1) hlt1 hZero1 rfl (by dsimp only [rb140]; bv_omega) rfl rfl hx23
                { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl, x24_eq := rfl,
                  x25_eq := rfl, x26_eq := rfl, x27_eq := hcsC.x27_eq, x28_eq := hcsC.x28_eq,
                  x29_eq := rfl, sp_eq := rfl,
                  d8_eq := hcsC.d8_eq, d9_eq := hcsC.d9_eq, d10_eq := hcsC.d10_eq, d11_eq := hcsC.d11_eq,
                  d12_eq := hcsC.d12_eq, d13_eq := hcsC.d13_eq, d14_eq := hcsC.d14_eq, d15_eq := hcsC.d15_eq }
                (PSh ∗ P)))
    · exfalso
      have hAnd := (base_0_or_16_iff_si base hBaseOk).mpr hb016
      rw [truncate32_and_base_mask, hx21] at hB16
      have h1 : (base &&& 0xffffffef#32) ≠ 0#32 := by simpa using hB16
      exact h1 hAnd
  · rw [truncate32_and_base_mask]
    have hRunD8 :
        (if (BitVec.truncate 32 rbC.x0 == BitVec.truncate 32 48#64) = true then
           subPState (BitVec.truncate 32 rbC.x21 &&& 0xffffffef#32) (BitVec.truncate 32 0#64)
         else PState.ofBits4 0#4).z = false := by
      by_cases hc0 : bs[cIdx] = 0x30#8
      · have hEq30 : (BitVec.truncate 32 rbC.x0 == BitVec.truncate 32 48#64) = true := by
          rw [hx0, hc0]; decide
        rw [hEq30]; simp only [↓reduceIte]
        have hNotB : ¬ (base.toNat = 0 ∨ base.toNat = 16) := fun hb => hPrefix ⟨hc0, hb⟩
        have hNe := mt (base_0_or_16_iff_si base hBaseOk).mp hNotB
        rw [hx21]
        change ConditionHolds .EQ (subPState (base &&& 0xffffffef#32) (BitVec.truncate 32 0#64)) = false
        rw [conditionHolds_EQ_subPState]
        exact beq_false_of_ne hNe
      · have hNe30 : (BitVec.truncate 32 rbC.x0 == BitVec.truncate 32 48#64) = false := by
          rw [hx0]; exact beq_false_of_ne (fun h => hc0 (by bv_omega))
        rw [hNe30]; rfl
    sym_branch hNever
    · exfalso
      have hT : (if (BitVec.truncate 32 rbC.x0 == BitVec.truncate 32 48#64) = true then
          subPState (BitVec.truncate 32 rbC.x21 &&& 0xffffffef#32) (BitVec.truncate 32 0#64)
        else PState.ofBits4 0#4).z = true := hNever
      rw [hRunD8] at hT; cases hT
    · simp only [hPrefix, ↓reduceIte]
      sym_bind_regs rbd8
      exact Reaches.mono_pre (by unfold scanIntCodeCtx; sep_frame)
        (Reaches.mono_post (fun _ => sepConj_mono (Entails.refl _) (sepExists_mono fun _ => by
          rw [List.drop_eq_getElem_cons hlt]; sep_perm))
        (intscan_dispatch_d8_ok onExit pl hPl tp hErrno f rpos shend shlim lim dqBuf dqShend dqShlim
          bs base.toNat hBaseOk hshlim hbd hNoShend oldErrno rb0 rbd8 hsp0 hsp_bd cap shStk hShCap neg
          cIdx hlt hZero rfl hx0 rfl (by dsimp only [rbd8]; rw [hx21]; apply BitVec.eq_of_toNat_eq; bv_omega)
          rfl hx23
          { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl, x24_eq := rfl,
            x25_eq := hcsC.x25_eq, x26_eq := hcsC.x26_eq, x27_eq := hcsC.x27_eq, x28_eq := hcsC.x28_eq,
            x29_eq := rfl, sp_eq := rfl,
            d8_eq := hcsC.d8_eq, d9_eq := hcsC.d9_eq, d10_eq := hcsC.d10_eq, d11_eq := hcsC.d11_eq,
            d12_eq := hcsC.d12_eq, d13_eq := hcsC.d13_eq, d14_eq := hcsC.d14_eq, d15_eq := hcsC.d15_eq }
          PSh QSh P (hShlim cIdx)))

private theorem intscan_sign_94_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxErr ctxSh : SepProp} [SepPersistent ctxErr] [SepPersistent ctxSh]
    (hPl : ScanIntPlacement pl)
    (tp : BitVec 64)
    (hErrno : AbiCallOk onExit (pl.symAddr "___errno_location") ctxErr (errnoLocationSpec tp))
    (f rpos shend shlim lim : BitVec 64) (dqBuf dqShend dqShlim : Dfrac)
    (bs : List (BitVec 8))
    (base pok : BitVec 32)
    (hBaseOk : base.toNat = 0 ∨ (2 ≤ base.toNat ∧ base.toNat ≤ 36))
    (hshlim : shlim.msb = false)
    (hbd : rpos.toNat + bs.length ≤ 2 ^ 64)
    (hNoShend : ∀ i < bs.length, rpos + BitVec.ofNat 64 i ≠ shend)
    (oldErrno : BitVec 32)
    (rb0 rbS : MachineRegs) (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bd : 0x60 ≤ rb0.sp.toNat)
    (cap shStk : Nat) (hShCap : shStk ≤ cap)
    (spIdx : Nat) (hlt : spIdx < bs.length) (hZero : 0#8 ∈ bs.drop spIdx)
    (hsp : rbS.sp = rb0.sp - 0x60#64)
    (hx0 : BitVec.truncate 32 rbS.x0 = BitVec.zeroExtend 32 bs[spIdx])
    (hx19 : rbS.x19 = f)
    (hx20 : BitVec.truncate 32 rbS.x20 = pok)
    (hx21 : BitVec.truncate 32 rbS.x21 = base)
    (hx22 : rbS.x22 = lim)
    (hcsS : CalleeSavedPreserved rb0 { rbS with
      x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
      x23 := rb0.x23, x24 := rb0.x24, x29 := rb0.x29, sp := rb0.sp })
    (PSh QSh P : SepProp)
    (hShlim : ∀ idx, AbiCallOk onExit (pl.symAddr "__shlim") ctxSh
      { stackNeed := shStk,
        pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = 0#64⌝ ∗
          ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 idx)) ∗
          ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
          ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗ PSh,
        post := fun _ _ => QSh }) :
    let (neg, cIdx, afterSign) :=
      if bs[spIdx] = 0x2b#8 ∨ bs[spIdx] = 0x2d#8 then (bs[spIdx] == 0x2d#8, spIdx + 1, bs.drop (spIdx + 1))
      else (false, spIdx, bs[spIdx] :: bs.drop (spIdx + 1))
    let res : IntscanResult :=
      match afterSign with
      | [] => { retVal := 0#64, consumed := cIdx, errnoOpt := some 22#32, didResetShlim := true }
      | c0 :: rest1 =>
        if c0 = 0x30#8 ∧ (base.toNat = 0 ∨ base.toNat = 16) then
          match rest1 with
          | [] =>
            let effBase := if base.toNat = 0 then 8 else 16
            let (v, o, cnt) := intscanAccum effBase 0 false []
            let (rv, eo) := intscanFinish v o neg lim
            { retVal := rv, consumed := cIdx + 1 + cnt, errnoOpt := eo, didResetShlim := false }
          | c1 :: rest2 =>
            if (c1 ||| 0x20#8) = 0x78#8 then
              match rest2 with
              | [] =>
                if pok ≠ 0#32 then
                  { retVal := 0#64, consumed := cIdx + 1, errnoOpt := none, didResetShlim := false }
                else
                  { retVal := 0#64, consumed := cIdx + 2, errnoOpt := none, didResetShlim := true }
              | c2 :: rest3 =>
                if intscanDigitVal c2 ≤ 15 then
                  let (v, o, cnt) := intscanAccum 16 0 false (c2 :: rest3)
                  let (rv, eo) := intscanFinish v o neg lim
                  { retVal := rv, consumed := cIdx + 2 + cnt, errnoOpt := eo, didResetShlim := false }
                else if pok ≠ 0#32 then
                  { retVal := 0#64, consumed := cIdx + 1, errnoOpt := none, didResetShlim := false }
                else
                  { retVal := 0#64, consumed := cIdx + 2, errnoOpt := none, didResetShlim := true }
            else
              let effBase := if base.toNat = 0 then 8 else 16
              let (v, o, cnt) := intscanAccum effBase 0 false (c1 :: rest2)
              let (rv, eo) := intscanFinish v o neg lim
              { retVal := rv, consumed := cIdx + 1 + cnt, errnoOpt := eo, didResetShlim := false }
        else
          let effBase := if base.toNat = 0 then 10 else base.toNat
          if intscanDigitVal c0 < effBase then
            let (v, o, cnt) := intscanAccum effBase 0 false (c0 :: rest1)
            let (rv, eo) := intscanFinish v o neg lim
            { retVal := rv, consumed := cIdx + cnt, errnoOpt := eo, didResetShlim := false }
          else
            { retVal := 0#64, consumed := cIdx, errnoOpt := some 22#32, didResetShlim := true }
    Reaches onExit (intscanAddr pl + 0x94#64)
      (scanIntCodeCtx pl ∗ ctxErr ∗ ctxSh ∗ regsOwn rbS ∗
        StackBelow (rb0.sp - 0x60#64) cap ∗
        ptsTo (rb0.sp - 0x60#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (rb0.sp - 0x50#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
        ptsTo (rb0.sp - 0x40#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
        ptsTo (rb0.sp - 0x30#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
        ptsToUninit (rb0.sp - 0x20#64) 0x20 ∗
        ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 (spIdx + 1))) ∗
        ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
        ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
        ptsTo rpos dqBuf bs ∗
        tpidrOwn .discarded tp ∗
        ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ PSh ∗ P)
      fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗
        sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.x0 = res.retVal⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (cap + 0x60) ∗
          (if res.didResetShlim then QSh
           else ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 res.consumed)) ∗
                ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
                ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗ PSh) ∗
          ptsTo rpos dqBuf bs ∗
          tpidrOwn .discarded tp ∗
          ptsTo (tp - 0xa4#64) .full (leBytes32 (res.errnoOpt.getD oldErrno)) ∗ P := by
  unfold intscanAddr scanIntCodeCtx
  have hrbS : rbS = { rbS with x19 := f, x22 := lim, sp := rb0.sp - 0x60#64 } := by
    cases rbS; simp_all
  sep_apply (Entails.of_eq (congrArg regsOwn hrbS))
  sym_steps 3
  sym_branch hNotSign
  · have hNS : ¬ (bs[spIdx] = 0x2b#8 ∨ bs[spIdx] = 0x2d#8) := by
      have h1 : ((BitVec.truncate 32 rbS.x0 - 0x2b#32) &&& 0xfffffffd#32) ≠ 0#32 := by
        simpa using hNotSign
      rw [hx0] at h1; exact mt (sign_tst_iff_si bs[spIdx]).mpr h1
    dsimp only; simp only [hNS, ↓reduceIte]
    sym_bind_regs rbc8
    exact Reaches.mono_pre (by unfold scanIntCodeCtx; sep_frame)
      (Reaches.mono_post (fun _ => sepConj_mono (Entails.refl _) (sepExists_mono fun _ => by
        rw [List.drop_eq_getElem_cons hlt]; sep_perm))
      (intscan_after_sign_c8_ok onExit pl hPl tp hErrno f rpos shend shlim lim dqBuf dqShend dqShlim
        bs base pok hBaseOk hshlim hbd hNoShend oldErrno rb0 rbc8 hsp0 hsp_bd cap shStk hShCap
        false spIdx hlt hZero rfl hx0 rfl hx20 hx21 rfl (by dsimp only [rbc8]; decide)
        { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl, x24_eq := rfl,
          x25_eq := hcsS.x25_eq, x26_eq := hcsS.x26_eq, x27_eq := hcsS.x27_eq, x28_eq := hcsS.x28_eq,
          x29_eq := rfl, sp_eq := rfl,
          d8_eq := hcsS.d8_eq, d9_eq := hcsS.d9_eq, d10_eq := hcsS.d10_eq, d11_eq := hcsS.d11_eq,
          d12_eq := hcsS.d12_eq, d13_eq := hcsS.d13_eq, d14_eq := hcsS.d14_eq, d15_eq := hcsS.d15_eq }
        PSh QSh P hShlim))
  · have hIsSign : bs[spIdx] = 0x2b#8 ∨ bs[spIdx] = 0x2d#8 := by
      have h1 : ((BitVec.truncate 32 rbS.x0 - 0x2b#32) &&& 0xfffffffd#32) = 0#32 := by
        simpa using hNotSign
      rw [hx0] at h1; exact (sign_tst_iff_si bs[spIdx]).mp h1
    have hZero1 : 0#8 ∈ bs.drop (spIdx + 1) :=
      mem_zero_drop_succ bs spIdx hlt (by rcases hIsSign with h | h <;> (rw [h]; decide)) hZero
    have hlt1 : spIdx + 1 < bs.length := mem_zero_drop_lt bs (spIdx + 1) hZero1
    sym_steps 5
    sym_branch hEqShend
    · exfalso
      have hEq : rpos + BitVec.ofNat 64 (spIdx + 1) = shend := by
        have h1 := beq_iff_eq.mp hEqShend
        simpa [AtomSep.Pure.word64OfBytesLE_leBytes64] using h1
      exact hNoShend (spIdx + 1) hlt1 hEq
    · sep_apply (ptsTo_focus_byte_at rpos dqBuf bs (spIdx + 1) hlt1 hbd)
      sym_open_inv as ⟨Rbuf1, hBufBack1⟩
      sym_steps 3
      sep_apply hBufBack1
      dsimp only; simp only [hIsSign, ↓reduceIte]
      sym_bind_regs rbc8
      exact Reaches.mono_pre (by unfold scanIntCodeCtx; sep_frame)
        (intscan_after_sign_c8_ok onExit pl hPl tp hErrno f rpos shend shlim lim dqBuf dqShend dqShlim
          bs base pok hBaseOk hshlim hbd hNoShend oldErrno rb0 rbc8 hsp0 hsp_bd cap shStk hShCap
          (bs[spIdx] == 0x2d#8) (spIdx + 1) hlt1 hZero1 rfl
          (by dsimp only [rbc8]; bv_omega)
          rfl hx20 hx21 rfl
          (by dsimp only [rbc8]; rw [hx0]; rcases hIsSign with h | h <;> (rw [h]; decide))
          { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl, x24_eq := rfl,
            x25_eq := hcsS.x25_eq, x26_eq := hcsS.x26_eq, x27_eq := hcsS.x27_eq, x28_eq := hcsS.x28_eq,
            x29_eq := rfl, sp_eq := rfl,
            d8_eq := hcsS.d8_eq, d9_eq := hcsS.d9_eq, d10_eq := hcsS.d10_eq, d11_eq := hcsS.d11_eq,
            d12_eq := hcsS.d12_eq, d13_eq := hcsS.d13_eq, d14_eq := hcsS.d14_eq, d15_eq := hcsS.d15_eq }
          PSh QSh P hShlim)

private theorem intscan_ws_loop_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxErr ctxSh : SepProp} [SepPersistent ctxErr] [SepPersistent ctxSh]
    (hPl : ScanIntPlacement pl)
    (tp : BitVec 64)
    (hErrno : AbiCallOk onExit (pl.symAddr "___errno_location") ctxErr (errnoLocationSpec tp))
    (f rpos shend shlim lim : BitVec 64) (dqBuf dqShend dqShlim : Dfrac)
    (bs : List (BitVec 8))
    (base pok : BitVec 32)
    (hBaseOk : base.toNat = 0 ∨ (2 ≤ base.toNat ∧ base.toNat ≤ 36))
    (hshlim : shlim.msb = false)
    (hbd : rpos.toNat + bs.length ≤ 2 ^ 64)
    (hNoShend : ∀ i < bs.length, rpos + BitVec.ofNat 64 i ≠ shend)
    (oldErrno : BitVec 32)
    (rb0 : MachineRegs) (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bd : 0x60 ≤ rb0.sp.toNat)
    (cap shStk : Nat) (hShCap : shStk ≤ cap)
    (PSh QSh P : SepProp)
    (hShlim : ∀ idx, AbiCallOk onExit (pl.symAddr "__shlim") ctxSh
      { stackNeed := shStk,
        pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = 0#64⌝ ∗
          ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 idx)) ∗
          ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
          ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗ PSh,
        post := fun _ _ => QSh }) :
    ∀ (rem idx : Nat), idx + rem = bs.length →
      ∀ (rbW : MachineRegs), idx < bs.length →
        0#8 ∈ bs.drop idx →
        rbW.sp = rb0.sp - 0x60#64 →
        rbW.x3 = shend →
        rbW.x19 = f →
        BitVec.truncate 32 rbW.x20 = pok →
        BitVec.truncate 32 rbW.x21 = base →
        rbW.x22 = lim →
        CalleeSavedPreserved rb0 { rbW with
          x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
          x23 := rb0.x23, x24 := rb0.x24, x29 := rb0.x29, sp := rb0.sp } →
        let spIdx := idx + countSpaces (bs.drop idx)
        let res : IntscanResult :=
          match bs.drop spIdx with
          | [] => { retVal := 0#64, consumed := spIdx, errnoOpt := some 22#32, didResetShlim := true }
          | b0 :: rest0 =>
            let (neg, cIdx, afterSign) :=
              if b0 = 0x2b#8 ∨ b0 = 0x2d#8 then (b0 == 0x2d#8, spIdx + 1, rest0)
              else (false, spIdx, b0 :: rest0)
            match afterSign with
            | [] => { retVal := 0#64, consumed := cIdx, errnoOpt := some 22#32, didResetShlim := true }
            | c0 :: rest1 =>
              if c0 = 0x30#8 ∧ (base.toNat = 0 ∨ base.toNat = 16) then
                match rest1 with
                | [] =>
                  let effBase := if base.toNat = 0 then 8 else 16
                  let (v, o, cnt) := intscanAccum effBase 0 false []
                  let (rv, eo) := intscanFinish v o neg lim
                  { retVal := rv, consumed := cIdx + 1 + cnt, errnoOpt := eo, didResetShlim := false }
                | c1 :: rest2 =>
                  if (c1 ||| 0x20#8) = 0x78#8 then
                    match rest2 with
                    | [] =>
                      if pok ≠ 0#32 then
                        { retVal := 0#64, consumed := cIdx + 1, errnoOpt := none, didResetShlim := false }
                      else
                        { retVal := 0#64, consumed := cIdx + 2, errnoOpt := none, didResetShlim := true }
                    | c2 :: rest3 =>
                      if intscanDigitVal c2 ≤ 15 then
                        let (v, o, cnt) := intscanAccum 16 0 false (c2 :: rest3)
                        let (rv, eo) := intscanFinish v o neg lim
                        { retVal := rv, consumed := cIdx + 2 + cnt, errnoOpt := eo, didResetShlim := false }
                      else if pok ≠ 0#32 then
                        { retVal := 0#64, consumed := cIdx + 1, errnoOpt := none, didResetShlim := false }
                      else
                        { retVal := 0#64, consumed := cIdx + 2, errnoOpt := none, didResetShlim := true }
                  else
                    let effBase := if base.toNat = 0 then 8 else 16
                    let (v, o, cnt) := intscanAccum effBase 0 false (c1 :: rest2)
                    let (rv, eo) := intscanFinish v o neg lim
                    { retVal := rv, consumed := cIdx + 1 + cnt, errnoOpt := eo, didResetShlim := false }
              else
                let effBase := if base.toNat = 0 then 10 else base.toNat
                if intscanDigitVal c0 < effBase then
                  let (v, o, cnt) := intscanAccum effBase 0 false (c0 :: rest1)
                  let (rv, eo) := intscanFinish v o neg lim
                  { retVal := rv, consumed := cIdx + cnt, errnoOpt := eo, didResetShlim := false }
                else
                  { retVal := 0#64, consumed := cIdx, errnoOpt := some 22#32, didResetShlim := true }
        Reaches onExit (intscanAddr pl + 0x6c#64)
          (scanIntCodeCtx pl ∗ ctxErr ∗ ctxSh ∗ regsOwn rbW ∗
            StackBelow (rb0.sp - 0x60#64) cap ∗
            ptsTo (rb0.sp - 0x60#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
            ptsTo (rb0.sp - 0x50#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
            ptsTo (rb0.sp - 0x40#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
            ptsTo (rb0.sp - 0x30#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
            ptsToUninit (rb0.sp - 0x20#64) 0x20 ∗
            ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 idx)) ∗
            ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
            ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
            ptsTo rpos dqBuf bs ∗
            tpidrOwn .discarded tp ∗
            ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ PSh ∗ P)
          fun pc' =>
            ⌜pc' = rb0.x30⌝ ∗
            sepExists fun rb' =>
              ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.x0 = res.retVal⌝ ∗
              regsOwn rb' ∗ StackBelow rb0.sp (cap + 0x60) ∗
              (if res.didResetShlim then QSh
               else ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 res.consumed)) ∗
                    ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
                    ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗ PSh) ∗
              ptsTo rpos dqBuf bs ∗
              tpidrOwn .discarded tp ∗
              ptsTo (tp - 0xa4#64) .full (leBytes32 (res.errnoOpt.getD oldErrno)) ∗ P := by
  intro rem
  induction rem with
  | zero => intro idx _ _ hlt; omega
  | succ rem ih =>
    intro idx hrem rbW hlt hZero hsp hx3 hx19 hx20 hx21 hx22 hcsW
    unfold intscanAddr scanIntCodeCtx
    have hrbW : rbW = { rbW with x3 := shend, x19 := f, x22 := lim, sp := rb0.sp - 0x60#64 } := by
      cases rbW; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx3, hx19, hx22, hsp⟩
    sep_apply (Entails.of_eq (congrArg regsOwn hrbW))
    sym_steps 3
    sym_branch hEqShend
    · exfalso
      have hEq : rpos + BitVec.ofNat 64 idx = shend := by
        have h1 := beq_iff_eq.mp hEqShend
        simpa [AtomSep.Pure.word64OfBytesLE_leBytes64] using h1
      exact hNoShend idx hlt hEq
    · sep_apply (ptsTo_focus_byte_at rpos dqBuf bs idx hlt hbd)
      sym_open_inv as ⟨Rbuf, hBufBack⟩
      sym_steps 4
      sym_steps 1
      sep_apply hBufBack
      by_cases hSp20 : bs[idx] = 0x20#8
      · -- `bs[idx] = ' '` -> `ne` is false -> `PState.ofBits4 0#4` (`ls` true) -> loop
        have hSp : isAsciiSpaceByte bs[idx] = true := by rw [hSp20]; decide
        have hEq20 : (BitVec.zeroExtend 32 bs[idx] != BitVec.truncate 32 32#64) = false := by
          rw [hSp20]; decide
        rw [hEq20]; simp only [Bool.false_eq_true, ↓reduceIte]
        sym_branch hLoop
        have hZero' : 0#8 ∈ bs.drop (idx + 1) :=
          mem_zero_drop_succ bs idx hlt (space_not_zero_si bs[idx] hSp) hZero
        have hlt' : idx + 1 < bs.length := mem_zero_drop_lt bs (idx + 1) hZero'
        have hSpEq : idx + countSpaces (bs.drop idx) = (idx + 1) + countSpaces (bs.drop (idx + 1)) := by
          rw [List.drop_eq_getElem_cons hlt, countSpaces_cons_true_si _ _ hSp]; omega
        rw [hSpEq]
        sym_bind_regs rbNext
        exact Reaches.mono_pre (by unfold scanIntCodeCtx; sep_frame)
          (ih (idx + 1) (by omega) rbNext hlt' hZero' rfl rfl rfl hx20 hx21 rfl
            { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl, x24_eq := rfl,
              x25_eq := hcsW.x25_eq, x26_eq := hcsW.x26_eq, x27_eq := hcsW.x27_eq, x28_eq := hcsW.x28_eq,
              x29_eq := rfl, sp_eq := rfl,
              d8_eq := hcsW.d8_eq, d9_eq := hcsW.d9_eq, d10_eq := hcsW.d10_eq, d11_eq := hcsW.d11_eq,
              d12_eq := hcsW.d12_eq, d13_eq := hcsW.d13_eq, d14_eq := hcsW.d14_eq, d15_eq := hcsW.d15_eq })
      · -- `bs[idx] ≠ ' '` -> `ne` is true -> compare `bs[idx] - 9 ≤ 4`
        have hNe20 : (BitVec.zeroExtend 32 bs[idx] != BitVec.truncate 32 32#64) = true :=
          bne_iff_ne.mpr (fun h => hSp20 (by bv_omega))
        rw [hNe20]; simp only [↓reduceIte]
        sym_branch hLoop
        · -- `bs[idx] - 9 ≤ 4` -> ASCII whitespace -> loop
          have hSp : isAsciiSpaceByte bs[idx] = true := by
            have h1 : BitVec.zeroExtend 32 bs[idx] - BitVec.truncate 32 9#64 ≤ BitVec.truncate 32 4#64 :=
              of_decide_eq_true hLoop
            exact (isAsciiSpaceByte_iff bs[idx]).mpr (Or.inr h1)
          have hZero' : 0#8 ∈ bs.drop (idx + 1) :=
            mem_zero_drop_succ bs idx hlt (space_not_zero_si bs[idx] hSp) hZero
          have hlt' : idx + 1 < bs.length := mem_zero_drop_lt bs (idx + 1) hZero'
          have hSpEq : idx + countSpaces (bs.drop idx) = (idx + 1) + countSpaces (bs.drop (idx + 1)) := by
            rw [List.drop_eq_getElem_cons hlt, countSpaces_cons_true_si _ _ hSp]; omega
          rw [hSpEq]
          sym_bind_regs rbNext
          exact Reaches.mono_pre (by unfold scanIntCodeCtx; sep_frame)
            (ih (idx + 1) (by omega) rbNext hlt' hZero' rfl rfl rfl hx20 hx21 rfl
              { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl, x24_eq := rfl,
                x25_eq := hcsW.x25_eq, x26_eq := hcsW.x26_eq, x27_eq := hcsW.x27_eq, x28_eq := hcsW.x28_eq,
                x29_eq := rfl, sp_eq := rfl,
                d8_eq := hcsW.d8_eq, d9_eq := hcsW.d9_eq, d10_eq := hcsW.d10_eq, d11_eq := hcsW.d11_eq,
                d12_eq := hcsW.d12_eq, d13_eq := hcsW.d13_eq, d14_eq := hcsW.d14_eq, d15_eq := hcsW.d15_eq })
        · -- Non-whitespace -> exit to `+0094`
          have hSpF : isAsciiSpaceByte bs[idx] = false := by
            have h1 : ¬ (BitVec.zeroExtend 32 bs[idx] - BitVec.truncate 32 9#64 ≤ BitVec.truncate 32 4#64) :=
              of_decide_eq_false hLoop
            exact Bool.eq_false_iff.mpr (fun h => by
              rcases (isAsciiSpaceByte_iff bs[idx]).mp h with h20 | hle
              · exact hSp20 h20
              · exact h1 hle)
          have hSpEq : idx + countSpaces (bs.drop idx) = idx := by
            rw [List.drop_eq_getElem_cons hlt, countSpaces_cons_false_si _ _ hSpF]; omega
          rw [hSpEq, List.drop_eq_getElem_cons hlt]
          sym_bind_regs rb94
          exact Reaches.mono_pre (by unfold scanIntCodeCtx; sep_frame)
            (intscan_sign_94_ok onExit pl hPl tp hErrno f rpos shend shlim lim dqBuf dqShend dqShlim
              bs base pok hBaseOk hshlim hbd hNoShend oldErrno rb0 rb94 hsp0 hsp_bd cap shStk hShCap
              idx hlt hZero rfl (by dsimp only [rb94]; bv_omega) rfl hx20 hx21 rfl
              { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl, x24_eq := rfl,
                x25_eq := hcsW.x25_eq, x26_eq := hcsW.x26_eq, x27_eq := hcsW.x27_eq, x28_eq := hcsW.x28_eq,
                x29_eq := rfl, sp_eq := rfl,
                d8_eq := hcsW.d8_eq, d9_eq := hcsW.d9_eq, d10_eq := hcsW.d10_eq, d11_eq := hcsW.d11_eq,
                d12_eq := hcsW.d12_eq, d13_eq := hcsW.d13_eq, d14_eq := hcsW.d14_eq, d15_eq := hcsW.d15_eq }
              PSh QSh P hShlim)

public section

/-- `AbiSpec` for musl's `__intscan(f, base, pok, lim)` over a NUL-terminated buffer `bs`
    at `rpos` with `shlim.msb = false`, `shend` disjoint from `rpos .. rpos + bs.length - 1`,
    parametric over `__shlim(f, 0)` on the `didResetShlim = true` path. -/
@[expose] def intscanSpec (f rpos shend shlim lim : BitVec 64)
    (base pok : BitVec 32) (dqBuf dqShend dqShlim : Dfrac)
    (bs : List (BitVec 8)) (tp : BitVec 64) (oldErrno : BitVec 32)
    (shStk : Nat) (PSh QSh : SepProp) : AbiSpec where
  stackNeed := 0x60 + shStk
  pre rb :=
    ⌜rb.x0 = f ∧ BitVec.truncate 32 rb.x1 = base ∧ BitVec.truncate 32 rb.x2 = pok ∧
      rb.x3 = lim ∧ shlim.msb = false ∧
      0#8 ∈ bs ∧ rpos.toNat + bs.length ≤ 2 ^ 64 ∧
      (∀ i < bs.length, rpos + BitVec.ofNat 64 i ≠ shend)⌝ ∗
    ptsTo (f + 0x08#64) .full (leBytes64 rpos) ∗
    ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
    ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
    ptsTo rpos dqBuf bs ∗
    tpidrOwn .discarded tp ∗
    ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ PSh
  post _ rb' :=
    let res := intscanPure bs base pok lim
    ⌜rb'.x0 = res.retVal⌝ ∗
    (if res.didResetShlim then QSh
     else ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 res.consumed)) ∗
          ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
          ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗ PSh) ∗
    ptsTo rpos dqBuf bs ∗
    tpidrOwn .discarded tp ∗
    ptsTo (tp - 0xa4#64) .full (leBytes32 (res.errnoOpt.getD oldErrno))

/-- Existential interface bundle for musl's `__intscan`. -/
structure ScanIntIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) where
  Ctx : SepProp
  [isPers : SepPersistent Ctx]
  intscan_ok : ∀ {ctxErr ctxSh : SepProp} [SepPersistent ctxErr] [SepPersistent ctxSh]
      (tp : BitVec 64)
      (f rpos shend shlim lim : BitVec 64)
      (base pok : BitVec 32) (dqBuf dqShend dqShlim : Dfrac)
      (bs : List (BitVec 8)) (oldErrno : BitVec 32)
      (shStk : Nat) (PSh QSh : SepProp),
    AbiCallOk onExit (pl.symAddr "___errno_location") ctxErr (errnoLocationSpec tp) →
    (∀ idx, AbiCallOk onExit (pl.symAddr "__shlim") ctxSh
      { stackNeed := shStk,
        pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = 0#64⌝ ∗
          ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 idx)) ∗
          ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
          ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗ PSh,
        post := fun _ _ => QSh }) →
    AbiCallOk onExit (pl.symAddr "__intscan") (Ctx ∗ ctxErr ∗ ctxSh)
      (intscanSpec f rpos shend shlim lim base pok dqBuf dqShend dqShlim
        bs tp oldErrno shStk PSh QSh)

end

private theorem intscan_abi_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxErr ctxSh : SepProp} [SepPersistent ctxErr] [SepPersistent ctxSh]
    (hPl : ScanIntPlacement pl)
    (tp : BitVec 64)
    (f rpos shend shlim lim : BitVec 64)
    (base pok : BitVec 32) (dqBuf dqShend dqShlim : Dfrac)
    (bs : List (BitVec 8)) (oldErrno : BitVec 32)
    (shStk : Nat) (PSh QSh : SepProp)
    (hErrno : AbiCallOk onExit (pl.symAddr "___errno_location") ctxErr (errnoLocationSpec tp))
    (hShlim : ∀ idx, AbiCallOk onExit (pl.symAddr "__shlim") ctxSh
      { stackNeed := shStk,
        pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = 0#64⌝ ∗
          ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 idx)) ∗
          ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
          ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗ PSh,
        post := fun _ _ => QSh }) :
    AbiCallOk onExit (pl.symAddr "__intscan") (scanIntCodeCtx pl ∗ ctxErr ∗ ctxSh)
      (intscanSpec f rpos shend shlim lim base pok dqBuf dqShend dqShlim
        bs tp oldErrno shStk PSh QSh) := by
  have ⟨hSym, hv56, _, _, _, _, _, _⟩ := hPl
  intro rb0 cap hsp0 hsp_bd
  dsimp only [intscanSpec] at hsp_bd ⊢
  sym_open_inv as ⟨hx0, hx1, hx2, hx3, hshlim, hZero, hbd, hNoShend⟩
  rw [hSym]
  unfold scanIntCodeCtx
  sym_stack_alloc 0x60
  have hsp60 : 0x60 ≤ rb0.sp.toNat := by omega
  stack_frame split (rb0.sp - 0x60#64) [16, 0x50]
  have hrb0 : rb0 = { rb0 with x0 := f, x3 := lim } := by cases rb0; simp_all
  sep_apply (Entails.of_eq (congrArg regsOwn hrb0))
  sym_steps 2
  sym_steps 1
  sym_steps 1
  rw [hx1]
  by_cases hBad : base.toNat > 36 ∨ base.toNat = 1
  · have hTakeCond : (if decide (base ≤ BitVec.truncate 32 36#64) = true then
        subPState base (BitVec.truncate 32 1#64) else PState.ofBits4 4#4).z = true := by
      by_cases hle : base ≤ BitVec.truncate 32 36#64
      · rw [decide_eq_true hle]; simp only [↓reduceIte, subPState]
        have h1 : base = 1#32 := by apply BitVec.eq_of_toNat_eq; bv_omega
        rw [h1]; decide
      · rw [decide_eq_false hle]; rfl
    sym_branch hTakeBad
    · have hsp16 : (rb0.sp - 0x60#64).toNat % 16 = 0 := by bv_omega
      have hErrCtx := AbiCallOk.mono_ctx
        (by sep_perm : (CodeAtomLoaded intscanAtom pl ∗ RODataAtomLoaded tableAtom pl ∗
          RODataAtomLoaded intscan_rodata_s4Atom pl ∗ ctxErr ∗ ctxSh) ⊢ ctxErr)
        hErrno
      sym_call hErrCtx
      have hcs1 : CalleeSavedPreserved _ rb_ret := hcs
      sym_open_inv as ⟨hErrRet⟩
      rw [hErrRet]
      sym_steps 5
      rw [show rb0.sp - 0x60#64 + 16#64 = rb0.sp - 0x50#64 by bv_omega]
      unfold intscanPure; simp only [hBad, ↓reduceIte]
      sym_bind_regs rb5a4
      exact Reaches.mono_pre (by unfold scanIntCodeCtx; sep_frame)
        (Reaches.mono_post (fun _ => sepConj_mono (Entails.refl _) (sepExists_mono fun _ => by
          have hCapEq : (cap - 0x60) + 0x60 = cap := by omega
          rw [hCapEq]
          simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero, Option.getD]
          refine pure_sepConj_elim_left fun ⟨hcs', hret'⟩ => ?_
          refine (Entails.trans (by sep_perm : _ ⊢ emp ∗ _) (sepConj_mono (pure_intro hcs')
            (Entails.trans (by sep_perm : _ ⊢ emp ∗ _) (sepConj_mono (pure_intro hret') (Entails.refl _))))).trans
            (by sep_perm)))
        (intscan_ret_5a4_pub onExit pl rb0 rb5a4 0#64 hsp0 rfl hsp60 rfl
          { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl, x24_eq := rfl,
            x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
            d8_eq := hcs1.d8_eq, d9_eq := hcs1.d9_eq, d10_eq := hcs1.d10_eq, d11_eq := hcs1.d11_eq,
            d12_eq := hcs1.d12_eq, d13_eq := hcs1.d13_eq, d14_eq := hcs1.d14_eq, d15_eq := hcs1.d15_eq }
          (cap - 0x60)
          (ptsTo (f + 0x08#64) .full (leBytes64 rpos) ∗
           ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
           ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
           ptsTo rpos dqBuf bs ∗ tpidrOwn .discarded tp ∗
           ptsTo (tp - 0xa4#64) .full (leBytes32 22#32) ∗ PSh)))
    · exfalso
      have hF : (if decide (base ≤ BitVec.truncate 32 36#64) = true then
          subPState base (BitVec.truncate 32 1#64) else PState.ofBits4 4#4).z = false := hTakeBad
      rw [hTakeCond] at hF; cases hF
  · have hSkipCond : (if decide (base ≤ BitVec.truncate 32 36#64) = true then
        subPState base (BitVec.truncate 32 1#64) else PState.ofBits4 4#4).z = false := by
      have hle : base ≤ BitVec.truncate 32 36#64 := by bv_omega
      rw [decide_eq_true hle]; simp only [↓reduceIte]
      change ConditionHolds .EQ (subPState base (BitVec.truncate 32 1#64)) = false
      rw [conditionHolds_EQ_subPState]
      exact beq_false_of_ne (fun h => hBad (Or.inr (by bv_omega)))
    sym_branch hSkipBad
    · exfalso
      have hT : (if decide (base ≤ BitVec.truncate 32 36#64) = true then
          subPState base (BitVec.truncate 32 1#64) else PState.ofBits4 4#4).z = true := hSkipBad
      rw [hSkipCond] at hT; cases hT
    · have hBaseOk : base.toNat = 0 ∨ (2 ≤ base.toNat ∧ base.toNat ≤ 36) := by omega
      have hZero0 : 0#8 ∈ bs.drop 0 := by simpa using hZero
      have hlt0 : 0 < bs.length := mem_zero_drop_lt bs 0 hZero0
      stack_frame split (rb0.sp - 0x60#64 + 16#64) [16, 16, 16, 0x20]
      sym_steps 9
      unfold intscanPure; simp only [hBad, ↓reduceIte]
      have hRpos0 : rpos = rpos + BitVec.ofNat 64 0 := by bv_omega
      sep_apply (Entails.of_eq (congrArg (fun a => ptsTo (f + 0x08#64) .full (leBytes64 a)) hRpos0))
      sym_bind_regs rb6c
      exact Reaches.mono_pre (by unfold scanIntCodeCtx; sep_frame)
        (Reaches.mono_post (fun _ => sepConj_mono (Entails.refl _) (sepExists_mono fun _ => by
          have hCapEq : (cap - 0x60) + 0x60 = cap := by omega
          have hPokIf : ∀ (a b : IntscanResult),
              (if pok ≠ 0#32 then a else b) = (if pok = 0#32 then b else a) := by
            intro a b; by_cases h : pok = 0#32 <;> simp [h]
          rw [hCapEq]
          simp only [List.drop_zero, Nat.zero_add, hPokIf]
          refine pure_sepConj_elim_left fun ⟨hcs', hret'⟩ => ?_
          refine (Entails.trans (by sep_perm : _ ⊢ emp ∗ _) (sepConj_mono (pure_intro hcs')
            (Entails.trans (by sep_perm : _ ⊢ emp ∗ _) (sepConj_mono (pure_intro hret') (Entails.refl _))))).trans
            (by sep_frame; exact hret')))
        (intscan_ws_loop_ok onExit pl hPl tp hErrno f rpos shend shlim lim dqBuf dqShend dqShlim
          bs base pok hBaseOk hshlim hbd hNoShend oldErrno rb0 hsp0 hsp60 (cap - 0x60) shStk (by omega)
          PSh QSh emp hShlim
          bs.length 0 (by omega) rb6c hlt0 hZero0 rfl rfl rfl
          (by dsimp only [rb6c]; rw [hx2, show BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 from rfl, BitVec.zero_or]; bv_omega)
          (by dsimp only [rb6c]; rw [hx1, show BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 from rfl, BitVec.zero_or]; bv_omega)
          rfl
          { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl, x24_eq := rfl,
            x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
            d8_eq := rfl, d9_eq := rfl, d10_eq := rfl, d11_eq := rfl,
            d12_eq := rfl, d13_eq := rfl, d14_eq := rfl, d15_eq := rfl }))

public section

/-- Construct the verified `ScanIntIface` for musl's `__intscan`. -/
def mkScanIntIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hPl : ScanIntPlacement pl) : ScanIntIface onExit pl where
  Ctx := scanIntCodeCtx pl
  intscan_ok tp f rpos shend shlim lim base pok dqBuf dqShend dqShlim bs oldErrno shStk PSh QSh
      hErrno hShlim :=
    intscan_abi_ok onExit pl hPl tp f rpos shend shlim lim base pok dqBuf dqShend dqShlim bs
      oldErrno shStk PSh QSh hErrno hShlim

theorem mkScanIntIface_ctx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hPl : ScanIntPlacement pl) :
    (mkScanIntIface onExit pl hPl).Ctx = scanIntCodeCtx pl := by rfl

/-- Registered `@[fn_spec "__intscan"]` theorem for musl's `__intscan`. -/
@[fn_spec "__intscan"]
theorem intscan_sym_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxErr ctxSh : SepProp} [SepPersistent ctxErr] [SepPersistent ctxSh]
    (hPl : ScanIntPlacement pl)
    (tp : BitVec 64)
    (f rpos shend shlim lim : BitVec 64)
    (base pok : BitVec 32) (dqBuf dqShend dqShlim : Dfrac)
    (bs : List (BitVec 8)) (oldErrno : BitVec 32)
    (shStk : Nat) (PSh QSh : SepProp)
    (hErrno : AbiCallOk onExit (pl.symAddr "___errno_location") ctxErr (errnoLocationSpec tp))
    (hShlim : ∀ idx, AbiCallOk onExit (pl.symAddr "__shlim") ctxSh
      { stackNeed := shStk,
        pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = 0#64⌝ ∗
          ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 idx)) ∗
          ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
          ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗ PSh,
        post := fun _ _ => QSh }) :
    AbiCallOk onExit (pl.symAddr "__intscan") (scanIntCodeCtx pl ∗ ctxErr ∗ ctxSh)
      (intscanSpec f rpos shend shlim lim base pok dqBuf dqShend dqShlim
        bs tp oldErrno shStk PSh QSh) :=
  intscan_abi_ok onExit pl hPl tp f rpos shend shlim lim base pok dqBuf dqShend dqShlim
    bs oldErrno shStk PSh QSh hErrno hShlim

end

end VerifiedLibraries.MuslRust
