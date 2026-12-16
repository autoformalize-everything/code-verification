/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms

/-!
# `std::sys::sync::rwlock::futex::RwLock::read_contended` (`VerifiedLibraries.RustStd.Proofs.Sync.RwLock`)

Placement-generic `AtomSep` verification of the uncontended retry path of
`std::sys::sync::rwlock::futex::RwLock::read_contended` (`400` B): when the 32-bit lock word `v`
satisfies `v.toNat < 0x3ffffffe` (no writer or reader-count saturation), increments `v` to `v + 1`
via `__aarch64_cas4_acq` and returns without entering `futex_wait`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

private theorem readSlice_pair_lo (a b : BitVec 64) :
    word64OfBytesLE (Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 0 = a := by
  have h : Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := by
    simp [Pure.readSlice, List.take_of_length_le]
  rw [h, word64OfBytesLE_append_leBytes64_zero]

private theorem readSlice_pair_hi (a b : BitVec 64) :
    word64OfBytesLE (Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 8 = b := by
  have h : Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := by
    simp [Pure.readSlice, List.take_of_length_le]
  rw [h, word64OfBytesLE_append_leBytes64_eight, Pure.word64OfBytesLE_leBytes64]

public section

/-- `CodeAtom` for `std::sys::sync::rwlock::futex::RwLock::read_contended` (`400` B). -/
abbrev rwlockReadContendedAtom : CodeAtom :=
  rNvMNtNtNtNtCsiKaSbYLw9fL_3std3sys4sync6rwlock5futexNtB2_6RwLock14read_contendedAtom

/-- Mangled symbol name for `std::sys::sync::rwlock::futex::RwLock::read_contended`. -/
abbrev rwlockReadContendedSym : String :=
  "_RNvMNtNtNtNtCsiKaSbYLw9fL_3std3sys4sync6rwlock5futexNtB2_6RwLock14read_contended"

/-- Persistent code ownership for `RwLock::read_contended`. -/
@[expose] def rwlockReadContendedCode (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rwlockReadContendedAtom pl

instance rwlockReadContendedCode_persistent (pl : LinkPlacement) :
    SepPersistent (rwlockReadContendedCode pl) :=
  inferInstanceAs (SepPersistent (CodeAtomLoaded rwlockReadContendedAtom pl))

/-- Static placement obligations for `RwLock::read_contended`'s uncontended CAS path. -/
@[expose] def rwlockReadContendedPlacementOk (pl : LinkPlacement) : Prop :=
  pl.symAddr rwlockReadContendedSym = pl.atomAddr rwlockReadContendedAtom.id ∧
  pl.veneerAt rwlockReadContendedAtom.id 0x74 = none

/-- Uncontended retry contract for `RwLock::read_contended(lockPtr)`: when the lock word `v`
    is unlocked or has room for another reader (`v.toNat < 0x3ffffffe`), increments `v` to `v + 1`
    via `__aarch64_cas4_acq` and returns without entering `futex_wait`. -/
@[expose] def rwlockReadContendedUncontendedSpec (casStack : Nat) (lockPtr : BitVec 64)
    (v : BitVec 32) : AbiSpec where
  stackNeed := 112 + casStack
  pre := fun rb =>
    ⌜rb.x0 = lockPtr ∧ v.toNat < 0x3ffffffe⌝ ∗
    ptsToU32 lockPtr .full v
  post := fun _ _ =>
    ptsToU32 lockPtr .full (v + 1#32)

#derive_abi_frames rwlockReadContendedUncontendedSpec

/-- Atom-addressed verification of `RwLock::read_contended` on the uncontended retry path. -/
theorem rwlock_read_contended_uncontended_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (casStack : Nat) (lockPtr : BitVec 64) (v : BitVec 32)
    (hven74 : pl.veneerAt rwlockReadContendedAtom.id 0x74 = none)
    (hcode : ctx ⊢ rwlockReadContendedCode pl)
    (hcas : AbiCallOk onExit (pl.symAddr "__aarch64_cas4_acq") ctx
      { stackNeed := casStack
        pre := fun rb =>
          ⌜rb.x0.truncate 32 = v ∧ rb.x1.truncate 32 = v + 1#32 ∧ rb.x2 = lockPtr⌝ ∗
          ptsToU32 lockPtr .full v
        post := fun _ rb' =>
          ⌜rb'.x0.truncate 32 = v⌝ ∗
          ptsToU32 lockPtr .full (v + 1#32) }) :
    AbiCallOk onExit (pl.atomAddr rwlockReadContendedAtom.id) ctx
      (rwlockReadContendedUncontendedSpec casStack lockPtr v) := by
  unfold rwlockReadContendedCode at hcode
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [rwlockReadContendedUncontendedSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = lockPtr ∧ v.toNat < 0x3ffffffe⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (112 + casStack) ∗ ptsToU32 lockPtr .full v))
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hv_lt⟩ => ?_)
  rw [← hx0]
  sym_stack_alloc 112
  sym_steps
  sym_branch hne_write
  · -- `v ≠ 0x3fffffff`: jump to `+0x50` -> `+0x84` -> `+0x9c` (since `w25 = 0`)
    sym_steps
    sym_branch hhs
    · exfalso
      rw [decide_eq_true_eq] at hhs
      have hl :
          BitVec.truncate 32
            (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| 4611686010911195134#64) =
          1073741822#32 := by
        have hz : BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 := rfl
        rw [hz, BitVec.zero_or]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      have hr : BitVec.truncate 32 (BitVec.zeroExtend 64 v &&& 4611686015206162431#64) = v := by
        have hstep :
            BitVec.truncate 32 (BitVec.zeroExtend 64 v &&& 4611686015206162431#64) =
            v &&& 0x3fffffff#32 := by
          have hmask32 : BitVec.setWidth 32 4611686015206162431#64 = 0x3fffffff#32 := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
          have htrv : BitVec.setWidth 32 (BitVec.setWidth 64 v) = v := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth,
              Nat.mod_eq_of_lt (by omega : v.toNat < 2 ^ 64), Nat.mod_eq_of_lt v.isLt]
          rw [BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_and, htrv, hmask32]
        rw [hstep]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_and, BitVec.toNat_ofNat]
        have hmask : 0x3fffffff % 2 ^ 32 = 2 ^ 30 - 1 := by decide
        rw [hmask, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
      rw [hl, hr] at hhs; bv_omega
    · sym_branch hbit30
      · exfalso
        have h30 : (BitVec.zeroExtend 64 v).getLsbD 30 = false := by
          have h1 : (BitVec.zeroExtend 64 v).toNat = v.toNat := by
            rw [BitVec.zeroExtend, BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
          rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat, h1,
            Nat.testBit_eq_decide_div_mod_eq]
          rw [decide_eq_false_iff_not]; omega
        rw [h30] at hbit30; cases hbit30
      · sym_branch hbit31
        · -- bit 31 = 0: jump to `+0x68` and execute `__aarch64_cas4_acq(v, v + 1, lockPtr)`
          sym_steps 3
          rw [hx0]
          sym_call (hcas)
          refine Reaches.mono_pre (P' := ⌜rb_ret.x0.truncate 32 = v⌝ ∗ _)
            (by sep_perm) (Reaches.pure_left fun hcas0 => ?_)
          sym_steps 1
          sym_branch hcas_eq
          · sym_steps
            simp only [readSlice_pair_lo, readSlice_pair_hi]
            sym_stack_free
            sym_ret!
          · exfalso; rw [hcas0] at hcas_eq; simp at hcas_eq
        · exfalso
          have h31 : v.getLsbD 31 = false := by
            rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat,
              Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not]; omega
          rw [h31] at hbit31; cases hbit31
  · exfalso
    have htr_c : BitVec.truncate 32 18446744070488326143#64 = 0x3fffffff#32 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    rw [htr_c] at hne_write
    have heq : v = 0x3fffffff#32 := by
      cases h : (v == 0x3fffffff#32)
      · simp [bne, h] at hne_write
      · exact beq_iff_eq.mp h
    have := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat] at this
    have hc : 0x3fffffff % 2 ^ 32 = 0x3fffffff := by decide
    rw [hc] at this; omega

/-- Symbol-addressed verification of `RwLock::read_contended` on the uncontended retry path. -/
@[fn_spec "_RNvMNtNtNtNtCsiKaSbYLw9fL_3std3sys4sync6rwlock5futexNtB2_6RwLock14read_contended"]
theorem rwlock_read_contended_uncontended_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (casStack : Nat) (lockPtr : BitVec 64) (v : BitVec 32)
    (hpl : rwlockReadContendedPlacementOk pl)
    (hcode : ctx ⊢ rwlockReadContendedCode pl)
    (hcas : AbiCallOk onExit (pl.symAddr "__aarch64_cas4_acq") ctx
      { stackNeed := casStack
        pre := fun rb =>
          ⌜rb.x0.truncate 32 = v ∧ rb.x1.truncate 32 = v + 1#32 ∧ rb.x2 = lockPtr⌝ ∗
          ptsToU32 lockPtr .full v
        post := fun _ rb' =>
          ⌜rb'.x0.truncate 32 = v⌝ ∗
          ptsToU32 lockPtr .full (v + 1#32) }) :
    AbiCallOk onExit (pl.symAddr rwlockReadContendedSym) ctx
      (rwlockReadContendedUncontendedSpec casStack lockPtr v) := by
  obtain ⟨hsym, hven74⟩ := hpl
  rw [hsym]
  exact rwlock_read_contended_uncontended_atom_ok casStack lockPtr v hven74 hcode hcas

end

end VerifiedLibraries.RustStd
