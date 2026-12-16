/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Proofs.Builtins.Cas4Acq
public import VerifiedLibraries.RustStd.Proofs.Builtins.Swp4Rel
public import VerifiedLibraries.RustStd.Proofs.Rt.Cleanup
import ProofLib.Pure.Bytes

/-!
# Rust `std::io::Stderr` Write Proofs (`VerifiedLibraries.RustStd.Proofs.Io.Stderr`)

Placement-generic `AtomSep` specifications for the three `Stderr::write_all` atoms in `std`,
parameterized over any full-write `write(2, ptr, len)` contract so callers can instantiate them
with either standard `stderrStream` or interactive channel traces:
1. `<std::sys::stdio::unix::Stderr as Write>::write_all` (`292 B`)
2. `<&std::io::Stderr as Write>::write_all` (`520 B`, TLSDESC + `ReentrantLock`)
3. `<std::io::Stderr as Write>::write_all` (`36 B`, 9-insn wrapper)
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

/-! ## Atom Aliases & Private Helpers -/

public abbrev unixStderrWriteAllAtom : CodeAtom :=
  std_fs_env_io_rNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StderrNtNtBa_2io5Write9write_allBaAtom

public abbrev stderrRefWriteAllAtom : CodeAtom :=
  rNvXsp_NtNtCsiKaSbYLw9fL_3std2io5stdioRNtB5_6StderrNtB7_5Write9write_allAtom

public abbrev stderrWriteAllAtom : CodeAtom :=
  rNvXso_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_6StderrNtB7_5Write9write_allAtom

private theorem word64_readSlice_pair0 (a b : BitVec 64) :
    word64OfBytesLE (Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 0 = a := by
  have hlen : (leBytes64 a ++ leBytes64 b).length = 16 := by simp [leBytes64]
  have hr : Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := by
    simp [Pure.readSlice, List.take_of_length_le (Nat.le_of_eq hlen)]
  rw [hr]
  have h1 := Pure.leBytes64_word64OfBytesLE (xs := leBytes64 a ++ leBytes64 b) (off := 0) (by omega)
  have h2 : ((leBytes64 a ++ leBytes64 b).drop 0).take 8 = leBytes64 a := by simp [leBytes64]
  rw [h2] at h1
  have := congrArg (fun bs => word64OfBytesLE bs 0) h1
  simp only [Pure.word64OfBytesLE_leBytes64] at this
  exact this

private theorem word64_readSlice_pair8 (a b : BitVec 64) :
    word64OfBytesLE (Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 8 = b := by
  have hlen : (leBytes64 a ++ leBytes64 b).length = 16 := by simp [leBytes64]
  have hr : Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := by
    simp [Pure.readSlice, List.take_of_length_le (Nat.le_of_eq hlen)]
  rw [hr]
  have h1 := Pure.leBytes64_word64OfBytesLE (xs := leBytes64 a ++ leBytes64 b) (off := 8) (by omega)
  have h2 : ((leBytes64 a ++ leBytes64 b).drop 8).take 8 = leBytes64 b := by simp [leBytes64]
  rw [h2] at h1
  have := congrArg (fun bs => word64OfBytesLE bs 0) h1
  simp only [Pure.word64OfBytesLE_leBytes64] at this
  exact this

private theorem ctx_dup_sym_got_stderr {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (sym : String) (hgot : ctx ⊢ GotSlotFrozen pl (.sym sym false)) :
    ctx ⊢ ctx ∗ ptsToU64 (pl.gotSlot (.sym sym false)) .discarded (pl.symAddr sym) := by
  refine Entails.trans (by sep_perm : ctx ⊢ ctx ∗ ctx) (sepConj_mono Entails.rfl (Entails.trans hgot ?_))
  unfold GotSlotFrozen
  have heq : Arm64.Obj.bytesLE 8 (pl.targetBase (.sym sym false)) = leBytes64 (pl.symAddr sym) := by
    simp only [LinkPlacement.targetBase]
    generalize pl.symAddr sym = v
    simp only [Arm64.Obj.bytesLE, leBytes64]
    congr 1 <;> bv_omega
  rw [heq]; exact Entails.rfl

/-! ## 1. `unix::Stderr::write_all` (`292 B`) -/

public section

abbrev osFunctionsSymStderr : String :=
  "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS"

abbrev stderrRefWriteAllSym : String :=
  "_RNvXsp_NtNtCsiKaSbYLw9fL_3std2io5stdioRNtB5_6StderrNtB7_5Write9write_all"

abbrev stderrWriteAllSym : String :=
  "_RNvXso_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_6StderrNtB7_5Write9write_all"

abbrev unixStderrWriteAllSym : String :=
  "_RNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StderrNtNtBa_2io5Write9write_allBa_"

@[expose] def unixStderrWriteAllCode (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded unixStderrWriteAllAtom pl ∗
  GotSlotFrozen pl (.sym osFunctionsSymStderr false)

instance instSepPersistentUnixStderrWriteAllCode (pl : LinkPlacement) :
    SepPersistent (unixStderrWriteAllCode pl) := by
  unfold unixStderrWriteAllCode; infer_instance

@[expose] def unixStderrWriteAllPlacementOk (pl : LinkPlacement) : Prop :=
  pl.symAddr unixStderrWriteAllSym = pl.atomAddr unixStderrWriteAllAtom.id ∧
  pl.veneerAt unixStderrWriteAllAtom.id 0x64 = none

/-- Parametric full-write contract for `write(2, bufPtr, data.length)` returning `data.length`. -/
@[expose] def stderrWriteFd2FullSpec (writeStack : Nat) (bufPtr : BitVec 64) (dq : Dfrac)
    (data : List (BitVec 8)) (preIo postIo : SepProp) : AbiSpec where
  stackNeed := writeStack
  pre := fun rb =>
    ⌜rb.x0.truncate 32 = 2#32 ∧ rb.x1 = bufPtr ∧ rb.x2 = BitVec.ofNat 64 data.length ∧
      0 < data.length ∧ data.length < 2 ^ 63⌝ ∗
    ptsTo bufPtr dq data ∗ preIo
  post := fun _ rb' =>
    ⌜rb'.x0 = BitVec.ofNat 64 data.length⌝ ∗
    ptsTo bufPtr dq data ∗ postIo

#derive_abi_frames stderrWriteFd2FullSpec

/-- Parametric contract for `unix::Stderr::write_all(_self, bufPtr, data.length)` (`112 + writeStack`):
    on `data = []` returns `0#64` with zero syscalls; on `0 < data.length < 2^63` calls
    `write(2, bufPtr, data.length)` once (which writes all bytes) and returns `0#64` (`Ok(())`). -/
@[expose] def unixStderrWriteAllParamSpec (writeStack : Nat) (bufPtr : BitVec 64) (dq : Dfrac)
    (data : List (BitVec 8)) (preIo postIo : SepProp) : AbiSpec where
  stackNeed := 112 + writeStack
  pre := fun rb =>
    ⌜rb.x1 = bufPtr ∧ rb.x2 = BitVec.ofNat 64 data.length ∧ data.length < 2 ^ 63 ∧
      (data = [] → preIo = postIo)⌝ ∗
    ptsTo bufPtr dq data ∗ preIo
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗ ptsTo bufPtr dq data ∗ postIo

#derive_abi_frames unixStderrWriteAllParamSpec

@[fn_spec "_RNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StderrNtNtBa_2io5Write9write_allBa_"]
theorem unix_stderr_write_all_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (writeStack : Nat) (bufPtr : BitVec 64) (dq : Dfrac)
    (data : List (BitVec 8)) (preIo postIo : SepProp)
    (hpl : unixStderrWriteAllPlacementOk pl)
    (hcode : ctx ⊢ unixStderrWriteAllCode pl)
    (hwrite : 0 < data.length →
      AbiCallOk onExit (pl.symAddr "write") ctx
        (stderrWriteFd2FullSpec writeStack bufPtr dq data preIo postIo)) :
    AbiCallOk onExit (pl.symAddr unixStderrWriteAllSym) ctx
      (unixStderrWriteAllParamSpec writeStack bufPtr dq data preIo postIo) := by
  obtain ⟨hsym, hven64⟩ := hpl
  unfold unixStderrWriteAllCode at hcode
  have hatom : ctx ⊢ CodeAtomLoaded unixStderrWriteAllAtom pl :=
    Entails.trans hcode (sepConj_elim_left _ _)
  have hgot : ctx ⊢ GotSlotFrozen pl (.sym osFunctionsSymStderr false) :=
    Entails.trans hcode (sepConj_elim_right _ _)
  have hgot_pts := ctx_dup_sym_got_stderr osFunctionsSymStderr hgot
  rw [hsym]
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [unixStderrWriteAllParamSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x1 = bufPtr ∧ rb0.x2 = BitVec.ofNat 64 data.length ∧ data.length < 2 ^ 63 ∧
        (data = [] → preIo = postIo)⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (112 + writeStack) ∗ ptsTo bufPtr dq data ∗ preIo))
    (by sep_perm) (Reaches.pure_left fun ⟨hx1, hx2, hlt63, hnil⟩ => ?_)
  refine Reaches.mono_pre (Entails.trans (sepConj_mono hgot_pts Entails.rfl) (by sep_perm)) ?_
  have hcode' : ctx ∗ ptsToU64 (pl.gotSlot (.sym osFunctionsSymStderr false)) .discarded
      (pl.symAddr osFunctionsSymStderr) ⊢ CodeAtomLoaded unixStderrWriteAllAtom pl :=
    Entails.trans (sepConj_elim_left _ _) hatom
  sym_stack_alloc 112
  sym_steps
  sym_branch hlen0
  · -- `data.length = 0`: return `0#64` immediately
    have hdata_nil : data = [] := by
      have h0 : (BitVec.ofNat 64 data.length).toNat = 0 := by
        rw [← hx2]; simpa using congrArg BitVec.toNat (beq_iff_eq.mp hlen0)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h0
      exact List.eq_nil_of_length_eq_zero h0
    rw [hnil hdata_nil]
    sym_steps
    sym_stack_free
    simp only [word64_readSlice_pair0, word64_readSlice_pair8]
    sym_ret!
  · -- `data.length > 0`: call `write(2, bufPtr, data.length)`
    have hpos : 0 < data.length := by
      by_cases hz : data.length = 0
      · exfalso; simp [hx2, hz] at hlen0
      · omega
    have hw := hwrite hpos
    dsimp only [stderrWriteFd2FullSpec] at hw
    sym_steps
    rw [hx1, hx2]
    sym_call (hw)
    apply Reaches.assert_pure (φ := rb_ret.x0 = BitVec.ofNat 64 data.length) (by sep_frame)
    intro hret0
    rw [hret0]
    sym_steps
    have hne_0 : BitVec.ofNat 64 data.length ≠ 0#64 := by
      intro heq
      have := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      have h0 : data.length = 0 := by simpa using this
      omega
    sym_branch hcmn
    · exfalso
      have heq : BitVec.ofNat 64 data.length + 1#64 = 0#64 := beq_iff_eq.mp hcmn
      have h0 := congrArg BitVec.toNat heq
      have hmod : data.length % 2 ^ 64 = data.length := Nat.mod_eq_of_lt (by omega)
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h0
      rw [hmod] at h0
      omega
    · sym_branch hcbz
      · exfalso; exact hne_0 (beq_iff_eq.mp hcbz)
      · sym_steps
        sym_branch hlo
        · exfalso
          have := BitVec.lt_def.mp (of_decide_eq_true hlo); omega
        · sym_steps
          sym_stack_free
          simp only [word64_readSlice_pair0, word64_readSlice_pair8]
          sym_ret!

/-! ## 2. `<&std::io::Stderr as Write>::write_all` (`520 B`) & `<std::io::Stderr as Write>::write_all` (`36 B`) -/

@[expose] def stderrRefWriteAllCode (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded stderrRefWriteAllAtom pl

instance instSepPersistentStderrRefWriteAllCode (pl : LinkPlacement) :
    SepPersistent (stderrRefWriteAllCode pl) := by
  unfold stderrRefWriteAllCode; infer_instance

@[expose] def stderrRefWriteAllPlacementOk (pl : LinkPlacement) : Prop :=
  pl.symAddr stderrRefWriteAllSym = pl.atomAddr stderrRefWriteAllAtom.id ∧
  pl.symAddr unixStderrWriteAllSym = pl.atomAddr unixStderrWriteAllAtom.id ∧
  pl.veneerAt stderrRefWriteAllAtom.id 0xc4 = none ∧
  pl.veneerAt stderrRefWriteAllAtom.id 0xf0 = none ∧
  pl.veneerAt stderrRefWriteAllAtom.id 0x158 = none

/-- Uncontended `ReentrantLock<RefCell<StderrRaw>>` ownership at `lockPtr` (unlocked, borrow = 0). -/
@[expose] def StderrLockIdle (lockPtr : BitVec 64) : SepProp :=
  ⌜lockPtr.toNat % 8 = 0⌝ ∗
  ptsToU64 lockPtr .full 0#64 ∗
  ptsToU32 (lockPtr + 8#64) .full 0#32 ∗
  ptsToU32 (lockPtr + 12#64) .full 0#32 ∗
  ptsToU64 (lockPtr + 16#64) .full 0#64

/-- Contract for `<&std::io::Stderr as Write>::write_all(selfRefPtr, bufPtr, data.length)`. -/
@[expose] def stderrRefWriteAllParamSpec (pl : LinkPlacement) (writeStack : Nat)
    (selfRefPtr stderrStructPtr lockPtr bufPtr tp tid : BitVec 64)
    (dqRef dqStd dqTp dqTid dqLse dq : Dfrac) (lseFlag : BitVec 8)
    (data : List (BitVec 8)) (preIo postIo : SepProp) : AbiSpec where
  stackNeed := 192 + writeStack
  pre := fun rb =>
    ⌜rb.x0 = selfRefPtr ∧ rb.x1 = bufPtr ∧ rb.x2 = BitVec.ofNat 64 data.length ∧
      tid ≠ 0#64 ∧ data.length < 2 ^ 63 ∧ (data = [] → preIo = postIo)⌝ ∗
    ptsToU64 selfRefPtr dqRef stderrStructPtr ∗
    ptsToU64 stderrStructPtr dqStd lockPtr ∗
    tpidrOwn dqTp tp ∗
    ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    StderrLockIdle lockPtr ∗
    ptsTo bufPtr dq data ∗ preIo
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    ptsToU64 selfRefPtr dqRef stderrStructPtr ∗
    ptsToU64 stderrStructPtr dqStd lockPtr ∗
    tpidrOwn dqTp tp ∗
    ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    StderrLockIdle lockPtr ∗
    ptsTo bufPtr dq data ∗ postIo

#derive_abi_frames stderrRefWriteAllParamSpec

@[fn_spec "_RNvXsp_NtNtCsiKaSbYLw9fL_3std2io5stdioRNtB5_6StderrNtB7_5Write9write_all"]
theorem stderr_ref_write_all_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (writeStack : Nat) (selfRefPtr stderrStructPtr lockPtr bufPtr tp tid : BitVec 64)
    (dqRef dqStd dqTp dqTid dqLse dq : Dfrac) (lseFlag : BitVec 8)
    (data : List (BitVec 8)) (preIo postIo : SepProp)
    (hpl : stderrRefWriteAllPlacementOk pl)
    (hcode : ctx ⊢ stderrRefWriteAllCode pl)
    (hcas4 : AbiCallOk onExit (pl.symAddr "__aarch64_cas4_acq") ctx
      (aarch64Cas4AcqSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 0#32))
    (hswp4 : AbiCallOk onExit (pl.symAddr "__aarch64_swp4_rel") ctx
      (aarch64Swp4RelSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 1#32))
    (hunix : AbiCallOk onExit (pl.symAddr unixStderrWriteAllSym) ctx
      (unixStderrWriteAllParamSpec writeStack bufPtr dq data preIo postIo)) :
    AbiCallOk onExit (pl.symAddr stderrRefWriteAllSym) ctx
      (stderrRefWriteAllParamSpec pl writeStack selfRefPtr stderrStructPtr lockPtr bufPtr tp tid
        dqRef dqStd dqTp dqTid dqLse dq lseFlag data preIo postIo) := by
  obtain ⟨hsym, hsym_unix, hven_c4, hven_f0, hven_158⟩ := hpl
  unfold stderrRefWriteAllCode at hcode
  rw [hsym]
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [stderrRefWriteAllParamSpec, StderrLockIdle]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = selfRefPtr ∧ rb0.x1 = bufPtr ∧ rb0.x2 = BitVec.ofNat 64 data.length ∧
        tid ≠ 0#64 ∧ data.length < 2 ^ 63 ∧ (data = [] → preIo = postIo)⌝ ∗
      (⌜lockPtr.toNat % 8 = 0⌝ ∗
        (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (192 + writeStack) ∗
          ptsToU64 selfRefPtr dqRef stderrStructPtr ∗
          ptsToU64 stderrStructPtr dqStd lockPtr ∗
          tpidrOwn dqTp tp ∗
          ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
          ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
          ptsToU64 lockPtr .full 0#64 ∗
          ptsToU32 (lockPtr + 8#64) .full 0#32 ∗
          ptsToU32 (lockPtr + 12#64) .full 0#32 ∗
          ptsToU64 (lockPtr + 16#64) .full 0#64 ∗
          ptsTo bufPtr dq data ∗ preIo)))
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hx2, htid_ne0, hlt63, hnil⟩ =>
      Reaches.pure_left fun hlock_al => ?_)
  have hlock8_al : (lockPtr + 8#64).toNat % 4 = 0 := by bv_omega
  rw [← hx0]
  sym_stack_alloc 80
  sym_steps
  sym_branch htid0
  · exfalso; exact htid_ne0 (beq_iff_eq.mp htid0)
  · sym_steps
    sym_branch howner_ne
    · sym_steps
      norm_regs
      sym_call (hcas4)
      simp only [← pure_sepConj_pure]
      apply Reaches.assert_pure (φ := rb_ret.x0 = (0#32).zeroExtend 64) (by sep_frame)
      intro hcas0
      rw [hcas0]
      sym_steps
      rw [hsym_unix] at hunix
      rw [hx1, hx2]
      sym_call (hunix)
      apply Reaches.assert_pure (φ := rb_ret.x0 = 0#64) (by sep_frame)
      intro hunix0
      rw [hunix0]
      sym_steps
      norm_regs
      sym_call (hswp4)
      simp only [← pure_sepConj_pure]
      apply Reaches.assert_pure (φ := rb_ret.x0 = (1#32).zeroExtend 64) (by sep_frame)
      intro hswp1
      rw [hswp1]
      sym_steps
      sym_stack_free
      simp only [word64_readSlice_pair0, word64_readSlice_pair8]
      sym_ret!
    · exfalso; exact htid_ne0 (by simpa [bne_iff_ne] using howner_ne)

@[expose] def stderrWriteAllCode (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded stderrWriteAllAtom pl

instance instSepPersistentStderrWriteAllCode (pl : LinkPlacement) :
    SepPersistent (stderrWriteAllCode pl) := by
  unfold stderrWriteAllCode; infer_instance

@[expose] def stderrWriteAllPlacementOk (pl : LinkPlacement) : Prop :=
  pl.symAddr stderrWriteAllSym = pl.atomAddr stderrWriteAllAtom.id ∧
  pl.veneerAt stderrWriteAllAtom.id 0x14 = none

/-- Contract for `<std::io::Stderr as Write>::write_all(stderrStructPtr, bufPtr, data.length)` (`36 B`). -/
@[expose] def stderrWriteAllParamSpec (pl : LinkPlacement) (writeStack : Nat)
    (stderrStructPtr lockPtr bufPtr tp tid : BitVec 64)
    (dqStd dqTp dqTid dqLse dq : Dfrac) (lseFlag : BitVec 8)
    (data : List (BitVec 8)) (preIo postIo : SepProp) : AbiSpec where
  stackNeed := 224 + writeStack
  pre := fun rb =>
    ⌜rb.x0 = stderrStructPtr ∧ rb.x1 = bufPtr ∧ rb.x2 = BitVec.ofNat 64 data.length ∧
      tid ≠ 0#64 ∧ data.length < 2 ^ 63 ∧ (data = [] → preIo = postIo)⌝ ∗
    ptsToU64 stderrStructPtr dqStd lockPtr ∗
    tpidrOwn dqTp tp ∗
    ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    StderrLockIdle lockPtr ∗
    ptsTo bufPtr dq data ∗ preIo
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    ptsToU64 stderrStructPtr dqStd lockPtr ∗
    tpidrOwn dqTp tp ∗
    ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    StderrLockIdle lockPtr ∗
    ptsTo bufPtr dq data ∗ postIo

#derive_abi_frames stderrWriteAllParamSpec

@[fn_spec "_RNvXso_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_6StderrNtB7_5Write9write_all"]
theorem stderr_write_all_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (writeStack : Nat) (stderrStructPtr lockPtr bufPtr tp tid : BitVec 64)
    (dqStd dqTp dqTid dqLse dq : Dfrac) (lseFlag : BitVec 8)
    (data : List (BitVec 8)) (preIo postIo : SepProp)
    (hpl : stderrWriteAllPlacementOk pl)
    (hcode : ctx ⊢ stderrWriteAllCode pl)
    (href : ∀ selfRefPtr : BitVec 64,
      AbiCallOk onExit (pl.symAddr stderrRefWriteAllSym) ctx
        (stderrRefWriteAllParamSpec pl writeStack selfRefPtr stderrStructPtr lockPtr bufPtr tp tid
          .full dqStd dqTp dqTid dqLse dq lseFlag data preIo postIo)) :
    AbiCallOk onExit (pl.symAddr stderrWriteAllSym) ctx
      (stderrWriteAllParamSpec pl writeStack stderrStructPtr lockPtr bufPtr tp tid
        dqStd dqTp dqTid dqLse dq lseFlag data preIo postIo) := by
  obtain ⟨hsym, hven14⟩ := hpl
  unfold stderrWriteAllCode at hcode
  rw [hsym]
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [stderrWriteAllParamSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = stderrStructPtr ∧ rb0.x1 = bufPtr ∧ rb0.x2 = BitVec.ofNat 64 data.length ∧
        tid ≠ 0#64 ∧ data.length < 2 ^ 63 ∧ (data = [] → preIo = postIo)⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (224 + writeStack) ∗
        ptsToU64 stderrStructPtr dqStd lockPtr ∗
        tpidrOwn dqTp tp ∗
        ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
        StderrLockIdle lockPtr ∗
        ptsTo bufPtr dq data ∗ preIo))
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hx2, htid_ne0, hlt63, hnil⟩ => ?_)
  sym_stack_alloc 32
  sym_steps
  have hcall := href (rb0.sp - 32#64 + 8#64)
  dsimp only [stderrRefWriteAllParamSpec] at hcall
  rw [hx0, hx1, hx2]
  sym_call (hcall)
  sym_steps
  sym_stack_free
  sym_ret!

end

end VerifiedLibraries.RustStd
