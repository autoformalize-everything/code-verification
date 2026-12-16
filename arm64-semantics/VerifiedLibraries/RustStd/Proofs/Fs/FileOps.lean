/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.RustStd.Proofs.Io.ErrorOsFunctions
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms

/-!
# `std::fs::File` & `BorrowedFd` Operations (`VerifiedLibraries.RustStd.Proofs.Fs.FileOps`)

Placement-generic `AtomSep` proofs for 4 core file-descriptor and `std::fs::File` atoms,
parametric over the underlying musl syscall contracts (`fcntl`, `read`, `readv`, `lseek`,
`__errno_location`) and `set_functions_inner`:
- `std::os::fd::owned::BorrowedFd::try_clone_to_owned`
- `<std::fs::File as std::io::Read>::read`
- `<std::fs::File as std::io::Read>::read_vectored`
- `<std::fs::File as std::io::Seek>::seek`
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust

private theorem ctx_dup_os_fn_got {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hgot : ctx ⊢ GotSlotFrozen pl (.sym "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS" false)) :
    ctx ⊢ ctx ∗
      ptsToU64 (pl.gotSlot (.sym "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS" false))
        .discarded (pl.symAddr "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS") := by
  refine Entails.trans (by sep_perm : ctx ⊢ ctx ∗ ctx) (sepConj_mono Entails.rfl (Entails.trans hgot ?_))
  unfold GotSlotFrozen
  have heq : Arm64.Obj.bytesLE 8
      (pl.targetBase (.sym "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS" false)) =
      leBytes64 (pl.symAddr "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS") := by
    simp only [LinkPlacement.targetBase]
    generalize pl.symAddr "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS" = v
    simp only [Arm64.Obj.bytesLE, leBytes64]
    congr 1 <;> bv_solve
  rw [heq]; exact Entails.rfl

public section

/-- Rust `io::Error` raw-OS-error representation packed into `u64`:
    tag `2` in low 32 bits, `errno` (`i32`) in high 32 bits. -/
@[expose] def packRawOsError (errno32 : BitVec 32) : BitVec 64 :=
  2#64 ||| ((BitVec.signExtend 64 errno32) <<< 32)

/-- Mutable `OS_FUNCTIONS` pointer slot updated lazily by `std::io::Error::last_os_error`. -/
@[expose] def OsFunctionsSlot (pl : LinkPlacement) : SepProp :=
  ∃ₛ curFn : BitVec 64,
    ptsToU64 (pl.symAddr "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS") .full curFn

/-- Exact `errno = err` ownership at thread pointer `tp`. -/
@[expose] def ErrnoAt (tp : BitVec 64) (err : BitVec 32) : SepProp :=
  tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full err

/-! ## 1. `BorrowedFd::try_clone_to_owned` -/

/-- Contract for `BorrowedFd::try_clone_to_owned(&self)` (16-byte sret in `x8`). -/
@[expose] def borrowedFdTryCloneSpec (fcntlStack : Nat) (fdPtr : BitVec 64) (dqFd : Dfrac) (fd32 : BitVec 32)
    (pl : LinkPlacement) (tp : BitVec 64) (ret32 err32 : BitVec 32)
    (preSys postSys : SepProp) : AbiSpec where
  stackNeed := 32 + fcntlStack
  pre := fun rb =>
    ⌜rb.x0 = fdPtr⌝ ∗
    ptsToU32 fdPtr dqFd fd32 ∗
    ptsToUninit rb.x8 16 ∗
    OsFunctionsSlot pl ∗
    preSys
  post := fun rb _ =>
    ptsToU32 fdPtr dqFd fd32 ∗
    OsFunctionsSlot pl ∗
    (if ret32 == -1#32 then
      ptsToU32 rb.x8 .full 1#32 ∗ ptsToUninit (rb.x8 + 4#64) 4 ∗
      ptsToU64 (rb.x8 + 8#64) .full (packRawOsError err32)
    else
      ptsToU32 rb.x8 .full 0#32 ∗ ptsToU32 (rb.x8 + 4#64) .full ret32 ∗
      ptsToUninit (rb.x8 + 8#64) 8) ∗
    ErrnoAt tp err32 ∗
    postSys

#derive_abi_frames borrowedFdTryCloneSpec

@[fn_spec "_RNvMs0_NtNtNtCsiKaSbYLw9fL_3std2os2fd5ownedNtB5_10BorrowedFd18try_clone_to_owned"]
theorem borrowed_fd_try_clone_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (fcntlStack : Nat) (fdPtr : BitVec 64) (dqFd : Dfrac) (fd32 : BitVec 32)
    (tp : BitVec 64) (ret32 err32 : BitVec 32) (preSys postSys : SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded rNvMs0_NtNtNtCsiKaSbYLw9fL_3std2os2fd5ownedNtB5_10BorrowedFd18try_clone_to_ownedAtom pl)
    (hgot : ctx ⊢ GotSlotFrozen pl (.sym "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS" false))
    (hfcntl : AbiCallOk onExit (pl.symAddr "fcntl") ctx
      { stackNeed := fcntlStack
        pre := fun rb =>
          ⌜rb.x0.truncate 32 = fd32 ∧ rb.x1.truncate 32 = 0x406#32 ∧ rb.x2.truncate 32 = 3#32⌝ ∗
          preSys
        post := fun _ rb' =>
          ⌜rb'.x0.truncate 32 = ret32⌝ ∗ ErrnoAt tp err32 ∗ postSys })
    (herrno : AbiCallOk onExit (pl.symAddr "__errno_location") ctx (errnoLocationSpec tp))
    (hset : ∀ oldVal, AbiCallOk onExit
      (pl.symAddr "_RNvNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions13set_functions19set_functions_inner")
      ctx
      (setOsFunctionsSpec
        (pl.gotSlot (.sym "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS" false))
        (pl.symAddr "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS")
        oldVal .discarded))
    (hven1c : pl.veneerAt rNvMs0_NtNtNtCsiKaSbYLw9fL_3std2os2fd5ownedNtB5_10BorrowedFd18try_clone_to_ownedAtom.id 0x1c = none)
    (hven38 : pl.veneerAt rNvMs0_NtNtNtCsiKaSbYLw9fL_3std2os2fd5ownedNtB5_10BorrowedFd18try_clone_to_ownedAtom.id 0x38 = none)
    (hven84 : pl.veneerAt rNvMs0_NtNtNtCsiKaSbYLw9fL_3std2os2fd5ownedNtB5_10BorrowedFd18try_clone_to_ownedAtom.id 0x84 = none) :
    AbiCallOk onExit
      (pl.atomAddr rNvMs0_NtNtNtCsiKaSbYLw9fL_3std2os2fd5ownedNtB5_10BorrowedFd18try_clone_to_ownedAtom.id)
      ctx
      (borrowedFdTryCloneSpec fcntlStack fdPtr dqFd fd32 pl tp ret32 err32 preSys postSys) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [borrowedFdTryCloneSpec, OsFunctionsSlot]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = fdPtr⌝ ∗
      ((∃ₛ curFn, ptsToU64 (pl.symAddr "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS") .full curFn) ∗
        (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (32 + fcntlStack) ∗
          ptsToU32 fdPtr dqFd fd32 ∗ ptsToUninit rb0.x8 16 ∗ preSys)))
    (by sep_perm) (Reaches.pure_left fun hx0 => Reaches.mono_pre (Entails.of_eq (sepExists_sepConj_left _ _)) (Reaches.exists_left fun curFn => ?_))
  rw [← hx0]
  sym_stack_alloc 32
  sym_steps
  sym_call (hfcntl)
  refine Reaches.mono_pre (P' := ⌜rb_ret.x0.truncate 32 = ret32⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun h_ret => ?_)
  sym_steps
  sym_branch herr
  · have hm1 : (ret32 == -1#32) = true := by
      rw [beq_iff_eq, ← h_ret]; bv_solve
    simp only [hm1, ↓reduceIte]
    dsimp only [ErrnoAt]
    have hcode_tp : ctx ∗ tpidrOwn .discarded tp ⊢
        CodeAtomLoaded rNvMs0_NtNtNtCsiKaSbYLw9fL_3std2os2fd5ownedNtB5_10BorrowedFd18try_clone_to_ownedAtom pl :=
      Entails.trans (sepConj_elim_left _ _) hcode
    sym_call (herrno)
    refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = tp - 0xa4#64⌝ ∗ _)
      (by sep_perm) (Reaches.pure_left fun h_ret_1 => ?_)
    rw [← h_ret_1]
    sym_steps
    sym_branch hne_fn
    · sym_steps
      refine Reaches.mono_pre
        (Entails.trans (sepConj_mono (ctx_dup_os_fn_got hgot) Entails.rfl) (by sep_perm)) ?_
      have hcode_got : ctx ∗
          ptsToU64 (pl.gotSlot (.sym "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS" false))
            .discarded (pl.symAddr "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS") ∗
          tpidrOwn .discarded tp ⊢
          CodeAtomLoaded rNvMs0_NtNtNtCsiKaSbYLw9fL_3std2os2fd5ownedNtB5_10BorrowedFd18try_clone_to_ownedAtom pl :=
        Entails.trans (sepConj_elim_left _ _) hcode
      sym_call (hset curFn)
      have hs1 : ptsToUninit rb0.x8 16 = ptsToUninit rb0.x8 4 ∗ ptsToUninit (rb0.x8 + 4#64) 12 :=
        ptsToUninit_split rb0.x8 4 12 (by omega)
      have hs2 : ptsToUninit (rb0.x8 + 4#64) 12 = ptsToUninit (rb0.x8 + 4#64) 4 ∗ ptsToUninit (rb0.x8 + 4#64 + 4#64) 8 :=
        ptsToUninit_split (rb0.x8 + 4#64) 4 8 (by omega)
      rw [hs1, hs2]
      have h8 : rb0.x8 + 4#64 + 4#64 = rb0.x8 + 8#64 := by bv_solve
      rw [h8]
      sym_steps
      sym_stack_free
      sym_ret!
      · refine Entails.trans ?_ (bupd_intro _)
        refine Entails.trans ?_ (sepExists_intro _ (pl.atomAddr std_fs_env_io_lanon_1699e6c0cf99637dfdb5a66151c647f0_71AtomId))
        exact Entails.trans (by sep_perm : _ ⊢ ptsToU64 _ .full _ ∗ _) (sepConj_elim_left _ _)
    · have hs1 : ptsToUninit rb0.x8 16 = ptsToUninit rb0.x8 4 ∗ ptsToUninit (rb0.x8 + 4#64) 12 :=
        ptsToUninit_split rb0.x8 4 12 (by omega)
      have hs2 : ptsToUninit (rb0.x8 + 4#64) 12 = ptsToUninit (rb0.x8 + 4#64) 4 ∗ ptsToUninit (rb0.x8 + 4#64 + 4#64) 8 :=
        ptsToUninit_split (rb0.x8 + 4#64) 4 8 (by omega)
      rw [hs1, hs2]
      have h8 : rb0.x8 + 4#64 + 4#64 = rb0.x8 + 8#64 := by bv_solve
      rw [h8]
      sym_steps
      sym_stack_free
      sym_ret!
      · refine Entails.trans ?_ (bupd_intro _)
        refine Entails.trans ?_ (sepExists_intro _ curFn)
        exact Entails.trans (by sep_perm : _ ⊢ ptsToU64 _ .full curFn ∗ _) (sepConj_elim_left _ _)
  · have hnm1 : (ret32 == -1#32) = false := by
      rw [beq_eq_false_iff_ne, ← h_ret]; intro h; rw [h] at herr; simp at herr
    simp only [hnm1, Bool.false_eq_true, ↓reduceIte]
    have hs1 : ptsToUninit rb0.x8 16 = ptsToUninit rb0.x8 8 ∗ ptsToUninit (rb0.x8 + 8#64) 8 :=
      ptsToUninit_split rb0.x8 8 8 (by omega)
    rw [hs1]
    sym_steps
    rw [h_ret]
    sym_stack_free
    sym_ret!
    · refine Entails.trans ?_ (bupd_intro _)
      refine Entails.trans ?_ (sepExists_intro _ curFn)
      exact Entails.trans (by sep_perm : _ ⊢ ptsToU64 _ .full curFn ∗ _) (sepConj_elim_left _ _)

/-! ## 2. `<std::fs::File as std::io::Read>::read` -/

/-- Contract for `<File as Read>::read(&mut self, buf)` returning `(x0, x1) : Result<usize, io::Error>`. -/
@[expose] def stdFileReadSpec (readStack : Nat) (fdPtr bufPtr bufLen : BitVec 64)
    (dqFd : Dfrac) (fd32 : BitVec 32) (pl : LinkPlacement) (tp : BitVec 64)
    (ret64 : BitVec 64) (err32 : BitVec 32) (preSys postSys : SepProp) : AbiSpec where
  stackNeed := 32 + readStack
  pre := fun rb =>
    ⌜rb.x0 = fdPtr ∧ rb.x1 = bufPtr ∧ rb.x2 = bufLen⌝ ∗
    ptsToU32 fdPtr dqFd fd32 ∗
    OsFunctionsSlot pl ∗
    preSys
  post := fun _ rb' =>
    ⌜rb'.x0 = (if ret64 == -1#64 then 1#64 else 0#64) ∧
      rb'.x1 = (if ret64 == -1#64 then packRawOsError err32 else ret64)⌝ ∗
    ptsToU32 fdPtr dqFd fd32 ∗
    OsFunctionsSlot pl ∗
    ErrnoAt tp err32 ∗
    postSys

#derive_abi_frames stdFileReadSpec

@[fn_spec "_RNvXsa_NtCsiKaSbYLw9fL_3std2fsNtB5_4FileNtNtB7_2io4Read4read"]
theorem std_file_read_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (readStack : Nat) (fdPtr bufPtr bufLen : BitVec 64)
    (dqFd : Dfrac) (fd32 : BitVec 32) (tp : BitVec 64)
    (ret64 : BitVec 64) (err32 : BitVec 32) (preSys postSys : SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded rNvXsa_NtCsiKaSbYLw9fL_3std2fsNtB5_4FileNtNtB7_2io4Read4readAtom pl)
    (hgot : ctx ⊢ GotSlotFrozen pl (.sym "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS" false))
    (hread : AbiCallOk onExit (pl.symAddr "read") ctx
      { stackNeed := readStack
        pre := fun rb => ⌜rb.x0.truncate 32 = fd32 ∧ rb.x1 = bufPtr ∧ rb.x2 = bufLen⌝ ∗ preSys
        post := fun _ rb' => ⌜rb'.x0 = ret64⌝ ∗ ErrnoAt tp err32 ∗ postSys })
    (herrno : AbiCallOk onExit (pl.symAddr "__errno_location") ctx (errnoLocationSpec tp))
    (hset : ∀ oldVal, AbiCallOk onExit
      (pl.symAddr "_RNvNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions13set_functions19set_functions_inner")
      ctx
      (setOsFunctionsSpec
        (pl.gotSlot (.sym "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS" false))
        (pl.symAddr "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS")
        oldVal .discarded))
    (hven10 : pl.veneerAt rNvXsa_NtCsiKaSbYLw9fL_3std2fsNtB5_4FileNtNtB7_2io4Read4readAtom.id 0x10 = none)
    (hven38 : pl.veneerAt rNvXsa_NtCsiKaSbYLw9fL_3std2fsNtB5_4FileNtNtB7_2io4Read4readAtom.id 0x38 = none)
    (hven80 : pl.veneerAt rNvXsa_NtCsiKaSbYLw9fL_3std2fsNtB5_4FileNtNtB7_2io4Read4readAtom.id 0x80 = none) :
    AbiCallOk onExit
      (pl.atomAddr rNvXsa_NtCsiKaSbYLw9fL_3std2fsNtB5_4FileNtNtB7_2io4Read4readAtom.id)
      ctx
      (stdFileReadSpec readStack fdPtr bufPtr bufLen dqFd fd32 pl tp ret64 err32 preSys postSys) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [stdFileReadSpec, OsFunctionsSlot]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = fdPtr ∧ rb0.x1 = bufPtr ∧ rb0.x2 = bufLen⌝ ∗
      ((∃ₛ curFn, ptsToU64 (pl.symAddr "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS") .full curFn) ∗
        (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (32 + readStack) ∗
          ptsToU32 fdPtr dqFd fd32 ∗ preSys)))
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hx2⟩ => Reaches.mono_pre (Entails.of_eq (sepExists_sepConj_left _ _)) (Reaches.exists_left fun curFn => ?_))
  rw [← hx0]
  sym_stack_alloc 32
  sym_steps
  sym_call (hread)
  refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = ret64⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun h_ret => ?_)
  sym_steps
  sym_branch herr
  · have hm1 : ret64 = -1#64 := by rw [← h_ret]; bv_solve
    dsimp only [ErrnoAt]
    have hcode_tp : ctx ∗ tpidrOwn .discarded tp ⊢
        CodeAtomLoaded rNvXsa_NtCsiKaSbYLw9fL_3std2fsNtB5_4FileNtNtB7_2io4Read4readAtom pl :=
      Entails.trans (sepConj_elim_left _ _) hcode
    sym_call (herrno)
    refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = tp - 0xa4#64⌝ ∗ _)
      (by sep_perm) (Reaches.pure_left fun h_ret_1 => ?_)
    rw [← h_ret_1]
    sym_steps
    sym_branch hne_fn
    · sym_steps
      refine Reaches.mono_pre
        (Entails.trans (sepConj_mono (ctx_dup_os_fn_got hgot) Entails.rfl) (by sep_perm)) ?_
      have hcode_got : ctx ∗
          ptsToU64 (pl.gotSlot (.sym "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS" false))
            .discarded (pl.symAddr "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS") ∗
          tpidrOwn .discarded tp ⊢
          CodeAtomLoaded rNvXsa_NtCsiKaSbYLw9fL_3std2fsNtB5_4FileNtNtB7_2io4Read4readAtom pl :=
        Entails.trans (sepConj_elim_left _ _) hcode
      sym_call (hset curFn)
      sym_steps
      sym_stack_free
      sym_ret!
      · rw [hm1]; exact ⟨by rw [h_ret, hm1]; decide, rfl⟩
      · refine Entails.trans ?_ (bupd_intro _)
        refine Entails.trans ?_ (sepExists_intro _ (pl.atomAddr std_fs_env_io_lanon_1699e6c0cf99637dfdb5a66151c647f0_71AtomId))
        exact Entails.trans (by sep_perm : _ ⊢ ptsToU64 _ .full _ ∗ _) (sepConj_elim_left _ _)
    · sym_steps
      sym_stack_free
      sym_ret!
      · rw [hm1]; exact ⟨by rw [h_ret, hm1]; decide, rfl⟩
      · refine Entails.trans ?_ (bupd_intro _)
        refine Entails.trans ?_ (sepExists_intro _ curFn)
        exact Entails.trans (by sep_perm : _ ⊢ ptsToU64 _ .full curFn ∗ _) (sepConj_elim_left _ _)
  · have hnm1 : (ret64 == -1#64) = false := by
      rw [beq_eq_false_iff_ne, ← h_ret]; intro h; rw [h] at herr; simp at herr
    sym_steps
    sym_stack_free
    sym_ret!
    · refine Entails.trans ?_ (bupd_intro _)
      refine Entails.trans ?_ (sepExists_intro _ curFn)
      exact Entails.trans (by sep_perm : _ ⊢ ptsToU64 _ .full curFn ∗ _) (sepConj_elim_left _ _)

/-! ## 3. `<std::fs::File as std::io::Read>::read_vectored` -/

/-- Contract for `<File as Read>::read_vectored(&mut self, bufs)` clamping `iovcnt` to `1024`. -/
@[expose] def stdFileReadVectoredSpec (readvStack : Nat) (fdPtr iovPtr iovCnt : BitVec 64)
    (dqFd : Dfrac) (fd32 : BitVec 32) (pl : LinkPlacement) (tp : BitVec 64)
    (ret64 : BitVec 64) (err32 : BitVec 32) (preSys postSys : SepProp) : AbiSpec where
  stackNeed := 32 + readvStack
  pre := fun rb =>
    ⌜rb.x0 = fdPtr ∧ rb.x1 = iovPtr ∧ rb.x2 = iovCnt⌝ ∗
    ptsToU32 fdPtr dqFd fd32 ∗
    OsFunctionsSlot pl ∗
    preSys
  post := fun _ rb' =>
    ⌜rb'.x0 = (if ret64 == -1#64 then 1#64 else 0#64) ∧
      rb'.x1 = (if ret64 == -1#64 then packRawOsError err32 else ret64)⌝ ∗
    ptsToU32 fdPtr dqFd fd32 ∗
    OsFunctionsSlot pl ∗
    ErrnoAt tp err32 ∗
    postSys

#derive_abi_frames stdFileReadVectoredSpec

@[fn_spec "_RNvXsa_NtCsiKaSbYLw9fL_3std2fsNtB5_4FileNtNtB7_2io4Read13read_vectored"]
theorem std_file_read_vectored_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (readvStack : Nat) (fdPtr iovPtr iovCnt : BitVec 64)
    (dqFd : Dfrac) (fd32 : BitVec 32) (tp : BitVec 64)
    (ret64 : BitVec 64) (err32 : BitVec 32) (preSys postSys : SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded rNvXsa_NtCsiKaSbYLw9fL_3std2fsNtB5_4FileNtNtB7_2io4Read13read_vectoredAtom pl)
    (hgot : ctx ⊢ GotSlotFrozen pl (.sym "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS" false))
    (hreadv : AbiCallOk onExit (pl.symAddr "readv") ctx
      { stackNeed := readvStack
        pre := fun rb =>
          ⌜rb.x0.truncate 32 = fd32 ∧ rb.x1 = iovPtr ∧
            rb.x2 = (if iovCnt < 0x400#64 then iovCnt else 0x400#64)⌝ ∗
          preSys
        post := fun _ rb' => ⌜rb'.x0 = ret64⌝ ∗ ErrnoAt tp err32 ∗ postSys })
    (herrno : AbiCallOk onExit (pl.symAddr "__errno_location") ctx (errnoLocationSpec tp))
    (hset : ∀ oldVal, AbiCallOk onExit
      (pl.symAddr "_RNvNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions13set_functions19set_functions_inner")
      ctx
      (setOsFunctionsSpec
        (pl.gotSlot (.sym "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS" false))
        (pl.symAddr "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS")
        oldVal .discarded))
    (hven1c : pl.veneerAt rNvXsa_NtCsiKaSbYLw9fL_3std2fsNtB5_4FileNtNtB7_2io4Read13read_vectoredAtom.id 0x1c = none)
    (hven44 : pl.veneerAt rNvXsa_NtCsiKaSbYLw9fL_3std2fsNtB5_4FileNtNtB7_2io4Read13read_vectoredAtom.id 0x44 = none)
    (hven8c : pl.veneerAt rNvXsa_NtCsiKaSbYLw9fL_3std2fsNtB5_4FileNtNtB7_2io4Read13read_vectoredAtom.id 0x8c = none) :
    AbiCallOk onExit
      (pl.atomAddr rNvXsa_NtCsiKaSbYLw9fL_3std2fsNtB5_4FileNtNtB7_2io4Read13read_vectoredAtom.id)
      ctx
      (stdFileReadVectoredSpec readvStack fdPtr iovPtr iovCnt dqFd fd32 pl tp ret64 err32 preSys postSys) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [stdFileReadVectoredSpec, OsFunctionsSlot]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = fdPtr ∧ rb0.x1 = iovPtr ∧ rb0.x2 = iovCnt⌝ ∗
      ((∃ₛ curFn, ptsToU64 (pl.symAddr "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS") .full curFn) ∗
        (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (32 + readvStack) ∗
          ptsToU32 fdPtr dqFd fd32 ∗ preSys)))
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hx2⟩ => Reaches.mono_pre (Entails.of_eq (sepExists_sepConj_left _ _)) (Reaches.exists_left fun curFn => ?_))
  rw [← hx0]
  sym_stack_alloc 32
  sym_steps
  rw [hx2]
  have hiov_clamp : (if decide (iovCnt < 1024#64) = true then iovCnt else BitVec.zeroExtend 64 (BitVec.truncate 32 1024#64)) =
      (if iovCnt < 0x400#64 then iovCnt else 0x400#64) := by
    by_cases hlt : iovCnt < 0x400#64
    · simp only [show iovCnt < 1024#64 from hlt, decide_true, ↓reduceIte]
    · simp only [show ¬(iovCnt < 1024#64) from hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      rfl
  rw [hiov_clamp]
  sym_call (hreadv)
  refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = ret64⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun h_ret => ?_)
  sym_steps
  sym_branch herr
  · have hm1 : ret64 = -1#64 := by rw [← h_ret]; bv_solve
    dsimp only [ErrnoAt]
    have hcode_tp : ctx ∗ tpidrOwn .discarded tp ⊢
        CodeAtomLoaded rNvXsa_NtCsiKaSbYLw9fL_3std2fsNtB5_4FileNtNtB7_2io4Read13read_vectoredAtom pl :=
      Entails.trans (sepConj_elim_left _ _) hcode
    sym_call (herrno)
    refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = tp - 0xa4#64⌝ ∗ _)
      (by sep_perm) (Reaches.pure_left fun h_ret_1 => ?_)
    rw [← h_ret_1]
    sym_steps
    sym_branch hne_fn
    · sym_steps
      refine Reaches.mono_pre
        (Entails.trans (sepConj_mono (ctx_dup_os_fn_got hgot) Entails.rfl) (by sep_perm)) ?_
      have hcode_got : ctx ∗
          ptsToU64 (pl.gotSlot (.sym "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS" false))
            .discarded (pl.symAddr "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS") ∗
          tpidrOwn .discarded tp ⊢
          CodeAtomLoaded rNvXsa_NtCsiKaSbYLw9fL_3std2fsNtB5_4FileNtNtB7_2io4Read13read_vectoredAtom pl :=
        Entails.trans (sepConj_elim_left _ _) hcode
      sym_call (hset curFn)
      sym_steps
      sym_stack_free
      sym_ret!
      · rw [hm1]; exact ⟨by rw [h_ret, hm1]; decide, rfl⟩
      · refine Entails.trans ?_ (bupd_intro _)
        refine Entails.trans ?_ (sepExists_intro _ (pl.atomAddr std_fs_env_io_lanon_1699e6c0cf99637dfdb5a66151c647f0_71AtomId))
        exact Entails.trans (by sep_perm : _ ⊢ ptsToU64 _ .full _ ∗ _) (sepConj_elim_left _ _)
    · sym_steps
      sym_stack_free
      sym_ret!
      · rw [hm1]; exact ⟨by rw [h_ret, hm1]; decide, rfl⟩
      · refine Entails.trans ?_ (bupd_intro _)
        refine Entails.trans ?_ (sepExists_intro _ curFn)
        exact Entails.trans (by sep_perm : _ ⊢ ptsToU64 _ .full curFn ∗ _) (sepConj_elim_left _ _)
  · have hnm1 : (ret64 == -1#64) = false := by
      rw [beq_eq_false_iff_ne, ← h_ret]; intro h; rw [h] at herr; simp at herr
    sym_steps
    sym_stack_free
    sym_ret!
    · refine Entails.trans ?_ (bupd_intro _)
      refine Entails.trans ?_ (sepExists_intro _ curFn)
      exact Entails.trans (by sep_perm : _ ⊢ ptsToU64 _ .full curFn ∗ _) (sepConj_elim_left _ _)

/-! ## 4. `<std::fs::File as std::io::Seek>::seek` -/

/-- Linux `whence` value looked up from `File::seek`'s switch table (`0 -> 0`, `1 -> 2`, `2 -> 1`). -/
@[expose] def seekWhenceOfTag (tag : BitVec 64) : BitVec 32 :=
  word32OfBytesLE lswitch_table_RNvXsc_NtCsiKaSbYLw9fL_3std2fsNtB5_4FileNtNtB7_2io4Seek4seekAtom.bytes
    (4 * tag.toNat)

/-- Contract for `<File as Seek>::seek(&mut self, pos : SeekFrom)` (`tag ∈ {0, 1, 2}`). -/
@[expose] def stdFileSeekSpec (lseekStack : Nat) (fdPtr seekTag seekOff : BitVec 64)
    (dqFd : Dfrac) (fd32 : BitVec 32) (pl : LinkPlacement) (tp : BitVec 64)
    (ret64 : BitVec 64) (err32 : BitVec 32) (preSys postSys : SepProp) : AbiSpec where
  stackNeed := 32 + lseekStack
  pre := fun rb =>
    ⌜rb.x0 = fdPtr ∧ rb.x1 = seekTag ∧ rb.x2 = seekOff ∧
      (seekTag = 0#64 ∨ seekTag = 1#64 ∨ seekTag = 2#64)⌝ ∗
    ptsToU32 fdPtr dqFd fd32 ∗
    OsFunctionsSlot pl ∗
    preSys
  post := fun _ rb' =>
    ⌜rb'.x0 = (if ret64 == -1#64 then 1#64 else 0#64) ∧
      rb'.x1 = (if ret64 == -1#64 then packRawOsError err32 else ret64)⌝ ∗
    ptsToU32 fdPtr dqFd fd32 ∗
    OsFunctionsSlot pl ∗
    ErrnoAt tp err32 ∗
    postSys

#derive_abi_frames stdFileSeekSpec

@[fn_spec "_RNvXsc_NtCsiKaSbYLw9fL_3std2fsNtB5_4FileNtNtB7_2io4Seek4seek"]
theorem std_file_seek_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (lseekStack : Nat) (fdPtr seekTag seekOff : BitVec 64)
    (dqFd : Dfrac) (fd32 : BitVec 32) (tp : BitVec 64)
    (ret64 : BitVec 64) (err32 : BitVec 32) (preSys postSys : SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded rNvXsc_NtCsiKaSbYLw9fL_3std2fsNtB5_4FileNtNtB7_2io4Seek4seekAtom pl)
    (htbl : ctx ⊢ RODataAtomLoaded lswitch_table_RNvXsc_NtCsiKaSbYLw9fL_3std2fsNtB5_4FileNtNtB7_2io4Seek4seekAtom pl)
    (hgot : ctx ⊢ GotSlotFrozen pl (.sym "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS" false))
    (hlseek : AbiCallOk onExit (pl.symAddr "lseek") ctx
      { stackNeed := lseekStack
        pre := fun rb =>
          ⌜rb.x0.truncate 32 = fd32 ∧ rb.x1 = seekOff ∧
            rb.x2.truncate 32 = seekWhenceOfTag seekTag⌝ ∗
          preSys
        post := fun _ rb' => ⌜rb'.x0 = ret64⌝ ∗ ErrnoAt tp err32 ∗ postSys })
    (herrno : AbiCallOk onExit (pl.symAddr "__errno_location") ctx (errnoLocationSpec tp))
    (hset : ∀ oldVal, AbiCallOk onExit
      (pl.symAddr "_RNvNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions13set_functions19set_functions_inner")
      ctx
      (setOsFunctionsSpec
        (pl.gotSlot (.sym "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS" false))
        (pl.symAddr "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS")
        oldVal .discarded))
    (hven24 : pl.veneerAt rNvXsc_NtCsiKaSbYLw9fL_3std2fsNtB5_4FileNtNtB7_2io4Seek4seekAtom.id 0x24 = none)
    (hven4c : pl.veneerAt rNvXsc_NtCsiKaSbYLw9fL_3std2fsNtB5_4FileNtNtB7_2io4Seek4seekAtom.id 0x4c = none)
    (hven94 : pl.veneerAt rNvXsc_NtCsiKaSbYLw9fL_3std2fsNtB5_4FileNtNtB7_2io4Seek4seekAtom.id 0x94 = none) :
    AbiCallOk onExit
      (pl.atomAddr rNvXsc_NtCsiKaSbYLw9fL_3std2fsNtB5_4FileNtNtB7_2io4Seek4seekAtom.id)
      ctx
      (stdFileSeekSpec lseekStack fdPtr seekTag seekOff dqFd fd32 pl tp ret64 err32 preSys postSys) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [stdFileSeekSpec, OsFunctionsSlot]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = fdPtr ∧ rb0.x1 = seekTag ∧ rb0.x2 = seekOff ∧
        (seekTag = 0#64 ∨ seekTag = 1#64 ∨ seekTag = 2#64)⌝ ∗
      ((∃ₛ curFn, ptsToU64 (pl.symAddr "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS") .full curFn) ∗
        (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (32 + lseekStack) ∗
          ptsToU32 fdPtr dqFd fd32 ∗ preSys)))
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hx2, htag⟩ => Reaches.mono_pre (Entails.of_eq (sepExists_sepConj_left _ _)) (Reaches.exists_left fun curFn => ?_))
  rw [← hx0]
  rcases htag with rfl | rfl | rfl <;>
  · sym_stack_alloc 32
    sym_steps
    rw [hx1]
    sym_steps
    sym_call (hlseek)
    refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = ret64⌝ ∗ _)
      (by sep_perm) (Reaches.pure_left fun h_ret => ?_)
    sym_steps
    sym_branch herr
    · have hm1 : ret64 = -1#64 := by rw [← h_ret]; bv_solve
      dsimp only [ErrnoAt]
      have hcode_tp : ctx ∗ tpidrOwn .discarded tp ⊢
          CodeAtomLoaded rNvXsc_NtCsiKaSbYLw9fL_3std2fsNtB5_4FileNtNtB7_2io4Seek4seekAtom pl :=
        Entails.trans (sepConj_elim_left _ _) hcode
      sym_call (herrno)
      refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = tp - 0xa4#64⌝ ∗ _)
        (by sep_perm) (Reaches.pure_left fun h_ret_1 => ?_)
      rw [← h_ret_1]
      sym_steps
      sym_branch hne_fn
      · sym_steps
        refine Reaches.mono_pre
          (Entails.trans (sepConj_mono (ctx_dup_os_fn_got hgot) Entails.rfl) (by sep_perm)) ?_
        have hcode_got : ctx ∗
            ptsToU64 (pl.gotSlot (.sym "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS" false))
              .discarded (pl.symAddr "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS") ∗
            tpidrOwn .discarded tp ⊢
            CodeAtomLoaded rNvXsc_NtCsiKaSbYLw9fL_3std2fsNtB5_4FileNtNtB7_2io4Seek4seekAtom pl :=
          Entails.trans (sepConj_elim_left _ _) hcode
        sym_call (hset curFn)
        sym_steps
        sym_stack_free
        sym_ret!
        · rw [hm1]; exact ⟨by rw [h_ret, hm1]; decide, rfl⟩
        · refine Entails.trans ?_ (bupd_intro _)
          refine Entails.trans ?_ (sepExists_intro _ (pl.atomAddr std_fs_env_io_lanon_1699e6c0cf99637dfdb5a66151c647f0_71AtomId))
          exact Entails.trans (by sep_perm : _ ⊢ ptsToU64 _ .full _ ∗ _) (sepConj_elim_left _ _)
      · sym_steps
        sym_stack_free
        sym_ret!
        · rw [hm1]; exact ⟨by rw [h_ret, hm1]; decide, rfl⟩
        · refine Entails.trans ?_ (bupd_intro _)
          refine Entails.trans ?_ (sepExists_intro _ curFn)
          exact Entails.trans (by sep_perm : _ ⊢ ptsToU64 _ .full curFn ∗ _) (sepConj_elim_left _ _)
    · have hnm1 : (ret64 == -1#64) = false := by
        rw [beq_eq_false_iff_ne, ← h_ret]; intro h; rw [h] at herr; simp at herr
      sym_steps
      sym_stack_free
      sym_ret!
      · refine Entails.trans ?_ (bupd_intro _)
        refine Entails.trans ?_ (sepExists_intro _ curFn)
        exact Entails.trans (by sep_perm : _ ⊢ ptsToU64 _ .full curFn ∗ _) (sepConj_elim_left _ _)

end

end VerifiedLibraries.RustStd
