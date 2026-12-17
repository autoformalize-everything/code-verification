/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.RustStd.Proofs.Fs.FileOps
public import VerifiedLibraries.RustStd.Proofs.Ffi.CStrFromBytes
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms

/-!
# `std::fs::OpenOptions` & `File::open_c` (`VerifiedLibraries.RustStd.Proofs.Fs.Open`)

Placement-generic `AtomSep` specifications for 4 file-open atoms:
1. `std::sys::fs::unix::File::open_c` (read-only `OpenOptions` Ok + non-`EINTR` Err paths)
2. `std::sys::fs::unix::File::open::{closure#0}` (tail-jump adapter to `File::open_c`)
3. `std::sys::helpers::small_c_string::run_with_cstr_allocating<File>` (`Ok` + existential-pointer paths)
4. `std::fs::OpenOptions::_open` (stack-buffer fast path `len ≤ 383`, heap fallback `len > 383`, and unified spec)
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust

/-! ## Atom Aliases & Private Helpers -/

public abbrev fileOpenCAtom : CodeAtom :=
  std_fs_env_io_rNvMsi_NtNtNtCsiKaSbYLw9fL_3std3sys2fs4unixNtB5_4File6open_cAtom

public abbrev fileOpenClosureAtom : CodeAtom :=
  rNCNvMsi_NtNtNtCsiKaSbYLw9fL_3std3sys2fs4unixNtB7_4File4open0BdAtom

public abbrev runWithCstrFileAtom : CodeAtom :=
  rINvNtNtNtCsiKaSbYLw9fL_3std3sys7helpers14small_c_string24run_with_cstr_allocatingNtNtNtB6_2fs4unix4FileEB8Atom

public abbrev openOptionsOpenAtom : CodeAtom :=
  rNvMsj_NtCsiKaSbYLw9fL_3std2fsNtB5_11OpenOptions5_openAtom

public abbrev osFnTable71AtomId : AtomId :=
  std_fs_env_io_lanon_1699e6c0cf99637dfdb5a66151c647f0_71AtomId

public abbrev nulErrConst74AtomId : AtomId :=
  std_fs_env_io_lanon_1699e6c0cf99637dfdb5a66151c647f0_74AtomId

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

private theorem uninit_of_ptsTo_fs {onExit : ProcessOutcome → Prop} {pc addr : BitVec 64}
    {bs : List (BitVec 8)} {n : Nat} {P R : SepProp} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ptsTo addr .full bs ∗ R) (hlen : bs.length = n)
    (h : Reaches onExit pc (ptsToUninit addr n ∗ R) post) : Reaches onExit pc P post := by
  subst hlen
  exact Reaches.bupd_left (Entails.trans hperm
    (Entails.trans (sepConj_mono (ptsTo_uninit_of_full addr bs) Entails.rfl) (bupd_frame_r _ _))) h

private theorem uninit_of_ptsToU64_fs {onExit : ProcessOutcome → Prop} {pc addr : BitVec 64}
    {v : BitVec 64} {P R : SepProp} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ptsToU64 addr .full v ∗ R)
    (h : Reaches onExit pc (ptsToUninit addr 8 ∗ R) post) : Reaches onExit pc P post :=
  uninit_of_ptsTo_fs (addr := addr) (bs := leBytes64 v) (n := 8) hperm rfl h

private theorem uninit_of_ptsToU32_fs {onExit : ProcessOutcome → Prop} {pc addr : BitVec 64}
    {v : BitVec 32} {P R : SepProp} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ptsToU32 addr .full v ∗ R)
    (h : Reaches onExit pc (ptsToUninit addr 4 ∗ R) post) : Reaches onExit pc P post :=
  uninit_of_ptsTo_fs (addr := addr) (bs := leBytes32 v) (n := 4) hperm rfl h

private theorem ctx_dup_os_fn_got_open {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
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

/-- `std::fs::OpenOptions` struct layout for read-only `File::open` (`read = true`, all other
    boolean flags `false`, `custom_flags`, `mode`). -/
@[expose] def OpenOptionsReadOnly (optsPtr : BitVec 64) (dq : Dfrac)
    (customFlags mode : BitVec 32) : SepProp :=
  ptsToU32 optsPtr dq customFlags ∗
  ptsToU32 (optsPtr + 4#64) dq mode ∗
  ptsToU8 (optsPtr + 8#64) dq 1#8 ∗
  ptsToU8 (optsPtr + 9#64) dq 0#8 ∗
  ptsToU8 (optsPtr + 10#64) dq 0#8 ∗
  ptsToU8 (optsPtr + 11#64) dq 0#8 ∗
  ptsToU8 (optsPtr + 12#64) dq 0#8 ∗
  ptsToU8 (optsPtr + 13#64) dq 0#8

/-- Rust `io::Result<File>` (`16 B`) written to `outPtr`:
    - `Ok(fd)` (`isErr = false`): `[outPtr] = 0#32`, `[outPtr + 4] = fd`, `[outPtr + 8..16)` uninit
    - `Err(errRepr)` (`isErr = true`): `[outPtr] = 1#32`, `[outPtr + 4..8)` uninit, `[outPtr + 8] = errRepr`. -/
@[expose] def IoResultFileOut (outPtr : BitVec 64) (res : Sum (BitVec 32) (BitVec 64)) : SepProp :=
  match res with
  | .inl fd =>
    ptsToU32 outPtr .full 0#32 ∗ ptsToU32 (outPtr + 4#64) .full fd ∗ ptsToUninit (outPtr + 8#64) 8
  | .inr errRepr =>
    ptsToU32 outPtr .full 1#32 ∗ ptsToUninit (outPtr + 4#64) 4 ∗ ptsToU64 (outPtr + 8#64) .full errRepr

/-- Address of the static `Error` constant for interior NUL bytes (`InvalidInput`). -/
@[expose] def nulErrReprAddr (pl : LinkPlacement) : BitVec 64 := pl.atomAddr nulErrConst74AtomId

/-- Address of the `std::io::error::os_functions` vtable (`std_fs_env_io_lanon_..._71`). -/
@[expose] def osFnTableAddr (pl : LinkPlacement) : BitVec 64 := pl.atomAddr osFnTable71AtomId

/-! ## 1. `std::sys::fs::unix::File::open_c` -/

abbrev fileOpenCSym : String :=
  "_RNvMsi_NtNtNtCsiKaSbYLw9fL_3std3sys2fs4unixNtB5_4File6open_c"

@[expose] def fileOpenCCode (pl : LinkPlacement) : SepProp := CodeAtomLoaded fileOpenCAtom pl

instance fileOpenCCode_persistent (pl : LinkPlacement) : SepPersistent (fileOpenCCode pl) :=
  inferInstanceAs (SepPersistent (CodeAtomLoaded fileOpenCAtom pl))

@[expose] def fileOpenCPlacementOk (pl : LinkPlacement) : Prop :=
  pl.symAddr fileOpenCSym = pl.atomAddr fileOpenCAtom.id ∧
  pl.veneerAt fileOpenCAtom.id 0x118 = none ∧
  pl.veneerAt fileOpenCAtom.id 0x124 = none ∧
  pl.veneerAt fileOpenCAtom.id 0x138 = none ∧
  pl.veneerAt fileOpenCAtom.id 0x154 = none

/-- Effective open flags computed by `File::open_c` for read-only `OpenOptions`. -/
@[expose] def openCReadOnlyFlags (customFlags : BitVec 32) : BitVec 32 :=
  (customFlags &&& 0xffd7fffc#32) ||| 0x80000#32

/-- Contract for `File::open_c(outPtr, cstrPtr, optsPtr)` on read-only `OpenOptions`
    (both `Ok(fd)` when `ret32 ≠ -1` and non-`EINTR` `Err(rawOsError err32)` when `ret32 = -1`). -/
@[expose] def fileOpenCReadOnlySpec (innerStack : Nat) (pl : LinkPlacement)
    (outPtr cstrPtr optsPtr : BitVec 64) (dqOpts : Dfrac)
    (customFlags mode : BitVec 32) (tp : BitVec 64) (ret32 err32 : BitVec 32)
    (preSys postSys : SepProp) : AbiSpec where
  stackNeed := 80 + innerStack
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ rb.x1 = cstrPtr ∧ rb.x2 = optsPtr⌝ ∗
    ptsToUninit outPtr 16 ∗
    OpenOptionsReadOnly optsPtr dqOpts customFlags mode ∗
    (∃ₛ curFn, ptsToU64 (pl.symAddr "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS") .full curFn) ∗
    preSys
  post := fun _ _ =>
    OpenOptionsReadOnly optsPtr dqOpts customFlags mode ∗
    (∃ₛ curFn, ptsToU64 (pl.symAddr "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS") .full curFn) ∗
    IoResultFileOut outPtr (if ret32 == -1#32 then .inr (packRawOsError err32) else .inl ret32) ∗
    (if ret32 == -1#32 then tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full err32 else emp) ∗
    postSys

#derive_abi_frames fileOpenCReadOnlySpec

@[fn_spec "_RNvMsi_NtNtNtCsiKaSbYLw9fL_3std3sys2fs4unixNtB5_4File6open_c"]
theorem file_open_c_readonly_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (innerStack : Nat) (outPtr cstrPtr optsPtr : BitVec 64) (dqOpts : Dfrac)
    (customFlags mode : BitVec 32) (tp isIntFn : BitVec 64) (ret32 err32 : BitVec 32)
    (preSys postSys : SepProp)
    (hpl : fileOpenCPlacementOk pl)
    (hcode : ctx ⊢ fileOpenCCode pl)
    (hgot : ctx ⊢ GotSlotFrozen pl (.sym "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS" false))
    (hvtbl : ctx ⊢ ptsToU64 (osFnTableAddr pl + 16#64) .discarded isIntFn)
    (hopen : AbiCallOk onExit (pl.symAddr "open") ctx
      { stackNeed := innerStack
        pre := fun rb =>
          ⌜rb.x0 = cstrPtr ∧ rb.x1.truncate 32 = openCReadOnlyFlags customFlags ∧
            rb.x2.truncate 32 = mode⌝ ∗ preSys
        post := fun _ rb' =>
          ⌜rb'.x0.truncate 32 = ret32⌝ ∗
          (if ret32 == -1#32 then tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full err32 else emp) ∗ postSys })
    (herrno : AbiCallOk onExit (pl.symAddr "__errno_location") ctx
      { stackNeed := innerStack
        pre := fun _ => tpidrOwn .discarded tp
        post := fun _ rb' => ⌜rb'.x0 = tp - 0xa4#64⌝ ∗ tpidrOwn .discarded tp })
    (hset : ∀ curFn : BitVec 64,
      AbiCallOk onExit (pl.symAddr "_RNvNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions13set_functions19set_functions_inner") ctx
        { stackNeed := innerStack
          pre := fun rb =>
            ⌜rb.x0 = osFnTableAddr pl⌝ ∗
            ptsToU64 (pl.symAddr "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS") .full curFn
          post := fun _ _ =>
            ptsToU64 (pl.symAddr "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS") .full (osFnTableAddr pl) })
    (hget : AbiCallOk onExit (pl.symAddr "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions16get_os_functions") ctx
      { stackNeed := innerStack
        pre := fun _ =>
          ptsToU64 (pl.symAddr "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS") .full (osFnTableAddr pl)
        post := fun _ rb' =>
          ⌜rb'.x0 = osFnTableAddr pl⌝ ∗
          ptsToU64 (pl.symAddr "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS") .full (osFnTableAddr pl) })
    (hisint : AbiCallOk onExit isIntFn ctx
      { stackNeed := innerStack
        pre := fun rb => ⌜rb.x0.truncate 32 = err32⌝
        post := fun _ rb' => ⌜rb'.x0.getLsbD 0 = false⌝ }) :
    AbiCallOk onExit (pl.symAddr fileOpenCSym) ctx
      (fileOpenCReadOnlySpec innerStack pl outPtr cstrPtr optsPtr dqOpts customFlags mode tp ret32 err32 preSys postSys) := by
  obtain ⟨hsym, hven118, hven124, hven138, hven154⟩ := hpl
  unfold fileOpenCCode at hcode; unfold osFnTableAddr at hvtbl hset hget
  rw [hsym]
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [fileOpenCReadOnlySpec, OpenOptionsReadOnly]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = outPtr ∧ rb0.x1 = cstrPtr ∧ rb0.x2 = optsPtr⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (80 + innerStack) ∗
        ptsToUninit outPtr 16 ∗
        ptsToU32 optsPtr dqOpts customFlags ∗ ptsToU32 (optsPtr + 4#64) dqOpts mode ∗
        ptsToU8 (optsPtr + 8#64) dqOpts 1#8 ∗ ptsToU8 (optsPtr + 9#64) dqOpts 0#8 ∗
        ptsToU8 (optsPtr + 10#64) dqOpts 0#8 ∗ ptsToU8 (optsPtr + 11#64) dqOpts 0#8 ∗
        ptsToU8 (optsPtr + 12#64) dqOpts 0#8 ∗ ptsToU8 (optsPtr + 13#64) dqOpts 0#8 ∗
        (∃ₛ curFn, ptsToU64 (pl.symAddr "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS") .full curFn) ∗
        preSys))
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hx2⟩ => ?_)
  refine Reaches.mono_pre
    (P' := (∃ₛ curFn, ptsToU64 (pl.symAddr "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS") .full curFn) ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (80 + innerStack) ∗
        ptsToUninit outPtr 16 ∗
        ptsToU32 optsPtr dqOpts customFlags ∗ ptsToU32 (optsPtr + 4#64) dqOpts mode ∗
        ptsToU8 (optsPtr + 8#64) dqOpts 1#8 ∗ ptsToU8 (optsPtr + 9#64) dqOpts 0#8 ∗
        ptsToU8 (optsPtr + 10#64) dqOpts 0#8 ∗ ptsToU8 (optsPtr + 11#64) dqOpts 0#8 ∗
        ptsToU8 (optsPtr + 12#64) dqOpts 0#8 ∗ ptsToU8 (optsPtr + 13#64) dqOpts 0#8 ∗
        preSys))
    (by sep_perm) (Reaches.mono_pre (Entails.of_eq (sepExists_sepConj_left _ _))
      (Reaches.exists_left fun curFn => ?_))
  refine Reaches.mono_pre
    (sepConj_mono Entails.rfl (sepConj_mono (ctx_dup_os_fn_got_open hgot) Entails.rfl)) ?_
  rw [← hx2]
  sym_stack_alloc 80
  sym_steps
  have hcode_p :
      ctx ∗
        ptsToU64 (pl.gotSlot (.sym "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS" false))
          .discarded (pl.symAddr "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS") ⊢
      CodeAtomLoaded fileOpenCAtom pl :=
    Entails.trans (sepConj_elim_left _ _) hcode
  have hmask : BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 65532#64) &&&
        18446744069414649855#64 ||| 4292280320#64) = 0xffd7fffc#32 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_or,
      BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    decide
  have hfl_eq :
      BitVec.truncate 32
        (BitVec.zeroExtend 64
          (BitVec.truncate 32
            (BitVec.zeroExtend 64 (0#32 ||| 0#32) |||
              BitVec.zeroExtend 64
                (BitVec.truncate 32 (BitVec.zeroExtend 64 customFlags) &&&
                  BitVec.truncate 32
                    (BitVec.zeroExtend 64 (BitVec.truncate 32 65532#64) &&&
                      18446744069414649855#64 ||| 4292280320#64))) ||| 524288#32)) =
      openCReadOnlyFlags customFlags := by
    rw [hmask]; unfold openCReadOnlyFlags; bv_solve
  have hmod_eq : BitVec.truncate 32 (BitVec.zeroExtend 64 mode) = mode := by bv_solve
  rw [hx1]
  sym_call (hopen)
  have hcs_open := hcs
  refine Reaches.mono_pre (P' := ⌜rb_ret.x0.truncate 32 = ret32⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun hret0 => ?_)
  sym_steps 1
  sym_branch hne_m1
  · -- `ret32 ≠ -1`: `Ok(ret32)`
    have hne : (ret32 == -1#32) = false := by
      rw [beq_eq_false_iff_ne]; intro heq
      rw [hret0, heq] at hne_m1; exact absurd hne_m1 (by decide)
    have hne' : (ret32 == 4294967295#32) = false := hne
    simp only [hne, hne', ↓reduceIte, Bool.false_eq_true, IoResultFileOut]
    have hsplit_out : ptsToUninit outPtr 16 =
        ptsToUninit outPtr 4 ∗ ptsToUninit (outPtr + 4#64) 4 ∗ ptsToUninit (outPtr + 8#64) 8 := by
      have h1 := ptsToUninit_split outPtr 4 12 (by omega)
      have h2 := ptsToUninit_split (outPtr + 4#64) 4 8 (by omega)
      have ha8 : outPtr + 4#64 + 4#64 = outPtr + 8#64 := by bv_omega
      rw [ha8] at h2; rw [h1, h2]
    refine Reaches.mono_pre
      (Entails.trans (by sep_perm : _ ⊢ ptsToUninit outPtr 16 ∗ _)
        (Entails.trans (sepConj_mono (Entails.of_eq hsplit_out) Entails.rfl) (by sep_perm))) ?_
    rw [hx0]
    sym_steps
    rw [hret0]
    repeat (first | rw [readSlice_pair_lo] | rw [readSlice_pair_hi])
    sym_stack_free
    refine Reaches.mono_pre
      (Entails.trans (by sep_perm : _ ⊢
          ptsToU64 (pl.symAddr "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS") .full curFn ∗ _)
        (Entails.trans (sepConj_mono (sepExists_intro _ curFn) Entails.rfl) (by sep_perm))) ?_
    sym_ret!
  · -- `ret32 = -1`: `Err(rawOsError err32)`
    have hret_m1 : ret32 = -1#32 := by rw [← hret0]; bv_solve
    have heq : (ret32 == -1#32) = true := by rw [hret_m1]; decide
    have heq' : (ret32 == 4294967295#32) = true := by rw [hret_m1]; decide
    simp only [heq, heq', ↓reduceIte, IoResultFileOut]
    have hcode_pt :
        ctx ∗
          ptsToU64 (pl.gotSlot (.sym "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS" false))
            .discarded (pl.symAddr "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS") ∗
          tpidrOwn .discarded tp ⊢
        CodeAtomLoaded fileOpenCAtom pl :=
      Entails.trans (sepConj_elim_left _ _) hcode
    sym_call (herrno)
    have hcs_errno := hcs
    refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = tp - 0xa4#64⌝ ∗ _)
      (by sep_perm) (Reaches.pure_left fun herr_ptr => ?_)
    rw [herr_ptr]
    sym_steps
    have hafter_osfn : ∀ (rb_g : MachineRegs),
        rb_g.x19 = outPtr → rb_g.x23 = BitVec.signExtend 64 err32 →
        rb_g.sp = rb0.sp - 80#64 →
        CalleeSavedPreserved rb0 { rb_g with
          x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
          x23 := rb0.x23, x24 := rb0.x24, x25 := rb0.x25,
          x29 := rb0.x29, x30 := rb0.x30, sp := rb0.sp } →
        Reaches onExit (pl.atomAddr fileOpenCAtom.id + 0x138#64)
          (ctx ∗ regsOwn rb_g ∗ StackBelow rb_g.sp (80 + innerStack - 80) ∗
            ptsTo (rb0.sp - 80#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
            ptsTo (rb0.sp - 80#64 + 16#64) .full (leBytes64 rb0.x25) ∗
            ptsToUninit (rb0.sp - 80#64 + 16#64 + 8#64) 8 ∗
            ptsTo (rb0.sp - 80#64 + 32#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
            ptsTo (rb0.sp - 80#64 + 16#64 + 8#64 + 24#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
            ptsTo (rb0.sp - 80#64 + 16#64 + 8#64 + 24#64 + 16#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
            ptsToU64 (pl.symAddr "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS")
              .full (pl.atomAddr osFnTable71AtomId) ∗
            ptsToUninit outPtr 16 ∗
            ptsToU32 rb0.x2 dqOpts customFlags ∗ ptsToU32 (rb0.x2 + 4#64) dqOpts mode ∗
            ptsToU8 (rb0.x2 + 8#64) dqOpts 1#8 ∗ ptsToU8 (rb0.x2 + 9#64) dqOpts 0#8 ∗
            ptsToU8 (rb0.x2 + 10#64) dqOpts 0#8 ∗ ptsToU8 (rb0.x2 + 11#64) dqOpts 0#8 ∗
            ptsToU8 (rb0.x2 + 12#64) dqOpts 0#8 ∗ ptsToU8 (rb0.x2 + 13#64) dqOpts 0#8 ∗
            tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full err32 ∗ postSys)
          (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
            regsOwn rb' ∗ StackBelow rb0.sp (80 + innerStack) ∗
            (ptsToU32 rb0.x2 dqOpts customFlags ∗ ptsToU32 (rb0.x2 + 4#64) dqOpts mode ∗
              ptsToU8 (rb0.x2 + 8#64) dqOpts 1#8 ∗ ptsToU8 (rb0.x2 + 9#64) dqOpts 0#8 ∗
              ptsToU8 (rb0.x2 + 10#64) dqOpts 0#8 ∗ ptsToU8 (rb0.x2 + 11#64) dqOpts 0#8 ∗
              ptsToU8 (rb0.x2 + 12#64) dqOpts 0#8 ∗ ptsToU8 (rb0.x2 + 13#64) dqOpts 0#8) ∗
            (∃ₛ curFn, ptsToU64 (pl.symAddr "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS") .full curFn) ∗
            (ptsToU32 outPtr .full 1#32 ∗ ptsToUninit (outPtr + 4#64) 4 ∗
              ptsToU64 (outPtr + 8#64) .full (packRawOsError err32)) ∗
            (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full err32) ∗ postSys) := by
      intro rb_g hgx19 hgx23 hgsp hgcs
      have hsp_g : rb_g.sp.toNat % 16 = 0 := by rw [hgsp]; bv_omega
      have hcode_t : ctx ∗ tpidrOwn .discarded tp ⊢ CodeAtomLoaded fileOpenCAtom pl :=
        Entails.trans (sepConj_elim_left _ _) hcode
      sym_call (hget)
      have hcs_get := hcs
      refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = pl.atomAddr osFnTable71AtomId⌝ ∗ _)
        (by sep_perm) (Reaches.pure_left fun hfn_tbl => ?_)
      refine Reaches.mono_pre
        (sepConj_mono (Entails.trans (by sep_perm : ctx ⊢ ctx ∗ ctx) (sepConj_mono Entails.rfl hvtbl)) Entails.rfl) ?_
      rw [hfn_tbl]
      sym_steps 2
      have hcode_vt :
          ctx ∗ ptsToU64 (pl.atomAddr osFnTable71AtomId + 16#64) .discarded isIntFn ∗
            tpidrOwn .discarded tp ⊢
          CodeAtomLoaded fileOpenCAtom pl :=
        Entails.trans (sepConj_elim_left _ _) hcode
      have htr_err :
          BitVec.truncate 32
            (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
              BitVec.zeroExtend 64 (BitVec.truncate 32 rb_g.x23)) = err32 := by
        rw [hgx23]; bv_solve
      sym_call (hisint)
      have hcs_isint := hcs
      refine Reaches.mono_pre (P' := ⌜rb_ret.x0.getLsbD 0 = false⌝ ∗ _)
        (by sep_perm) (Reaches.pure_left fun hnot_int => ?_)
      sym_branch hretry
      have hsplit_out : ptsToUninit outPtr 16 =
          ptsToUninit outPtr 4 ∗ ptsToUninit (outPtr + 4#64) 4 ∗ ptsToUninit (outPtr + 8#64) 8 := by
        have h1 := ptsToUninit_split outPtr 4 12 (by omega)
        have h2 := ptsToUninit_split (outPtr + 4#64) 4 8 (by omega)
        have ha8 : outPtr + 4#64 + 4#64 = outPtr + 8#64 := by bv_omega
        rw [ha8] at h2; rw [h1, h2]
      refine Reaches.mono_pre
        (Entails.trans (by sep_perm : _ ⊢ ptsToUninit outPtr 16 ∗ _)
          (Entails.trans (sepConj_mono (Entails.of_eq hsplit_out) Entails.rfl) (by sep_perm))) ?_
      rw [hgsp]
      sym_steps
      have hpack :
          (BitVec.zeroExtend 64 (BitVec.truncate 32 2#64) ||| rb_g.x23 <<< 32) =
          packRawOsError err32 := by
        rw [hgx23]; unfold packRawOsError; bv_solve
      rw [hpack]
      repeat (first | rw [readSlice_pair_lo] | rw [readSlice_pair_hi])
      sym_stack_free
      refine Reaches.mono_pre
        (Entails.trans (by sep_perm : _ ⊢
            ptsToU64 (pl.symAddr "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS")
              .full (pl.atomAddr osFnTable71AtomId) ∗ _)
          (Entails.trans (sepConj_mono (sepExists_intro _ (pl.atomAddr osFnTable71AtomId)) Entails.rfl)
            (by sep_perm))) ?_
      sym_ret!
    let x25v : BitVec 64 :=
      BitVec.zeroExtend 64
        (BitVec.truncate 32
          (BitVec.zeroExtend 64
              (BitVec.truncate 32
                (BitVec.zeroExtend 64
                    (BitVec.truncate 32
                      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
                        BitVec.zeroExtend 64 (BitVec.truncate 32 0#64))) |||
                  BitVec.zeroExtend 64
                    (BitVec.truncate 32
                      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
                        BitVec.zeroExtend 64 (BitVec.truncate 32 0#64))))) |||
            BitVec.zeroExtend 64
              (BitVec.truncate 32
                (BitVec.zeroExtend 64 customFlags &&&
                  BitVec.zeroExtend 64
                    (BitVec.truncate 32
                      (BitVec.zeroExtend 64 (BitVec.truncate 32 65532#64) &&& 18446744069414649855#64 |||
                        4292280320#64))))))
    sym_branch hne_fn
    · -- `curFn ≠ osFnTable`: call `set_functions_inner` first
      sym_steps 1
      sym_call (hset curFn)
      have hcs_set := hcs
      sym_steps 1
      let rb_g1 : MachineRegs := { rb_ret with
        x19 := rb0.x0, x20 := cstrPtr, x21 := BitVec.zeroExtend 64 mode,
        x22 := pl.atomAddr osFnTable71AtomId, x23 := BitVec.signExtend 64 err32,
        x24 := pl.symAddr "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS",
        x25 := x25v, x26 := rb0.x26, x27 := rb0.x27, x28 := rb0.x28,
        x29 := rb0.sp - 80#64, sp := rb0.sp - 80#64 }
      refine Reaches.mono_pre (by sep_perm) (hafter_osfn rb_g1 hx0 rfl rfl {
        x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl,
        x24_eq := rfl, x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := rfl,
        x29_eq := rfl, sp_eq := rfl,
        d8_eq := hcs_set.d8_eq.trans (hcs_errno.d8_eq.trans hcs_open.d8_eq),
        d9_eq := hcs_set.d9_eq.trans (hcs_errno.d9_eq.trans hcs_open.d9_eq),
        d10_eq := hcs_set.d10_eq.trans (hcs_errno.d10_eq.trans hcs_open.d10_eq),
        d11_eq := hcs_set.d11_eq.trans (hcs_errno.d11_eq.trans hcs_open.d11_eq),
        d12_eq := hcs_set.d12_eq.trans (hcs_errno.d12_eq.trans hcs_open.d12_eq),
        d13_eq := hcs_set.d13_eq.trans (hcs_errno.d13_eq.trans hcs_open.d13_eq),
        d14_eq := hcs_set.d14_eq.trans (hcs_errno.d14_eq.trans hcs_open.d14_eq),
        d15_eq := hcs_set.d15_eq.trans (hcs_errno.d15_eq.trans hcs_open.d15_eq) })
    · -- `curFn = osFnTable`
      have hcur_eq : curFn = pl.atomAddr osFnTable71AtomId := by simpa using hne_fn
      subst hcur_eq
      let rb_g2 : MachineRegs := { rb_ret with
        x0 := tp - 0xa4#64, x8 := pl.atomAddr osFnTable71AtomId,
        x19 := rb0.x0, x20 := cstrPtr, x21 := BitVec.zeroExtend 64 mode,
        x22 := pl.atomAddr osFnTable71AtomId, x23 := BitVec.signExtend 64 err32,
        x24 := pl.symAddr "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS",
        x25 := x25v, x26 := rb0.x26, x27 := rb0.x27, x28 := rb0.x28,
        x29 := rb0.sp - 80#64, sp := rb0.sp - 80#64,
        pstate := subPState (pl.atomAddr osFnTable71AtomId) (pl.atomAddr osFnTable71AtomId) }
      refine Reaches.mono_pre (by sep_perm) (hafter_osfn rb_g2 hx0 rfl rfl {
        x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl,
        x24_eq := rfl, x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := rfl,
        x29_eq := rfl, sp_eq := rfl,
        d8_eq := hcs_errno.d8_eq.trans hcs_open.d8_eq,
        d9_eq := hcs_errno.d9_eq.trans hcs_open.d9_eq,
        d10_eq := hcs_errno.d10_eq.trans hcs_open.d10_eq,
        d11_eq := hcs_errno.d11_eq.trans hcs_open.d11_eq,
        d12_eq := hcs_errno.d12_eq.trans hcs_open.d12_eq,
        d13_eq := hcs_errno.d13_eq.trans hcs_open.d13_eq,
        d14_eq := hcs_errno.d14_eq.trans hcs_open.d14_eq,
        d15_eq := hcs_errno.d15_eq.trans hcs_open.d15_eq })

/-! ## 2. `std::sys::fs::unix::File::open::{closure#0}` -/

abbrev fileOpenClosureSym : String :=
  "_RNCNvMsi_NtNtNtCsiKaSbYLw9fL_3std3sys2fs4unixNtB7_4File4open0Bd_"

@[expose] def fileOpenClosureCode (pl : LinkPlacement) : SepProp := CodeAtomLoaded fileOpenClosureAtom pl

instance fileOpenClosureCode_persistent (pl : LinkPlacement) : SepPersistent (fileOpenClosureCode pl) :=
  inferInstanceAs (SepPersistent (CodeAtomLoaded fileOpenClosureAtom pl))

@[expose] def fileOpenClosurePlacementOk (pl : LinkPlacement) : Prop :=
  pl.symAddr fileOpenClosureSym = pl.atomAddr fileOpenClosureAtom.id ∧
  pl.atomAddr fileOpenCAtom.id = pl.symAddr fileOpenCSym ∧
  pl.veneerAt fileOpenClosureAtom.id 0x08 = none

/-- Generic tail-jump contract for `File::open::{closure#0}(envPtr, cstrPtr, _, sret=outPtr)`:
    loads `optsPtr = *[envPtr]` and tail-calls `File::open_c(outPtr, cstrPtr, optsPtr)`. -/
@[expose] def fileOpenClosureSpec (openCStack : Nat) (envPtr optsPtr outPtr cstrPtr : BitVec 64)
    (dqEnv : Dfrac) (preBody postBody : SepProp) : AbiSpec where
  stackNeed := openCStack
  pre := fun rb =>
    ⌜rb.x0 = envPtr ∧ rb.x1 = cstrPtr ∧ rb.x8 = outPtr⌝ ∗
    ptsToU64 envPtr dqEnv optsPtr ∗
    preBody
  post := fun _ _ =>
    ptsToU64 envPtr dqEnv optsPtr ∗
    postBody

#derive_abi_frames fileOpenClosureSpec

@[fn_spec "_RNCNvMsi_NtNtNtCsiKaSbYLw9fL_3std3sys2fs4unixNtB7_4File4open0Bd_"]
theorem file_open_closure_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (openCStack : Nat) (envPtr optsPtr outPtr cstrPtr : BitVec 64)
    (dqEnv : Dfrac) (preBody postBody : SepProp)
    (hpl : fileOpenClosurePlacementOk pl)
    (hcode : ctx ⊢ fileOpenClosureCode pl)
    (hopenC : AbiCallOk onExit (pl.symAddr fileOpenCSym) ctx
      { stackNeed := openCStack
        pre := fun rb => ⌜rb.x0 = outPtr ∧ rb.x1 = cstrPtr ∧ rb.x2 = optsPtr⌝ ∗ preBody
        post := fun _ _ => postBody }) :
    AbiCallOk onExit (pl.symAddr fileOpenClosureSym) ctx
      (fileOpenClosureSpec openCStack envPtr optsPtr outPtr cstrPtr dqEnv preBody postBody) := by
  obtain ⟨hsym, htarget, hven08⟩ := hpl
  unfold fileOpenClosureCode at hcode
  rw [hsym]
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [fileOpenClosureSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = envPtr ∧ rb0.x1 = cstrPtr ∧ rb0.x8 = outPtr⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp openCStack ∗ ptsToU64 envPtr dqEnv optsPtr ∗ preBody))
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hx8⟩ => ?_)
  rw [← hx0]
  sym_steps 2
  sym_step
  change Reaches onExit (pl.atomAddr fileOpenCAtom.id) _ _
  rw [htarget]
  let rb1 : MachineRegs := { rb0 with x0 := rb0.x8, x2 := optsPtr }
  have htail := AbiCallOk.def_iff.mp hopenC rb1 openCStack hsp (Nat.le_refl _)
  refine Reaches.mono_pre
    (Entails.trans (by sep_perm : _ ⊢ (ctx ∗ regsOwn rb1 ∗ StackBelow rb0.sp openCStack ∗ (emp ∗ preBody)) ∗
        ptsToU64 rb0.x0 dqEnv optsPtr)
      (sepConj_mono (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
        (sepConj_mono (pure_intro ⟨hx8, hx1, rfl⟩) Entails.rfl)))) Entails.rfl))
    (Reaches.mono_post (fun pc' => ?_) (Reaches.frame (ptsToU64 rb0.x0 dqEnv optsPtr) htail))
  dsimp only
  refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (sepConj_mono Entails.rfl ?_)
  refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _)) (sepExists_mono fun rb2 => ?_)
  refine Entails.trans (by sep_perm : _ ⊢ ⌜CalleeSavedPreserved rb1 rb2⌝ ∗ _)
    (sepConj_mono (pure_elim fun hcs => pure_intro (CalleeSavedPreserved.trans (by constructor <;> rfl) hcs))
      (by sep_perm))

/-! ## 3. `run_with_cstr_allocating<File>` -/

abbrev runWithCstrFileSym : String :=
  "_RINvNtNtNtCsiKaSbYLw9fL_3std3sys7helpers14small_c_string24run_with_cstr_allocatingNtNtNtB6_2fs4unix4FileEB8_"

@[expose] def runWithCstrFileCode (pl : LinkPlacement) : SepProp := CodeAtomLoaded runWithCstrFileAtom pl

instance runWithCstrFileCode_persistent (pl : LinkPlacement) : SepPersistent (runWithCstrFileCode pl) :=
  inferInstanceAs (SepPersistent (CodeAtomLoaded runWithCstrFileAtom pl))

@[expose] def runWithCstrFilePlacementOk (pl : LinkPlacement) : Prop :=
  pl.symAddr runWithCstrFileSym = pl.atomAddr runWithCstrFileAtom.id ∧
  pl.veneerAt runWithCstrFileAtom.id 0x30 = none ∧
  pl.veneerAt runWithCstrFileAtom.id 0x8c = none

/-- Contract for `run_with_cstr_allocating<File>(outPtr, pathPtr, pathLen, envPtr, fnPtr)`:
    allocates a `CString` via `spec_new_impl`, invokes `fnPtr(envPtr, cstrPtr, cstrLen, sret=outPtr)`
    on `Ok`, zeros `[cstrPtr]` and deallocates via `___rust_dealloc` (when `cstrLen ≠ 0`), or
    writes `Err(nulErrReprAddr pl)` on `NulError`. -/
@[expose] def runWithCstrFileSpec (innerStack : Nat)
    (outPtr pathPtr pathLen envPtr fnPtr : BitVec 64)
    (preState postState : SepProp) : AbiSpec where
  stackNeed := 96 + innerStack
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ rb.x1 = pathPtr ∧ rb.x2 = pathLen ∧ rb.x3 = envPtr ∧ rb.x4 = fnPtr⌝ ∗
    preState
  post := fun _ _ => postState

#derive_abi_frames runWithCstrFileSpec

@[fn_spec "_RINvNtNtNtCsiKaSbYLw9fL_3std3sys7helpers14small_c_string24run_with_cstr_allocatingNtNtNtB6_2fs4unix4FileEB8_"]
theorem run_with_cstr_file_ok_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (innerStack : Nat) (outPtr pathPtr pathLen envPtr fnPtr cstrPtr cstrLen : BitVec 64)
    (preState midCstr midCall postState : SepProp) (b0 : BitVec 8)
    (hcstr_nz : cstrLen ≠ 0#64)
    (hpl : runWithCstrFilePlacementOk pl)
    (hcode : ctx ⊢ runWithCstrFileCode pl)
    (hnew : ∀ sretPtr : BitVec 64,
      AbiCallOk onExit (pl.symAddr "_RNvXs_NvMs_NtNtCshlmZ2E5RoO1_5alloc3ffi5c_strNtB9_7CString3newRShNtB4_11SpecNewImpl13spec_new_impl") ctx
        { stackNeed := innerStack
          pre := fun rb => ⌜rb.x0 = pathPtr ∧ rb.x1 = pathLen ∧ rb.x8 = sretPtr⌝ ∗
            ptsToUninit sretPtr 24 ∗ preState
          post := fun _ _ =>
            ptsToU64 sretPtr .full (-1#64) ∗
            ptsToU64 (sretPtr + 8#64) .full cstrPtr ∗
            ptsToU64 (sretPtr + 16#64) .full cstrLen ∗ midCstr })
    (hfn : AbiCallOk onExit fnPtr ctx
      { stackNeed := innerStack
        pre := fun rb => ⌜rb.x0 = envPtr ∧ rb.x1 = cstrPtr ∧ rb.x2 = cstrLen ∧ rb.x8 = outPtr⌝ ∗ midCstr
        post := fun _ _ => ptsToU8 cstrPtr .full b0 ∗ midCall })
    (hdealloc : AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc") ctx
      { stackNeed := innerStack
        pre := fun rb => ⌜rb.x0 = cstrPtr ∧ rb.x1 = cstrLen ∧ rb.x2.truncate 32 = 1#32⌝ ∗
          ptsToU8 cstrPtr .full 0#8 ∗ midCall
        post := fun _ _ => postState }) :
    AbiCallOk onExit (pl.symAddr runWithCstrFileSym) ctx
      (runWithCstrFileSpec innerStack outPtr pathPtr pathLen envPtr fnPtr preState postState) := by
  obtain ⟨hsym, hven30, hven8c⟩ := hpl
  unfold runWithCstrFileCode at hcode; rw [hsym]
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [runWithCstrFileSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = outPtr ∧ rb0.x1 = pathPtr ∧ rb0.x2 = pathLen ∧ rb0.x3 = envPtr ∧ rb0.x4 = fnPtr⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (96 + innerStack) ∗ preState))
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hx2, hx3, hx4⟩ => ?_)
  sym_stack_alloc 96
  sym_steps
  have hsp_split : ptsToUninit (rb0.sp - 96#64) 32 =
      ptsToUninit (rb0.sp - 96#64) 24 ∗ ptsToUninit (rb0.sp - 96#64 + 24#64) 8 :=
    ptsToUninit_split (rb0.sp - 96#64) 24 8 (by omega)
  refine Reaches.mono_pre
    (Entails.trans (by sep_perm : _ ⊢ ptsToUninit (rb0.sp - 96#64) 32 ∗ _)
      (Entails.trans (sepConj_mono (Entails.of_eq hsp_split) Entails.rfl) (by sep_perm))) ?_
  rw [hx1, hx2]
  sym_call (hnew (rb0.sp - 96#64))
  sym_steps
  rw [hx4, hx3, hx0]
  sym_call (hfn)
  sym_steps
  sym_branch hzero
  · exfalso; exact hcstr_nz (beq_iff_eq.mp hzero)
  · sym_steps
    sym_call (hdealloc)
    sym_steps
    repeat (first | rw [readSlice_pair_lo] | rw [readSlice_pair_hi])
    sym_stack_free
    sym_ret!

/-! ## 4. `std::fs::OpenOptions::_open` (fast path `len ≤ 383` and heap path `len > 383`) -/

abbrev openOptionsOpenSym : String :=
  "_RNvMsj_NtCsiKaSbYLw9fL_3std2fsNtB5_11OpenOptions5__open"

@[expose] def openOptionsOpenCode (pl : LinkPlacement) : SepProp := CodeAtomLoaded openOptionsOpenAtom pl

instance openOptionsOpenCode_persistent (pl : LinkPlacement) : SepPersistent (openOptionsOpenCode pl) :=
  inferInstanceAs (SepPersistent (CodeAtomLoaded openOptionsOpenAtom pl))

@[expose] def openOptionsOpenPlacementOk (pl : LinkPlacement) : Prop :=
  pl.symAddr openOptionsOpenSym = pl.atomAddr openOptionsOpenAtom.id ∧
  pl.atomAddr fileOpenCAtom.id = pl.symAddr fileOpenCSym ∧
  pl.atomAddr runWithCstrFileAtom.id = pl.symAddr runWithCstrFileSym ∧
  pl.atomAddr fileOpenClosureAtom.id = pl.symAddr fileOpenClosureSym ∧
  pl.veneerAt openOptionsOpenAtom.id 0x3c = none ∧
  pl.veneerAt openOptionsOpenAtom.id 0x50 = none ∧
  pl.veneerAt openOptionsOpenAtom.id 0x90 = none ∧
  pl.veneerAt openOptionsOpenAtom.id 0xc4 = none

/-- Contract for `OpenOptions::_open(optsPtr, pathPtr, pathLen, sret=outPtr)` (`stackNeed := 496 + innerStack`):
    dispatches to the stack-buffer fast path (`pathLen ≤ 383`) or heap path (`pathLen > 383`)
    and writes the resulting `io::Result<File>` to `outPtr`. -/
@[expose] def openOptionsOpenSpec (innerStack : Nat) (optsPtr pathPtr outPtr : BitVec 64)
    (pathLen : Nat) (res : Sum (BitVec 32) (BitVec 64))
    (preState postState : SepProp) : AbiSpec where
  stackNeed := 496 + innerStack
  pre := fun rb =>
    ⌜rb.x0 = optsPtr ∧ rb.x1 = pathPtr ∧ rb.x2 = BitVec.ofNat 64 pathLen ∧ rb.x8 = outPtr⌝ ∗
    ptsToUninit outPtr 16 ∗ preState
  post := fun _ _ =>
    IoResultFileOut outPtr res ∗ postState

#derive_abi_frames openOptionsOpenSpec

/-- Stack-buffer fast path (`pathLen ≤ 383`, NUL-free `pathBytes`) of `OpenOptions::_open`. -/
@[fn_spec "_RNvMsj_NtCsiKaSbYLw9fL_3std2fsNtB5_11OpenOptions5__open"]
theorem open_options_open_fast_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (innerStack : Nat) (optsPtr pathPtr outPtr : BitVec 64)
    (pathBytes : List (BitVec 8)) (hlen_le : pathBytes.length ≤ 383)
    (res : Sum (BitVec 32) (BitVec 64))
    (preState midCopy postState : SepProp)
    (hpl : openOptionsOpenPlacementOk pl)
    (hcode : ctx ⊢ openOptionsOpenCode pl)
    (hmemcpy : ∀ dst : BitVec 64,
      AbiCallOk onExit (pl.symAddr "memcpy") ctx
        { stackNeed := innerStack
          pre := fun rb =>
            ⌜rb.x0 = dst ∧ rb.x1 = pathPtr ∧ rb.x2 = BitVec.ofNat 64 pathBytes.length⌝ ∗
            ptsToUninit dst pathBytes.length ∗ preState
          post := fun _ rb' =>
            ⌜rb'.x0 = dst⌝ ∗ ptsTo dst .full pathBytes ∗ midCopy })
    (hcstr : ∀ (bufPtr sretPtr : BitVec 64),
      AbiCallOk onExit (pl.symAddr "_RNvMs3_NtNtCs2kXltWtc1W_4core3ffi5c_strNtB5_4CStr19from_bytes_with_nul") ctx
        { stackNeed := innerStack
          pre := fun rb =>
            ⌜rb.x0 = bufPtr ∧ rb.x1 = BitVec.ofNat 64 (pathBytes.length + 1) ∧ rb.x8 = sretPtr⌝ ∗
            ptsToUninit sretPtr 24 ∗ ptsTo bufPtr .full (pathBytes ++ [0#8]) ∗ midCopy
          post := fun _ _ =>
            ptsToU64 sretPtr .full 0#64 ∗
            ptsToU64 (sretPtr + 8#64) .full bufPtr ∗
            ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 (pathBytes.length + 1)) ∗
            ptsTo bufPtr .full (pathBytes ++ [0#8]) ∗ midCopy })
    (hopenC : ∀ (localOut bufPtr : BitVec 64),
      AbiCallOk onExit (pl.symAddr fileOpenCSym) ctx
        { stackNeed := innerStack
          pre := fun rb =>
            ⌜rb.x0 = localOut ∧ rb.x1 = bufPtr ∧ rb.x2 = optsPtr⌝ ∗
            ptsToUninit localOut 16 ∗ ptsTo bufPtr .full (pathBytes ++ [0#8]) ∗ midCopy
          post := fun _ _ =>
            IoResultFileOut localOut res ∗ ptsTo bufPtr .full (pathBytes ++ [0#8]) ∗ postState }) :
    AbiCallOk onExit (pl.symAddr openOptionsOpenSym) ctx
      (openOptionsOpenSpec innerStack optsPtr pathPtr outPtr pathBytes.length res preState postState) := by
  obtain ⟨hsym, hopenC_addr, _, _, hven3c, hven50, hven90, _⟩ := hpl
  unfold openOptionsOpenCode at hcode; rw [hsym]
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [openOptionsOpenSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = optsPtr ∧ rb0.x1 = pathPtr ∧ rb0.x2 = BitVec.ofNat 64 pathBytes.length ∧ rb0.x8 = outPtr⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (496 + innerStack) ∗ ptsToUninit outPtr 16 ∗ preState))
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hx2, hx8⟩ => ?_)
  sym_stack_alloc 496
  let sp' : BitVec 64 := rb0.sp - 496#64
  sym_steps
  sym_branch hhi
  · exfalso
    have hlt : 383 < (BitVec.ofNat 64 pathBytes.length).toNat := by
      rw [hx2] at hhi; simpa [BitVec.lt_def] using hhi
    simp only [BitVec.toNat_ofNat] at hlt; omega
  · sym_steps
    -- Split `ptsToUninit sp' 432` into:
    -- `[sp'+0..8)` (8B), `[sp'+8..24)` (16B localOut), `[sp'+24..24+len)` (len),
    -- `[sp'+24+len..24+len+1)` (1B NUL), `[sp'+25+len..408)` (383-len), `[sp'+408..432)` (24B cstr sret)
    have hsp_split : ptsToUninit sp' 432 =
        ptsToUninit sp' 8 ∗ ptsToUninit (sp' + 8#64) 16 ∗
        ptsToUninit (sp' + 24#64) pathBytes.length ∗
        ptsToUninit (sp' + 24#64 + BitVec.ofNat 64 pathBytes.length) 1 ∗
        ptsToUninit (sp' + 24#64 + BitVec.ofNat 64 (pathBytes.length + 1)) (383 - pathBytes.length) ∗
        ptsToUninit (sp' + 408#64) 24 := by
      have h1 := ptsToUninit_split sp' 8 424 (by omega)
      have h2 := ptsToUninit_split (sp' + 8#64) 16 408 (by omega)
      have h3 := ptsToUninit_split (sp' + 24#64) 384 24 (by omega)
      have h4 := ptsToUninit_split (sp' + 24#64) pathBytes.length (384 - pathBytes.length) (by omega)
      have h5 := ptsToUninit_split (sp' + 24#64 + BitVec.ofNat 64 pathBytes.length) 1 (383 - pathBytes.length) (by omega)
      have ha24 : sp' + 8#64 + 16#64 = sp' + 24#64 := by bv_omega
      have ha408 : sp' + 24#64 + 384#64 = sp' + 408#64 := by bv_omega
      have ha_p1 : sp' + 24#64 + BitVec.ofNat 64 pathBytes.length + 1#64 =
          sp' + 24#64 + BitVec.ofNat 64 (pathBytes.length + 1) := by bv_omega
      have h384 : pathBytes.length + (384 - pathBytes.length) = 384 := by omega
      have h383 : 1 + (383 - pathBytes.length) = 384 - pathBytes.length := by omega
      rw [ha24] at h2; rw [ha408] at h3; rw [h384] at h4; rw [h383, ha_p1] at h5
      rw [h1, h2, h3, h4, h5]
      simp only [sepConj_assoc]
    refine Reaches.mono_pre
      (Entails.trans (by sep_perm : _ ⊢ ptsToUninit sp' 432 ∗ _)
        (Entails.trans (sepConj_mono (Entails.of_eq hsp_split) Entails.rfl) (by sep_perm))) ?_
    rw [hx1, hx2]
    sym_call (hmemcpy (sp' + 24#64))
    have ha_nul : sp' + 24#64 + BitVec.ofNat 64 pathBytes.length =
        sp' + BitVec.ofNat 64 (24 + pathBytes.length) := by bv_omega
    rw [ha_nul]
    sym_steps
    rw [← ha_nul]
    have hjoin_nul :
        ptsTo (sp' + 24#64) .full pathBytes ∗
        ptsToU8 (sp' + 24#64 + BitVec.ofNat 64 pathBytes.length) .full 0#8 =
        ptsTo (sp' + 24#64) .full (pathBytes ++ [0#8]) := by
      have h := ptsTo_append (addr := sp' + 24#64) (dq := .full) (bs1 := pathBytes) (bs2 := [0#8]) (by simp; omega)
      simpa [ptsToU8] using h.symm
    have hadd1 : BitVec.ofNat 64 pathBytes.length + 1#64 = BitVec.ofNat 64 (pathBytes.length + 1) := by bv_omega
    have hsret_addr : sp' + 432#64 - 24#64 = sp' + 408#64 := by bv_omega
    rw [hsret_addr, hadd1]
    refine Reaches.mono_pre
      (Entails.trans (by sep_perm : _ ⊢
          (ptsTo (sp' + 24#64) .full pathBytes ∗
            ptsToU8 (sp' + 24#64 + BitVec.ofNat 64 pathBytes.length) .full 0#8) ∗ _)
        (Entails.trans (sepConj_mono (Entails.of_eq hjoin_nul) Entails.rfl) (by sep_perm))) ?_
    sym_call (hcstr (sp' + 24#64) (sp' + 408#64))
    rw [hx0]
    sym_steps
    have hopenC_atom := hopenC (sp' + 8#64) (sp' + 24#64)
    rw [← hopenC_addr] at hopenC_atom
    change AbiCallOk onExit (pl.atomAddr std_fs_env_io_rNvMsi_NtNtNtCsiKaSbYLw9fL_3std3sys2fs4unixNtB5_4File6open_cAtomId) _ _ at hopenC_atom
    sym_call (hopenC_atom)
    have hsplit_out : ptsToUninit outPtr 16 =
        ptsToUninit outPtr 4 ∗ ptsToUninit (outPtr + 4#64) 4 ∗ ptsToUninit (outPtr + 8#64) 8 := by
      have h1 := ptsToUninit_split outPtr 4 12 (by omega)
      have h2 := ptsToUninit_split (outPtr + 4#64) 4 8 (by omega)
      have ha8 : outPtr + 4#64 + 4#64 = outPtr + 8#64 := by bv_omega
      rw [ha8] at h2; rw [h1, h2]
    cases res with
    | inl fd =>
      dsimp only [IoResultFileOut]
      refine Reaches.mono_pre
        (Entails.trans (by sep_perm : _ ⊢ ptsToUninit outPtr 16 ∗ _)
          (Entails.trans (sepConj_mono (Entails.of_eq hsplit_out) Entails.rfl) (by sep_perm))) ?_
      rw [hx8]
      sym_steps
      refine uninit_of_ptsTo_fs (addr := sp' + 24#64) (bs := pathBytes ++ [0#8]) (n := pathBytes.length + 1)
        (by sep_perm) (by simp) ?_
      have hm_buf : ptsToUninit (sp' + 24#64) (pathBytes.length + 1) ∗
          ptsToUninit (sp' + 24#64 + BitVec.ofNat 64 (pathBytes.length + 1)) (383 - pathBytes.length) =
          ptsToUninit (sp' + 24#64) 384 := by
        have h := ptsToUninit_split (sp' + 24#64) (pathBytes.length + 1) (383 - pathBytes.length) (by omega)
        simpa [show pathBytes.length + 1 + (383 - pathBytes.length) = 384 by omega] using h.symm
      refine Reaches.mono_pre
        (Entails.trans (by sep_perm : _ ⊢
            (ptsToUninit (sp' + 24#64) (pathBytes.length + 1) ∗
              ptsToUninit (sp' + 24#64 + BitVec.ofNat 64 (pathBytes.length + 1)) (383 - pathBytes.length)) ∗ _)
          (sepConj_mono (Entails.of_eq hm_buf) Entails.rfl)) ?_
      repeat (first | rw [readSlice_pair_lo] | rw [readSlice_pair_hi])
      sym_stack_free
      sym_ret!
    | inr errRepr =>
      dsimp only [IoResultFileOut]
      refine Reaches.mono_pre
        (Entails.trans (by sep_perm : _ ⊢ ptsToUninit outPtr 16 ∗ _)
          (Entails.trans (sepConj_mono (Entails.of_eq hsplit_out) Entails.rfl) (by sep_perm))) ?_
      rw [hx8]
      sym_steps
      refine uninit_of_ptsTo_fs (addr := sp' + 24#64) (bs := pathBytes ++ [0#8]) (n := pathBytes.length + 1)
        (by sep_perm) (by simp) ?_
      have hm_buf : ptsToUninit (sp' + 24#64) (pathBytes.length + 1) ∗
          ptsToUninit (sp' + 24#64 + BitVec.ofNat 64 (pathBytes.length + 1)) (383 - pathBytes.length) =
          ptsToUninit (sp' + 24#64) 384 := by
        have h := ptsToUninit_split (sp' + 24#64) (pathBytes.length + 1) (383 - pathBytes.length) (by omega)
        simpa [show pathBytes.length + 1 + (383 - pathBytes.length) = 384 by omega] using h.symm
      refine Reaches.mono_pre
        (Entails.trans (by sep_perm : _ ⊢
            (ptsToUninit (sp' + 24#64) (pathBytes.length + 1) ∗
              ptsToUninit (sp' + 24#64 + BitVec.ofNat 64 (pathBytes.length + 1)) (383 - pathBytes.length)) ∗ _)
          (sepConj_mono (Entails.of_eq hm_buf) Entails.rfl)) ?_
      repeat (first | rw [readSlice_pair_lo] | rw [readSlice_pair_hi])
      sym_stack_free
      sym_ret!

/-! ## 5. Heap-Allocated Slow Path (`pathLen > 383`) & Unified `OpenOptions::_open` -/

private theorem abiCallOk_weaken_stack {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {spec : AbiSpec} {s' : Nat} (hle : spec.stackNeed ≤ s')
    (h : AbiCallOk onExit entry ctx spec) :
    AbiCallOk onExit entry ctx { spec with stackNeed := s' } := by
  apply AbiCallOk.def_iff.mpr
  intro rb0 avail hsp havail
  exact AbiCallOk.def_iff.mp h rb0 avail hsp (Nat.le_trans hle havail)

private theorem abiCallOk_frame_state {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {spec : AbiSpec} (F : SepProp)
    (h : AbiCallOk onExit entry ctx spec) :
    AbiCallOk onExit entry ctx
      { stackNeed := spec.stackNeed
        pre := fun rb => spec.pre rb ∗ F
        post := fun rb rb' => spec.post rb rb' ∗ F } := by
  apply AbiCallOk.def_iff.mpr
  intro rb0 avail hsp havail
  have h0 := Reaches.frame F (AbiCallOk.def_iff.mp h rb0 avail hsp havail)
  refine Reaches.mono_pre (by dsimp only; sep_perm) (Reaches.mono_post (fun pc' => ?_) h0)
  dsimp only
  refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (sepConj_mono Entails.rfl ?_)
  refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _)) (sepExists_mono fun rb' => ?_)
  sep_perm

/-- Placement predicate for the long-slice (`len ≥ 16`) path of `CString::new::spec_new_impl`,
    extending `cstringSpecNewImplPlacementOk` with no veneers at `+0x58` (`memcpy`) and
    `+0xa4` (`core::slice::memchr::memchr_aligned`). -/
@[expose] def cstringSpecNewLongPlacementOk (pl : LinkPlacement) : Prop :=
  cstringSpecNewImplPlacementOk pl ∧
  pl.veneerAt cstringSpecNewImplAtom.id 0x58 = none ∧
  pl.veneerAt cstringSpecNewImplAtom.id 0xa4 = none

/-- Existential-pointer contract for the long-slice (`16 ≤ pathBytes.length`, `len + 1 < 2^63`,
    NUL-free) path of `CString::new::<&[u8]>::spec_new_impl(slicePtr, len, sret=sretPtr)`. -/
@[expose] def cstringSpecNewLongExistSpec (innerStack : Nat)
    (slicePtr sretPtr : BitVec 64) (pathBytes : List (BitVec 8))
    (preAlloc : SepProp) (postState : BitVec 64 → SepProp) : AbiSpec where
  stackNeed := 96 + innerStack
  pre := fun rb =>
    ⌜rb.x0 = slicePtr ∧ rb.x1 = BitVec.ofNat 64 pathBytes.length ∧ rb.x8 = sretPtr⌝ ∗
    ptsToUninit sretPtr 24 ∗ preAlloc
  post := fun _ _ =>
    ∃ₛ allocPtr : BitVec 64,
      ⌜allocPtr ≠ 0#64 ∧ allocPtr.toNat + (pathBytes.length + 1) ≤ 2 ^ 64⌝ ∗
      ptsToU64 sretPtr .full (-1#64) ∗
      ptsToU64 (sretPtr + 8#64) .full allocPtr ∗
      ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 (pathBytes.length + 1)) ∗
      ptsTo allocPtr .full (pathBytes ++ [0#8]) ∗
      postState allocPtr

#derive_abi_frames cstringSpecNewLongExistSpec

/-- Long-slice (`16 ≤ pathBytes.length`, `pathBytes.length + 1 < 2^63`, NUL-free) proof of
    `CString::new::<&[u8]>::spec_new_impl` with existential allocator return `allocPtr`. -/
theorem cstring_spec_new_long_exist_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (innerStack : Nat) (hinner80 : 80 ≤ innerStack)
    (slicePtr sretPtr : BitVec 64) (pathBytes : List (BitVec 8))
    (hlen_ge : 16 ≤ pathBytes.length) (hlen_lt : pathBytes.length + 1 < 2 ^ 63)
    (preAlloc : SepProp) (midAlloc midCopy postState : BitVec 64 → SepProp)
    (hpl : cstringSpecNewLongPlacementOk pl)
    (hcode : ctx ⊢ cstringSpecNewImplCode pl)
    (hpl_from : cstringFromVecUncheckedPlacementOk pl)
    (hcode_from : ctx ⊢ cstringFromVecUncheckedCode pl)
    (hshim : AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2") ctx
      { stackNeed := innerStack, pre := fun _ => emp, post := fun _ _ => emp })
    (halloc : AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc") ctx
      { stackNeed := innerStack
        pre := fun rb => ⌜rb.x0 = BitVec.ofNat 64 (pathBytes.length + 1) ∧ rb.x1 = 1#64⌝ ∗ preAlloc
        post := fun _ rb' =>
          ∃ₛ allocPtr : BitVec 64,
            ⌜rb'.x0 = allocPtr ∧ allocPtr ≠ 0#64 ∧ allocPtr.toNat + (pathBytes.length + 1) ≤ 2 ^ 64⌝ ∗
            ptsToUninit allocPtr (pathBytes.length + 1) ∗ midAlloc allocPtr })
    (hmemcpy : ∀ allocPtr : BitVec 64, allocPtr ≠ 0#64 → allocPtr.toNat + (pathBytes.length + 1) ≤ 2 ^ 64 →
      AbiCallOk onExit (pl.symAddr "memcpy") ctx
        { stackNeed := innerStack
          pre := fun rb =>
            ⌜rb.x0 = allocPtr ∧ rb.x1 = slicePtr ∧ rb.x2 = BitVec.ofNat 64 pathBytes.length⌝ ∗
            ptsToUninit allocPtr pathBytes.length ∗ midAlloc allocPtr
          post := fun _ rb' => ⌜rb'.x0 = allocPtr⌝ ∗ ptsTo allocPtr .full pathBytes ∗ midCopy allocPtr })
    (hmemchr : ∀ allocPtr : BitVec 64, allocPtr ≠ 0#64 → allocPtr.toNat + (pathBytes.length + 1) ≤ 2 ^ 64 →
      AbiCallOk onExit (pl.symAddr "_RNvNtNtCs2kXltWtc1W_4core5slice6memchr14memchr_aligned") ctx
        { stackNeed := innerStack
          pre := fun rb =>
            ⌜rb.x0.truncate 8 = 0#8 ∧ rb.x1 = slicePtr ∧ rb.x2 = BitVec.ofNat 64 pathBytes.length⌝ ∗
            midCopy allocPtr
          post := fun _ rb' => ⌜rb'.x0 = 0#64⌝ ∗ postState allocPtr }) :
    AbiCallOk onExit (pl.symAddr cstringSpecNewImplSym) ctx
      (cstringSpecNewLongExistSpec innerStack slicePtr sretPtr pathBytes preAlloc postState) := by
  obtain ⟨⟨hsym, hven2c, hven3c, hvendc⟩, hven58, hvena4⟩ := hpl
  unfold cstringSpecNewImplCode at hcode; rw [hsym]
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [cstringSpecNewLongExistSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = slicePtr ∧ rb0.x1 = BitVec.ofNat 64 pathBytes.length ∧ rb0.x8 = sretPtr⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (96 + innerStack) ∗ ptsToUninit sretPtr 24 ∗ preAlloc))
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hx8⟩ => ?_)
  sym_stack_alloc 96
  let sp' : BitVec 64 := rb0.sp - 96#64
  sym_steps
  sym_branch hmi
  · exfalso
    rw [hx1] at hmi
    have hmsb : (BitVec.ofNat 64 pathBytes.length + 1#64).msb = false := by
      rw [BitVec.msb_eq_decide]
      have hto : (BitVec.ofNat 64 pathBytes.length + 1#64).toNat = pathBytes.length + 1 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      simp [hto]; omega
    simp [hmsb] at hmi
  · sym_steps
    sym_call (hshim)
    have hadd1 : BitVec.ofNat 64 pathBytes.length + 1#64 = BitVec.ofNat 64 (pathBytes.length + 1) := by bv_omega
    rw [hx1, hadd1]
    sym_steps
    sym_call (halloc)
    refine Reaches.mono_pre
      (P' := (∃ₛ allocPtr : BitVec 64,
        ⌜rb_ret.x0 = allocPtr ∧ allocPtr ≠ 0#64 ∧ allocPtr.toNat + (pathBytes.length + 1) ≤ 2 ^ 64⌝ ∗
        ptsToUninit allocPtr (pathBytes.length + 1) ∗ midAlloc allocPtr) ∗ _)
      (by sep_perm) ?_
    refine Reaches.mono_pre (Entails.of_eq (sepExists_sepConj_left _ _)) (Reaches.exists_left fun allocPtr => ?_)
    refine Reaches.mono_pre
      (P' := ⌜rb_ret.x0 = allocPtr ∧ allocPtr ≠ 0#64 ∧ allocPtr.toNat + (pathBytes.length + 1) ≤ 2 ^ 64⌝ ∗ _)
      (by sep_perm) (Reaches.pure_left fun ⟨hret_ptr, halloc_nz, halloc_bd⟩ => ?_)
    sym_branch hnull
    · exfalso; rw [hret_ptr] at hnull; exact halloc_nz (beq_iff_eq.mp hnull)
    · sym_steps
      sym_branch hlen0
      · exfalso
        have h0 : BitVec.ofNat 64 pathBytes.length = 0#64 := beq_iff_eq.mp hlen0
        have hnat := congrArg BitVec.toNat h0
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pathBytes.length < 2 ^ 64)] at hnat
        omega
      · have halloc_split : ptsToUninit allocPtr (pathBytes.length + 1) =
            ptsToUninit allocPtr pathBytes.length ∗
            ptsToUninit (allocPtr + BitVec.ofNat 64 pathBytes.length) 1 :=
          ptsToUninit_split allocPtr pathBytes.length 1 (by omega)
        refine Reaches.mono_pre
          (Entails.trans (by sep_perm : _ ⊢ ptsToUninit allocPtr (pathBytes.length + 1) ∗ _)
            (Entails.trans (sepConj_mono (Entails.of_eq halloc_split) Entails.rfl) (by sep_perm))) ?_
        rw [hret_ptr, hx0]
        sym_steps
        sym_call (hmemcpy allocPtr halloc_nz halloc_bd)
        sym_steps
        sym_branch hhi
        · sym_steps
          sym_call (hmemchr allocPtr halloc_nz halloc_bd)
          refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = 0#64⌝ ∗ _)
            (by sep_perm) (Reaches.pure_left fun hmc0 => ?_)
          rw [hmc0]
          sym_steps
          have hvec_split :
              ptsTo (sp' + 8#64) .full (leBytes64 (BitVec.ofNat 64 (pathBytes.length + 1)) ++ leBytes64 allocPtr) =
              ptsToU64 (sp' + 8#64) .full (BitVec.ofNat 64 pathBytes.length + 1#64) ∗
              ptsToU64 (sp' + 8#64 + 8#64) .full allocPtr := by
            rw [← hadd1]
            simpa [ptsToU64] using ptsTo_append (addr := sp' + 8#64) (dq := .full)
              (bs1 := leBytes64 (BitVec.ofNat 64 pathBytes.length + 1#64)) (bs2 := leBytes64 allocPtr)
              (by simp [leBytes64])
          have ha16_vec : sp' + 8#64 + 8#64 = sp' + 16#64 := by bv_omega
          refine Reaches.mono_pre
            (Entails.trans (by sep_perm : _ ⊢
                ptsTo (sp' + 8#64) .full (leBytes64 (BitVec.ofNat 64 (pathBytes.length + 1)) ++ leBytes64 allocPtr) ∗ _)
              (Entails.trans (sepConj_mono (Entails.of_eq hvec_split) Entails.rfl) (by sep_perm))) ?_
          rw [ha16_vec]
          have hfrom := abiCallOk_weaken_stack (s' := innerStack)
            (by dsimp only [cstringFromVecUncheckedExactSpec]; omega)
            (cstring_from_vec_unchecked_exact_sym_ok (onExit := onExit) (sp' + 8#64) allocPtr
              (BitVec.ofNat 64 pathBytes.length) .full hpl_from hcode_from)
          sym_call (hfrom)
          refine Reaches.mono_pre
            (P' := ⌜rb_ret.x0 = allocPtr ∧ rb_ret.x1 = BitVec.ofNat 64 pathBytes.length + 1#64⌝ ∗ _)
            (by sep_perm) (Reaches.pure_left fun ⟨hfx0, hfx1⟩ => ?_)
          have hjoin_nul :
              ptsTo allocPtr .full pathBytes ∗
              ptsToU8 (allocPtr + BitVec.ofNat 64 pathBytes.length) .full 0#8 =
              ptsTo allocPtr .full (pathBytes ++ [0#8]) := by
            have h := ptsTo_append (addr := allocPtr) (dq := .full) (bs1 := pathBytes) (bs2 := [0#8]) (by simp; omega)
            simpa [ptsToU8] using h.symm
          have hsret_split : ptsToUninit sretPtr 24 =
              ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 16 :=
            ptsToUninit_split sretPtr 8 16 (by omega)
          refine Reaches.mono_pre
            (Entails.trans (by sep_perm : _ ⊢
                (ptsTo allocPtr .full pathBytes ∗
                  ptsToU8 (allocPtr + BitVec.ofNat 64 pathBytes.length) .full 0#8) ∗
                ptsToUninit sretPtr 24 ∗ _)
              (Entails.trans
                (sepConj_mono (Entails.of_eq hjoin_nul) (sepConj_mono (Entails.of_eq hsret_split) Entails.rfl))
                (by sep_perm))) ?_
          rw [hx8, hfx0, hfx1, hadd1]
          sym_steps
          have hsret_out_split :
              ptsTo (sretPtr + 8#64) .full (leBytes64 allocPtr ++ leBytes64 (BitVec.ofNat 64 (pathBytes.length + 1))) =
              ptsToU64 (sretPtr + 8#64) .full allocPtr ∗
              ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 (pathBytes.length + 1)) := by
            have h := ptsTo_append (addr := sretPtr + 8#64) (dq := .full)
              (bs1 := leBytes64 allocPtr) (bs2 := leBytes64 (BitVec.ofNat 64 (pathBytes.length + 1)))
              (by simp [leBytes64])
            have h8 : (leBytes64 allocPtr).length = 8 := rfl
            have ha16 : sretPtr + 8#64 + 8#64 = sretPtr + 16#64 := by bv_omega
            rw [h8, ha16] at h; simpa [ptsToU64] using h
          refine Reaches.mono_pre
            (Entails.trans (by sep_perm : _ ⊢
                ptsTo (sretPtr + 8#64) .full (leBytes64 allocPtr ++ leBytes64 (BitVec.ofNat 64 (pathBytes.length + 1))) ∗ _)
              (Entails.trans (sepConj_mono (Entails.of_eq hsret_out_split) Entails.rfl) (by sep_perm))) ?_
          refine uninit_of_ptsToU64_fs (addr := sp' + 8#64) (v := BitVec.ofNat 64 (pathBytes.length + 1)) (by sep_perm) ?_
          refine uninit_of_ptsToU64_fs (addr := sp' + 16#64) (v := allocPtr) (by sep_perm) ?_
          refine uninit_of_ptsToU64_fs (addr := sp' + 24#64) (v := BitVec.ofNat 64 pathBytes.length) (by sep_perm) ?_
          repeat (first | rw [readSlice_pair_lo] | rw [readSlice_pair_hi])
          sym_stack_free
          sym_ret
          refine Entails.trans ?_ (bupd_intro _)
          refine Entails.trans ?_ (sepExists_intro _ allocPtr)
          dsimp only [ptsToU64]
          sep_frame
        · exfalso
          have hle15 : ¬(15 < (BitVec.ofNat 64 pathBytes.length).toNat) := by
            simpa [BitVec.lt_def] using hhi
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pathBytes.length < 2 ^ 64)] at hle15
          omega

/-- Existential-pointer variant of `run_with_cstr_file_ok_sym_ok`: `spec_new_impl` returns an
    existential non-null `cstrPtr`, which is passed to `fnPtr`, zeroed at byte 0, and freed via
    `___rust_dealloc`. -/
theorem run_with_cstr_file_exist_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (innerStack : Nat) (outPtr pathPtr pathLen envPtr fnPtr cstrLen : BitVec 64)
    (preState postState : SepProp) (midCstr midCall : BitVec 64 → SepProp) (b0 : BitVec 8)
    (hcstr_nz : cstrLen ≠ 0#64)
    (hpl : runWithCstrFilePlacementOk pl)
    (hcode : ctx ⊢ runWithCstrFileCode pl)
    (hnew : ∀ sretPtr : BitVec 64,
      AbiCallOk onExit (pl.symAddr cstringSpecNewImplSym) ctx
        { stackNeed := innerStack
          pre := fun rb => ⌜rb.x0 = pathPtr ∧ rb.x1 = pathLen ∧ rb.x8 = sretPtr⌝ ∗
            ptsToUninit sretPtr 24 ∗ preState
          post := fun _ _ =>
            ∃ₛ cstrPtr : BitVec 64,
              ⌜cstrPtr ≠ 0#64 ∧ cstrPtr.toNat + cstrLen.toNat ≤ 2 ^ 64⌝ ∗
              ptsToU64 sretPtr .full (-1#64) ∗
              ptsToU64 (sretPtr + 8#64) .full cstrPtr ∗
              ptsToU64 (sretPtr + 16#64) .full cstrLen ∗ midCstr cstrPtr })
    (hfn : ∀ cstrPtr : BitVec 64, cstrPtr ≠ 0#64 → cstrPtr.toNat + cstrLen.toNat ≤ 2 ^ 64 →
      AbiCallOk onExit fnPtr ctx
        { stackNeed := innerStack
          pre := fun rb => ⌜rb.x0 = envPtr ∧ rb.x1 = cstrPtr ∧ rb.x2 = cstrLen ∧ rb.x8 = outPtr⌝ ∗
            midCstr cstrPtr
          post := fun _ _ => ptsToU8 cstrPtr .full b0 ∗ midCall cstrPtr })
    (hdealloc : ∀ cstrPtr : BitVec 64, cstrPtr ≠ 0#64 → cstrPtr.toNat + cstrLen.toNat ≤ 2 ^ 64 →
      AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc") ctx
        { stackNeed := innerStack
          pre := fun rb => ⌜rb.x0 = cstrPtr ∧ rb.x1 = cstrLen ∧ rb.x2.truncate 32 = 1#32⌝ ∗
            ptsToU8 cstrPtr .full 0#8 ∗ midCall cstrPtr
          post := fun _ _ => postState }) :
    AbiCallOk onExit (pl.symAddr runWithCstrFileSym) ctx
      (runWithCstrFileSpec innerStack outPtr pathPtr pathLen envPtr fnPtr preState postState) := by
  obtain ⟨hsym, hven30, hven8c⟩ := hpl
  unfold runWithCstrFileCode at hcode; rw [hsym]
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [runWithCstrFileSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = outPtr ∧ rb0.x1 = pathPtr ∧ rb0.x2 = pathLen ∧ rb0.x3 = envPtr ∧ rb0.x4 = fnPtr⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (96 + innerStack) ∗ preState))
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hx2, hx3, hx4⟩ => ?_)
  sym_stack_alloc 96
  sym_steps
  have hsp_split : ptsToUninit (rb0.sp - 96#64) 32 =
      ptsToUninit (rb0.sp - 96#64) 24 ∗ ptsToUninit (rb0.sp - 96#64 + 24#64) 8 :=
    ptsToUninit_split (rb0.sp - 96#64) 24 8 (by omega)
  refine Reaches.mono_pre
    (Entails.trans (by sep_perm : _ ⊢ ptsToUninit (rb0.sp - 96#64) 32 ∗ _)
      (Entails.trans (sepConj_mono (Entails.of_eq hsp_split) Entails.rfl) (by sep_perm))) ?_
  rw [hx1, hx2]
  sym_call (hnew (rb0.sp - 96#64))
  refine Reaches.mono_pre
    (P' := (∃ₛ cstrPtr : BitVec 64,
      ⌜cstrPtr ≠ 0#64 ∧ cstrPtr.toNat + cstrLen.toNat ≤ 2 ^ 64⌝ ∗
      ptsToU64 (rb0.sp - 96#64) .full (-1#64) ∗
      ptsToU64 (rb0.sp - 96#64 + 8#64) .full cstrPtr ∗
      ptsToU64 (rb0.sp - 96#64 + 16#64) .full cstrLen ∗ midCstr cstrPtr) ∗ _)
    (by sep_perm) ?_
  refine Reaches.mono_pre (Entails.of_eq (sepExists_sepConj_left _ _)) (Reaches.exists_left fun cstrPtr => ?_)
  refine Reaches.mono_pre
    (P' := ⌜cstrPtr ≠ 0#64 ∧ cstrPtr.toNat + cstrLen.toNat ≤ 2 ^ 64⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨hcstr_ptr_nz, hcstr_bd⟩ => ?_)
  sym_steps
  rw [hx4, hx3, hx0]
  sym_call (hfn cstrPtr hcstr_ptr_nz hcstr_bd)
  sym_steps
  sym_branch hzero
  · exfalso; exact hcstr_nz (beq_iff_eq.mp hzero)
  · sym_steps
    sym_call (hdealloc cstrPtr hcstr_ptr_nz hcstr_bd)
    sym_steps
    repeat (first | rw [readSlice_pair_lo] | rw [readSlice_pair_hi])
    sym_stack_free
    sym_ret!

/-- Heap-allocated slow path (`383 < pathLen < 2^64`) of `OpenOptions::_open`, parameterized over
    `run_with_cstr_allocating<File>`. -/
theorem open_options_open_slow_raw_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (innerStack : Nat) (optsPtr pathPtr outPtr : BitVec 64)
    (pathLen : Nat) (hlen_gt : 383 < pathLen) (hlen_lt : pathLen < 2 ^ 64)
    (res : Sum (BitVec 32) (BitVec 64))
    (preState postState : SepProp)
    (hpl : openOptionsOpenPlacementOk pl)
    (hcode : ctx ⊢ openOptionsOpenCode pl)
    (hrun : ∀ (localOut envPtr : BitVec 64),
      AbiCallOk onExit (pl.symAddr runWithCstrFileSym) ctx
        (runWithCstrFileSpec innerStack localOut pathPtr (BitVec.ofNat 64 pathLen)
          envPtr (pl.symAddr fileOpenClosureSym)
          (ptsToUninit localOut 16 ∗ ptsToU64 envPtr .full optsPtr ∗ preState)
          (IoResultFileOut localOut res ∗ ptsToU64 envPtr .full optsPtr ∗ postState))) :
    AbiCallOk onExit (pl.symAddr openOptionsOpenSym) ctx
      (openOptionsOpenSpec (96 + innerStack) optsPtr pathPtr outPtr pathLen res preState postState) := by
  obtain ⟨hsym, _, hrun_addr, hclos_addr, _, _, _, hvenc4⟩ := hpl
  unfold openOptionsOpenCode at hcode; rw [hsym]
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [openOptionsOpenSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = optsPtr ∧ rb0.x1 = pathPtr ∧ rb0.x2 = BitVec.ofNat 64 pathLen ∧ rb0.x8 = outPtr⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (496 + (96 + innerStack)) ∗ ptsToUninit outPtr 16 ∗ preState))
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hx2, hx8⟩ => ?_)
  sym_stack_alloc 496
  let sp' : BitVec 64 := rb0.sp - 496#64
  sym_steps
  sym_branch hhi
  · have hsp_split : ptsToUninit sp' 432 =
        ptsToUninit sp' 8 ∗ ptsToUninit (sp' + 8#64) 16 ∗ ptsToUninit (sp' + 24#64) 408 := by
      have h1 := ptsToUninit_split sp' 8 424 (by omega)
      have h2 := ptsToUninit_split (sp' + 8#64) 16 408 (by omega)
      have ha24 : sp' + 8#64 + 16#64 = sp' + 24#64 := by bv_omega
      rw [ha24] at h2; rw [h1, h2]
    refine Reaches.mono_pre
      (Entails.trans (by sep_perm : _ ⊢ ptsToUninit sp' 432 ∗ _)
        (Entails.trans (sepConj_mono (Entails.of_eq hsp_split) Entails.rfl) (by sep_perm))) ?_
    sym_steps
    have hclos_id : pl.atomAddr rNCNvMsi_NtNtNtCsiKaSbYLw9fL_3std3sys2fs4unixNtB7_4File4open0BdAtomId =
        pl.symAddr fileOpenClosureSym := hclos_addr
    have ha456 : rb0.sp - 496#64 + 448#64 + 8#64 = sp' + 456#64 := by dsimp only [sp']; bv_omega
    rw [hx0, hx1, hx2, hclos_id, ha456]
    have hrun_atom := hrun (sp' + 8#64) (sp' + 456#64)
    rw [← hrun_addr] at hrun_atom
    change AbiCallOk onExit (pl.atomAddr rINvNtNtNtCsiKaSbYLw9fL_3std3sys7helpers14small_c_string24run_with_cstr_allocatingNtNtNtB6_2fs4unix4FileEB8AtomId) _ _ at hrun_atom
    sym_call (hrun_atom)
    have hsplit_out : ptsToUninit outPtr 16 =
        ptsToUninit outPtr 4 ∗ ptsToUninit (outPtr + 4#64) 4 ∗ ptsToUninit (outPtr + 8#64) 8 := by
      have h1 := ptsToUninit_split outPtr 4 12 (by omega)
      have h2 := ptsToUninit_split (outPtr + 4#64) 4 8 (by omega)
      have ha8 : outPtr + 4#64 + 4#64 = outPtr + 8#64 := by bv_omega
      rw [ha8] at h2; rw [h1, h2]
    cases res with
    | inl fd =>
      dsimp only [IoResultFileOut]
      refine Reaches.mono_pre
        (Entails.trans (by sep_perm : _ ⊢ ptsToUninit outPtr 16 ∗ _)
          (Entails.trans (sepConj_mono (Entails.of_eq hsplit_out) Entails.rfl) (by sep_perm))) ?_
      rw [hx8]
      sym_steps
      repeat (first | rw [readSlice_pair_lo] | rw [readSlice_pair_hi])
      sym_stack_free
      sym_ret!
    | inr errRepr =>
      dsimp only [IoResultFileOut]
      refine Reaches.mono_pre
        (Entails.trans (by sep_perm : _ ⊢ ptsToUninit outPtr 16 ∗ _)
          (Entails.trans (sepConj_mono (Entails.of_eq hsplit_out) Entails.rfl) (by sep_perm))) ?_
      rw [hx8]
      sym_steps
      repeat (first | rw [readSlice_pair_lo] | rw [readSlice_pair_hi])
      sym_stack_free
      sym_ret!
  · exfalso
    have hle : ¬(383 < (BitVec.ofNat 64 pathLen).toNat) := by
      rw [hx2] at hhi; simpa [BitVec.lt_def] using hhi
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen_lt] at hle
    omega

/-- Combined placement requirements for both fast (`len ≤ 383`) and slow (`len > 383`) paths of
    `OpenOptions::_open`. -/
@[expose] def openOptionsOpenAllPlacementOk (pl : LinkPlacement) : Prop :=
  openOptionsOpenPlacementOk pl ∧
  runWithCstrFilePlacementOk pl ∧
  fileOpenClosurePlacementOk pl ∧
  cstringSpecNewLongPlacementOk pl ∧
  cstringFromVecUncheckedPlacementOk pl

/-- Combined code bundle for both fast and slow paths of `OpenOptions::_open`. -/
@[expose] def openOptionsOpenAllCode (pl : LinkPlacement) : SepProp :=
  openOptionsOpenCode pl ∗
  runWithCstrFileCode pl ∗
  fileOpenClosureCode pl ∗
  cstringSpecNewImplCode pl ∗
  cstringFromVecUncheckedCode pl

instance openOptionsOpenAllCode_persistent (pl : LinkPlacement) :
    SepPersistent (openOptionsOpenAllCode pl) := by
  unfold openOptionsOpenAllCode; infer_instance

/-- End-to-end heap slow path (`383 < pathBytes.length`, `pathBytes.length + 1 < 2^63`, NUL-free)
    of `OpenOptions::_open`, composing `open_options_open_slow_raw_sym_ok`,
    `run_with_cstr_file_exist_sym_ok`, `cstring_spec_new_long_exist_sym_ok`, and
    `file_open_closure_sym_ok` directly down to `__rust_alloc`/`memcpy`/`memchr_aligned`/
    `File::open_c`/`__rust_dealloc`. -/
theorem open_options_open_slow_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (leafStack : Nat) (hleaf80 : 80 ≤ leafStack)
    (optsPtr pathPtr outPtr : BitVec 64)
    (pathBytes : List (BitVec 8))
    (hlen_gt : 383 < pathBytes.length) (hlen_lt : pathBytes.length + 1 < 2 ^ 63)
    (res : Sum (BitVec 32) (BitVec 64))
    (preState postState : SepProp)
    (midAlloc midCopy midCstr midOpen : BitVec 64 → SepProp)
    (hpl : openOptionsOpenAllPlacementOk pl)
    (hcode : ctx ⊢ openOptionsOpenAllCode pl)
    (hshim : AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2") ctx
      { stackNeed := leafStack, pre := fun _ => emp, post := fun _ _ => emp })
    (halloc : AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc") ctx
      { stackNeed := leafStack
        pre := fun rb => ⌜rb.x0 = BitVec.ofNat 64 (pathBytes.length + 1) ∧ rb.x1 = 1#64⌝ ∗ preState
        post := fun _ rb' =>
          ∃ₛ allocPtr : BitVec 64,
            ⌜rb'.x0 = allocPtr ∧ allocPtr ≠ 0#64 ∧ allocPtr.toNat + (pathBytes.length + 1) ≤ 2 ^ 64⌝ ∗
            ptsToUninit allocPtr (pathBytes.length + 1) ∗ midAlloc allocPtr })
    (hmemcpy : ∀ allocPtr : BitVec 64, allocPtr ≠ 0#64 → allocPtr.toNat + (pathBytes.length + 1) ≤ 2 ^ 64 →
      AbiCallOk onExit (pl.symAddr "memcpy") ctx
        { stackNeed := leafStack
          pre := fun rb =>
            ⌜rb.x0 = allocPtr ∧ rb.x1 = pathPtr ∧ rb.x2 = BitVec.ofNat 64 pathBytes.length⌝ ∗
            ptsToUninit allocPtr pathBytes.length ∗ midAlloc allocPtr
          post := fun _ rb' => ⌜rb'.x0 = allocPtr⌝ ∗ ptsTo allocPtr .full pathBytes ∗ midCopy allocPtr })
    (hmemchr : ∀ allocPtr : BitVec 64, allocPtr ≠ 0#64 → allocPtr.toNat + (pathBytes.length + 1) ≤ 2 ^ 64 →
      AbiCallOk onExit (pl.symAddr "_RNvNtNtCs2kXltWtc1W_4core5slice6memchr14memchr_aligned") ctx
        { stackNeed := leafStack
          pre := fun rb =>
            ⌜rb.x0.truncate 8 = 0#8 ∧ rb.x1 = pathPtr ∧ rb.x2 = BitVec.ofNat 64 pathBytes.length⌝ ∗
            midCopy allocPtr
          post := fun _ rb' => ⌜rb'.x0 = 0#64⌝ ∗ midCstr allocPtr })
    (hopenC : ∀ (localOut allocPtr : BitVec 64),
      allocPtr ≠ 0#64 → allocPtr.toNat + (pathBytes.length + 1) ≤ 2 ^ 64 →
      AbiCallOk onExit (pl.symAddr fileOpenCSym) ctx
        { stackNeed := leafStack
          pre := fun rb =>
            ⌜rb.x0 = localOut ∧ rb.x1 = allocPtr ∧ rb.x2 = optsPtr⌝ ∗
            ptsToUninit localOut 16 ∗ ptsTo allocPtr .full (pathBytes ++ [0#8]) ∗ midCstr allocPtr
          post := fun _ _ =>
            IoResultFileOut localOut res ∗ ptsTo allocPtr .full (pathBytes ++ [0#8]) ∗ midOpen allocPtr })
    (hdealloc : ∀ allocPtr : BitVec 64, allocPtr ≠ 0#64 → allocPtr.toNat + (pathBytes.length + 1) ≤ 2 ^ 64 →
      AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc") ctx
        { stackNeed := leafStack
          pre := fun rb =>
            ⌜rb.x0 = allocPtr ∧ rb.x1 = BitVec.ofNat 64 (pathBytes.length + 1) ∧ rb.x2.truncate 32 = 1#32⌝ ∗
            ptsToUninit allocPtr (pathBytes.length + 1) ∗ midOpen allocPtr
          post := fun _ _ => postState }) :
    AbiCallOk onExit (pl.symAddr openOptionsOpenSym) ctx
      (openOptionsOpenSpec (192 + leafStack) optsPtr pathPtr outPtr pathBytes.length res preState postState) := by
  obtain ⟨hpl_open, hpl_run, hpl_clos, hpl_new, hpl_from⟩ := hpl
  unfold openOptionsOpenAllCode at hcode
  have hcode_open : ctx ⊢ openOptionsOpenCode pl :=
    Entails.trans hcode (Entails.trans (by sep_perm) (sepConj_elim_left _ _))
  have hcode_run : ctx ⊢ runWithCstrFileCode pl :=
    Entails.trans hcode (Entails.trans (by sep_perm) (sepConj_elim_left _ _))
  have hcode_clos : ctx ⊢ fileOpenClosureCode pl :=
    Entails.trans hcode (Entails.trans (by sep_perm) (sepConj_elim_left _ _))
  have hcode_new : ctx ⊢ cstringSpecNewImplCode pl :=
    Entails.trans hcode (Entails.trans (by sep_perm) (sepConj_elim_left _ _))
  have hcode_from : ctx ⊢ cstringFromVecUncheckedCode pl :=
    Entails.trans hcode (Entails.trans (by sep_perm) (sepConj_elim_left _ _))
  have h192 : 192 + leafStack = 96 + (96 + leafStack) := by omega
  rw [h192]
  refine open_options_open_slow_raw_sym_ok (96 + leafStack) optsPtr pathPtr outPtr
    pathBytes.length hlen_gt (by omega) res preState postState hpl_open hcode_open ?_
  intro localOut envPtr
  have hcstr_nz : BitVec.ofNat 64 (pathBytes.length + 1) ≠ 0#64 := by
    intro h0; have hnat := congrArg BitVec.toNat h0
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pathBytes.length + 1 < 2 ^ 64)] at hnat
    omega
  have hcstr_toNat : (BitVec.ofNat 64 (pathBytes.length + 1)).toNat = pathBytes.length + 1 := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pathBytes.length + 1 < 2 ^ 64)]
  have hb0_eq : pathBytes = pathBytes[0]'(by omega) :: pathBytes.tail := by
    cases pathBytes with
    | nil => simp at hlen_gt
    | cons _ _ => rfl
  refine run_with_cstr_file_exist_sym_ok (96 + leafStack) localOut pathPtr
    (BitVec.ofNat 64 pathBytes.length) envPtr (pl.symAddr fileOpenClosureSym)
    (BitVec.ofNat 64 (pathBytes.length + 1))
    (ptsToUninit localOut 16 ∗ ptsToU64 envPtr .full optsPtr ∗ preState)
    (IoResultFileOut localOut res ∗ ptsToU64 envPtr .full optsPtr ∗ postState)
    (fun p => ptsToUninit localOut 16 ∗ ptsToU64 envPtr .full optsPtr ∗
      ptsTo p .full (pathBytes ++ [0#8]) ∗ midCstr p)
    (fun p => IoResultFileOut localOut res ∗ ptsToU64 envPtr .full optsPtr ∗
      ptsTo (p + 1#64) .full (pathBytes.tail ++ [0#8]) ∗ midOpen p)
    (pathBytes[0]'(by omega)) hcstr_nz hpl_run hcode_run ?_ ?_ ?_
  · intro sretPtr
    have hnew0 := cstring_spec_new_long_exist_sym_ok leafStack hleaf80 pathPtr sretPtr pathBytes
      (by omega) hlen_lt preState midAlloc midCopy midCstr
      hpl_new hcode_new hpl_from hcode_from hshim halloc hmemcpy hmemchr
    have hnewF := abiCallOk_frame_state (ptsToUninit localOut 16 ∗ ptsToU64 envPtr .full optsPtr) hnew0
    apply AbiCallOk.def_iff.mpr
    intro rb0 avail hsp havail
    have hre := AbiCallOk.def_iff.mp hnewF rb0 avail hsp havail
    refine Reaches.mono_pre (by dsimp only [cstringSpecNewLongExistSpec]; sep_perm)
      (Reaches.mono_post (fun pc' => ?_) hre)
    dsimp only [cstringSpecNewLongExistSpec]
    refine sepConj_mono Entails.rfl (sepExists_mono fun rb' => ?_)
    refine Entails.trans (by sep_perm : _ ⊢
        (∃ₛ allocPtr : BitVec 64,
          ⌜allocPtr ≠ 0#64 ∧ allocPtr.toNat + (pathBytes.length + 1) ≤ 2 ^ 64⌝ ∗
          ptsToU64 sretPtr .full (-1#64) ∗
          ptsToU64 (sretPtr + 8#64) .full allocPtr ∗
          ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 (pathBytes.length + 1)) ∗
          ptsTo allocPtr .full (pathBytes ++ [0#8]) ∗ midCstr allocPtr) ∗ _) ?_
    refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _)) (sepExists_elim fun allocPtr => ?_)
    refine Entails.trans (by sep_perm : _ ⊢
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp avail ∗ _)
      (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
        (Entails.trans ?_ (sepExists_intro _ allocPtr)))))
    rw [hcstr_toNat]; sep_perm
  · intro cstrPtr hcstr_ptr_nz hcstr_bd
    rw [hcstr_toNat] at hcstr_bd
    have hopen0 := hopenC localOut cstrPtr hcstr_ptr_nz hcstr_bd
    have hclos0 := file_open_closure_sym_ok leafStack envPtr optsPtr localOut cstrPtr .full
      (ptsToUninit localOut 16 ∗ ptsTo cstrPtr .full (pathBytes ++ [0#8]) ∗ midCstr cstrPtr)
      (IoResultFileOut localOut res ∗ ptsTo cstrPtr .full (pathBytes ++ [0#8]) ∗ midOpen cstrPtr)
      hpl_clos hcode_clos hopen0
    have hclosW := abiCallOk_weaken_stack (s' := 96 + leafStack) (by dsimp only [fileOpenClosureSpec]; omega) hclos0
    apply AbiCallOk.def_iff.mpr
    intro rb0 avail hsp havail
    dsimp only
    refine Reaches.mono_pre
      (P' := ⌜rb0.x0 = envPtr ∧ rb0.x1 = cstrPtr ∧ rb0.x2 = BitVec.ofNat 64 (pathBytes.length + 1) ∧ rb0.x8 = localOut⌝ ∗
        (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp avail ∗
          ptsToUninit localOut 16 ∗ ptsToU64 envPtr .full optsPtr ∗
          ptsTo cstrPtr .full (pathBytes ++ [0#8]) ∗ midCstr cstrPtr))
      (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, _, hx8⟩ => ?_)
    have hre := AbiCallOk.def_iff.mp hclosW rb0 avail hsp havail
    refine Reaches.mono_pre
      (Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
        (Entails.trans (sepConj_mono (pure_intro (P := emp)
          (φ := rb0.x0 = envPtr ∧ rb0.x1 = cstrPtr ∧ rb0.x8 = localOut) ⟨hx0, hx1, hx8⟩) Entails.rfl)
          (by dsimp only [fileOpenClosureSpec]; sep_perm)))
      (Reaches.mono_post (fun pc' => ?_) hre)
    dsimp only [fileOpenClosureSpec]
    refine sepConj_mono Entails.rfl (sepExists_mono fun rb' => ?_)
    have hsplit_cstr : ptsTo cstrPtr .full (pathBytes ++ [0#8]) =
        ptsToU8 cstrPtr .full (pathBytes[0]'(by omega)) ∗
        ptsTo (cstrPtr + 1#64) .full (pathBytes.tail ++ [0#8]) := by
      have h := ptsTo_append (addr := cstrPtr) (dq := .full)
        (bs1 := [pathBytes[0]'(by omega)]) (bs2 := pathBytes.tail ++ [0#8]) (by simp; omega)
      have hcons : [pathBytes[0]'(by omega)] ++ (pathBytes.tail ++ [0#8]) = pathBytes ++ [0#8] := by
        calc [pathBytes[0]'(by omega)] ++ (pathBytes.tail ++ [0#8])
            = (pathBytes[0]'(by omega) :: pathBytes.tail) ++ [0#8] := rfl
          _ = pathBytes ++ [0#8] := by rw [← hb0_eq]
      rw [hcons] at h; simpa [ptsToU8] using h
    rw [hsplit_cstr]; sep_perm
  · intro cstrPtr hcstr_ptr_nz hcstr_bd
    rw [hcstr_toNat] at hcstr_bd
    have hd0 := abiCallOk_frame_state (IoResultFileOut localOut res ∗ ptsToU64 envPtr .full optsPtr)
      (abiCallOk_weaken_stack (s' := 96 + leafStack) (by dsimp only; omega) (hdealloc cstrPtr hcstr_ptr_nz hcstr_bd))
    apply AbiCallOk.def_iff.mpr
    intro rb0 avail hsp havail
    have hre := AbiCallOk.def_iff.mp hd0 rb0 avail hsp havail
    have hjoin_zero :
        ptsToU8 cstrPtr .full 0#8 ∗ ptsTo (cstrPtr + 1#64) .full (pathBytes.tail ++ [0#8]) =
        ptsTo cstrPtr .full (0#8 :: (pathBytes.tail ++ [0#8])) := by
      have h := ptsTo_append (addr := cstrPtr) (dq := .full)
        (bs1 := [0#8]) (bs2 := pathBytes.tail ++ [0#8]) (by simp; omega)
      simpa [ptsToU8] using h.symm
    refine uninit_of_ptsTo_fs (addr := cstrPtr) (bs := 0#8 :: (pathBytes.tail ++ [0#8]))
      (n := pathBytes.length + 1)
      (by dsimp only; rw [← hjoin_zero]; sep_perm) (by simp; omega) ?_
    refine Reaches.mono_pre (by dsimp only; sep_perm) (Reaches.mono_post (fun pc' => ?_) hre)
    dsimp only; refine sepConj_mono Entails.rfl (sepExists_mono fun rb' => by sep_perm)

/-- Unified `OpenOptions::_open` theorem covering ALL valid NUL-free paths of any length
    (`pathBytes.length + 1 < 2^63`), dispatching between the stack-buffer fast path
    (`pathBytes.length ≤ 383`) and the heap-allocated `CString` slow path (`383 < pathBytes.length`). -/
theorem open_options_open_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (leafStack : Nat) (hleaf80 : 80 ≤ leafStack)
    (optsPtr pathPtr outPtr : BitVec 64)
    (pathBytes : List (BitVec 8))
    (hlen_lt : pathBytes.length + 1 < 2 ^ 63)
    (res : Sum (BitVec 32) (BitVec 64))
    (preState midFastCopy postState : SepProp)
    (midSlowAlloc midSlowCopy midSlowCstr midSlowOpen : BitVec 64 → SepProp)
    (hpl : openOptionsOpenAllPlacementOk pl)
    (hcode : ctx ⊢ openOptionsOpenAllCode pl)
    (hmemcpy_fast : pathBytes.length ≤ 383 → ∀ dst : BitVec 64,
      AbiCallOk onExit (pl.symAddr "memcpy") ctx
        { stackNeed := leafStack
          pre := fun rb =>
            ⌜rb.x0 = dst ∧ rb.x1 = pathPtr ∧ rb.x2 = BitVec.ofNat 64 pathBytes.length⌝ ∗
            ptsToUninit dst pathBytes.length ∗ preState
          post := fun _ rb' => ⌜rb'.x0 = dst⌝ ∗ ptsTo dst .full pathBytes ∗ midFastCopy })
    (hcstr_fast : pathBytes.length ≤ 383 → ∀ (bufPtr sretPtr : BitVec 64),
      AbiCallOk onExit (pl.symAddr cstrFromBytesWithNulSym) ctx
        { stackNeed := leafStack
          pre := fun rb =>
            ⌜rb.x0 = bufPtr ∧ rb.x1 = BitVec.ofNat 64 (pathBytes.length + 1) ∧ rb.x8 = sretPtr⌝ ∗
            ptsToUninit sretPtr 24 ∗ ptsTo bufPtr .full (pathBytes ++ [0#8]) ∗ midFastCopy
          post := fun _ _ =>
            ptsToU64 sretPtr .full 0#64 ∗
            ptsToU64 (sretPtr + 8#64) .full bufPtr ∗
            ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 (pathBytes.length + 1)) ∗
            ptsTo bufPtr .full (pathBytes ++ [0#8]) ∗ midFastCopy })
    (hopenC_fast : pathBytes.length ≤ 383 → ∀ (localOut bufPtr : BitVec 64),
      AbiCallOk onExit (pl.symAddr fileOpenCSym) ctx
        { stackNeed := leafStack
          pre := fun rb =>
            ⌜rb.x0 = localOut ∧ rb.x1 = bufPtr ∧ rb.x2 = optsPtr⌝ ∗
            ptsToUninit localOut 16 ∗ ptsTo bufPtr .full (pathBytes ++ [0#8]) ∗ midFastCopy
          post := fun _ _ =>
            IoResultFileOut localOut res ∗ ptsTo bufPtr .full (pathBytes ++ [0#8]) ∗ postState })
    (hshim_slow : 383 < pathBytes.length →
      AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2") ctx
        { stackNeed := leafStack, pre := fun _ => emp, post := fun _ _ => emp })
    (halloc_slow : 383 < pathBytes.length →
      AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc") ctx
        { stackNeed := leafStack
          pre := fun rb => ⌜rb.x0 = BitVec.ofNat 64 (pathBytes.length + 1) ∧ rb.x1 = 1#64⌝ ∗ preState
          post := fun _ rb' =>
            ∃ₛ allocPtr : BitVec 64,
              ⌜rb'.x0 = allocPtr ∧ allocPtr ≠ 0#64 ∧ allocPtr.toNat + (pathBytes.length + 1) ≤ 2 ^ 64⌝ ∗
              ptsToUninit allocPtr (pathBytes.length + 1) ∗ midSlowAlloc allocPtr })
    (hmemcpy_slow : 383 < pathBytes.length →
      ∀ allocPtr : BitVec 64, allocPtr ≠ 0#64 → allocPtr.toNat + (pathBytes.length + 1) ≤ 2 ^ 64 →
      AbiCallOk onExit (pl.symAddr "memcpy") ctx
        { stackNeed := leafStack
          pre := fun rb =>
            ⌜rb.x0 = allocPtr ∧ rb.x1 = pathPtr ∧ rb.x2 = BitVec.ofNat 64 pathBytes.length⌝ ∗
            ptsToUninit allocPtr pathBytes.length ∗ midSlowAlloc allocPtr
          post := fun _ rb' => ⌜rb'.x0 = allocPtr⌝ ∗ ptsTo allocPtr .full pathBytes ∗ midSlowCopy allocPtr })
    (hmemchr_slow : 383 < pathBytes.length →
      ∀ allocPtr : BitVec 64, allocPtr ≠ 0#64 → allocPtr.toNat + (pathBytes.length + 1) ≤ 2 ^ 64 →
      AbiCallOk onExit (pl.symAddr "_RNvNtNtCs2kXltWtc1W_4core5slice6memchr14memchr_aligned") ctx
        { stackNeed := leafStack
          pre := fun rb =>
            ⌜rb.x0.truncate 8 = 0#8 ∧ rb.x1 = pathPtr ∧ rb.x2 = BitVec.ofNat 64 pathBytes.length⌝ ∗
            midSlowCopy allocPtr
          post := fun _ rb' => ⌜rb'.x0 = 0#64⌝ ∗ midSlowCstr allocPtr })
    (hopenC_slow : 383 < pathBytes.length →
      ∀ (localOut allocPtr : BitVec 64),
      allocPtr ≠ 0#64 → allocPtr.toNat + (pathBytes.length + 1) ≤ 2 ^ 64 →
      AbiCallOk onExit (pl.symAddr fileOpenCSym) ctx
        { stackNeed := leafStack
          pre := fun rb =>
            ⌜rb.x0 = localOut ∧ rb.x1 = allocPtr ∧ rb.x2 = optsPtr⌝ ∗
            ptsToUninit localOut 16 ∗ ptsTo allocPtr .full (pathBytes ++ [0#8]) ∗ midSlowCstr allocPtr
          post := fun _ _ =>
            IoResultFileOut localOut res ∗ ptsTo allocPtr .full (pathBytes ++ [0#8]) ∗ midSlowOpen allocPtr })
    (hdealloc_slow : 383 < pathBytes.length →
      ∀ allocPtr : BitVec 64, allocPtr ≠ 0#64 → allocPtr.toNat + (pathBytes.length + 1) ≤ 2 ^ 64 →
      AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc") ctx
        { stackNeed := leafStack
          pre := fun rb =>
            ⌜rb.x0 = allocPtr ∧ rb.x1 = BitVec.ofNat 64 (pathBytes.length + 1) ∧ rb.x2.truncate 32 = 1#32⌝ ∗
            ptsToUninit allocPtr (pathBytes.length + 1) ∗ midSlowOpen allocPtr
          post := fun _ _ => postState }) :
    AbiCallOk onExit (pl.symAddr openOptionsOpenSym) ctx
      (openOptionsOpenSpec (192 + leafStack) optsPtr pathPtr outPtr pathBytes.length res preState postState) := by
  by_cases hle : pathBytes.length ≤ 383
  · have hcode_open : ctx ⊢ openOptionsOpenCode pl :=
      Entails.trans hcode (by unfold openOptionsOpenAllCode; exact sepConj_elim_left _ _)
    exact open_options_open_fast_sym_ok (192 + leafStack) optsPtr pathPtr outPtr pathBytes hle res
      preState midFastCopy postState hpl.1 hcode_open
      (fun dst => abiCallOk_weaken_stack (s' := 192 + leafStack) (by dsimp only; omega) (hmemcpy_fast hle dst))
      (fun bufPtr sretPtr => abiCallOk_weaken_stack (s' := 192 + leafStack) (by dsimp only; omega) (hcstr_fast hle bufPtr sretPtr))
      (fun localOut bufPtr => abiCallOk_weaken_stack (s' := 192 + leafStack) (by dsimp only; omega) (hopenC_fast hle localOut bufPtr))
  · have hgt : 383 < pathBytes.length := by omega
    exact open_options_open_slow_sym_ok leafStack hleaf80 optsPtr pathPtr outPtr pathBytes hgt hlen_lt
      res preState postState midSlowAlloc midSlowCopy midSlowCstr midSlowOpen hpl hcode
      (hshim_slow hgt) (halloc_slow hgt) (hmemcpy_slow hgt) (hmemchr_slow hgt) (hopenC_slow hgt) (hdealloc_slow hgt)

end

end VerifiedLibraries.RustStd
