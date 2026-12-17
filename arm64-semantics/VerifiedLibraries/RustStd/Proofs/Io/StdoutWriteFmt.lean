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
public import VerifiedLibraries.RustStd.Proofs.Io.StdoutInit
public import VerifiedLibraries.RustStd.Proofs.Io.StdoutFmtWrite
import ProofLib.Arm64.V4.Upper
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
import VerifiedLibraries.RustStd.Proofs.Io.StdoutWriteFmtV4
import VerifiedLibraries.RustStd.Proofs.Io.StdoutWriteFmtWpV4

/-!
# `print_to_buffer_if_capture_used` & `<&Stdout as Write>::write_fmt` (`Io.StdoutWriteFmt`)

1. `print_to_buffer_if_capture_used`
   (`_RNvNtNtCsiKaSbYLw9fL_3std2io5stdio31print_to_buffer_if_capture_used`):
   when `OUTPUT_CAPTURE_USED = 0#8`, immediately returns `0#64` (`false`).
2. `<&Stdout as Write>::write_fmt`
   (`_RNvXsf_NtNtCsiKaSbYLw9fL_3std2io5stdioRNtB5_6StdoutNtB7_5Write9write_fmt`):
   acquires the uncontended `ReentrantLock` on `STDOUT` (`tid ≠ 0#64`), runs `core::fmt::write`
   on stack-allocated `Adapter<StdoutLock>`, releases the lock, and returns `0#64` (`Ok(())`).
   Proved both parameterized over `hfmt` (`coreFmtWriteTargetSpec`) and instantiated end-to-end
   for `u64` / `usize` decimal + newline on `StdoutPayloadReady`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.Mallocng

abbrev outputCaptureUsedAtom : ObjDataAtom := rNvNtNtCsiKaSbYLw9fL_3std2io5stdio19OUTPUT_CAPTURE_USED_0Atom
abbrev printToBufferIfCaptureUsedAtom : CodeAtom := rNvNtNtCsiKaSbYLw9fL_3std2io5stdio31print_to_buffer_if_capture_usedAtom
abbrev printToBufferIfCaptureUsedSym : String := "_RNvNtNtCsiKaSbYLw9fL_3std2io5stdio31print_to_buffer_if_capture_used"
abbrev stdoutWriteFmtAtom : CodeAtom := rNvXsf_NtNtCsiKaSbYLw9fL_3std2io5stdioRNtB5_6StdoutNtB7_5Write9write_fmtAtom
abbrev stdoutWriteFmtSym : String := "_RNvXsf_NtNtCsiKaSbYLw9fL_3std2io5stdioRNtB5_6StdoutNtB7_5Write9write_fmt"

#derive_abi_frames coreFmtWriteTargetSpec

/-! ## 1. `print_to_buffer_if_capture_used` -/

/-- `BssDataAtomInit` for `OUTPUT_CAPTURE_USED` is definitionally `ptsToU8 ... .full 0#8`. -/
theorem output_capture_used_bss_ptsToU8 (pl : LinkPlacement) :
    BssDataAtomInit outputCaptureUsedAtom pl =
      ptsToU8 (pl.atomAddr outputCaptureUsedAtom.id) .full 0#8 := rfl

/-- Contract for `std::io::stdio::print_to_buffer_if_capture_used` when `OUTPUT_CAPTURE_USED = 0#8`. -/
@[expose] def printToBufferIfCaptureUsedSpec (pl : LinkPlacement) (dqCap : Dfrac) : AbiSpec where
  stackNeed := 96
  pre := fun _ => ptsToU8 (pl.atomAddr outputCaptureUsedAtom.id) dqCap 0#8
  post := fun _ rb' => ⌜rb'.x0 = 0#64⌝ ∗ ptsToU8 (pl.atomAddr outputCaptureUsedAtom.id) dqCap 0#8

#derive_abi_frames printToBufferIfCaptureUsedSpec

/-- Atom-level proof of `print_to_buffer_if_capture_used` (`OUTPUT_CAPTURE_USED = 0#8`). -/
theorem print_to_buffer_if_capture_used_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (dqCap : Dfrac)
    (hcode : ctx ⊢ CodeAtomLoaded printToBufferIfCaptureUsedAtom pl) :
    AbiCallOk onExit (pl.atomAddr printToBufferIfCaptureUsedAtom.id) ctx
      (printToBufferIfCaptureUsedSpec pl dqCap) := by
  let envCtx : ProofLib.Arm64.V4.Arm64EnvCtx :=
    { symAddr := fun sym =>
        if sym = 0 then pl.atomAddr outputCaptureUsedAtom.id else 0#64
      calls := fun _ _ _ => False
      callsInd := fun _ _ _ => False }
  have hLower := printToBufferIfCaptureUsed_lower_l2 (onExit := onExit) (pl := pl) (ctx := ctx)
    (envCtx := envCtx) hcode rfl
  let v4Spec : ProofLib.V4.V4CallSpec SepProp :=
    { cc := ccId_gpr 0 1
      pre := fun args => ⌜args = []⌝ ∗ ptsToU8 (pl.atomAddr outputCaptureUsedAtom.id) dqCap 0#8
      post := fun _ rets =>
        ⌜rets = [.int .w64 0#64]⌝ ∗ ptsToU8 (pl.atomAddr outputCaptureUsedAtom.id) dqCap 0#8 }
  refine AbiCallOk.conseq (spec := ProofLib.Arm64.V4.V4CallSpec.toAbiSpec cc0_1 96 v4Spec)
    (Nat.le_refl 96) ?_ ?_
    (ProofLib.Arm64.V4.abiCallOk_of_abiLowerSoundTermNoTpidr hLower fun args ab => ?_)
  · intro _
    dsimp only [printToBufferIfCaptureUsedSpec, ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, v4Spec]
    exact pure_sepConj_intro_left rfl Entails.rfl
  · intro _ rb'
    dsimp only [printToBufferIfCaptureUsedSpec, ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, v4Spec]
    apply pure_sepConj_elim_left; intro hrets
    change [ProofLib.V4.Val.int .w64 rb'.x0] = _ at hrets
    simp only [List.cons.injEq, ProofLib.V4.Val.int.injEq, heq_eq_eq, and_true, true_and] at hrets
    exact pure_sepConj_intro_left hrets Entails.rfl
  · dsimp only [v4Spec]
    rw [sepConj_assoc]
    apply pure_sepConj_elim_left; intro hargs; subst hargs
    exact Entails.trans (printToBufferIfCaptureUsed_wp dqCap (envCtx := envCtx)
        (cfg := { tlsBase := 0#64 }) (ab := ab) rfl)
      (ProofLib.V4.wpFnTerm_mono ProofLib.Arm64.V4.arm64V4Arch .erased envCtx { tlsBase := 0#64 }
        printToBufferIfCaptureUsed_l2 ab (fun _ => Entails.rfl)
        (fun _ => by change ⌜False⌝ ⊢ _; rw [← sepConj_emp ⌜False⌝]; exact pure_sepConj_elim_left False.elim)
        (fun _ _ h => h) _)

@[fn_spec "_RNvNtNtCsiKaSbYLw9fL_3std2io5stdio31print_to_buffer_if_capture_used"]
theorem print_to_buffer_if_capture_used_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (dqCap : Dfrac)
    (hsym : pl.symAddr printToBufferIfCaptureUsedSym = pl.atomAddr printToBufferIfCaptureUsedAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded printToBufferIfCaptureUsedAtom pl) :
    AbiCallOk onExit (pl.symAddr printToBufferIfCaptureUsedSym) ctx
      (printToBufferIfCaptureUsedSpec pl dqCap) := by
  rw [hsym]; exact print_to_buffer_if_capture_used_atom_ok dqCap hcode

/-! ## 2. `<&Stdout as Write>::write_fmt` -/

/-- Pure layout and thread-ID invariants for `<&Stdout as Write>::write_fmt`. -/
@[expose] def StdoutWriteFmtInvs (pl : LinkPlacement) (selfRefPtr stdoutStructPtr tp tid : BitVec 64) : Prop :=
  selfRefPtr.toNat % 8 = 0 ∧ stdoutStructPtr.toNat % 8 = 0 ∧ tid ≠ 0#64 ∧
  (tp + currentThreadIdTlsOff pl).toNat % 8 = 0 ∧
  (stdoutGlobalAddr pl).toNat % 8 = 0 ∧ (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 64

/-- Precondition resources for `<&Stdout as Write>::write_fmt` parameterized over `fmtPre`. -/
@[expose] def stdoutWriteFmtPre (pl : LinkPlacement) (selfRefPtr stdoutStructPtr tp tid : BitVec 64)
    (dqRef dqStd dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8) (fmtPre : SepProp) : SepProp :=
  ptsToU64 selfRefPtr dqRef stdoutStructPtr ∗ ptsToU64 stdoutStructPtr dqStd (stdoutGlobalAddr pl) ∗
  tpidrOwn dqTp tp ∗ ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
  ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
  ptsToU64 (stdoutGlobalAddr pl) .full 0#64 ∗
  ptsToU32 (stdoutGlobalAddr pl + 8#64) .full 0#32 ∗
  ptsToU32 (stdoutGlobalAddr pl + 12#64) .full 0#32 ∗ fmtPre

/-- Postcondition resources for `<&Stdout as Write>::write_fmt` parameterized over `fmtPost`. -/
@[expose] def stdoutWriteFmtPost (pl : LinkPlacement) (selfRefPtr stdoutStructPtr tp tid : BitVec 64)
    (dqRef dqStd dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8) (fmtPost : SepProp) : SepProp :=
  ptsToU64 selfRefPtr dqRef stdoutStructPtr ∗ ptsToU64 stdoutStructPtr dqStd (stdoutGlobalAddr pl) ∗
  tpidrOwn dqTp tp ∗ ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
  ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
  ptsToU64 (stdoutGlobalAddr pl) .full 0#64 ∗
  ptsToU32 (stdoutGlobalAddr pl + 8#64) .full 0#32 ∗
  ptsToU32 (stdoutGlobalAddr pl + 12#64) .full 0#32 ∗ fmtPost

/-- Parameterized ABI contract for `<&Stdout as Write>::write_fmt`. -/
@[expose] def stdoutWriteFmtSpec (pl : LinkPlacement)
    (selfRefPtr stdoutStructPtr templatePtr argsPtr tp tid : BitVec 64)
    (dqRef dqStd dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
    (fmtNeed : Nat) (fmtPre fmtPost : SepProp) : AbiSpec where
  stackNeed := 128 + fmtNeed
  pre := fun rb =>
    ⌜rb.x0 = selfRefPtr ∧ rb.x1 = templatePtr ∧ rb.x2 = argsPtr ∧
      StdoutWriteFmtInvs pl selfRefPtr stdoutStructPtr tp tid⌝ ∗
    stdoutWriteFmtPre pl selfRefPtr stdoutStructPtr tp tid dqRef dqStd dqTp dqTid dqLse lseFlag fmtPre
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    stdoutWriteFmtPost pl selfRefPtr stdoutStructPtr tp tid dqRef dqStd dqTp dqTid dqLse lseFlag fmtPost

#derive_abi_frames stdoutWriteFmtSpec

/-- Atom-level proof of `<&Stdout as Write>::write_fmt` parameterized over `hfmt`. -/
theorem stdout_write_fmt_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (selfRefPtr stdoutStructPtr templatePtr argsPtr tp tid : BitVec 64)
    (dqRef dqStd dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
    (fmtNeed : Nat) (fmtPre fmtPost : SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded stdoutWriteFmtAtom pl)
    (hcas4 : AbiCallOk onExit (pl.symAddr "__aarch64_cas4_acq") ctx
      (aarch64Cas4AcqSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 0#32))
    (hswp4 : AbiCallOk onExit (pl.symAddr "__aarch64_swp4_rel") ctx
      (aarch64Swp4RelSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 1#32))
    (hven_cas : pl.veneerAt stdoutWriteFmtAtom.id 0xc8 = none)
    (hven_fw : pl.veneerAt stdoutWriteFmtAtom.id 0xfc = none)
    (hven_swp : pl.veneerAt stdoutWriteFmtAtom.id 0x180 = none)
    (hfmt : ∀ (adapterPtr lockPtr : BitVec 64),
      adapterPtr = lockPtr + 8#64 → adapterPtr.toNat % 8 = 0 → lockPtr.toNat % 8 = 0 →
      AbiCallOk onExit (pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write") ctx
        (coreFmtWriteTargetSpec adapterPtr (adapterStdoutLockVtableAddr pl) templatePtr argsPtr fmtNeed
          (ptsToU64 adapterPtr .full lockPtr ∗ ptsToU64 lockPtr .full (stdoutGlobalAddr pl) ∗ fmtPre)
          (ptsToU64 adapterPtr .full lockPtr ∗ ptsToU64 lockPtr .full (stdoutGlobalAddr pl) ∗ fmtPost)
          0#32)) :
    AbiCallOk onExit (pl.atomAddr stdoutWriteFmtAtom.id) ctx
      (stdoutWriteFmtSpec pl selfRefPtr stdoutStructPtr templatePtr argsPtr tp tid
        dqRef dqStd dqTp dqTid dqLse lseFlag fmtNeed fmtPre fmtPost) := by
  let casSpec : ProofLib.V4.V4CallSpec SepProp :=
    { cc := ccId_outlineAtomic3
      pre := fun args =>
        ⌜args = [.int .w64 0#64, .int .w64 1#64, .int .w64 (stdoutGlobalAddr pl + 8#64)] ∧
          (stdoutGlobalAddr pl + 8#64).toNat % 4 = 0⌝ ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
        ptsToU32 (stdoutGlobalAddr pl + 8#64) .full 0#32
      post := fun args rets =>
        match args with
        | [.int .w64 a0, .int .w64 a1, .int .w64 a2] =>
          ⌜rets = [.int .w64 0#64]⌝ ∗
          ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
          ptsToU32 a2 .full (if 0#32 == a0.truncate 32 then a1.truncate 32 else 0#32)
        | _ => ⌜False⌝ }
  let swpSpec : ProofLib.V4.V4CallSpec SepProp :=
    { cc := ccId_outlineAtomic2
      pre := fun args =>
        ⌜args = [.int .w64 0#64, .int .w64 (stdoutGlobalAddr pl + 8#64)] ∧
          (stdoutGlobalAddr pl + 8#64).toNat % 4 = 0⌝ ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
        ptsToU32 (stdoutGlobalAddr pl + 8#64) .full 1#32
      post := fun args rets =>
        match args with
        | [.int .w64 a0, .int .w64 a1] =>
          ⌜rets = [.int .w64 1#64]⌝ ∗
          ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
          ptsToU32 a1 .full (a0.truncate 32)
        | _ => ⌜False⌝ }
  let fwSpec (adapterPtr lockPtr : BitVec 64) : ProofLib.V4.V4CallSpec SepProp :=
    { cc := ccId_gpr 4 1
      pre := fun args =>
        ⌜args = [.int .w64 adapterPtr, .int .w64 (adapterStdoutLockVtableAddr pl),
          .int .w64 templatePtr, .int .w64 argsPtr]⌝ ∗
        ptsToU64 lockPtr .full (stdoutGlobalAddr pl) ∗
        ptsToU64 adapterPtr .full lockPtr ∗
        ptsToU64 (adapterPtr + 8#64) .full 0#64 ∗ fmtPre
      post := fun _ rets =>
        (∃ₛ r0 : BitVec 64, ⌜rets = [.int .w64 r0] ∧ r0.truncate 32 = 0#32⌝) ∗
        ptsToU64 lockPtr .full (stdoutGlobalAddr pl) ∗
        ptsToU64 adapterPtr .full lockPtr ∗
        ptsToU64 (adapterPtr + 8#64) .full 0#64 ∗ fmtPost }
  let envCtx : ProofLib.Arm64.V4.Arm64EnvCtx :=
    { symAddr := fun sym =>
        if sym = 0 then currentThreadIdTlsOff pl
        else if sym = 1 then adapterStdoutLockVtableAddr pl
        else 0#64
      calls := fun sym cc spec =>
        (sym = 2 ∧ cc = ccId_outlineAtomic3 ∧ spec = casSpec) ∨
        (sym = 3 ∧ cc = ccId_gpr 4 1 ∧
          ∃ adapterPtr lockPtr : BitVec 64,
            adapterPtr = lockPtr + 8#64 ∧ adapterPtr.toNat % 8 = 0 ∧ lockPtr.toNat % 8 = 0 ∧
            spec = fwSpec adapterPtr lockPtr) ∨
        (sym = 4 ∧ cc = ccId_outlineAtomic2 ∧ spec = swpSpec)
      callsInd := fun _ _ _ => False }
  have hLower := stdoutWriteFmt_lower_l2 (onExit := onExit) (pl := pl) (ctx := ctx)
    (envCtx := envCtx) (dqTp := dqTp) fmtNeed hcode hven_cas hven_fw hven_swp rfl rfl
    (by
      intro spec hcall
      rcases hcall with ⟨_, _, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · refine ⟨by simp [LinkPlacement.isUndefWeakTarget], ?_⟩
        refine ProofLib.Arm64.V4.Bridges.fnSpecAt_of_abiCallOk_v4 (cc := ccOutlineAtomic3) (stackNeed := 0)
          (callConvToCallSig?_ccOutlineAtomic3 0 .sysv) (Nat.le_refl 0) ?_ ?_ hcas4
        · intro rb; dsimp only [casSpec, aarch64Cas4AcqSpec]
          apply pure_sepConj_elim_left; rintro ⟨hargs, hal⟩
          change [ProofLib.V4.Val.int .w64 rb.x0, ProofLib.V4.Val.int .w64 rb.x1,
            ProofLib.V4.Val.int .w64 rb.x2] = _ at hargs
          simp only [List.cons.injEq, ProofLib.V4.Val.int.injEq, heq_eq_eq, and_true, true_and] at hargs
          rw [hargs.2.2]; exact pure_sepConj_intro_left hal Entails.rfl
        · intro rb rb'; dsimp only [casSpec, aarch64Cas4AcqSpec]
          apply pure_sepConj_elim_left; rintro ⟨hx0, _⟩
          exact pure_sepConj_intro_left (by
            change [ProofLib.V4.Val.int .w64 rb'.x0] = _; simp [hx0]) Entails.rfl
      · cases h
      · cases h)
    (by
      intro spec hcall
      rcases hcall with ⟨h, _⟩ | ⟨_, _, adapterPtr, lockPtr, heq, had_al, hlk_al, rfl⟩ | ⟨h, _⟩
      · cases h
      · refine ⟨by simp [LinkPlacement.isUndefWeakTarget], ?_⟩
        refine ProofLib.Arm64.V4.Bridges.fnSpecAt_of_abiCallOk_v4 (cc := cc4_1) (stackNeed := fmtNeed)
          (callConvToCallSig?_cc4_1 fmtNeed .sysv) (Nat.le_refl fmtNeed) ?_ ?_
          (AbiCallOk.frame (ptsToU64 (adapterPtr + 8#64) .full 0#64)
            (hfmt adapterPtr lockPtr heq had_al hlk_al))
        · intro rb; dsimp only [fwSpec, AbiSpec.frame, coreFmtWriteTargetSpec]
          apply pure_sepConj_elim_left; intro hargs
          change [ProofLib.V4.Val.int .w64 rb.x0, ProofLib.V4.Val.int .w64 rb.x1,
            ProofLib.V4.Val.int .w64 rb.x2, ProofLib.V4.Val.int .w64 rb.x3] = _ at hargs
          simp only [List.cons.injEq, ProofLib.V4.Val.int.injEq, heq_eq_eq, and_true, true_and] at hargs
          refine Entails.trans (by sep_perm : _ ⊢
            (ptsToU64 adapterPtr .full lockPtr ∗ ptsToU64 lockPtr .full (stdoutGlobalAddr pl) ∗ fmtPre) ∗
              ptsToU64 (adapterPtr + 8#64) .full 0#64) ?_
          exact sepConj_mono_left _ (pure_sepConj_intro_left ⟨hargs.1, hargs.2.1, hargs.2.2.1, hargs.2.2.2⟩ Entails.rfl)
        · intro _ rb'; dsimp only [fwSpec, AbiSpec.frame, coreFmtWriteTargetSpec]
          rw [sepConj_assoc]
          apply pure_sepConj_elim_left; intro hr0
          refine Entails.trans (by sep_perm : _ ⊢
            emp ∗ (ptsToU64 lockPtr .full (stdoutGlobalAddr pl) ∗
              ptsToU64 adapterPtr .full lockPtr ∗
              ptsToU64 (adapterPtr + 8#64) .full 0#64 ∗ fmtPost)) ?_
          refine sepConj_mono_left _ (Entails.trans ?_ (sepExists_intro _ rb'.x0))
          exact pure_intro ⟨rfl, hr0⟩
      · cases h)
    (by
      intro spec hcall
      rcases hcall with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, rfl⟩
      · cases h
      · cases h
      · refine ⟨by simp [LinkPlacement.isUndefWeakTarget], ?_⟩
        refine ProofLib.Arm64.V4.Bridges.fnSpecAt_of_abiCallOk_v4 (cc := ccOutlineAtomic2) (stackNeed := 0)
          (callConvToCallSig?_ccOutlineAtomic2 0 .sysv) (Nat.le_refl 0) ?_ ?_ hswp4
        · intro rb; dsimp only [swpSpec, aarch64Swp4RelSpec]
          apply pure_sepConj_elim_left; rintro ⟨hargs, hal⟩
          change [ProofLib.V4.Val.int .w64 rb.x0, ProofLib.V4.Val.int .w64 rb.x1] = _ at hargs
          simp only [List.cons.injEq, ProofLib.V4.Val.int.injEq, heq_eq_eq, and_true, true_and] at hargs
          rw [hargs.2]; exact pure_sepConj_intro_left hal Entails.rfl
        · intro rb rb'; dsimp only [swpSpec, aarch64Swp4RelSpec]
          apply pure_sepConj_elim_left; rintro ⟨hx0, _⟩
          exact pure_sepConj_intro_left (by
            change [ProofLib.V4.Val.int .w64 rb'.x0] = _; simp [hx0]) Entails.rfl)
  let v4Spec : ProofLib.V4.V4CallSpec SepProp :=
    { cc := ccId_gpr 3 1
      pre := fun args =>
        ⌜args = [.int .w64 selfRefPtr, .int .w64 templatePtr, .int .w64 argsPtr] ∧
          StdoutWriteFmtInvs pl selfRefPtr stdoutStructPtr tp tid⌝ ∗
        ptsToU64 selfRefPtr dqRef stdoutStructPtr ∗
        ptsToU64 stdoutStructPtr dqStd (stdoutGlobalAddr pl) ∗
        ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
        ptsToU64 (stdoutGlobalAddr pl) .full 0#64 ∗
        ptsToU32 (stdoutGlobalAddr pl + 8#64) .full 0#32 ∗
        ptsToU32 (stdoutGlobalAddr pl + 12#64) .full 0#32 ∗ fmtPre
      post := fun _ rets =>
        ⌜rets = [.int .w64 0#64]⌝ ∗
        ptsToU64 selfRefPtr dqRef stdoutStructPtr ∗
        ptsToU64 stdoutStructPtr dqStd (stdoutGlobalAddr pl) ∗
        ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
        ptsToU64 (stdoutGlobalAddr pl) .full 0#64 ∗
        ptsToU32 (stdoutGlobalAddr pl + 8#64) .full 0#32 ∗
        ptsToU32 (stdoutGlobalAddr pl + 12#64) .full 0#32 ∗ fmtPost }
  refine AbiCallOk.conseq (Nat.le_refl (128 + fmtNeed)) ?_ ?_
    (ProofLib.Arm64.V4.abiCallOk_of_abiLowerSoundTermTpidrDfracWith tp v4Spec hLower
      fun args ab hLayout => ?_)
  · intro rb
    dsimp only [stdoutWriteFmtSpec, stdoutWriteFmtPre, v4Spec]
    apply pure_sepConj_elim_left; rintro ⟨hx0, hx1, hx2, hinvs⟩
    refine Entails.trans (by sep_perm : _ ⊢ tpidrOwn dqTp tp ∗ _) (sepConj_mono_right _ ?_)
    exact pure_sepConj_intro_left ⟨by change [ProofLib.V4.Val.int .w64 rb.x0,
      ProofLib.V4.Val.int .w64 rb.x1, ProofLib.V4.Val.int .w64 rb.x2] = _; simp [hx0, hx1, hx2],
      hinvs⟩ Entails.rfl
  · intro _ rb'
    dsimp only [stdoutWriteFmtSpec, stdoutWriteFmtPost, v4Spec]
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜ProofLib.Arm64.V4.readCallConvRets cc3_1 rb' = [ProofLib.V4.Val.int .w64 0#64]⌝ ∗ _) ?_
    apply pure_sepConj_elim_left; intro hrets
    change [ProofLib.V4.Val.int .w64 rb'.x0] = _ at hrets
    simp only [List.cons.injEq, ProofLib.V4.Val.int.injEq, heq_eq_eq, and_true, true_and] at hrets
    exact pure_sepConj_intro_left hrets (by sep_perm)
  · dsimp only [v4Spec]
    rw [sepConj_assoc]
    apply pure_sepConj_elim_left
    rintro ⟨hargs, h1, h2, h3, h4, h5, h6⟩
    subst hargs
    have hwp := stdoutWriteFmt_wp (onExit := onExit) selfRefPtr stdoutStructPtr templatePtr argsPtr tp
      (currentThreadIdTlsOff pl) tid dqRef dqStd dqTid dqLse lseFlag fmtPre fmtPost
      (envCtx := envCtx) hLayout rfl rfl
      (casSpec := casSpec) (swpSpec := swpSpec) (fwSpec := fwSpec)
      (Or.inl ⟨rfl, rfl, rfl⟩)
      (by dsimp only [casSpec]; apply pure_sepConj_elim_left; intro hal; exact pure_sepConj_intro_left ⟨rfl, hal⟩ Entails.rfl)
      (fun _ => by dsimp only [casSpec]; exact Entails.rfl)
      (fun adapterPtr lockPtr heq had hlk => Or.inr (Or.inl ⟨rfl, rfl, adapterPtr, lockPtr, heq, had, hlk, rfl⟩))
      (fun _ _ _ _ _ => by dsimp only [fwSpec]; exact pure_sepConj_intro_left rfl Entails.rfl)
      (fun _ _ _ _ _ _ => by dsimp only [fwSpec]; exact Entails.rfl)
      (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
      (by dsimp only [swpSpec]; apply pure_sepConj_elim_left; intro hal; exact pure_sepConj_intro_left ⟨rfl, hal⟩ Entails.rfl)
      (fun _ => by dsimp only [swpSpec]; exact Entails.rfl)
    refine Entails.trans ?_ (Entails.trans hwp (ProofLib.V4.wpFnTerm_mono ProofLib.Arm64.V4.arm64V4Arch
      .erased envCtx { tlsBase := tp } stdoutWriteFmt_l2 ab
      (fun _ => Entails.rfl)
      (fun _ => by change ⌜False⌝ ⊢ _; rw [← sepConj_emp ⌜False⌝]; exact pure_sepConj_elim_left False.elim)
      (fun _ _ h => h) _))
    exact sepConj_mono_left _ (pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, h6⟩ Entails.rfl)

@[fn_spec "_RNvXsf_NtNtCsiKaSbYLw9fL_3std2io5stdioRNtB5_6StdoutNtB7_5Write9write_fmt"]
theorem stdout_write_fmt_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (selfRefPtr stdoutStructPtr templatePtr argsPtr tp tid : BitVec 64)
    (dqRef dqStd dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
    (fmtNeed : Nat) (fmtPre fmtPost : SepProp)
    (hsym : pl.symAddr stdoutWriteFmtSym = pl.atomAddr stdoutWriteFmtAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded stdoutWriteFmtAtom pl)
    (hcas4 : AbiCallOk onExit (pl.symAddr "__aarch64_cas4_acq") ctx
      (aarch64Cas4AcqSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 0#32))
    (hswp4 : AbiCallOk onExit (pl.symAddr "__aarch64_swp4_rel") ctx
      (aarch64Swp4RelSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 1#32))
    (hven_cas : pl.veneerAt stdoutWriteFmtAtom.id 0xc8 = none)
    (hven_fw : pl.veneerAt stdoutWriteFmtAtom.id 0xfc = none)
    (hven_swp : pl.veneerAt stdoutWriteFmtAtom.id 0x180 = none)
    (hfmt : ∀ (adapterPtr lockPtr : BitVec 64),
      adapterPtr = lockPtr + 8#64 → adapterPtr.toNat % 8 = 0 → lockPtr.toNat % 8 = 0 →
      AbiCallOk onExit (pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write") ctx
        (coreFmtWriteTargetSpec adapterPtr (adapterStdoutLockVtableAddr pl) templatePtr argsPtr fmtNeed
          (ptsToU64 adapterPtr .full lockPtr ∗ ptsToU64 lockPtr .full (stdoutGlobalAddr pl) ∗ fmtPre)
          (ptsToU64 adapterPtr .full lockPtr ∗ ptsToU64 lockPtr .full (stdoutGlobalAddr pl) ∗ fmtPost)
          0#32)) :
    AbiCallOk onExit (pl.symAddr stdoutWriteFmtSym) ctx
      (stdoutWriteFmtSpec pl selfRefPtr stdoutStructPtr templatePtr argsPtr tp tid
        dqRef dqStd dqTp dqTid dqLse lseFlag fmtNeed fmtPre fmtPost) := by
  rw [hsym]; exact stdout_write_fmt_atom_ok selfRefPtr stdoutStructPtr templatePtr argsPtr tp tid
    dqRef dqStd dqTp dqTid dqLse lseFlag fmtNeed fmtPre fmtPost
    hcode hcas4 hswp4 hven_cas hven_fw hven_swp hfmt

/-! ## 3. End-to-End `u64` / `usize` Instantiation on `StdoutPayloadReady` -/

/-- Pure invariants for `<&Stdout as Write>::write_fmt` specialized to `u64`/`usize` + `"\n"`. -/
@[expose] def StdoutWriteFmtU64Invs (pl : LinkPlacement)
    (selfRefPtr stdoutStructPtr templatePtr argsPtr valPtr tp tid : BitVec 64)
    (bufBytes : List (BitVec 8)) : Prop :=
  selfRefPtr.toNat % 8 = 0 ∧ stdoutStructPtr.toNat % 8 = 0 ∧
  templatePtr.toNat + 4 ≤ 2 ^ 64 ∧ argsPtr.toNat % 8 = 0 ∧ valPtr.toNat % 8 = 0 ∧
  tid ≠ 0#64 ∧ (tp + currentThreadIdTlsOff pl).toNat % 8 = 0 ∧
  bufBytes.length + 21 < Pure.STDOUT_BUF_CAP

/-- ABI contract for `<&Stdout as Write>::write_fmt` instantiated on `StdoutPayloadReady`
    for `u64` / `usize` decimal + newline formatting (`stackNeed = 576`). -/
@[expose] def stdoutWriteFmtU64Spec {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (selfRefPtr stdoutStructPtr templatePtr : BitVec 64) (tdq : Dfrac)
    (argsPtr valPtr fmtFn : BitVec 64) (argsDq valDq : Dfrac) (v : BitVec 64)
    (tp tid : BitVec 64) (dqRef dqStd dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
    (bufBytes outBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 576
  pre := fun rb =>
    ⌜rb.x0 = selfRefPtr ∧ rb.x1 = templatePtr ∧ rb.x2 = argsPtr ∧
      StdoutWriteFmtU64Invs pl selfRefPtr stdoutStructPtr templatePtr argsPtr valPtr tp tid bufBytes⌝ ∗
    ptsToU64 selfRefPtr dqRef stdoutStructPtr ∗ ptsToU64 stdoutStructPtr dqStd (stdoutGlobalAddr pl) ∗
    tpidrOwn dqTp tp ∗ ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    ptsTo templatePtr tdq [0xc0#8, 0x01#8, 0x0a#8, 0x00#8] ∗
    ptsTo argsPtr argsDq (leBytes64 valPtr ++ leBytes64 fmtFn) ∗ ptsToU64 valPtr valDq v ∗
    StdoutPayloadReady pl m bufBytes ∗ stdoutStream outBytes
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    ptsToU64 selfRefPtr dqRef stdoutStructPtr ∗ ptsToU64 stdoutStructPtr dqStd (stdoutGlobalAddr pl) ∗
    tpidrOwn dqTp tp ∗ ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    ptsTo templatePtr tdq [0xc0#8, 0x01#8, 0x0a#8, 0x00#8] ∗
    ptsTo argsPtr argsDq (leBytes64 valPtr ++ leBytes64 fmtFn) ∗ ptsToU64 valPtr valDq v ∗
    StdoutPayloadReady pl m [] ∗
    stdoutStream (outBytes ++ ((bufBytes ++ formatDecimalNat v.toNat) ++ [0x0a#8]))

#derive_abi_frames stdoutWriteFmtU64Spec

/-- Unpack `StdoutPayloadReady pl m bufBytes` exposing `stdoutRefCellWriter`. -/
theorem stdoutPayloadReady_to_refCell {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (bufBytes : List (BitVec 8)) :
    StdoutPayloadReady pl m bufBytes ⊢ ∃ₛ bufPtr : BitVec 64,
      ⌜stdoutGlobalAddr pl ≠ 0#64 ∧ (stdoutGlobalAddr pl).toNat % 8 = 0 ∧
        (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 48 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat % 16 = 0 ∧
        bufPtr.toNat + Pure.STDOUT_BUF_CAP ≤ USER_VA_LIMIT ∧
        bufPtr.toNat + Pure.STDOUT_BUF_CAP ≤ 2 ^ 64 ∧
        Pure.LineWriterBufInv Pure.STDOUT_BUF_CAP bufBytes⌝ ∗
      ptsToU64 (stdoutGlobalAddr pl) .full 0#64 ∗
      ptsToU32 (stdoutGlobalAddr pl + 8#64) .full 0#32 ∗
      ptsToU32 (stdoutGlobalAddr pl + 12#64) .full 0#32 ∗
      stdoutRefCellWriter (stdoutGlobalAddr pl) 1024#64 bufPtr bufBytes ∗
      ptsTo (stdoutGlobalAddr pl + 49#64) .full (List.replicate 7 0#8) ∗
      m.Block bufPtr Pure.STDOUT_BUF_CAP := by
  dsimp only [StdoutPayloadReady, StdoutLineWriterReady, stdoutRefCellWriter]
  apply pure_sepConj_elim_left; rintro ⟨h1, h2, h3⟩; simp only [sepExists_sepConj_right]
  apply sepExists_mono; intro bufPtr; simp only [← sepConj_assoc]
  refine Entails.trans (by sep_cancel : _ ⊢
    ⌜bufPtr ≠ 0#64 ∧ bufPtr.toNat % 16 = 0 ∧ bufPtr.toNat + Pure.STDOUT_BUF_CAP ≤ USER_VA_LIMIT ∧
      bufPtr.toNat + Pure.STDOUT_BUF_CAP ≤ 2 ^ 64 ∧ Pure.LineWriterBufInv Pure.STDOUT_BUF_CAP bufBytes⌝ ∗
    ptsToU64 (stdoutGlobalAddr pl) .full 0#64 ∗ ptsToU32 (stdoutGlobalAddr pl + 8#64) .full 0#32 ∗
    ptsToU32 (stdoutGlobalAddr pl + 12#64) .full 0#32 ∗ ptsToU64 (stdoutGlobalAddr pl + 16#64) .full 0#64 ∗
    bufWriterStdoutFields (stdoutGlobalAddr pl + 24#64) 1024#64 bufPtr bufBytes.length ∗
    bufWriterStdoutBuf 1024#64 bufPtr bufBytes ∗
    ptsTo (stdoutGlobalAddr pl + 49#64) .full (List.replicate 7 0#8) ∗ m.Block bufPtr Pure.STDOUT_BUF_CAP) ?_
  apply pure_sepConj_elim_left; rintro ⟨b1, b2, b3, b4, b5⟩
  have hp : ⌜stdoutGlobalAddr pl ≠ 0#64 ∧ (stdoutGlobalAddr pl).toNat % 8 = 0 ∧
      (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 48 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat % 16 = 0 ∧
      bufPtr.toNat + Pure.STDOUT_BUF_CAP ≤ USER_VA_LIMIT ∧
      bufPtr.toNat + Pure.STDOUT_BUF_CAP ≤ 2 ^ 64 ∧
      Pure.LineWriterBufInv Pure.STDOUT_BUF_CAP bufBytes⌝ = (emp : SepProp) := by
    simp [h1, h2, h3, b1, b2, b3, b4, b5]
  rw [hp]; sep_cancel

/-- Repack `StdoutPayloadReady pl m bufBytes` from `stdoutRefCellWriter`. -/
theorem stdoutPayloadReady_of_refCell {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (bufPtr : BitVec 64) (bufBytes : List (BitVec 8))
    (h1 : stdoutGlobalAddr pl ≠ 0#64) (h2 : (stdoutGlobalAddr pl).toNat % 8 = 0)
    (h3 : (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 48) (b1 : bufPtr ≠ 0#64) (b2 : bufPtr.toNat % 16 = 0)
    (b3 : bufPtr.toNat + Pure.STDOUT_BUF_CAP ≤ USER_VA_LIMIT)
    (b4 : bufPtr.toNat + Pure.STDOUT_BUF_CAP ≤ 2 ^ 64)
    (b5 : Pure.LineWriterBufInv Pure.STDOUT_BUF_CAP bufBytes) :
    (ptsToU64 (stdoutGlobalAddr pl) .full 0#64 ∗ ptsToU32 (stdoutGlobalAddr pl + 8#64) .full 0#32 ∗
      ptsToU32 (stdoutGlobalAddr pl + 12#64) .full 0#32 ∗
      stdoutRefCellWriter (stdoutGlobalAddr pl) 1024#64 bufPtr bufBytes ∗
      ptsTo (stdoutGlobalAddr pl + 49#64) .full (List.replicate 7 0#8) ∗
      m.Block bufPtr Pure.STDOUT_BUF_CAP) ⊢ StdoutPayloadReady pl m bufBytes := by
  dsimp only [StdoutPayloadReady, StdoutLineWriterReady, stdoutRefCellWriter]
  simp only [sepExists_sepConj_right]; refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  have hp1 : ⌜stdoutGlobalAddr pl ≠ 0#64 ∧ (stdoutGlobalAddr pl).toNat % 8 = 0 ∧
      (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 48⌝ = (emp : SepProp) := by simp [h1, h2, h3]
  have hp2 : ⌜bufPtr ≠ 0#64 ∧ bufPtr.toNat % 16 = 0 ∧
      bufPtr.toNat + Pure.STDOUT_BUF_CAP ≤ USER_VA_LIMIT ∧
      bufPtr.toNat + Pure.STDOUT_BUF_CAP ≤ 2 ^ 64 ∧
      Pure.LineWriterBufInv Pure.STDOUT_BUF_CAP bufBytes⌝ = (emp : SepProp) := by
    simp [b1, b2, b3, b4, b5]
  rw [hp1, hp2]; sep_cancel

/-- Helper to unpack `StdoutPayloadReady pl m bufBytes` at the head of a `Reaches` goal. -/
theorem reaches_unpack_stdoutPayloadReady {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (bufBytes : List (BitVec 8))
    {pc : BitVec 64} {P R : SepProp} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ StdoutPayloadReady pl m bufBytes ∗ R)
    (hk : ∀ bufPtr : BitVec 64,
      stdoutGlobalAddr pl ≠ 0#64 → (stdoutGlobalAddr pl).toNat % 8 = 0 →
      (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 48 → bufPtr ≠ 0#64 → bufPtr.toNat % 16 = 0 →
      bufPtr.toNat + Pure.STDOUT_BUF_CAP ≤ USER_VA_LIMIT →
      bufPtr.toNat + Pure.STDOUT_BUF_CAP ≤ 2 ^ 64 →
      Pure.LineWriterBufInv Pure.STDOUT_BUF_CAP bufBytes →
      Reaches onExit pc
        (ptsToU64 (stdoutGlobalAddr pl) .full 0#64 ∗
          ptsToU32 (stdoutGlobalAddr pl + 8#64) .full 0#32 ∗
          ptsToU32 (stdoutGlobalAddr pl + 12#64) .full 0#32 ∗
          stdoutRefCellWriter (stdoutGlobalAddr pl) 1024#64 bufPtr bufBytes ∗
          ptsTo (stdoutGlobalAddr pl + 49#64) .full (List.replicate 7 0#8) ∗
          m.Block bufPtr Pure.STDOUT_BUF_CAP ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre
    (Entails.trans hperm
      (Entails.trans (sepConj_mono_left R (stdoutPayloadReady_to_refCell pl m bufBytes))
        (Entails.of_eq (sepExists_sepConj_left _ R))))
    (Reaches.exists_left fun bufPtr => ?_)
  refine Reaches.mono_pre (by simp only [sepConj_assoc]; exact Entails.rfl)
    (Reaches.pure_left fun hpure => ?_)
  rcases hpure with ⟨h1, h2, h3, b1, b2, b3, b4, b5⟩
  exact Reaches.mono_pre (by sep_cancel) (hk bufPtr h1 h2 h3 b1 b2 b3 b4 b5)

/-- End-to-end `<&Stdout as Write>::write_fmt` contract instantiated for `u64` / `usize` + `"\n"`
    on `StdoutPayloadReady`. -/
theorem stdout_write_fmt_u64_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (selfRefPtr stdoutStructPtr templatePtr : BitVec 64) (tdq : Dfrac)
    (argsPtr valPtr fmtFn : BitVec 64) (argsDq valDq : Dfrac) (v : BitVec 64)
    (tp tid : BitVec 64) (dqRef dqStd dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
    (bufBytes outBytes : List (BitVec 8))
    (hsym : pl.symAddr stdoutWriteFmtSym = pl.atomAddr stdoutWriteFmtAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded stdoutWriteFmtAtom pl)
    (hcas4 : AbiCallOk onExit (pl.symAddr "__aarch64_cas4_acq") ctx
      (aarch64Cas4AcqSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 0#32))
    (hswp4 : AbiCallOk onExit (pl.symAddr "__aarch64_swp4_rel") ctx
      (aarch64Swp4RelSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 1#32))
    (hven_cas : pl.veneerAt stdoutWriteFmtAtom.id 0xc8 = none)
    (hven_fw : pl.veneerAt stdoutWriteFmtAtom.id 0xfc = none)
    (hven_swp : pl.veneerAt stdoutWriteFmtAtom.id 0x180 = none)
    (hfmt_fn_eq : fmtFn =
      pl.atomAddr rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id)
    (hdeps : StdoutFmtWriteDeps onExit pl ctx outBytes) :
    AbiCallOk onExit (pl.symAddr stdoutWriteFmtSym) ctx
      (stdoutWriteFmtU64Spec pl m selfRefPtr stdoutStructPtr templatePtr tdq argsPtr valPtr fmtFn
        argsDq valDq v tp tid dqRef dqStd dqTp dqTid dqLse lseFlag bufBytes outBytes) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [stdoutWriteFmtU64Spec]
  apply Reaches.assert_pure
    (φ := rb.x0 = selfRefPtr ∧ rb.x1 = templatePtr ∧ rb.x2 = argsPtr ∧
      StdoutWriteFmtU64Invs pl selfRefPtr stdoutStructPtr templatePtr argsPtr valPtr tp tid bufBytes)
    (by sep_frame)
  rintro ⟨hx0, hx1, hx2, href_al, hstr_al, htpl_bnd, hargs_al, hval_al, htid_ne0, htls_al, hfit⟩
  refine reaches_unpack_stdoutPayloadReady m bufBytes (by sep_frame; exact Entails.rfl) ?_
  intro bufPtr hstd_ne0 hstd_al hstd_bnd48 hbuf_ne0 hbuf_al16 hbuf_va hbuf_bnd64 hbuf_inv
  let fmtPre : SepProp :=
    ptsTo templatePtr tdq [0xc0#8, 0x01#8, 0x0a#8, 0x00#8] ∗
    ptsTo argsPtr argsDq (leBytes64 valPtr ++ leBytes64 fmtFn) ∗ ptsToU64 valPtr valDq v ∗
    stdoutRefCellWriter (stdoutGlobalAddr pl) 1024#64 bufPtr bufBytes ∗
    ptsTo (stdoutGlobalAddr pl + 49#64) .full (List.replicate 7 0#8) ∗
    m.Block bufPtr Pure.STDOUT_BUF_CAP ∗ stdoutStream outBytes
  let fmtPost : SepProp :=
    ptsTo templatePtr tdq [0xc0#8, 0x01#8, 0x0a#8, 0x00#8] ∗
    ptsTo argsPtr argsDq (leBytes64 valPtr ++ leBytes64 fmtFn) ∗ ptsToU64 valPtr valDq v ∗
    stdoutRefCellWriter (stdoutGlobalAddr pl) 1024#64 bufPtr [] ∗
    ptsTo (stdoutGlobalAddr pl + 49#64) .full (List.replicate 7 0#8) ∗
    m.Block bufPtr Pure.STDOUT_BUF_CAP ∗
    stdoutStream (outBytes ++ ((bufBytes ++ formatDecimalNat v.toNat) ++ [0x0a#8]))
  have hgen := stdout_write_fmt_sym_ok selfRefPtr stdoutStructPtr templatePtr argsPtr tp tid
    dqRef dqStd dqTp dqTid dqLse lseFlag 448 fmtPre fmtPost
    hsym hcode hcas4 hswp4 hven_cas hven_fw hven_swp
    (fun adapterPtr lockPtr _ had_al hlk_al => by
      have hbnds : StdoutAdapterBounds adapterPtr lockPtr (stdoutGlobalAddr pl) 1024#64 bufPtr :=
        ⟨had_al, hlk_al, hstd_al, by omega, by simpa [Pure.STDOUT_BUF_CAP] using hbuf_bnd64, by decide⟩
      have hcore := core_fmt_write_u64_stdout_ok templatePtr tdq argsPtr valPtr fmtFn
        argsDq valDq v adapterPtr .full lockPtr .full (stdoutGlobalAddr pl) 1024#64 bufPtr
        bufBytes outBytes (by simpa [Pure.STDOUT_BUF_CAP] using hbuf_inv) hfmt_fn_eq hdeps
      refine AbiCallOk.conseq ?_ ?_ ?_
        (AbiCallOk.frame (ptsTo (stdoutGlobalAddr pl + 49#64) .full (List.replicate 7 0#8) ∗
          m.Block bufPtr Pure.STDOUT_BUF_CAP) hcore)
      · exact Nat.le_refl _
      · intro _
        dsimp only [AbiSpec.frame, coreFmtWriteTargetSpec, coreFmtWriteU64StdoutPre, stdoutAdapterRecv, fmtPre]
        have hp : ⌜templatePtr.toNat + 4 ≤ 2 ^ 64 ∧ argsPtr.toNat % 8 = 0 ∧ valPtr.toNat % 8 = 0 ∧
            StdoutAdapterBounds adapterPtr lockPtr (stdoutGlobalAddr pl) 1024#64 bufPtr ∧
            bufBytes.length + 21 < (1024#64 : BitVec 64).toNat⌝ = (emp : SepProp) := by
          have hfit1024 : bufBytes.length + 21 < 1024 := hfit
          simp [htpl_bnd, hargs_al, hval_al, hbnds, hfit1024]
        rw [hp]; sep_cancel
      · intro _ _
        dsimp only [AbiSpec.frame, coreFmtWriteTargetSpec, coreFmtWriteU64StdoutPost, stdoutAdapterRecv, fmtPost]
        sep_cancel)
  have hrun := hgen rb 576 hsp (Nat.le_refl _)
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hrun)
  · dsimp only [stdoutWriteFmtSpec, stdoutWriteFmtPre, fmtPre]
    have hinvs : StdoutWriteFmtInvs pl selfRefPtr stdoutStructPtr tp tid :=
      ⟨href_al, hstr_al, htid_ne0, htls_al, hstd_al, by omega⟩
    have hp : ⌜rb.x0 = selfRefPtr ∧ rb.x1 = templatePtr ∧ rb.x2 = argsPtr ∧
        StdoutWriteFmtInvs pl selfRefPtr stdoutStructPtr tp tid⌝ = (emp : SepProp) := by
      simp [hx0, hx1, hx2, hinvs]
    rw [hp]; sep_cancel
  · intro pc'; apply sepConj_mono_right; apply sepExists_mono; intro rb'
    dsimp only [stdoutWriteFmtSpec, stdoutWriteFmtPost, fmtPost]
    apply sepConj_mono_right; apply sepConj_mono_right
    apply sepConj_mono_right; apply sepConj_mono_right
    have hpack := stdoutPayloadReady_of_refCell pl m bufPtr []
      hstd_ne0 hstd_al hstd_bnd48 hbuf_ne0 hbuf_al16 hbuf_va hbuf_bnd64
      (Pure.LineWriterBufInv_init _)
    refine Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢
      (ptsToU64 (stdoutGlobalAddr pl) .full 0#64 ∗
        ptsToU32 (stdoutGlobalAddr pl + 8#64) .full 0#32 ∗
        ptsToU32 (stdoutGlobalAddr pl + 12#64) .full 0#32 ∗
        stdoutRefCellWriter (stdoutGlobalAddr pl) 1024#64 bufPtr [] ∗
        ptsTo (stdoutGlobalAddr pl + 49#64) .full (List.replicate 7 0#8) ∗
        m.Block bufPtr Pure.STDOUT_BUF_CAP) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hpack) ?_
    sep_cancel

end VerifiedLibraries.RustStd

end
