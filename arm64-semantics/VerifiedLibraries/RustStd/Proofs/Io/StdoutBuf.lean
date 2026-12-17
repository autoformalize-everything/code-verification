/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Proofs.Builtins.Cas4Acq
public import VerifiedLibraries.RustStd.Proofs.Builtins.Swp4Rel
public import VerifiedLibraries.RustStd.Proofs.Io.StdoutBufBase
import VerifiedLibraries.RustStd.Proofs.Io.StdinBuf
import VerifiedLibraries.RustStd.Proofs.Io.StdoutWriteFmt
import VerifiedLibraries.RustStd.Proofs.Io.PrintBase
import ProofLib.Arm64.V4.Upper
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
import VerifiedLibraries.RustStd.Proofs.Io.StdoutBufV4
import VerifiedLibraries.RustStd.Proofs.Io.StdoutBufWpV4
import VerifiedLibraries.RustStd.Proofs.Io.StdoutRefBufV4
import VerifiedLibraries.RustStd.Proofs.Io.StdoutRefBufWpV4

/-!
# Buffered `<Stdout as Write>` & `<&Stdout as Write>` (`VerifiedLibraries.RustStd.Proofs.Io.StdoutBuf`)

Verifies the top-level `std::io::Write` methods on `Stdout` and `&Stdout` over
`m : MallocngIface onExit pl`:
1. `<&Stdout as Write>::write_all` (`stdoutRefWriteAllSpec`, `stdout_ref_write_all_atom_ok`,
   `stdout_ref_write_all_sym_ok`).
2. `<Stdout as Write>::write_all` (`stdoutWriteAllSpec`, `stdout_write_all_atom_ok`,
   `stdout_write_all_sym_ok`).
3. `<&Stdout as Write>::flush` (`stdoutRefFlushSpec`, `stdout_ref_flush_atom_ok`,
   `stdout_ref_flush_sym_ok`).
4. `<Stdout as Write>::flush` (`stdoutFlushSpec`, `stdout_flush_atom_ok`,
   `stdout_flush_sym_ok`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.Mallocng VerifiedLibraries.MuslRust

abbrev stdoutRefWriteAllSym : String :=
  "_RNvXsf_NtNtCsiKaSbYLw9fL_3std2io5stdioRNtB5_6StdoutNtB7_5Write9write_all"

abbrev stdoutRefWriteAllAtom : CodeAtom :=
  rNvXsf_NtNtCsiKaSbYLw9fL_3std2io5stdioRNtB5_6StdoutNtB7_5Write9write_allAtom

abbrev stdoutWriteAllSym : String :=
  "_RNvXse_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_6StdoutNtB7_5Write9write_all"

abbrev stdoutWriteAllAtom : CodeAtom :=
  rNvXse_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_6StdoutNtB7_5Write9write_allAtom

abbrev stdoutRefFlushSym : String :=
  "_RNvXsf_NtNtCsiKaSbYLw9fL_3std2io5stdioRNtB5_6StdoutNtB7_5Write5flush"

abbrev stdoutRefFlushAtom : CodeAtom :=
  rNvXsf_NtNtCsiKaSbYLw9fL_3std2io5stdioRNtB5_6StdoutNtB7_5Write5flushAtom

abbrev stdoutFlushSym : String :=
  "_RNvXse_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_6StdoutNtB7_5Write5flush"

abbrev stdoutFlushAtom : CodeAtom :=
  rNvXse_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_6StdoutNtB7_5Write5flushAtom

/-! ## 1. `<&Stdout as Write>::write_all` & `<Stdout as Write>::write_all` -/

/-- Contract for `<&Stdout as Write>::write_all(selfRefPtr, strPtr, bs.length)` (`stackNeed = 352`). -/
@[expose] def stdoutRefWriteAllSpec {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (selfRefPtr stdoutStructPtr strPtr tp tid : BitVec 64)
    (dqRef dqStd dqTp dqTid dqLse dq : Dfrac) (lseFlag : BitVec 8)
    (bs outBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 352
  pre := fun rb =>
    ⌜rb.x0 = selfRefPtr ∧ rb.x1 = strPtr ∧ rb.x2 = BitVec.ofNat 64 bs.length ∧
      selfRefPtr.toNat % 8 = 0 ∧ stdoutStructPtr.toNat % 8 = 0 ∧
      tid ≠ 0#64 ∧ (tp + currentThreadIdTlsOff pl).toNat % 8 = 0 ∧
      strPtr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < syscallErrThreshold.toNat⌝ ∗
    ptsToU64 selfRefPtr dqRef stdoutStructPtr ∗ ptsToU64 stdoutStructPtr dqStd (stdoutGlobalAddr pl) ∗
    tpidrOwn dqTp tp ∗ ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    ptsTo strPtr dq bs ∗ StdoutInstanceReady pl m [] ∗ stdoutStream outBytes
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗ ptsToU64 selfRefPtr dqRef stdoutStructPtr ∗
    ptsToU64 stdoutStructPtr dqStd (stdoutGlobalAddr pl) ∗ tpidrOwn dqTp tp ∗
    ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗ ptsTo strPtr dq bs ∗
    ∃ₛ (flushed bufAfter : List (BitVec 8)), ⌜flushed ++ bufAfter = bs⌝ ∗
      StdoutInstanceReady pl m bufAfter ∗ stdoutStream (outBytes ++ flushed)

#derive_abi_frames stdoutRefWriteAllSpec

attribute [local simp] stdoutRefWriteAllSpec_frameX16 stdoutRefWriteAllSpec_frameX30

theorem stdout_ref_write_all_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (selfRefPtr stdoutStructPtr strPtr tp tid : BitVec 64)
    (dqRef dqStd dqTp dqTid dqLse dq : Dfrac) (lseFlag : BitVec 8) (bs outBytes : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded stdoutRefWriteAllAtom pl)
    (hven_cas : pl.veneerAt stdoutRefWriteAllAtom.id 0xc8 = none)
    (hven_wa : pl.veneerAt stdoutRefWriteAllAtom.id 0xec = none)
    (hven_swp : pl.veneerAt stdoutRefWriteAllAtom.id 0x110 = none)
    (hcas4 : AbiCallOk onExit (pl.symAddr "__aarch64_cas4_acq") ctx
      (aarch64Cas4AcqSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 0#32))
    (hswp4 : AbiCallOk onExit (pl.symAddr "__aarch64_swp4_rel") ctx
      (aarch64Swp4RelSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 1#32))
    (hlock_wa : ∀ (lockPtr bufPtr : BitVec 64),
      lockPtr.toNat % 8 = 0 → bufPtr.toNat + 1024 ≤ 2 ^ 64 →
      AbiCallOk onExit (pl.symAddr stdoutLockWriteAllSym) ctx
        (stdoutLockWriteAllFromEmptySpec lockPtr .full (stdoutGlobalAddr pl) bufPtr strPtr dq
          bs outBytes)) :
    AbiCallOk onExit (pl.atomAddr stdoutRefWriteAllAtom.id) ctx
      (stdoutRefWriteAllSpec pl m selfRefPtr stdoutStructPtr strPtr tp tid
        dqRef dqStd dqTp dqTid dqLse dq lseFlag bs outBytes) := by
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
  let waSpec (lockPtr bufPtr : BitVec 64) : ProofLib.V4.V4CallSpec SepProp :=
    { cc := ccId_gpr 3 1
      pre := fun args =>
        ⌜args = [.int .w64 lockPtr, .int .w64 strPtr, .int .w64 (BitVec.ofNat 64 bs.length)] ∧
          lockPtr.toNat % 8 = 0 ∧ (stdoutGlobalAddr pl).toNat % 8 = 0 ∧
          (stdoutGlobalAddr pl).toNat + 56 ≤ 2 ^ 64 ∧ bufPtr.toNat + 1024 ≤ 2 ^ 64 ∧
          strPtr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < syscallErrThreshold.toNat⌝ ∗
        ptsToU64 lockPtr .full (stdoutGlobalAddr pl) ∗ ptsTo strPtr dq bs ∗
        stdoutRefCellWriter (stdoutGlobalAddr pl) 1024#64 bufPtr [] ∗ stdoutStream outBytes
      post := fun _ rets =>
        ⌜rets = [.int .w64 0#64]⌝ ∗ ptsToU64 lockPtr .full (stdoutGlobalAddr pl) ∗ ptsTo strPtr dq bs ∗
        ∃ₛ (flushed bufAfter : List (BitVec 8)),
          ⌜flushed ++ bufAfter = bs ∧ Pure.LineWriterBufInv 1024 bufAfter⌝ ∗
          stdoutRefCellWriter (stdoutGlobalAddr pl) 1024#64 bufPtr bufAfter ∗
          stdoutStream (outBytes ++ flushed) }
  let envCtx : ProofLib.Arm64.V4.Arm64EnvCtx :=
    { symAddr := fun sym => if sym = 0 then currentThreadIdTlsOff pl else 0#64
      calls := fun sym cc spec =>
        (sym = 1 ∧ cc = ccId_outlineAtomic3 ∧ spec = casSpec) ∨
        (sym = 2 ∧ cc = ccId_gpr 3 1 ∧
          ∃ lockPtr bufPtr : BitVec 64,
            lockPtr.toNat % 8 = 0 ∧ bufPtr.toNat + 1024 ≤ 2 ^ 64 ∧ spec = waSpec lockPtr bufPtr) ∨
        (sym = 3 ∧ cc = ccId_outlineAtomic2 ∧ spec = swpSpec)
      callsInd := fun _ _ _ => False }
  have hLower := stdoutRefWriteAll_lower_l2 (onExit := onExit) (pl := pl) (ctx := ctx)
    (envCtx := envCtx) (dqTp := dqTp) hcode hven_cas hven_wa hven_swp rfl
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
      rcases hcall with ⟨h, _⟩ | ⟨_, _, lockPtr, bufPtr, hlk_al, hbuf_bnd, rfl⟩ | ⟨h, _⟩
      · cases h
      · refine ⟨by simp [LinkPlacement.isUndefWeakTarget], ?_⟩
        refine ProofLib.Arm64.V4.Bridges.fnSpecAt_of_abiCallOk_v4 (cc := cc3_1) (stackNeed := 256)
          (callConvToCallSig?_cc3_1 256 .sysv) (Nat.le_refl 256) ?_ ?_
          (hlock_wa lockPtr bufPtr hlk_al hbuf_bnd)
        · intro rb; dsimp only [waSpec, stdoutLockWriteAllFromEmptySpec]
          apply pure_sepConj_elim_left; rintro ⟨hargs, h1, h2, h3, h4, h5, h6⟩
          change [ProofLib.V4.Val.int .w64 rb.x0, ProofLib.V4.Val.int .w64 rb.x1,
            ProofLib.V4.Val.int .w64 rb.x2] = _ at hargs
          simp only [List.cons.injEq, ProofLib.V4.Val.int.injEq, heq_eq_eq, and_true, true_and] at hargs
          exact pure_sepConj_intro_left ⟨hargs.1, hargs.2.1, hargs.2.2, h1, h2, h3, h4, h5, h6⟩ Entails.rfl
        · intro _ rb'; dsimp only [waSpec, stdoutLockWriteAllFromEmptySpec]
          apply pure_sepConj_elim_left; intro hx0
          exact pure_sepConj_intro_left (by
            change [ProofLib.V4.Val.int .w64 rb'.x0] = _; simp [hx0]) Entails.rfl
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
        ⌜args = [.int .w64 selfRefPtr, .int .w64 strPtr, .int .w64 (BitVec.ofNat 64 bs.length)] ∧
          selfRefPtr.toNat % 8 = 0 ∧ stdoutStructPtr.toNat % 8 = 0 ∧
          tid ≠ 0#64 ∧ (tp + currentThreadIdTlsOff pl).toNat % 8 = 0 ∧
          strPtr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < syscallErrThreshold.toNat⌝ ∗
        ptsToU64 selfRefPtr dqRef stdoutStructPtr ∗
        ptsToU64 stdoutStructPtr dqStd (stdoutGlobalAddr pl) ∗
        ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
        ptsTo strPtr dq bs ∗ StdoutInstanceReady pl m [] ∗ stdoutStream outBytes
      post := fun _ rets =>
        ⌜rets = [.int .w64 0#64]⌝ ∗ ptsToU64 selfRefPtr dqRef stdoutStructPtr ∗
        ptsToU64 stdoutStructPtr dqStd (stdoutGlobalAddr pl) ∗
        ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗ ptsTo strPtr dq bs ∗
        ∃ₛ (flushed bufAfter : List (BitVec 8)), ⌜flushed ++ bufAfter = bs⌝ ∗
          StdoutInstanceReady pl m bufAfter ∗ stdoutStream (outBytes ++ flushed) }
  refine AbiCallOk.conseq (Nat.le_refl 352) ?_ ?_
    (ProofLib.Arm64.V4.abiCallOk_of_abiLowerSoundTermTpidrDfracWith tp v4Spec hLower
      fun args ab hLayout => ?_)
  · intro rb
    dsimp only [stdoutRefWriteAllSpec, v4Spec]
    apply pure_sepConj_elim_left; rintro ⟨hx0, hx1, hx2, h1, h2, h3, h4, h5, h6⟩
    refine Entails.trans (by sep_perm : _ ⊢ tpidrOwn dqTp tp ∗ _) (sepConj_mono_right _ ?_)
    exact pure_sepConj_intro_left ⟨by change [ProofLib.V4.Val.int .w64 rb.x0,
      ProofLib.V4.Val.int .w64 rb.x1, ProofLib.V4.Val.int .w64 rb.x2] = _; simp [hx0, hx1, hx2],
      h1, h2, h3, h4, h5, h6⟩ Entails.rfl
  · intro _ rb'
    dsimp only [stdoutRefWriteAllSpec, v4Spec]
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
    have hwp := stdoutRefWriteAll_wp m selfRefPtr stdoutStructPtr strPtr tp (currentThreadIdTlsOff pl) tid
      dqRef dqStd dqTid dqLse dq lseFlag bs outBytes (envCtx := envCtx) hLayout rfl
      (casSpec := casSpec) (swpSpec := swpSpec) (waSpec := waSpec)
      (Or.inl ⟨rfl, rfl, rfl⟩)
      (by dsimp only [casSpec]; apply pure_sepConj_elim_left; intro hal; exact pure_sepConj_intro_left ⟨rfl, hal⟩ Entails.rfl)
      (fun _ => by dsimp only [casSpec]; exact Entails.rfl)
      (fun lockPtr bufPtr hlk hbuf => Or.inr (Or.inl ⟨rfl, rfl, lockPtr, bufPtr, hlk, hbuf, rfl⟩))
      (fun lockPtr bufPtr hlk hbuf => by
        dsimp only [waSpec, stdoutRefCellWriter]
        apply pure_sepConj_elim_left; rintro ⟨hs_al, hs_bnd, hstr, hbs⟩
        exact pure_sepConj_intro_left ⟨rfl, hlk, hs_al, by omega, hbuf, hstr, hbs⟩ (by sep_perm))
      (fun lockPtr bufPtr _ _ _ => by
        dsimp only [waSpec, stdoutRefCellWriter]
        apply pure_sepConj_elim_left; intro hrets
        refine pure_sepConj_intro_left hrets ?_
        refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
        apply sepExists_mono; intro flushed; apply sepExists_mono; intro bufAfter
        sep_perm)
      (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
      (by dsimp only [swpSpec]; apply pure_sepConj_elim_left; intro hal; exact pure_sepConj_intro_left ⟨rfl, hal⟩ Entails.rfl)
      (fun _ => by dsimp only [swpSpec]; exact Entails.rfl)
    refine Entails.trans ?_ (Entails.trans hwp (ProofLib.V4.wpFnTerm_mono ProofLib.Arm64.V4.arm64V4Arch
      .erased envCtx { tlsBase := tp } stdoutRefWriteAll_l2 ab
      (fun _ => Entails.rfl)
      (fun _ => by change ⌜False⌝ ⊢ _; rw [← sepConj_emp ⌜False⌝]; exact pure_sepConj_elim_left False.elim)
      (fun _ _ h => h) _))
    exact sepConj_mono_left _ (pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, h6⟩ Entails.rfl)

#derive_fn_specs sym "_RNvXsf_NtNtCsiKaSbYLw9fL_3std2io5stdioRNtB5_6StdoutNtB7_5Write9write_all"
  from stdout_ref_write_all_atom_ok as stdout_ref_write_all_sym_ok

/-- Contract for `<Stdout as Write>::write_all(stdoutStructPtr, strPtr, bs.length)`
    (`stackNeed = 384`). -/
@[expose] def stdoutWriteAllSpec {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (stdoutStructPtr strPtr tp tid : BitVec 64)
    (dqStd dqTp dqTid dqLse dq : Dfrac) (lseFlag : BitVec 8)
    (bs outBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 384
  pre := fun rb =>
    ⌜rb.x0 = stdoutStructPtr ∧ rb.x1 = strPtr ∧ rb.x2 = BitVec.ofNat 64 bs.length ∧
      stdoutStructPtr.toNat % 8 = 0 ∧ tid ≠ 0#64 ∧ (tp + currentThreadIdTlsOff pl).toNat % 8 = 0 ∧
      strPtr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < syscallErrThreshold.toNat⌝ ∗
    ptsToU64 stdoutStructPtr dqStd (stdoutGlobalAddr pl) ∗ tpidrOwn dqTp tp ∗
    ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    ptsTo strPtr dq bs ∗ StdoutInstanceReady pl m [] ∗ stdoutStream outBytes
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗ ptsToU64 stdoutStructPtr dqStd (stdoutGlobalAddr pl) ∗ tpidrOwn dqTp tp ∗
    ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗ ptsTo strPtr dq bs ∗
    ∃ₛ (flushed bufAfter : List (BitVec 8)), ⌜flushed ++ bufAfter = bs⌝ ∗
      StdoutInstanceReady pl m bufAfter ∗ stdoutStream (outBytes ++ flushed)

#derive_abi_frames stdoutWriteAllSpec

theorem stdout_write_all_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (stdoutStructPtr strPtr tp tid : BitVec 64) (dqStd dqTp dqTid dqLse dq : Dfrac)
    (lseFlag : BitVec 8) (bs outBytes : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded stdoutWriteAllAtom pl)
    (hven_ref : pl.veneerAt stdoutWriteAllAtom.id 0x14 = none)
    (href_wa : ∀ selfRefPtr : BitVec 64, selfRefPtr.toNat % 8 = 0 →
      AbiCallOk onExit (pl.symAddr stdoutRefWriteAllSym) ctx
        (stdoutRefWriteAllSpec pl m selfRefPtr stdoutStructPtr strPtr tp tid
          .full dqStd dqTp dqTid dqLse dq lseFlag bs outBytes)) :
    AbiCallOk onExit (pl.atomAddr stdoutWriteAllAtom.id) ctx
      (stdoutWriteAllSpec pl m stdoutStructPtr strPtr tp tid
        dqStd dqTp dqTid dqLse dq lseFlag bs outBytes) := by
  let refSpec (selfRefPtr : BitVec 64) : ProofLib.V4.V4CallSpec SepProp :=
    { cc := ccId_gpr 3 1
      pre := fun args =>
        ⌜args = [.int .w64 selfRefPtr, .int .w64 strPtr, .int .w64 (BitVec.ofNat 64 bs.length)] ∧
          selfRefPtr.toNat % 8 = 0 ∧ stdoutStructPtr.toNat % 8 = 0 ∧ tid ≠ 0#64 ∧
          (tp + currentThreadIdTlsOff pl).toNat % 8 = 0 ∧ strPtr.toNat + bs.length ≤ 2 ^ 64 ∧
          bs.length < syscallErrThreshold.toNat⌝ ∗
        ptsToU64 selfRefPtr .full stdoutStructPtr ∗
        ptsToU64 stdoutStructPtr dqStd (stdoutGlobalAddr pl) ∗
        tpidrOwn dqTp tp ∗ ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
        ptsTo strPtr dq bs ∗ StdoutInstanceReady pl m [] ∗ stdoutStream outBytes
      post := fun _ rets =>
        ⌜rets = [.int .w64 0#64]⌝ ∗ ptsToU64 selfRefPtr .full stdoutStructPtr ∗
        ptsToU64 stdoutStructPtr dqStd (stdoutGlobalAddr pl) ∗
        tpidrOwn dqTp tp ∗ ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗ ptsTo strPtr dq bs ∗
        ∃ₛ (flushed bufAfter : List (BitVec 8)), ⌜flushed ++ bufAfter = bs⌝ ∗
          StdoutInstanceReady pl m bufAfter ∗ stdoutStream (outBytes ++ flushed) }
  let envCtx : ProofLib.Arm64.V4.Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun sym cc spec =>
        sym = 0 ∧ cc = ccId_gpr 3 1 ∧
        ∃ selfRefPtr : BitVec 64, selfRefPtr.toNat % 8 = 0 ∧ spec = refSpec selfRefPtr
      callsInd := fun _ _ _ => False }
  have hLower := stdoutWriteAll_lower_l2 (onExit := onExit) (pl := pl) (ctx := ctx) (envCtx := envCtx)
    hcode hven_ref
    (by
      intro spec ⟨_, _, selfRefPtr, hself_al, hspec⟩; subst hspec
      refine ⟨by simp [LinkPlacement.isUndefWeakTarget], ?_⟩
      refine ProofLib.Arm64.V4.Bridges.fnSpecAt_of_abiCallOk_v4 (cc := cc3_1) (stackNeed := 352)
        (callConvToCallSig?_cc3_1 352 .sysv) (Nat.le_refl 352) ?_ ?_ (href_wa selfRefPtr hself_al)
      · intro rb
        dsimp only [refSpec, stdoutRefWriteAllSpec]
        apply pure_sepConj_elim_left; rintro ⟨hargs, h1, h2, h3, h4, h5, h6⟩
        change [ProofLib.V4.Val.int .w64 rb.x0, ProofLib.V4.Val.int .w64 rb.x1,
          ProofLib.V4.Val.int .w64 rb.x2] = _ at hargs
        simp only [List.cons.injEq, ProofLib.V4.Val.int.injEq, heq_eq_eq, and_true, true_and] at hargs
        exact pure_sepConj_intro_left ⟨hargs.1, hargs.2.1, hargs.2.2, h1, h2, h3, h4, h5, h6⟩ Entails.rfl
      · intro _ rb'
        dsimp only [refSpec, stdoutRefWriteAllSpec]
        apply pure_sepConj_elim_left; intro hx0
        exact pure_sepConj_intro_left (by change [ProofLib.V4.Val.int .w64 rb'.x0] = _; simp [hx0]) Entails.rfl)
  let v4Spec : ProofLib.V4.V4CallSpec SepProp :=
    { cc := ccId_gpr 3 1
      pre := fun args =>
        ⌜args = [.int .w64 stdoutStructPtr, .int .w64 strPtr, .int .w64 (BitVec.ofNat 64 bs.length)] ∧
          stdoutStructPtr.toNat % 8 = 0 ∧ tid ≠ 0#64 ∧ (tp + currentThreadIdTlsOff pl).toNat % 8 = 0 ∧
          strPtr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < syscallErrThreshold.toNat⌝ ∗
        ptsToU64 stdoutStructPtr dqStd (stdoutGlobalAddr pl) ∗ tpidrOwn dqTp tp ∗
        ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
        ptsTo strPtr dq bs ∗ StdoutInstanceReady pl m [] ∗ stdoutStream outBytes
      post := fun _ rets =>
        ⌜rets = [.int .w64 0#64]⌝ ∗ ptsToU64 stdoutStructPtr dqStd (stdoutGlobalAddr pl) ∗
        tpidrOwn dqTp tp ∗ ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗ ptsTo strPtr dq bs ∗
        ∃ₛ (flushed bufAfter : List (BitVec 8)), ⌜flushed ++ bufAfter = bs⌝ ∗
          StdoutInstanceReady pl m bufAfter ∗ stdoutStream (outBytes ++ flushed) }
  refine AbiCallOk.conseq (spec := ProofLib.Arm64.V4.V4CallSpec.toAbiSpec cc3_1 384 v4Spec)
    (Nat.le_refl 384) ?_ ?_
    (ProofLib.Arm64.V4.abiCallOk_of_abiLowerSoundTermNoTpidrWith hLower fun args ab hLayout => ?_)
  · intro rb
    dsimp only [stdoutWriteAllSpec, ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, v4Spec]
    apply pure_sepConj_elim_left; rintro ⟨hx0, hx1, hx2, h1, h2, h3, h4, h5⟩
    exact pure_sepConj_intro_left ⟨by change [ProofLib.V4.Val.int .w64 rb.x0,
      ProofLib.V4.Val.int .w64 rb.x1, ProofLib.V4.Val.int .w64 rb.x2] = _; simp [hx0, hx1, hx2],
      h1, h2, h3, h4, h5⟩ Entails.rfl
  · intro _ rb'
    dsimp only [stdoutWriteAllSpec, ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, v4Spec]
    apply pure_sepConj_elim_left; intro hrets
    change [ProofLib.V4.Val.int .w64 rb'.x0] = _ at hrets
    simp only [List.cons.injEq, ProofLib.V4.Val.int.injEq, heq_eq_eq, and_true, true_and] at hrets
    exact pure_sepConj_intro_left hrets Entails.rfl
  · dsimp only [v4Spec]
    rw [sepConj_assoc]
    apply pure_sepConj_elim_left
    rintro ⟨hargs, hstr_al, htid_ne0, htls_al, hstr_bnd, hbs_err⟩
    subst hargs
    have hwp := stdoutWriteAll_wp m stdoutStructPtr strPtr tp (currentThreadIdTlsOff pl) tid
      dqStd dqTp dqTid dqLse dq lseFlag bs outBytes (envCtx := envCtx) (cfg := { tlsBase := 0#64 })
      hLayout (refSpec := refSpec)
      (fun selfRefPtr hself_al => ⟨rfl, rfl, selfRefPtr, hself_al, rfl⟩)
      (fun selfRefPtr hself_al => by
        dsimp only [refSpec]
        apply pure_sepConj_elim_left; rintro ⟨h1, h2, h3, h4, h5⟩
        exact pure_sepConj_intro_left ⟨rfl, hself_al, h1, h2, h3, h4, h5⟩ Entails.rfl)
      (fun _ _ _ => Entails.rfl)
    refine Entails.trans ?_ (Entails.trans hwp (ProofLib.V4.wpFnTerm_mono ProofLib.Arm64.V4.arm64V4Arch
      .erased envCtx { tlsBase := 0#64 } stdoutWriteAll_l2 ab
      (fun _ => Entails.rfl)
      (fun _ => by change ⌜False⌝ ⊢ _; rw [← sepConj_emp ⌜False⌝]; exact pure_sepConj_elim_left False.elim)
      (fun _ _ h => h) _))
    refine sepConj_mono_left _ (pure_sepConj_intro_left ⟨hstr_al, htid_ne0, htls_al, hstr_bnd, hbs_err⟩ Entails.rfl)

#derive_fn_specs sym "_RNvXse_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_6StdoutNtB7_5Write9write_all"
  from stdout_write_all_atom_ok as stdout_write_all_sym_ok

/-! ## 2. `<&Stdout as Write>::flush` & `<Stdout as Write>::flush` -/

/-- Contract for `<&Stdout as Write>::flush(selfRefPtr)` (`stackNeed = 208`). -/
@[expose] def stdoutRefFlushSpec {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (selfRefPtr stdoutStructPtr tp tid : BitVec 64)
    (dqRef dqStd dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
    (bufBytes outBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 208
  pre := fun rb =>
    ⌜rb.x0 = selfRefPtr ∧ selfRefPtr.toNat % 8 = 0 ∧ stdoutStructPtr.toNat % 8 = 0 ∧
      tid ≠ 0#64 ∧ (tp + currentThreadIdTlsOff pl).toNat % 8 = 0⌝ ∗
    ptsToU64 selfRefPtr dqRef stdoutStructPtr ∗ ptsToU64 stdoutStructPtr dqStd (stdoutGlobalAddr pl) ∗
    tpidrOwn dqTp tp ∗ ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    StdoutInstanceReady pl m bufBytes ∗ stdoutStream outBytes
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗ ptsToU64 selfRefPtr dqRef stdoutStructPtr ∗
    ptsToU64 stdoutStructPtr dqStd (stdoutGlobalAddr pl) ∗
    tpidrOwn dqTp tp ∗ ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    StdoutInstanceReady pl m [] ∗ stdoutStream (outBytes ++ bufBytes)

#derive_abi_frames stdoutRefFlushSpec

attribute [local simp] stdoutRefFlushSpec_frameX16 stdoutRefFlushSpec_frameX30

theorem stdout_ref_flush_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (selfRefPtr stdoutStructPtr tp tid : BitVec 64)
    (dqRef dqStd dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
    (bufBytes outBytes : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded stdoutRefFlushAtom pl)
    (hven_cas : pl.veneerAt stdoutRefFlushAtom.id 0xb8 = none)
    (hven_fl : pl.veneerAt stdoutRefFlushAtom.id 0xe0 = none)
    (hven_swp : pl.veneerAt stdoutRefFlushAtom.id 0x124 = none)
    (hcas4 : AbiCallOk onExit (pl.symAddr "__aarch64_cas4_acq") ctx
      (aarch64Cas4AcqSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 0#32))
    (hswp4 : AbiCallOk onExit (pl.symAddr "__aarch64_swp4_rel") ctx
      (aarch64Swp4RelSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 1#32))
    (hflush : ∀ bufPtr : BitVec 64, bufBytes.length ≤ 1024 → bufPtr.toNat + 1024 ≤ 2 ^ 64 →
      AbiCallOk onExit (pl.atomAddr stdoutFlushBufAtom.id) ctx
        (bufWriterFlushBufSpec (stdoutGlobalAddr pl + 0x18#64) 1024#64 bufPtr bufBytes outBytes)) :
    AbiCallOk onExit (pl.atomAddr stdoutRefFlushAtom.id) ctx
      (stdoutRefFlushSpec pl m selfRefPtr stdoutStructPtr tp tid
        dqRef dqStd dqTp dqTid dqLse lseFlag bufBytes outBytes) := by
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  have hPeek : StdoutInstanceReady pl m bufBytes ⊢
      ⌜(stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 48⌝ ∗ StdoutInstanceReady pl m bufBytes := by
    unfold StdoutInstanceReady StdoutPayloadReady; dsimp only
    rw [sepConj_assoc]
    apply pure_sepConj_elim_left; rintro ⟨h1, h2, h3⟩
    exact pure_sepConj_intro_left h3
      (by rw [sepConj_assoc]; exact pure_sepConj_intro_left ⟨h1, h2, h3⟩ Entails.rfl)
  have hPrePeek :
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        (stdoutRefFlushSpec pl m selfRefPtr stdoutStructPtr tp tid
          dqRef dqStd dqTp dqTid dqLse lseFlag bufBytes outBytes).pre rb) ⊢
      ⌜(stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 48⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          (stdoutRefFlushSpec pl m selfRefPtr stdoutStructPtr tp tid
            dqRef dqStd dqTp dqTid dqLse lseFlag bufBytes outBytes).pre rb) := by
    dsimp only [stdoutRefFlushSpec]
    refine Entails.trans (by sep_perm : _ ⊢ StdoutInstanceReady pl m bufBytes ∗ _) ?_
    exact Entails.trans (sepConj_mono_left _ hPeek) (by sep_perm)
  refine Reaches.mono_pre hPrePeek (Reaches.pure_left fun hStdBnd => ?_)
  have hStd24Bnd : (stdoutGlobalAddr pl + 24#64).toNat + 25 ≤ 2 ^ 64 := by
    have h24 : (stdoutGlobalAddr pl + 24#64).toNat = (stdoutGlobalAddr pl).toNat + 24 := by
      rw [BitVec.toNat_add, show (24#64 : BitVec 64).toNat = 24 from rfl]
      exact Nat.mod_eq_of_lt (by omega)
    omega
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
  let flSpec (bufPtr : BitVec 64) : ProofLib.V4.V4CallSpec SepProp :=
    { cc := ccId_gpr 1 1
      pre := fun args =>
        ⌜args = [.int .w64 (stdoutGlobalAddr pl + 24#64)] ∧
          (stdoutGlobalAddr pl + 24#64).toNat % 8 = 0 ∧
          (stdoutGlobalAddr pl + 24#64).toNat + 25 ≤ 2 ^ 64 ∧
          bufBytes.length ≤ 1024 ∧ bufPtr.toNat + 1024 ≤ 2 ^ 64 ∧
          (1024#64 : BitVec 64).toNat < syscallErrThreshold.toNat⌝ ∗
        bufWriterStdoutFields (stdoutGlobalAddr pl + 24#64) 1024#64 bufPtr bufBytes.length ∗
        bufWriterStdoutBuf 1024#64 bufPtr bufBytes ∗ stdoutStream outBytes
      post := fun _ rets =>
        ⌜rets = [.int .w64 0#64]⌝ ∗
        bufWriterStdoutFields (stdoutGlobalAddr pl + 24#64) 1024#64 bufPtr 0 ∗
        bufWriterStdoutBuf 1024#64 bufPtr [] ∗ stdoutStream (outBytes ++ bufBytes) }
  let envCtx : ProofLib.Arm64.V4.Arm64EnvCtx :=
    { symAddr := fun sym => if sym = 0 then currentThreadIdTlsOff pl else 0#64
      calls := fun sym cc spec =>
        (sym = 1 ∧ cc = ccId_outlineAtomic3 ∧ spec = casSpec) ∨
        (sym = 2 ∧ cc = ccId_gpr 1 1 ∧
          ∃ bufPtr : BitVec 64,
            bufBytes.length ≤ 1024 ∧ bufPtr.toNat + 1024 ≤ 2 ^ 64 ∧ spec = flSpec bufPtr) ∨
        (sym = 3 ∧ cc = ccId_outlineAtomic2 ∧ spec = swpSpec)
      callsInd := fun _ _ _ => False }
  have hLower := stdoutRefFlush_lower_l2 (onExit := onExit) (pl := pl) (ctx := ctx)
    (envCtx := envCtx) (dqTp := dqTp) hcode hven_cas hven_fl hven_swp rfl
    (by
      intro spec hcall
      rcases hcall with ⟨_, _, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · refine ⟨by simp [LinkPlacement.isUndefWeakTarget], ?_⟩
        refine ProofLib.Arm64.V4.Bridges.fnSpecAt_of_abiCallOk_v4 (cc := ccOutlineAtomic3) (stackNeed := 0)
          (callConvToCallSig?_ccOutlineAtomic3 0 .sysv) (Nat.le_refl 0) ?_ ?_ hcas4
        · intro rb0; dsimp only [casSpec, aarch64Cas4AcqSpec]
          apply pure_sepConj_elim_left; rintro ⟨hargs, hal⟩
          change [ProofLib.V4.Val.int .w64 rb0.x0, ProofLib.V4.Val.int .w64 rb0.x1,
            ProofLib.V4.Val.int .w64 rb0.x2] = _ at hargs
          simp only [List.cons.injEq, ProofLib.V4.Val.int.injEq, heq_eq_eq, and_true, true_and] at hargs
          rw [hargs.2.2]; exact pure_sepConj_intro_left hal Entails.rfl
        · intro rb0 rb0'; dsimp only [casSpec, aarch64Cas4AcqSpec]
          apply pure_sepConj_elim_left; rintro ⟨hx0, _⟩
          exact pure_sepConj_intro_left (by
            change [ProofLib.V4.Val.int .w64 rb0'.x0] = _; simp [hx0]) Entails.rfl
      · cases h
      · cases h)
    (by
      intro spec hcall
      rcases hcall with ⟨h, _⟩ | ⟨_, _, bufPtr, hlen, hbuf, rfl⟩ | ⟨h, _⟩
      · cases h
      · refine ProofLib.Arm64.V4.Bridges.fnSpecAt_of_abiCallOk_v4 (cc := cc1_1) (stackNeed := 144)
          (callConvToCallSig?_cc1_1 144 .sysv) (Nat.le_refl 144) ?_ ?_
          (hflush bufPtr hlen hbuf)
        · intro rb0; dsimp only [flSpec, bufWriterFlushBufSpec]
          apply pure_sepConj_elim_left; rintro ⟨hargs, h1, h2, h3, h4, h5⟩
          change [ProofLib.V4.Val.int .w64 rb0.x0] = _ at hargs
          simp only [List.cons.injEq, ProofLib.V4.Val.int.injEq, heq_eq_eq, and_true, true_and] at hargs
          exact pure_sepConj_intro_left ⟨hargs, h1, h2, h3, h4, h5⟩ Entails.rfl
        · intro _ rb0'; dsimp only [flSpec, bufWriterFlushBufSpec]
          apply pure_sepConj_elim_left; intro hx0
          have hbuf_nil : ptsToUninit bufPtr (1024#64).toNat = bufWriterStdoutBuf 1024#64 bufPtr [] := by
            dsimp only [bufWriterStdoutBuf]; simp [ptsTo_nil]
          rw [hbuf_nil]
          exact pure_sepConj_intro_left (by
            change [ProofLib.V4.Val.int .w64 rb0'.x0] = _; simp [hx0]) Entails.rfl
      · cases h)
    (by
      intro spec hcall
      rcases hcall with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, rfl⟩
      · cases h
      · cases h
      · refine ⟨by simp [LinkPlacement.isUndefWeakTarget], ?_⟩
        refine ProofLib.Arm64.V4.Bridges.fnSpecAt_of_abiCallOk_v4 (cc := ccOutlineAtomic2) (stackNeed := 0)
          (callConvToCallSig?_ccOutlineAtomic2 0 .sysv) (Nat.le_refl 0) ?_ ?_ hswp4
        · intro rb0; dsimp only [swpSpec, aarch64Swp4RelSpec]
          apply pure_sepConj_elim_left; rintro ⟨hargs, hal⟩
          change [ProofLib.V4.Val.int .w64 rb0.x0, ProofLib.V4.Val.int .w64 rb0.x1] = _ at hargs
          simp only [List.cons.injEq, ProofLib.V4.Val.int.injEq, heq_eq_eq, and_true, true_and] at hargs
          rw [hargs.2]; exact pure_sepConj_intro_left hal Entails.rfl
        · intro rb0 rb0'; dsimp only [swpSpec, aarch64Swp4RelSpec]
          apply pure_sepConj_elim_left; rintro ⟨hx0, _⟩
          exact pure_sepConj_intro_left (by
            change [ProofLib.V4.Val.int .w64 rb0'.x0] = _; simp [hx0]) Entails.rfl)
  let v4Spec : ProofLib.V4.V4CallSpec SepProp :=
    { cc := ccId_gpr 1 1
      pre := fun args =>
        ⌜args = [.int .w64 selfRefPtr] ∧ selfRefPtr.toNat % 8 = 0 ∧
          stdoutStructPtr.toNat % 8 = 0 ∧ tid ≠ 0#64 ∧
          (tp + currentThreadIdTlsOff pl).toNat % 8 = 0⌝ ∗
        ptsToU64 selfRefPtr dqRef stdoutStructPtr ∗
        ptsToU64 stdoutStructPtr dqStd (stdoutGlobalAddr pl) ∗
        ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
        StdoutInstanceReady pl m bufBytes ∗ stdoutStream outBytes
      post := fun _ rets =>
        ⌜rets = [.int .w64 0#64]⌝ ∗ ptsToU64 selfRefPtr dqRef stdoutStructPtr ∗
        ptsToU64 stdoutStructPtr dqStd (stdoutGlobalAddr pl) ∗
        ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
        StdoutInstanceReady pl m [] ∗ stdoutStream (outBytes ++ bufBytes) }
  have hAbi : AbiCallOk onExit (pl.atomAddr stdoutRefFlushAtom.id) ctx
      (stdoutRefFlushSpec pl m selfRefPtr stdoutStructPtr tp tid
        dqRef dqStd dqTp dqTid dqLse lseFlag bufBytes outBytes) := by
    refine AbiCallOk.conseq (Nat.le_refl 208) ?_ ?_
      (ProofLib.Arm64.V4.abiCallOk_of_abiLowerSoundTermTpidrDfrac tp v4Spec hLower
        fun args ab => ?_)
    · intro rb0
      dsimp only [stdoutRefFlushSpec, v4Spec]
      apply pure_sepConj_elim_left; rintro ⟨hx0, h1, h2, h3, h4⟩
      refine Entails.trans (by sep_perm : _ ⊢ tpidrOwn dqTp tp ∗ _) (sepConj_mono_right _ ?_)
      exact pure_sepConj_intro_left ⟨by change [ProofLib.V4.Val.int .w64 rb0.x0] = _; simp [hx0],
        h1, h2, h3, h4⟩ Entails.rfl
    · intro _ rb0'
      dsimp only [stdoutRefFlushSpec, v4Spec]
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜ProofLib.Arm64.V4.readCallConvRets cc1_1 rb0' = [ProofLib.V4.Val.int .w64 0#64]⌝ ∗ _) ?_
      apply pure_sepConj_elim_left; intro hrets
      change [ProofLib.V4.Val.int .w64 rb0'.x0] = _ at hrets
      simp only [List.cons.injEq, ProofLib.V4.Val.int.injEq, heq_eq_eq, and_true, true_and] at hrets
      exact pure_sepConj_intro_left hrets (by sep_perm)
    · dsimp only [v4Spec]
      rw [sepConj_assoc]
      apply pure_sepConj_elim_left
      rintro ⟨hargs, h1, h2, h3, h4⟩
      subst hargs
      have hwp := stdoutRefFlush_wp m selfRefPtr stdoutStructPtr tp (currentThreadIdTlsOff pl) tid
        dqRef dqStd dqTid dqLse lseFlag bufBytes outBytes (envCtx := envCtx) (ab := ab) rfl
        (casSpec := casSpec) (swpSpec := swpSpec) (flSpec := flSpec)
        (Or.inl ⟨rfl, rfl, rfl⟩)
        (by dsimp only [casSpec]; apply pure_sepConj_elim_left; intro hal; exact pure_sepConj_intro_left ⟨rfl, hal⟩ Entails.rfl)
        (fun _ => by dsimp only [casSpec]; exact Entails.rfl)
        (fun bufPtr hlen hbuf => Or.inr (Or.inl ⟨rfl, rfl, bufPtr, hlen, hbuf, rfl⟩))
        (fun bufPtr hlen hbuf => by
          dsimp only [flSpec]
          apply pure_sepConj_elim_left; rintro ⟨h24_al, _⟩
          exact pure_sepConj_intro_left ⟨rfl, h24_al, hStd24Bnd, hlen, hbuf, by decide⟩ Entails.rfl)
        (fun _ _ _ _ => by dsimp only [flSpec]; exact Entails.rfl)
        (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
        (by dsimp only [swpSpec]; apply pure_sepConj_elim_left; intro hal; exact pure_sepConj_intro_left ⟨rfl, hal⟩ Entails.rfl)
        (fun _ => by dsimp only [swpSpec]; exact Entails.rfl)
      refine Entails.trans ?_ (Entails.trans hwp (ProofLib.V4.wpFnTerm_mono ProofLib.Arm64.V4.arm64V4Arch
        .erased envCtx { tlsBase := tp } stdoutRefFlush_l2 ab
        (fun _ => Entails.rfl)
        (fun _ => by change ⌜False⌝ ⊢ _; rw [← sepConj_emp ⌜False⌝]; exact pure_sepConj_elim_left False.elim)
        (fun _ _ h => h) _))
      exact sepConj_mono_left _ (pure_sepConj_intro_left ⟨h1, h2, h3, h4⟩ Entails.rfl)
  exact (AbiCallOk.def_iff.mp hAbi) rb cap hsp hcap

#derive_fn_specs sym "_RNvXsf_NtNtCsiKaSbYLw9fL_3std2io5stdioRNtB5_6StdoutNtB7_5Write5flush"
  from stdout_ref_flush_atom_ok as stdout_ref_flush_sym_ok

/-- Contract for `<Stdout as Write>::flush(stdoutStructPtr)` (`stackNeed = 240`). -/
@[expose] def stdoutFlushSpec {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (stdoutStructPtr tp tid : BitVec 64)
    (dqStd dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
    (bufBytes outBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 240
  pre := fun rb =>
    ⌜rb.x0 = stdoutStructPtr ∧ stdoutStructPtr.toNat % 8 = 0 ∧
      tid ≠ 0#64 ∧ (tp + currentThreadIdTlsOff pl).toNat % 8 = 0⌝ ∗
    ptsToU64 stdoutStructPtr dqStd (stdoutGlobalAddr pl) ∗ tpidrOwn dqTp tp ∗
    ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    StdoutInstanceReady pl m bufBytes ∗ stdoutStream outBytes
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗ ptsToU64 stdoutStructPtr dqStd (stdoutGlobalAddr pl) ∗ tpidrOwn dqTp tp ∗
    ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    StdoutInstanceReady pl m [] ∗ stdoutStream (outBytes ++ bufBytes)

#derive_abi_frames stdoutFlushSpec

theorem stdout_flush_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (stdoutStructPtr tp tid : BitVec 64) (dqStd dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
    (bufBytes outBytes : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded stdoutFlushAtom pl)
    (hven_ref : pl.veneerAt stdoutFlushAtom.id 0x14 = none)
    (href_fl : ∀ selfRefPtr : BitVec 64, selfRefPtr.toNat % 8 = 0 →
      AbiCallOk onExit (pl.symAddr stdoutRefFlushSym) ctx
        (stdoutRefFlushSpec pl m selfRefPtr stdoutStructPtr tp tid
          .full dqStd dqTp dqTid dqLse lseFlag bufBytes outBytes)) :
    AbiCallOk onExit (pl.atomAddr stdoutFlushAtom.id) ctx
      (stdoutFlushSpec pl m stdoutStructPtr tp tid
        dqStd dqTp dqTid dqLse lseFlag bufBytes outBytes) := by
  let refSpec (selfRefPtr : BitVec 64) : ProofLib.V4.V4CallSpec SepProp :=
    { cc := ccId_gpr 1 1
      pre := fun args =>
        ⌜args = [.int .w64 selfRefPtr] ∧ selfRefPtr.toNat % 8 = 0 ∧
          stdoutStructPtr.toNat % 8 = 0 ∧ tid ≠ 0#64 ∧
          (tp + currentThreadIdTlsOff pl).toNat % 8 = 0⌝ ∗
        ptsToU64 selfRefPtr .full stdoutStructPtr ∗
        ptsToU64 stdoutStructPtr dqStd (stdoutGlobalAddr pl) ∗
        tpidrOwn dqTp tp ∗ ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
        StdoutInstanceReady pl m bufBytes ∗ stdoutStream outBytes
      post := fun _ rets =>
        ⌜rets = [.int .w64 0#64]⌝ ∗ ptsToU64 selfRefPtr .full stdoutStructPtr ∗
        ptsToU64 stdoutStructPtr dqStd (stdoutGlobalAddr pl) ∗
        tpidrOwn dqTp tp ∗ ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
        StdoutInstanceReady pl m [] ∗ stdoutStream (outBytes ++ bufBytes) }
  let envCtx : ProofLib.Arm64.V4.Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun sym cc spec =>
        sym = 0 ∧ cc = ccId_gpr 1 1 ∧
        ∃ selfRefPtr : BitVec 64, selfRefPtr.toNat % 8 = 0 ∧ spec = refSpec selfRefPtr
      callsInd := fun _ _ _ => False }
  have hLower := stdoutFlush_lower_l2 (onExit := onExit) (pl := pl) (ctx := ctx) (envCtx := envCtx)
    hcode hven_ref
    (by
      intro spec ⟨_, _, selfRefPtr, hself_al, hspec⟩; subst hspec
      refine ⟨by simp [LinkPlacement.isUndefWeakTarget], ?_⟩
      refine ProofLib.Arm64.V4.Bridges.fnSpecAt_of_abiCallOk_v4 (cc := cc1_1) (stackNeed := 208)
        (callConvToCallSig?_cc1_1 208 .sysv) (Nat.le_refl 208) ?_ ?_ (href_fl selfRefPtr hself_al)
      · intro rb
        dsimp only [refSpec, stdoutRefFlushSpec]
        apply pure_sepConj_elim_left; rintro ⟨hargs, h1, h2, h3, h4⟩
        change [ProofLib.V4.Val.int .w64 rb.x0] = _ at hargs
        simp only [List.cons.injEq, ProofLib.V4.Val.int.injEq, heq_eq_eq, and_true, true_and] at hargs
        exact pure_sepConj_intro_left ⟨hargs, h1, h2, h3, h4⟩ Entails.rfl
      · intro _ rb'
        dsimp only [refSpec, stdoutRefFlushSpec]
        apply pure_sepConj_elim_left; intro hx0
        exact pure_sepConj_intro_left (by change [ProofLib.V4.Val.int .w64 rb'.x0] = _; simp [hx0]) Entails.rfl)
  let v4Spec : ProofLib.V4.V4CallSpec SepProp :=
    { cc := ccId_gpr 1 1
      pre := fun args =>
        ⌜args = [.int .w64 stdoutStructPtr] ∧ stdoutStructPtr.toNat % 8 = 0 ∧
          tid ≠ 0#64 ∧ (tp + currentThreadIdTlsOff pl).toNat % 8 = 0⌝ ∗
        ptsToU64 stdoutStructPtr dqStd (stdoutGlobalAddr pl) ∗ tpidrOwn dqTp tp ∗
        ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
        StdoutInstanceReady pl m bufBytes ∗ stdoutStream outBytes
      post := fun _ rets =>
        ⌜rets = [.int .w64 0#64]⌝ ∗ ptsToU64 stdoutStructPtr dqStd (stdoutGlobalAddr pl) ∗
        tpidrOwn dqTp tp ∗ ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
        StdoutInstanceReady pl m [] ∗ stdoutStream (outBytes ++ bufBytes) }
  refine AbiCallOk.conseq (spec := ProofLib.Arm64.V4.V4CallSpec.toAbiSpec cc1_1 240 v4Spec)
    (Nat.le_refl 240) ?_ ?_
    (ProofLib.Arm64.V4.abiCallOk_of_abiLowerSoundTermNoTpidrWith hLower fun args ab hLayout => ?_)
  · intro rb
    dsimp only [stdoutFlushSpec, ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, v4Spec]
    apply pure_sepConj_elim_left; rintro ⟨hx0, h1, h2, h3⟩
    exact pure_sepConj_intro_left ⟨by change [ProofLib.V4.Val.int .w64 rb.x0] = _; simp [hx0],
      h1, h2, h3⟩ Entails.rfl
  · intro _ rb'
    dsimp only [stdoutFlushSpec, ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, v4Spec]
    apply pure_sepConj_elim_left; intro hrets
    change [ProofLib.V4.Val.int .w64 rb'.x0] = _ at hrets
    simp only [List.cons.injEq, ProofLib.V4.Val.int.injEq, heq_eq_eq, and_true, true_and] at hrets
    exact pure_sepConj_intro_left hrets Entails.rfl
  · dsimp only [v4Spec]
    rw [sepConj_assoc]
    apply pure_sepConj_elim_left
    rintro ⟨hargs, hstr_al, htid_ne0, htls_al⟩
    subst hargs
    have hwp := stdoutFlush_wp m stdoutStructPtr tp (currentThreadIdTlsOff pl) tid
      dqStd dqTp dqTid dqLse lseFlag bufBytes outBytes (envCtx := envCtx) (cfg := { tlsBase := 0#64 })
      hLayout (refSpec := refSpec)
      (fun selfRefPtr hself_al => ⟨rfl, rfl, selfRefPtr, hself_al, rfl⟩)
      (fun selfRefPtr hself_al => by
        dsimp only [refSpec]
        apply pure_sepConj_elim_left; rintro ⟨h1, h2, h3⟩
        exact pure_sepConj_intro_left ⟨rfl, hself_al, h1, h2, h3⟩ Entails.rfl)
      (fun _ _ _ => Entails.rfl)
    refine Entails.trans ?_ (Entails.trans hwp (ProofLib.V4.wpFnTerm_mono ProofLib.Arm64.V4.arm64V4Arch
      .erased envCtx { tlsBase := 0#64 } stdoutFlush_l2 ab
      (fun _ => Entails.rfl)
      (fun _ => by change ⌜False⌝ ⊢ _; rw [← sepConj_emp ⌜False⌝]; exact pure_sepConj_elim_left False.elim)
      (fun _ _ h => h) _))
    refine sepConj_mono_left _ (pure_sepConj_intro_left ⟨hstr_al, htid_ne0, htls_al⟩ Entails.rfl)

#derive_fn_specs sym "_RNvXse_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_6StdoutNtB7_5Write5flush"
  from stdout_flush_atom_ok as stdout_flush_sym_ok

end VerifiedLibraries.RustStd

end
