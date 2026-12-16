/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Upper
public import VerifiedLibraries.Libcxx.Generated.LibcxxAtoms
public import VerifiedLibraries.Libcxx.Generated.StringCoreV4
public import VerifiedLibraries.Libcxx.Proofs.CcTable

/-!
# ProofLib V4 Lowering Wrappers for `StringCore` Throw Helpers (7 Atoms)

Placement-generic symbolic-`calleeStack` lowering wrappers over the out-of-source synthesized
certificates in `VerifiedLibraries.Libcxx.Generated.StringCoreV4` (`Proofs/Build/decompile.toml`,
`v4_mode = "synth"`) for the 7 no-exceptions noreturn-`bl` throw/abort helpers in
`Runtime/StringCore.lean`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx

open Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L1 ProofLib.Arm64.V4

/-! ## 1. Placement-Generic Cyclic V4 Lowering Helpers (L0 → L1 = L2) -/

private def hintsNoExtra (hints : Arm64AtomHints) : Prop :=
  frameChunksNoLocalAllocas hints.chunks = true ∧
  hints.gotRefs = [] ∧ hints.gotPairs = [] ∧ hints.tlsDescRefs = [] ∧
  hints.indCalls = [] ∧ hints.indCallees = [] ∧ hints.syms = [] ∧
  hints.tailAllocCallees = [] ∧ hints.indCalleesExt = [] ∧
  hints.tailAllocIndCallees = [] ∧ hints.jumpTablesExt = []

private theorem lower_throw0_aux {onExit : ProcessOutcome → Prop}
    (atom : CodeAtom) (calleeSym : String) (calleeWeak : Bool) (roId : AtomId)
    (hints : Arm64AtomHints) (fn : V4Fn)
    (hCc : libcxxCcTable.lookup fn.cc = some lcxxCc0_0)
    (hFrame : hints.frameSize = 16)
    (hCallees : hints.callees = [
      { sym := 0, target := .sym calleeSym calleeWeak, addend := 0,
        ccId := 1, stackNeed := 0, flavor := .sysv }])
    (hDataRefs : hints.dataRefs = [
      { sym := 1, target := .atom roId 0, addend := 0, symAddend := 0 }])
    (hExtra : hintsNoExtra hints)
    (hCert : checkArm64Atom atom libcxxCcTable hints fn = true)
    (hNoTp : checkAtomNoTpidr atom hints = true)
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx) (calleeStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hCall0 : ∀ (spec : V4CallSpec SepProp), envCtx.calls 0 1 spec →
      pl.isUndefWeakTarget (.sym calleeSym calleeWeak) = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.symAddr calleeSym)
        (V4CallSpec.toCallSpec (CallSig.c 1 0 calleeStack .sysv) spec)))
    (hData0 : envCtx.symAddr 1 = pl.atomAddr roId) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr atom.id) ctx envCtx lcxxCc0_0 (16 + calleeStack) .sysv
      fn := by
  rcases hExtra with ⟨hCh, hGR, hGP, hTD, hIC, hIL, hSy, hTA, hIE, hTI, hJT⟩
  have hChk := checkArm64Atom_mapCalleeStacks atom libcxxCcTable hints fn
    calleeStack (fun _ => calleeStack) hCert (fun _ _ => Nat.le_refl _)
    (hTailTop := Or.inl hCh)
    (hIndLe := by intro _ h; rw [hIL] at h; cases h)
  have hLower := arm64AtomBridge_abiLowerSoundTermNoTpidr onExit atom pl ctx libcxxCcTable lcxxCc0_0
    { hints with
      maxCalleeStack := calleeStack,
      callees := hints.callees.map fun d => { d with stackNeed := calleeStack } }
    fn envCtx hCc (fun _ h => h) hCode hVen hChk hNoTp
    (by
      intro desc calleeCc sig spec hMem hCc' hSig hCall
      dsimp only at hMem
      simp only [hCallees, List.map_cons, List.map_nil, List.mem_singleton] at hMem
      subst hMem
      cases hCc'; rw [callConvToCallSig?_lcxxCc1_0] at hSig; cases hSig
      have ⟨hDef, hSpec⟩ := hCall0 spec hCall
      exact ⟨hDef, by simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hSpec⟩)
    (by
      intro desc hMem
      dsimp only at hMem
      simp only [hDataRefs, List.mem_singleton] at hMem
      subst hMem
      simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hData0)
    (hIndCalls := by intro desc _ _ _ hMem; dsimp only at hMem; rw [hIC] at hMem; cases hMem)
    (hGotRefs := by intro desc hMem; dsimp only at hMem; rw [hGR] at hMem; cases hMem)
    (hSyms := by intro desc hMem; dsimp only at hMem; rw [hSy] at hMem; cases hMem)
    (hCallsInd := by intro desc _ _ _ _ hMem; dsimp only at hMem; rw [hIL] at hMem; cases hMem)
    (hGotPairs := by intro desc hMem; dsimp only at hMem; rw [hGP] at hMem; cases hMem)
    (hTlsDescRefs := by intro desc hMem; dsimp only at hMem; rw [hTD] at hMem; cases hMem)
    (hNoTailAlloc := by intro desc hMem; dsimp only at hMem; rw [hTA] at hMem; cases hMem)
    (hIndExtEmpty := by intro desc hMem; dsimp only at hMem; rw [hIE] at hMem; cases hMem)
    (hNoTailInd := hTI)
    (hJtExtEmpty := by intro desc hMem; dsimp only at hMem; rw [hJT] at hMem; cases hMem)
  simpa [hFrame] using hLower

private theorem lower_throw1_aux {onExit : ProcessOutcome → Prop}
    (atom : CodeAtom) (roId : AtomId)
    (hints : Arm64AtomHints) (fn : V4Fn)
    (hCc : libcxxCcTable.lookup fn.cc = some lcxxCc1_0)
    (hFrame : hints.frameSize = 16)
    (hCallees : hints.callees = [
      { sym := 0, target := .sym "_ZNSt3__122__libcpp_verbose_abortEPKcz" false, addend := 0,
        ccId := 3, stackNeed := 0, flavor := .sysv }])
    (hDataRefs : hints.dataRefs = [
      { sym := 1, target := .atom roId 0, addend := 0, symAddend := 0 }])
    (hExtra : hintsNoExtra hints)
    (hCert : checkArm64Atom atom libcxxCcTable hints fn = true)
    (hNoTp : checkAtomNoTpidr atom hints = true)
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx) (vaStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded atom pl)
    (hCall0 : ∀ (spec : V4CallSpec SepProp), envCtx.calls 0 3 spec →
      (ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZNSt3__122__libcpp_verbose_abortEPKcz")
        (V4CallSpec.toCallSpec (CallSig.c 2 0 vaStack .sysv) spec)))
    (hData0 : envCtx.symAddr 1 = pl.atomAddr roId) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr atom.id) ctx envCtx lcxxCc1_0 (16 + vaStack) .sysv
      fn := by
  rcases hExtra with ⟨hCh, hGR, hGP, hTD, hIC, hIL, hSy, hTA, hIE, hTI, hJT⟩
  have hChk := checkArm64Atom_mapCalleeStacks atom libcxxCcTable hints fn
    vaStack (fun _ => vaStack) hCert (fun _ _ => Nat.le_refl _)
    (hTailTop := Or.inl hCh)
    (hIndLe := by intro _ h; rw [hIL] at h; cases h)
  have hLower := arm64AtomBridge_abiLowerSoundTermNoTpidr onExit atom pl ctx libcxxCcTable lcxxCc1_0
    { hints with
      maxCalleeStack := vaStack,
      callees := hints.callees.map fun d => { d with stackNeed := vaStack } }
    fn envCtx hCc (fun _ h => h) hCode hVen hChk hNoTp
    (by
      intro desc calleeCc sig spec hMem hCc' hSig hCall
      dsimp only at hMem
      simp only [hCallees, List.map_cons, List.map_nil, List.mem_singleton] at hMem
      subst hMem
      cases hCc'; rw [callConvToCallSig?_lcxxCc2_0] at hSig; cases hSig
      exact ⟨rfl, by simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hCall0 spec hCall⟩)
    (by
      intro desc hMem
      dsimp only at hMem
      simp only [hDataRefs, List.mem_singleton] at hMem
      subst hMem
      simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hData0)
    (hIndCalls := by intro desc _ _ _ hMem; dsimp only at hMem; rw [hIC] at hMem; cases hMem)
    (hGotRefs := by intro desc hMem; dsimp only at hMem; rw [hGR] at hMem; cases hMem)
    (hSyms := by intro desc hMem; dsimp only at hMem; rw [hSy] at hMem; cases hMem)
    (hCallsInd := by intro desc _ _ _ _ hMem; dsimp only at hMem; rw [hIL] at hMem; cases hMem)
    (hGotPairs := by intro desc hMem; dsimp only at hMem; rw [hGP] at hMem; cases hMem)
    (hTlsDescRefs := by intro desc hMem; dsimp only at hMem; rw [hTD] at hMem; cases hMem)
    (hNoTailAlloc := by intro desc hMem; dsimp only at hMem; rw [hTA] at hMem; cases hMem)
    (hIndExtEmpty := by intro desc hMem; dsimp only at hMem; rw [hIE] at hMem; cases hMem)
    (hNoTailInd := hTI)
    (hJtExtEmpty := by intro desc hMem; dsimp only at hMem; rw [hJT] at hMem; cases hMem)
  simpa [hFrame] using hLower

public section

@[expose] def throwAbort0_l2 : V4Fn := throwBadAlloc_l1
@[expose] def throwAbort1_l2 : V4Fn := throwLengthError_l1
@[expose] def throwBadAlloc_l2 : V4Fn := throwBadAlloc_l1
@[expose] def throwLengthError_l2 : V4Fn := throwLengthError_l1
@[expose] def throwOutOfRange_l2 : V4Fn := throwOutOfRange_l1
@[expose] def commonThrowLengthError_l2 : V4Fn := commonThrowLengthError_l1
@[expose] def commonThrowOutOfRange_l2 : V4Fn := commonThrowOutOfRange_l1
@[expose] def strThrowLengthError_l2 : V4Fn := strThrowLengthError_l1
@[expose] def strThrowOutOfRange_l2 : V4Fn := strThrowOutOfRange_l1

theorem throwBadAlloc_lower_l2 {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx) (vaStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded std_throw_bad_allocAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded std_throw_bad_allocAtom pl)
    (hCall0 : ∀ (spec : V4CallSpec SepProp), envCtx.calls 0 1 spec →
      (ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZNSt3__122__libcpp_verbose_abortEPKcz")
        (V4CallSpec.toCallSpec (CallSig.c 1 0 vaStack .sysv) spec)))
    (hData0 : envCtx.symAddr 1 = pl.atomAddr new_helpers_str1_1AtomId) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr std_throw_bad_allocAtom.id) ctx envCtx lcxxCc0_0
      (16 + vaStack) .sysv throwBadAlloc_l2 :=
  lower_throw0_aux std_throw_bad_allocAtom "_ZNSt3__122__libcpp_verbose_abortEPKcz" false
    new_helpers_str1_1AtomId throwBadAlloc_hints throwBadAlloc_l2
    rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    throwBadAlloc_cert1 throwBadAlloc_no_tpidr
    pl ctx envCtx vaStack hCode hVen (fun spec h => ⟨rfl, hCall0 spec h⟩) hData0

theorem throwLengthError_lower_l2 {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx) (vaStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded std_1_throw_length_errorAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded std_1_throw_length_errorAtom pl)
    (hCall0 : ∀ (spec : V4CallSpec SepProp), envCtx.calls 0 3 spec →
      (ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZNSt3__122__libcpp_verbose_abortEPKcz")
        (V4CallSpec.toCallSpec (CallSig.c 2 0 vaStack .sysv) spec)))
    (hData0 : envCtx.symAddr 1 = pl.atomAddr str1_1_off79AtomId) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr std_1_throw_length_errorAtom.id) ctx envCtx lcxxCc1_0
      (16 + vaStack) .sysv throwLengthError_l2 :=
  lower_throw1_aux std_1_throw_length_errorAtom str1_1_off79AtomId throwLengthError_hints throwLengthError_l2
    rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    throwLengthError_cert1 throwLengthError_no_tpidr
    pl ctx envCtx vaStack hCode hVen hCall0 hData0

theorem throwOutOfRange_lower_l2 {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx) (vaStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded std_1_throw_out_of_rangeAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded std_1_throw_out_of_rangeAtom pl)
    (hCall0 : ∀ (spec : V4CallSpec SepProp), envCtx.calls 0 3 spec →
      (ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZNSt3__122__libcpp_verbose_abortEPKcz")
        (V4CallSpec.toCallSpec (CallSig.c 2 0 vaStack .sysv) spec)))
    (hData0 : envCtx.symAddr 1 = pl.atomAddr str1_1_offbbAtomId) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr std_1_throw_out_of_rangeAtom.id) ctx envCtx lcxxCc1_0
      (16 + vaStack) .sysv throwOutOfRange_l2 :=
  lower_throw1_aux std_1_throw_out_of_rangeAtom str1_1_offbbAtomId throwOutOfRange_hints throwOutOfRange_l2
    rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    throwOutOfRange_cert1 throwOutOfRange_no_tpidr
    pl ctx envCtx vaStack hCode hVen hCall0 hData0

theorem commonThrowLengthError_lower_l2 {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx) (calleeStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded std_1_basic_string_common_true_throw_length_errorAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded std_1_basic_string_common_true_throw_length_errorAtom pl)
    (hDef : pl.undefWeak "_ZNSt3__120__throw_length_errorB9nqn220108EPKc" = false)
    (hCall0 : ∀ (spec : V4CallSpec SepProp), envCtx.calls 0 1 spec →
      (ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZNSt3__120__throw_length_errorB9nqn220108EPKc")
        (V4CallSpec.toCallSpec (CallSig.c 1 0 calleeStack .sysv) spec)))
    (hData0 : envCtx.symAddr 1 = pl.atomAddr str1_1_off0AtomId) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr std_1_basic_string_common_true_throw_length_errorAtom.id)
      ctx envCtx lcxxCc0_0 (16 + calleeStack) .sysv commonThrowLengthError_l2 :=
  lower_throw0_aux std_1_basic_string_common_true_throw_length_errorAtom
    "_ZNSt3__120__throw_length_errorB9nqn220108EPKc" true str1_1_off0AtomId
    commonThrowLengthError_hints commonThrowLengthError_l2
    rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    commonThrowLengthError_cert1 commonThrowLengthError_no_tpidr
    pl ctx envCtx calleeStack hCode hVen (fun spec h => ⟨hDef, hCall0 spec h⟩) hData0

theorem commonThrowOutOfRange_lower_l2 {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx) (calleeStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded std_1_basic_string_common_true_throw_out_of_rangeAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded std_1_basic_string_common_true_throw_out_of_rangeAtom pl)
    (hDef : pl.undefWeak "_ZNSt3__120__throw_out_of_rangeB9nqn220108EPKc" = false)
    (hCall0 : ∀ (spec : V4CallSpec SepProp), envCtx.calls 0 1 spec →
      (ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZNSt3__120__throw_out_of_rangeB9nqn220108EPKc")
        (V4CallSpec.toCallSpec (CallSig.c 1 0 calleeStack .sysv) spec)))
    (hData0 : envCtx.symAddr 1 = pl.atomAddr str1_1_off0AtomId) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr std_1_basic_string_common_true_throw_out_of_rangeAtom.id)
      ctx envCtx lcxxCc0_0 (16 + calleeStack) .sysv commonThrowOutOfRange_l2 :=
  lower_throw0_aux std_1_basic_string_common_true_throw_out_of_rangeAtom
    "_ZNSt3__120__throw_out_of_rangeB9nqn220108EPKc" true str1_1_off0AtomId
    commonThrowOutOfRange_hints commonThrowOutOfRange_l2
    rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    commonThrowOutOfRange_cert1 commonThrowOutOfRange_no_tpidr
    pl ctx envCtx calleeStack hCode hVen (fun spec h => ⟨hDef, hCall0 spec h⟩) hData0

theorem strThrowLengthError_lower_l2 {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx) (calleeStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded std_1_basic_string_throw_length_errorAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded std_1_basic_string_throw_length_errorAtom pl)
    (hDef : pl.undefWeak "_ZNSt3__120__throw_length_errorB9nqn220108EPKc" = false)
    (hCall0 : ∀ (spec : V4CallSpec SepProp), envCtx.calls 0 1 spec →
      (ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZNSt3__120__throw_length_errorB9nqn220108EPKc")
        (V4CallSpec.toCallSpec (CallSig.c 1 0 calleeStack .sysv) spec)))
    (hData0 : envCtx.symAddr 1 = pl.atomAddr str1_1_off0AtomId) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr std_1_basic_string_throw_length_errorAtom.id)
      ctx envCtx lcxxCc0_0 (16 + calleeStack) .sysv strThrowLengthError_l2 :=
  lower_throw0_aux std_1_basic_string_throw_length_errorAtom
    "_ZNSt3__120__throw_length_errorB9nqn220108EPKc" true str1_1_off0AtomId
    strThrowLengthError_hints strThrowLengthError_l2
    rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    strThrowLengthError_cert1 strThrowLengthError_no_tpidr
    pl ctx envCtx calleeStack hCode hVen (fun spec h => ⟨hDef, hCall0 spec h⟩) hData0

theorem strThrowOutOfRange_lower_l2 {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx) (calleeStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded std_1_basic_string_throw_out_of_rangeAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded std_1_basic_string_throw_out_of_rangeAtom pl)
    (hDef : pl.undefWeak "_ZNSt3__120__throw_out_of_rangeB9nqn220108EPKc" = false)
    (hCall0 : ∀ (spec : V4CallSpec SepProp), envCtx.calls 0 1 spec →
      (ctx ⊢ FnSpecAt onExit (pl.symAddr "_ZNSt3__120__throw_out_of_rangeB9nqn220108EPKc")
        (V4CallSpec.toCallSpec (CallSig.c 1 0 calleeStack .sysv) spec)))
    (hData0 : envCtx.symAddr 1 = pl.atomAddr str1_1_off0AtomId) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr std_1_basic_string_throw_out_of_rangeAtom.id)
      ctx envCtx lcxxCc0_0 (16 + calleeStack) .sysv strThrowOutOfRange_l2 :=
  lower_throw0_aux std_1_basic_string_throw_out_of_rangeAtom
    "_ZNSt3__120__throw_out_of_rangeB9nqn220108EPKc" true str1_1_off0AtomId
    strThrowOutOfRange_hints strThrowOutOfRange_l2
    rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    strThrowOutOfRange_cert1 strThrowOutOfRange_no_tpidr
    pl ctx envCtx calleeStack hCode hVen (fun spec h => ⟨hDef, hCall0 spec h⟩) hData0

end -- public section

end VerifiedLibraries.Libcxx
