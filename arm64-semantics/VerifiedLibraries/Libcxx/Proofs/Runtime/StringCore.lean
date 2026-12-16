/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Logic
public import VerifiedLibraries.CxxAbi.Proofs.GuardsAndAbort
public import VerifiedLibraries.CxxAbi.Proofs.NewDelete
public import VerifiedLibraries.Libcxx.Proofs.Containers.StringAt
public import VerifiedLibraries.Libcxx.Generated.LibcxxAtoms

import ProofLib.Sep.Tactics
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import VerifiedLibraries.Libcxx.Proofs.CcTable
import VerifiedLibraries.Libcxx.Proofs.ShallowHelpers
import VerifiedLibraries.Libcxx.Proofs.V4.StringCoreWp

/-!
# LLVM `libc++` Core `std::string` & Throw-Helper Proofs (`VerifiedLibraries.Libcxx.Proofs.Runtime.StringCore`)

Verifies all 13 core LLVM `22.1.8` `libc++` `string.cpp` and `new_helpers.cpp` atoms in
`VerifiedLibraries.Libcxx.Generated.LibcxxAtoms` compiled under `-fno-exceptions` via ProofLib V4
(`StringCoreV4` + `StringCoreWp` + `abiCallOk_of_v4_noTpidr`):

1. **No-exceptions abort/throw helpers** (7 atoms composing with `VerifiedLibraries.CxxAbi`
   `_ZNSt3__122__libcpp_verbose_abortEPKcz`):
   `std_throw_bad_allocAtom`, `std_1_throw_length_errorAtom`, `std_1_throw_out_of_rangeAtom`,
   `std_1_basic_string_common_true_throw_length_errorAtom`,
   `std_1_basic_string_common_true_throw_out_of_rangeAtom`,
   `std_1_basic_string_throw_length_errorAtom`, `std_1_basic_string_throw_out_of_rangeAtom`.
2. **`basic_string<char>::~basic_string()` D2** (`string_std_1_basic_string_basic_stringAtom`,
   8 insns): SSO returns immediately reclaiming `ptsToUninit rb.x0 24`; Long tail-calls `_ZdlPvm`.
3. **`basic_string<char>::operator=(char)`** (`std_1_basic_string_operatorAtom`, 12 insns):
   overwrites any SSO or Long string in place with `[c]` (`stackNeed := 0`).
4. **`basic_string<char>::at(size_t)`** (mutable `std_1_basic_string_atAtom` & const
   `string_std_1_basic_string_atAtom`, 15 insns each): for `pos < bs.length`, returns the exact
   element pointer without trapping (`stackNeed := 0`).
5. **`basic_string<char>::assign(const char*, size_t)`**
   (`string_std_1_basic_string_assign_s12Atom`, 1 insn) & **`basic_string<char>::resize(size_t, char)`**
   (`std_1_basic_string_resizeAtom`, 18 insns): in-place shrink (`n ≤ bs.length`, `stackNeed := 0`)
   and unified shrink/grow delegating to `append(n - bs.length, c)`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Libcxx

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.CxxAbi
open VerifiedLibraries.Mallocng

/-! ## 1. Internal ProofLib V4 Bridging Helpers -/

private def emptyV4EnvCtx : ProofLib.Arm64.V4.Arm64EnvCtx :=
  { symAddr := fun _ => 0#64, calls := fun _ _ _ => False, callsInd := fun _ _ _ => False }

private theorem atomVeneersLoaded_of_single_none {ctx : SepProp} {atom : CodeAtom}
    {pl : LinkPlacement} {off : Nat} (hven : pl.veneerAt atom.id off = none)
    (hAll : atom.relocs.all (fun r => decide ((r.kind = .call26 ∨ r.kind = .jump26) → r.offset = off)) = true := by decide) :
    ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded atom pl := by
  have hEmp : emp ⊢ AtomSep.ABI.V2.AtomVeneersLoaded atom pl :=
    AtomSep.ABI.V2.atomVeneersLoaded_of_relocs fun r hr hk => by
      have hmem := (List.all_eq_true.mp hAll) r hr
      simp only [decide_eq_true_eq] at hmem
      rw [hmem hk]; exact hven
  exact Entails.trans (by sep_perm : ctx ⊢ emp ∗ ctx)
    (Entails.trans (sepConj_mono_left ctx hEmp) (sepConj_elim_left _ _))

private theorem reaches_of_v4_noTpidr_frame {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} {envCtx : ProofLib.Arm64.V4.Arm64EnvCtx}
    {cc : ProofLib.V4.CallConv ProofLib.Arm64.V4.Arm64Loc} {stackNeed : Nat}
    {fn : ProofLib.V4.V4Fn} {rb : MachineRegs} {cap : Nat}
    {P F : SepProp} {post : List ProofLib.V4.Val → SepProp}
    (hSp : rb.sp.toNat % 16 = 0) (hCap : stackNeed ≤ cap)
    (hLower : ProofLib.Arm64.V4.Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx cc stackNeed .sysv fn)
    (hWp : ∀ (ab : ProofLib.V4.AllocaId → BitVec 64),
      (P ∗ ProofLib.Arm64.V4.allocaRes fn.allocas ab) ⊢
        ProofLib.V4.wpFnTerm ProofLib.Arm64.V4.arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
          (fun rets => |==> (ProofLib.Arm64.V4.allocaRes fn.allocas ab ∗ post rets))
          (fun rets => |==> (ProofLib.Arm64.V4.allocaRes fn.allocas ab ∗ post rets))
          (fun out _ => onExit out) (ProofLib.Arm64.V4.readCallConvArgs cc rb)) :
    Reaches onExit entry
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ (P ∗ F))
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor .sysv rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp cap ∗ (post (ProofLib.Arm64.V4.readCallConvRets cc rb') ∗ F)) := by
  obtain ⟨ab, hReach⟩ := hLower 0#64 rb cap post post hSp hCap
  have hBase :
      Reaches onExit entry
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ P)
        (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor .sysv rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp cap ∗ post (ProofLib.Arm64.V4.readCallConvRets cc rb')) := by
    refine Reaches.conseq
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepImp_intro (hWp ab)))))
      (fun pc' => sepConj_mono_right _ (sepExists_elim fun rb' => ?_))
      hReach
    refine Entails.trans ?_ (sepExists_intro _ rb')
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepOr_elim (Entails.refl _) (Entails.refl _))))
  refine Reaches.conseq (by sep_perm) (fun pc' => ?_) (Reaches.frame F hBase)
  refine Entails.trans (by sep_perm) ?_
  refine sepConj_mono_right _ ?_
  rw [sepExists_sepConj_left]
  refine sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb')
  sep_perm

private theorem fnSpecAt_of_abiCallOk_bupd_core {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx]
    {cc : ProofLib.V4.CallConv ProofLib.Arm64.V4.Arm64Loc} {stackNeed : Nat}
    {sig : AtomSep.ABI.V2.CallSig} {abiSpec : AbiSpec}
    {v4Spec : ProofLib.V4.V4CallSpec SepProp}
    (hSig : ProofLib.Arm64.V4.callConvToCallSig? cc stackNeed .sysv = some sig)
    (hFlav : sig.flavor = .sysv)
    (hStack : abiSpec.stackNeed ≤ stackNeed)
    (hPre : ∀ rb : MachineRegs, v4Spec.pre (ProofLib.Arm64.V4.readCallConvArgs cc rb) ⊢ |==> abiSpec.pre rb)
    (hPost : ∀ rb rb' : MachineRegs,
      abiSpec.post rb rb' ⊢
        v4Spec.post (ProofLib.Arm64.V4.readCallConvArgs cc rb)
          (ProofLib.Arm64.V4.readCallConvRets cc rb'))
    (hOk : AbiCallOk onExit entry ctx abiSpec) :
    ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit entry (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig v4Spec) := by
  apply AtomSep.ABI.V2.fnSpecAt_of_abiCallOk
  rw [ProofLib.Arm64.V4.V4CallSpec.toCallSpec_toAbiSpec_eq hSig]
  change AbiCallOk onExit entry ctx (ProofLib.Arm64.V4.V4CallSpec.toAbiSpec cc stackNeed v4Spec) sig.flavor
  rw [hFlav]
  intro rb cap hsp hcap
  have hRun := hOk rb cap hsp (Nat.le_trans hStack hcap)
  dsimp only [ProofLib.Arm64.V4.V4CallSpec.toAbiSpec]
  refine Reaches.bupd_in_pre
    (Pre := ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap)
    (A := v4Spec.pre (ProofLib.Arm64.V4.readCallConvArgs cc rb))
    (B := abiSpec.pre rb)
    (by sep_perm) (hPre rb) ?_
  refine Reaches.mono_pre (by sep_perm) ?_
  refine Reaches.mono_post ?_ hRun
  intro pc'
  refine pure_sepConj_elim_left fun hpc => pure_sepConj_intro_left hpc ?_
  refine sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb')
  refine pure_sepConj_elim_left fun hcs => pure_sepConj_intro_left hcs ?_
  exact sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (hPost rb rb'))

private def v4AbortEntry0Spec (abortPre : SepProp) : ProofLib.V4.V4CallSpec SepProp where
  cc := 0
  pre := fun
    | [] => abortPre
    | _ => ⌜False⌝
  post := fun _ _ => ⌜False⌝

private def v4AbortEntry1Spec (abortPre : SepProp) : ProofLib.V4.V4CallSpec SepProp where
  cc := 1
  pre := fun
    | [.int .w64 _] => abortPre
    | _ => ⌜False⌝
  post := fun _ _ => ⌜False⌝

private theorem throw0_atom_ok_of_v4 {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {calleeEntry : BitVec 64}
    (abortPre : SepProp) (calleeStack : Nat) (roAddr : BitVec 64)
    (hcallee : AbiCallOk onExit calleeEntry ctx (cxxAbortCallSpec (fun _ => abortPre) calleeStack))
    (hLower : ∀ (envCtx : ProofLib.Arm64.V4.Arm64EnvCtx),
      (∀ (spec : ProofLib.V4.V4CallSpec SepProp), envCtx.calls 0 1 spec →
        ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit calleeEntry
          (ProofLib.Arm64.V4.V4CallSpec.toCallSpec (AtomSep.ABI.V2.CallSig.c 1 0 calleeStack .sysv) spec)) →
      envCtx.symAddr 1 = roAddr →
      ProofLib.Arm64.V4.Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx lcxxCc0_0
        (16 + calleeStack) .sysv throwAbort0_l2) :
    AbiCallOk onExit entry ctx (cxxAbortCallSpec (fun _ => abortPre) (calleeStack + 16)) := by
  let envCtx : ProofLib.Arm64.V4.Arm64EnvCtx :=
    { symAddr := fun s => if s = 1 then roAddr else 0#64
      calls := fun sym ccId spec => sym = 0 ∧ ccId = 1 ∧ spec = v4AbortSpec 1 abortPre
      callsInd := fun _ _ _ => False }
  have hCall0 : ∀ (spec : ProofLib.V4.V4CallSpec SepProp), envCtx.calls 0 1 spec →
      ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit calleeEntry
        (ProofLib.Arm64.V4.V4CallSpec.toCallSpec (AtomSep.ABI.V2.CallSig.c 1 0 calleeStack .sysv) spec) := by
    intro spec ⟨_, _, hEq⟩
    subst hEq
    exact fnSpecAt_of_abiCallOk_v4_sysv (callConvToCallSig?_lcxxCc1_0 calleeStack) (Nat.le_refl _)
      (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hcallee
  refine abiCallOk_of_v4_noTpidr (cc := lcxxCc0_0) (v4Spec := v4AbortEntry0Spec abortPre)
    (by dsimp only [cxxAbortCallSpec]; omega)
    (fun _ => Entails.refl _)
    (fun _ _ => Entails.refl _)
    (hLower envCtx hCall0 rfl) ?_
  intro args ab
  match args with
  | [] => exact throwAbort0_wp abortPre ⟨rfl, rfl, rfl⟩
  | _ :: _ => exact pure_sepConj_elim_left False.elim

private theorem throw1_atom_ok_of_v4 {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {calleeEntry : BitVec 64}
    (abortPre : SepProp) (vaStack : Nat) (roAddr : BitVec 64)
    (hcallee : AbiCallOk onExit calleeEntry ctx (cxxAbortCallSpec (fun _ => abortPre) vaStack))
    (hLower : ∀ (envCtx : ProofLib.Arm64.V4.Arm64EnvCtx),
      (∀ (spec : ProofLib.V4.V4CallSpec SepProp), envCtx.calls 0 3 spec →
        ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit calleeEntry
          (ProofLib.Arm64.V4.V4CallSpec.toCallSpec (AtomSep.ABI.V2.CallSig.c 2 0 vaStack .sysv) spec)) →
      envCtx.symAddr 1 = roAddr →
      ProofLib.Arm64.V4.Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx lcxxCc1_0
        (16 + vaStack) .sysv throwAbort1_l2) :
    AbiCallOk onExit entry ctx (cxxAbortCallSpec (fun _ => abortPre) (vaStack + 16)) := by
  let envCtx : ProofLib.Arm64.V4.Arm64EnvCtx :=
    { symAddr := fun s => if s = 1 then roAddr else 0#64
      calls := fun sym ccId spec => sym = 0 ∧ ccId = 3 ∧ spec = v4AbortSpec 3 abortPre
      callsInd := fun _ _ _ => False }
  have hCall0 : ∀ (spec : ProofLib.V4.V4CallSpec SepProp), envCtx.calls 0 3 spec →
      ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit calleeEntry
        (ProofLib.Arm64.V4.V4CallSpec.toCallSpec (AtomSep.ABI.V2.CallSig.c 2 0 vaStack .sysv) spec) := by
    intro spec ⟨_, _, hEq⟩
    subst hEq
    exact fnSpecAt_of_abiCallOk_v4_sysv (callConvToCallSig?_lcxxCc2_0 vaStack) (Nat.le_refl _)
      (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hcallee
  refine abiCallOk_of_v4_noTpidr (cc := lcxxCc1_0) (v4Spec := v4AbortEntry1Spec abortPre)
    (by dsimp only [cxxAbortCallSpec]; omega)
    (fun _ => Entails.refl _)
    (fun _ _ => Entails.refl _)
    (hLower envCtx hCall0 rfl) ?_
  intro args ab
  rcases args with _ | ⟨v, rest⟩
  · exact pure_sepConj_elim_left False.elim
  · cases v with
    | int w msg =>
      cases w <;> cases rest <;>
        first
        | exact throwAbort1_wp abortPre msg ⟨rfl, rfl, rfl⟩
        | exact pure_sepConj_elim_left False.elim
    | _ => exact pure_sepConj_elim_left False.elim

/-! ## 2. No-Exceptions Abort & Throw Helpers (7 Atoms) -/

/-- `std::__throw_bad_alloc()` (`_ZSt17__throw_bad_allocv`, 5 insns). -/
theorem std_throw_bad_alloc_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (abortPre : SepProp) (vaStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded std_throw_bad_allocAtom pl)
    (hven : pl.veneerAt std_throw_bad_allocAtom.id 0x10 = none)
    (hva : AbiCallOk onExit (pl.symAddr "_ZNSt3__122__libcpp_verbose_abortEPKcz") ctx
      (cxxAbortCallSpec (fun _ => abortPre) vaStack)) :
    AbiCallOk onExit (pl.atomAddr std_throw_bad_allocAtom.id) ctx
      (cxxAbortCallSpec (fun _ => abortPre) (vaStack + 16)) :=
  throw0_atom_ok_of_v4 abortPre vaStack (pl.atomAddr new_helpers_str1_1AtomId) hva fun envCtx hCall0 hData0 =>
    throwBadAlloc_lower_l2 pl ctx envCtx vaStack hcode (atomVeneersLoaded_of_single_none hven) hCall0 hData0

@[fn_spec "_ZSt17__throw_bad_allocv"]
theorem std_throw_bad_alloc_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (abortPre : SepProp) (vaStack : Nat)
    (hsym : pl.symAddr "_ZSt17__throw_bad_allocv" = pl.atomAddr std_throw_bad_allocAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded std_throw_bad_allocAtom pl)
    (hven : pl.veneerAt std_throw_bad_allocAtom.id 0x10 = none)
    (hva : AbiCallOk onExit (pl.symAddr "_ZNSt3__122__libcpp_verbose_abortEPKcz") ctx
      (cxxAbortCallSpec (fun _ => abortPre) vaStack)) :
    AbiCallOk onExit (pl.symAddr "_ZSt17__throw_bad_allocv") ctx
      (cxxAbortCallSpec (fun _ => abortPre) (vaStack + 16)) :=
  hsym ▸ std_throw_bad_alloc_atom_ok abortPre vaStack hcode hven hva

/-- `std::__1::__throw_length_error(const char*)` (6 insns). -/
theorem std_1_throw_length_error_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (abortPre : SepProp) (vaStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_throw_length_errorAtom pl)
    (hven : pl.veneerAt std_1_throw_length_errorAtom.id 0x14 = none)
    (hva : AbiCallOk onExit (pl.symAddr "_ZNSt3__122__libcpp_verbose_abortEPKcz") ctx
      (cxxAbortCallSpec (fun _ => abortPre) vaStack)) :
    AbiCallOk onExit (pl.atomAddr std_1_throw_length_errorAtom.id) ctx
      (cxxAbortCallSpec (fun _ => abortPre) (vaStack + 16)) :=
  throw1_atom_ok_of_v4 abortPre vaStack (pl.atomAddr str1_1_off79AtomId) hva fun envCtx hCall0 hData0 =>
    throwLengthError_lower_l2 pl ctx envCtx vaStack hcode (atomVeneersLoaded_of_single_none hven) hCall0 hData0

@[fn_spec "_ZNSt3__120__throw_length_errorB9nqn220108EPKc"]
theorem std_1_throw_length_error_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (abortPre : SepProp) (vaStack : Nat)
    (hsym : pl.symAddr "_ZNSt3__120__throw_length_errorB9nqn220108EPKc" =
      pl.atomAddr std_1_throw_length_errorAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_throw_length_errorAtom pl)
    (hven : pl.veneerAt std_1_throw_length_errorAtom.id 0x14 = none)
    (hva : AbiCallOk onExit (pl.symAddr "_ZNSt3__122__libcpp_verbose_abortEPKcz") ctx
      (cxxAbortCallSpec (fun _ => abortPre) vaStack)) :
    AbiCallOk onExit (pl.symAddr "_ZNSt3__120__throw_length_errorB9nqn220108EPKc") ctx
      (cxxAbortCallSpec (fun _ => abortPre) (vaStack + 16)) :=
  hsym ▸ std_1_throw_length_error_atom_ok abortPre vaStack hcode hven hva

/-- `std::__1::__throw_out_of_range(const char*)` (6 insns). -/
theorem std_1_throw_out_of_range_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (abortPre : SepProp) (vaStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_throw_out_of_rangeAtom pl)
    (hven : pl.veneerAt std_1_throw_out_of_rangeAtom.id 0x14 = none)
    (hva : AbiCallOk onExit (pl.symAddr "_ZNSt3__122__libcpp_verbose_abortEPKcz") ctx
      (cxxAbortCallSpec (fun _ => abortPre) vaStack)) :
    AbiCallOk onExit (pl.atomAddr std_1_throw_out_of_rangeAtom.id) ctx
      (cxxAbortCallSpec (fun _ => abortPre) (vaStack + 16)) :=
  throw1_atom_ok_of_v4 abortPre vaStack (pl.atomAddr str1_1_offbbAtomId) hva fun envCtx hCall0 hData0 =>
    throwOutOfRange_lower_l2 pl ctx envCtx vaStack hcode (atomVeneersLoaded_of_single_none hven) hCall0 hData0

@[fn_spec "_ZNSt3__120__throw_out_of_rangeB9nqn220108EPKc"]
theorem std_1_throw_out_of_range_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (abortPre : SepProp) (vaStack : Nat)
    (hsym : pl.symAddr "_ZNSt3__120__throw_out_of_rangeB9nqn220108EPKc" =
      pl.atomAddr std_1_throw_out_of_rangeAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_throw_out_of_rangeAtom pl)
    (hven : pl.veneerAt std_1_throw_out_of_rangeAtom.id 0x14 = none)
    (hva : AbiCallOk onExit (pl.symAddr "_ZNSt3__122__libcpp_verbose_abortEPKcz") ctx
      (cxxAbortCallSpec (fun _ => abortPre) vaStack)) :
    AbiCallOk onExit (pl.symAddr "_ZNSt3__120__throw_out_of_rangeB9nqn220108EPKc") ctx
      (cxxAbortCallSpec (fun _ => abortPre) (vaStack + 16)) :=
  hsym ▸ std_1_throw_out_of_range_atom_ok abortPre vaStack hcode hven hva

/-- `std::__1::__basic_string_common<true>::__throw_length_error()` (5 insns). -/
theorem basic_string_common_throw_length_error_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (abortPre : SepProp) (calleeStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_common_true_throw_length_errorAtom pl)
    (hven : pl.veneerAt std_1_basic_string_common_true_throw_length_errorAtom.id 0x10 = none)
    (hdef : pl.undefWeak "_ZNSt3__120__throw_length_errorB9nqn220108EPKc" = false)
    (hcallee : AbiCallOk onExit (pl.symAddr "_ZNSt3__120__throw_length_errorB9nqn220108EPKc") ctx
      (cxxAbortCallSpec (fun _ => abortPre) calleeStack)) :
    AbiCallOk onExit (pl.atomAddr std_1_basic_string_common_true_throw_length_errorAtom.id) ctx
      (cxxAbortCallSpec (fun _ => abortPre) (calleeStack + 16)) :=
  throw0_atom_ok_of_v4 abortPre calleeStack (pl.atomAddr str1_1_off0AtomId) hcallee fun envCtx hCall0 hData0 =>
    commonThrowLengthError_lower_l2 pl ctx envCtx calleeStack hcode (atomVeneersLoaded_of_single_none hven)
      hdef hCall0 hData0

@[fn_spec "_ZNKSt3__121__basic_string_commonILb1EE20__throw_length_errorEv"]
theorem basic_string_common_throw_length_error_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (abortPre : SepProp) (calleeStack : Nat)
    (hsym : pl.symAddr "_ZNKSt3__121__basic_string_commonILb1EE20__throw_length_errorEv" =
      pl.atomAddr std_1_basic_string_common_true_throw_length_errorAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_common_true_throw_length_errorAtom pl)
    (hven : pl.veneerAt std_1_basic_string_common_true_throw_length_errorAtom.id 0x10 = none)
    (hdef : pl.undefWeak "_ZNSt3__120__throw_length_errorB9nqn220108EPKc" = false)
    (hcallee : AbiCallOk onExit (pl.symAddr "_ZNSt3__120__throw_length_errorB9nqn220108EPKc") ctx
      (cxxAbortCallSpec (fun _ => abortPre) calleeStack)) :
    AbiCallOk onExit (pl.symAddr "_ZNKSt3__121__basic_string_commonILb1EE20__throw_length_errorEv")
      ctx (cxxAbortCallSpec (fun _ => abortPre) (calleeStack + 16)) :=
  hsym ▸ basic_string_common_throw_length_error_atom_ok abortPre calleeStack hcode hven hdef hcallee

theorem basic_string_common_throw_length_error_via_va_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (abortPre : SepProp) (vaStack : Nat)
    (hcode1 : ctx ⊢ CodeAtomLoaded std_1_basic_string_common_true_throw_length_errorAtom pl)
    (hcode2 : ctx ⊢ CodeAtomLoaded std_1_throw_length_errorAtom pl)
    (hsym2 : pl.symAddr "_ZNSt3__120__throw_length_errorB9nqn220108EPKc" =
      pl.atomAddr std_1_throw_length_errorAtom.id)
    (hven1 : pl.veneerAt std_1_basic_string_common_true_throw_length_errorAtom.id 0x10 = none)
    (hven2 : pl.veneerAt std_1_throw_length_errorAtom.id 0x14 = none)
    (hdef : pl.undefWeak "_ZNSt3__120__throw_length_errorB9nqn220108EPKc" = false)
    (hva : AbiCallOk onExit (pl.symAddr "_ZNSt3__122__libcpp_verbose_abortEPKcz") ctx
      (cxxAbortCallSpec (fun _ => abortPre) vaStack)) :
    AbiCallOk onExit (pl.atomAddr std_1_basic_string_common_true_throw_length_errorAtom.id) ctx
      (cxxAbortCallSpec (fun _ => abortPre) (vaStack + 32)) :=
  basic_string_common_throw_length_error_atom_ok abortPre (vaStack + 16) hcode1 hven1 hdef
    (std_1_throw_length_error_sym_ok abortPre vaStack hsym2 hcode2 hven2 hva)

/-- `std::__1::__basic_string_common<true>::__throw_out_of_range()` (5 insns). -/
theorem basic_string_common_throw_out_of_range_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (abortPre : SepProp) (calleeStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_common_true_throw_out_of_rangeAtom pl)
    (hven : pl.veneerAt std_1_basic_string_common_true_throw_out_of_rangeAtom.id 0x10 = none)
    (hdef : pl.undefWeak "_ZNSt3__120__throw_out_of_rangeB9nqn220108EPKc" = false)
    (hcallee : AbiCallOk onExit (pl.symAddr "_ZNSt3__120__throw_out_of_rangeB9nqn220108EPKc") ctx
      (cxxAbortCallSpec (fun _ => abortPre) calleeStack)) :
    AbiCallOk onExit (pl.atomAddr std_1_basic_string_common_true_throw_out_of_rangeAtom.id) ctx
      (cxxAbortCallSpec (fun _ => abortPre) (calleeStack + 16)) :=
  throw0_atom_ok_of_v4 abortPre calleeStack (pl.atomAddr str1_1_off0AtomId) hcallee fun envCtx hCall0 hData0 =>
    commonThrowOutOfRange_lower_l2 pl ctx envCtx calleeStack hcode (atomVeneersLoaded_of_single_none hven)
      hdef hCall0 hData0

@[fn_spec "_ZNKSt3__121__basic_string_commonILb1EE20__throw_out_of_rangeEv"]
theorem basic_string_common_throw_out_of_range_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (abortPre : SepProp) (calleeStack : Nat)
    (hsym : pl.symAddr "_ZNKSt3__121__basic_string_commonILb1EE20__throw_out_of_rangeEv" =
      pl.atomAddr std_1_basic_string_common_true_throw_out_of_rangeAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_common_true_throw_out_of_rangeAtom pl)
    (hven : pl.veneerAt std_1_basic_string_common_true_throw_out_of_rangeAtom.id 0x10 = none)
    (hdef : pl.undefWeak "_ZNSt3__120__throw_out_of_rangeB9nqn220108EPKc" = false)
    (hcallee : AbiCallOk onExit (pl.symAddr "_ZNSt3__120__throw_out_of_rangeB9nqn220108EPKc") ctx
      (cxxAbortCallSpec (fun _ => abortPre) calleeStack)) :
    AbiCallOk onExit (pl.symAddr "_ZNKSt3__121__basic_string_commonILb1EE20__throw_out_of_rangeEv")
      ctx (cxxAbortCallSpec (fun _ => abortPre) (calleeStack + 16)) :=
  hsym ▸ basic_string_common_throw_out_of_range_atom_ok abortPre calleeStack hcode hven hdef hcallee

theorem basic_string_common_throw_out_of_range_via_va_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (abortPre : SepProp) (vaStack : Nat)
    (hcode1 : ctx ⊢ CodeAtomLoaded std_1_basic_string_common_true_throw_out_of_rangeAtom pl)
    (hcode2 : ctx ⊢ CodeAtomLoaded std_1_throw_out_of_rangeAtom pl)
    (hsym2 : pl.symAddr "_ZNSt3__120__throw_out_of_rangeB9nqn220108EPKc" =
      pl.atomAddr std_1_throw_out_of_rangeAtom.id)
    (hven1 : pl.veneerAt std_1_basic_string_common_true_throw_out_of_rangeAtom.id 0x10 = none)
    (hven2 : pl.veneerAt std_1_throw_out_of_rangeAtom.id 0x14 = none)
    (hdef : pl.undefWeak "_ZNSt3__120__throw_out_of_rangeB9nqn220108EPKc" = false)
    (hva : AbiCallOk onExit (pl.symAddr "_ZNSt3__122__libcpp_verbose_abortEPKcz") ctx
      (cxxAbortCallSpec (fun _ => abortPre) vaStack)) :
    AbiCallOk onExit (pl.atomAddr std_1_basic_string_common_true_throw_out_of_rangeAtom.id) ctx
      (cxxAbortCallSpec (fun _ => abortPre) (vaStack + 32)) :=
  basic_string_common_throw_out_of_range_atom_ok abortPre (vaStack + 16) hcode1 hven1 hdef
    (std_1_throw_out_of_range_sym_ok abortPre vaStack hsym2 hcode2 hven2 hva)

/-- `std::__1::basic_string<char>::__throw_length_error()` (5 insns). -/
theorem basic_string_throw_length_error_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (abortPre : SepProp) (calleeStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_throw_length_errorAtom pl)
    (hven : pl.veneerAt std_1_basic_string_throw_length_errorAtom.id 0x10 = none)
    (hdef : pl.undefWeak "_ZNSt3__120__throw_length_errorB9nqn220108EPKc" = false)
    (hcallee : AbiCallOk onExit (pl.symAddr "_ZNSt3__120__throw_length_errorB9nqn220108EPKc") ctx
      (cxxAbortCallSpec (fun _ => abortPre) calleeStack)) :
    AbiCallOk onExit (pl.atomAddr std_1_basic_string_throw_length_errorAtom.id) ctx
      (cxxAbortCallSpec (fun _ => abortPre) (calleeStack + 16)) :=
  throw0_atom_ok_of_v4 abortPre calleeStack (pl.atomAddr str1_1_off0AtomId) hcallee fun envCtx hCall0 hData0 =>
    strThrowLengthError_lower_l2 pl ctx envCtx calleeStack hcode (atomVeneersLoaded_of_single_none hven)
      hdef hCall0 hData0

@[fn_spec "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE20__throw_length_errorB9nqn220108Ev"]
theorem basic_string_throw_length_error_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (abortPre : SepProp) (calleeStack : Nat)
    (hsym : pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE20__throw_length_errorB9nqn220108Ev" =
      pl.atomAddr std_1_basic_string_throw_length_errorAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_throw_length_errorAtom pl)
    (hven : pl.veneerAt std_1_basic_string_throw_length_errorAtom.id 0x10 = none)
    (hdef : pl.undefWeak "_ZNSt3__120__throw_length_errorB9nqn220108EPKc" = false)
    (hcallee : AbiCallOk onExit (pl.symAddr "_ZNSt3__120__throw_length_errorB9nqn220108EPKc") ctx
      (cxxAbortCallSpec (fun _ => abortPre) calleeStack)) :
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE20__throw_length_errorB9nqn220108Ev")
      ctx (cxxAbortCallSpec (fun _ => abortPre) (calleeStack + 16)) :=
  hsym ▸ basic_string_throw_length_error_atom_ok abortPre calleeStack hcode hven hdef hcallee

theorem basic_string_throw_length_error_via_va_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (abortPre : SepProp) (vaStack : Nat)
    (hcode1 : ctx ⊢ CodeAtomLoaded std_1_basic_string_throw_length_errorAtom pl)
    (hcode2 : ctx ⊢ CodeAtomLoaded std_1_throw_length_errorAtom pl)
    (hsym2 : pl.symAddr "_ZNSt3__120__throw_length_errorB9nqn220108EPKc" =
      pl.atomAddr std_1_throw_length_errorAtom.id)
    (hven1 : pl.veneerAt std_1_basic_string_throw_length_errorAtom.id 0x10 = none)
    (hven2 : pl.veneerAt std_1_throw_length_errorAtom.id 0x14 = none)
    (hdef : pl.undefWeak "_ZNSt3__120__throw_length_errorB9nqn220108EPKc" = false)
    (hva : AbiCallOk onExit (pl.symAddr "_ZNSt3__122__libcpp_verbose_abortEPKcz") ctx
      (cxxAbortCallSpec (fun _ => abortPre) vaStack)) :
    AbiCallOk onExit (pl.atomAddr std_1_basic_string_throw_length_errorAtom.id) ctx
      (cxxAbortCallSpec (fun _ => abortPre) (vaStack + 32)) :=
  basic_string_throw_length_error_atom_ok abortPre (vaStack + 16) hcode1 hven1 hdef
    (std_1_throw_length_error_sym_ok abortPre vaStack hsym2 hcode2 hven2 hva)

/-- `std::__1::basic_string<char>::__throw_out_of_range()` (5 insns). -/
theorem basic_string_throw_out_of_range_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (abortPre : SepProp) (calleeStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_throw_out_of_rangeAtom pl)
    (hven : pl.veneerAt std_1_basic_string_throw_out_of_rangeAtom.id 0x10 = none)
    (hdef : pl.undefWeak "_ZNSt3__120__throw_out_of_rangeB9nqn220108EPKc" = false)
    (hcallee : AbiCallOk onExit (pl.symAddr "_ZNSt3__120__throw_out_of_rangeB9nqn220108EPKc") ctx
      (cxxAbortCallSpec (fun _ => abortPre) calleeStack)) :
    AbiCallOk onExit (pl.atomAddr std_1_basic_string_throw_out_of_rangeAtom.id) ctx
      (cxxAbortCallSpec (fun _ => abortPre) (calleeStack + 16)) :=
  throw0_atom_ok_of_v4 abortPre calleeStack (pl.atomAddr str1_1_off0AtomId) hcallee fun envCtx hCall0 hData0 =>
    strThrowOutOfRange_lower_l2 pl ctx envCtx calleeStack hcode (atomVeneersLoaded_of_single_none hven)
      hdef hCall0 hData0

@[fn_spec "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE20__throw_out_of_rangeB9nqn220108Ev"]
theorem basic_string_throw_out_of_range_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (abortPre : SepProp) (calleeStack : Nat)
    (hsym : pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE20__throw_out_of_rangeB9nqn220108Ev" =
      pl.atomAddr std_1_basic_string_throw_out_of_rangeAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_throw_out_of_rangeAtom pl)
    (hven : pl.veneerAt std_1_basic_string_throw_out_of_rangeAtom.id 0x10 = none)
    (hdef : pl.undefWeak "_ZNSt3__120__throw_out_of_rangeB9nqn220108EPKc" = false)
    (hcallee : AbiCallOk onExit (pl.symAddr "_ZNSt3__120__throw_out_of_rangeB9nqn220108EPKc") ctx
      (cxxAbortCallSpec (fun _ => abortPre) calleeStack)) :
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE20__throw_out_of_rangeB9nqn220108Ev")
      ctx (cxxAbortCallSpec (fun _ => abortPre) (calleeStack + 16)) :=
  hsym ▸ basic_string_throw_out_of_range_atom_ok abortPre calleeStack hcode hven hdef hcallee

theorem basic_string_throw_out_of_range_via_va_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (abortPre : SepProp) (vaStack : Nat)
    (hcode1 : ctx ⊢ CodeAtomLoaded std_1_basic_string_throw_out_of_rangeAtom pl)
    (hcode2 : ctx ⊢ CodeAtomLoaded std_1_throw_out_of_rangeAtom pl)
    (hsym2 : pl.symAddr "_ZNSt3__120__throw_out_of_rangeB9nqn220108EPKc" =
      pl.atomAddr std_1_throw_out_of_rangeAtom.id)
    (hven1 : pl.veneerAt std_1_basic_string_throw_out_of_rangeAtom.id 0x10 = none)
    (hven2 : pl.veneerAt std_1_throw_out_of_rangeAtom.id 0x14 = none)
    (hdef : pl.undefWeak "_ZNSt3__120__throw_out_of_rangeB9nqn220108EPKc" = false)
    (hva : AbiCallOk onExit (pl.symAddr "_ZNSt3__122__libcpp_verbose_abortEPKcz") ctx
      (cxxAbortCallSpec (fun _ => abortPre) vaStack)) :
    AbiCallOk onExit (pl.atomAddr std_1_basic_string_throw_out_of_rangeAtom.id) ctx
      (cxxAbortCallSpec (fun _ => abortPre) (vaStack + 32)) :=
  basic_string_throw_out_of_range_atom_ok abortPre (vaStack + 16) hcode1 hven1 hdef
    (std_1_throw_out_of_range_sym_ok abortPre vaStack hsym2 hcode2 hven2 hva)

/-! ## 3. `basic_string<char>::~basic_string()` D2 -/

/-- Parametric deallocation contract for `_ZdlPvm(ptr, cap)` (`operator delete(void*, size_t)`). -/
@[expose] def cxxDeleteBlockSpec (heapPre heapPost : SepProp)
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (cap : Nat)
    (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧ ptr ≠ 0#64⌝ ∗ ptsToUninit ptr cap ∗ block ptr cap ∗ heapPre
  post := fun _ _ => heapPost

#derive_abi_frames cxxDeleteBlockSpec

/-- AAPCS64 contract for `std::__1::basic_string<char>::~basic_string()` D2
    (`_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEED2Ev`):
    reclaims `ptsToUninit rb.x0 24` and frees the heap buffer in Long mode. -/
@[expose] def libcxxStringDtorSpec (heapPre heapPost : SepProp)
    (block : BitVec 64 → Nat → SepProp) (bs : List (BitVec 8))
    (freeStack : Nat := 0) : AbiSpec where
  stackNeed := freeStack
  pre := fun rb => LibcxxStringAt block rb.x0 bs ∗ heapPre
  post := fun rb _ => ptsToUninit rb.x0 24 ∗ heapPost

#derive_abi_frames libcxxStringDtorSpec

/-- Budget-aware AAPCS64 contract for `~basic_string()` D2 composing directly with `mallocng`'s
    `freeBlockBudgetSpec`. -/
@[expose] def libcxxStringDtorBudgetSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat) (freeStack : Nat := 0) : AbiSpec :=
  libcxxStringDtorSpec (heap physAvail slotsAvail)
    (∃ₛ phys', ⌜physAvail ≤ phys'⌝ ∗ heap phys' slotsAvail) block bs freeStack

#derive_abi_frames libcxxStringDtorBudgetSpec

private theorem fnSpecAt_v4DeleteBlock {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx]
    (heapPre heapPost : SepProp) (block : BitVec 64 → Nat → SepProp)
    (strPtr : BitVec 64) (freeStack : Nat)
    (hdel : ∀ (ptr : BitVec 64) (cap : Nat),
      AbiCallOk onExit entry ctx (cxxDeleteBlockSpec heapPre heapPost block ptr cap freeStack)) :
    ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit entry
      (ProofLib.Arm64.V4.V4CallSpec.toCallSpec (AtomSep.ABI.V2.CallSig.c 2 0 freeStack .sysv)
        (v4DeleteBlockSpec heapPre heapPost block strPtr)) := by
  apply AtomSep.ABI.V2.fnSpecAt_of_abiCallOk
  rw [ProofLib.Arm64.V4.V4CallSpec.toCallSpec_toAbiSpec_eq (callConvToCallSig?_lcxxCc2_0 freeStack)]
  intro rb stackCap hsp hcap
  dsimp only [ProofLib.Arm64.V4.V4CallSpec.toAbiSpec]
  have hArgs : ProofLib.Arm64.V4.readCallConvArgs lcxxCc2_0 rb = [.int .w64 rb.x0, .int .w64 rb.x1] := rfl
  rw [hArgs]
  dsimp only [v4DeleteBlockSpec]
  refine Reaches.bupd_in_pre
    (Pre := ctx ∗ regsOwn rb ∗ StackBelow rb.sp stackCap)
    (A := |==> (⌜rb.x0 ≠ 0#64⌝ ∗ ptsToUninit strPtr 24 ∗ ptsToUninit rb.x0 rb.x1.toNat ∗
      block rb.x0 rb.x1.toNat ∗ heapPre))
    (B := ⌜rb.x0 ≠ 0#64⌝ ∗ ptsToUninit strPtr 24 ∗ ptsToUninit rb.x0 rb.x1.toNat ∗
      block rb.x0 rb.x1.toNat ∗ heapPre)
    (by sep_perm) (Entails.refl _) ?_
  have hRun := Reaches.frame (ptsToUninit strPtr 24) (hdel rb.x0 rb.x1.toNat rb stackCap hsp hcap)
  refine Reaches.conseq ?_ (fun pc' => ?_) hRun
  · dsimp only [cxxDeleteBlockSpec]
    refine Entails.trans (Q := ⌜rb.x0 ≠ 0#64⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp stackCap ∗
         ptsToUninit rb.x0 rb.x1.toNat ∗ block rb.x0 rb.x1.toNat ∗ heapPre ∗
         ptsToUninit strPtr 24)) (by sep_perm) ?_
    refine pure_sepConj_elim_left fun hne => ?_
    refine Entails.trans (Q := ⌜rb.x0 = rb.x0 ∧ rb.x0 ≠ 0#64⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp stackCap ∗
         ptsToUninit rb.x0 rb.x1.toNat ∗ block rb.x0 rb.x1.toNat ∗ heapPre ∗
         ptsToUninit strPtr 24))
      (pure_sepConj_intro_left ⟨rfl, hne⟩ (Entails.refl _)) (by sep_perm)
  · refine Entails.trans (by sep_perm) ?_
    refine sepConj_mono_right _ ?_
    rw [sepExists_sepConj_left]
    refine sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb')
    have hRets : ProofLib.Arm64.V4.readCallConvRets lcxxCc2_0 rb' = [] := rfl
    rw [hRets]
    dsimp only [cxxDeleteBlockSpec]
    sep_frame

/-- `string_std_1_basic_string_basic_stringAtom` (`~basic_string()` D2, 8 insns),
    proved end-to-end via ProofLib V4. -/
theorem libcxx_string_dtor_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heapPre heapPost : SepProp) (block : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8)) (freeStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_basic_stringAtom pl)
    (hven : pl.veneerAt string_std_1_basic_string_basic_stringAtom.id 0x1c = none)
    (hdel : ∀ (ptr : BitVec 64) (cap : Nat),
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (cxxDeleteBlockSpec heapPre heapPost block ptr cap freeStack))
    (hheap : heapPre ⊢ heapPost := by exact Entails.refl _) :
    AbiCallOk onExit (pl.atomAddr string_std_1_basic_string_basic_stringAtom.id) ctx
      (libcxxStringDtorSpec heapPre heapPost block bs freeStack) := by
  let envCtx : ProofLib.Arm64.V4.Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun sym ccId spec =>
        sym = 0 ∧ ccId = 1 ∧ ∃ strPtr : BitVec 64, spec = v4DeleteBlockSpec heapPre heapPost block strPtr
      callsInd := fun _ _ _ => False }
  have hLower := (Generated.StringDtorDecomp.stringDtor_lowerSoundWith onExit pl ctx envCtx
    freeStack (fun _ => freeStack)
    hcode (atomVeneersLoaded_of_single_none hven)
    (fun _ _ => Nat.le_refl _)
    (by
      intro desc calleeCc sig spec hMem hCc hSig hCall
      simp only [Generated.StringDtorDecomp.stringDtor_hints, List.mem_singleton] at hMem
      subst hMem
      cases hCc
      change ProofLib.Arm64.V4.callConvToCallSig? lcxxCc2_0 freeStack .sysv = some sig at hSig
      rw [callConvToCallSig?_lcxxCc2_0] at hSig
      cases hSig
      rcases hCall with ⟨_, _, strPtr, rfl⟩
      exact ⟨rfl, (by
        simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using
          fnSpecAt_v4DeleteBlock heapPre heapPost block strPtr freeStack hdel)⟩)).forget
  let v4Spec : ProofLib.V4.V4CallSpec SepProp :=
    { cc := 0
      pre := fun
        | [.int .w64 strPtr] => LibcxxStringAt block strPtr bs ∗ heapPre
        | _ => ⌜False⌝
      post := fun args rets =>
        match args with
        | [.int .w64 strPtr] => ⌜rets = []⌝ ∗ ptsToUninit strPtr 24 ∗ heapPost
        | _ => ⌜False⌝ }
  refine abiCallOk_of_v4_noTpidr (cc := Generated.StringDtorDecomp.stringDtor_cc) (v4Spec := v4Spec)
    (by dsimp only [Generated.StringDtorDecomp.stringDtor_hints, libcxxStringDtorSpec]; omega)
    (fun _ => Entails.refl _)
    (fun _ _ => sepConj_elim_right _ _)
    hLower ?_
  intro args ab
  rcases args with _ | ⟨v, rest⟩
  · exact pure_sepConj_elim_left False.elim
  · cases v with
    | int w strPtr =>
      cases w <;> cases rest <;>
        first
        | exact stringDtor_wp heapPre heapPost block strPtr bs ⟨rfl, rfl, strPtr, rfl⟩ hheap
        | exact pure_sepConj_elim_left False.elim
    | _ => exact pure_sepConj_elim_left False.elim

@[fn_spec "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEED2Ev"]
theorem libcxx_string_dtor_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heapPre heapPost : SepProp) (block : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8)) (freeStack : Nat)
    (hsym : pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEED2Ev" =
      pl.atomAddr string_std_1_basic_string_basic_stringAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_basic_stringAtom pl)
    (hven : pl.veneerAt string_std_1_basic_string_basic_stringAtom.id 0x1c = none)
    (hdel : ∀ (ptr : BitVec 64) (cap : Nat),
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (cxxDeleteBlockSpec heapPre heapPost block ptr cap freeStack))
    (hheap : heapPre ⊢ heapPost := by exact Entails.refl _) :
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEED2Ev")
      ctx (libcxxStringDtorSpec heapPre heapPost block bs freeStack) :=
  hsym ▸ libcxx_string_dtor_atom_ok heapPre heapPost block bs freeStack hcode hven hdel hheap

/-- Budget-aware specialization composing with `operator_delete_sized_sym_ok` and
    `Mallocng.freeBlockBudgetSpec`. -/
theorem libcxx_string_dtor_budget_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8)) (physAvail slotsAvail freeStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_basic_stringAtom pl)
    (hven : pl.veneerAt string_std_1_basic_string_basic_stringAtom.id 0x1c = none)
    (hdel : ∀ (ptr : BitVec 64) (cap : Nat),
      AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx
        (freeBlockBudgetSpec heap block ptr cap physAvail slotsAvail freeStack)) :
    AbiCallOk onExit (pl.atomAddr string_std_1_basic_string_basic_stringAtom.id) ctx
      (libcxxStringDtorBudgetSpec heap block bs physAvail slotsAvail freeStack) := by
  refine libcxx_string_dtor_atom_ok
    (heap physAvail slotsAvail)
    (∃ₛ phys', ⌜physAvail ≤ phys'⌝ ∗ heap phys' slotsAvail)
    block bs freeStack hcode hven ?_ ?_
  · intro ptr cap
    refine AbiCallOk.conseq
      (spec := freeBlockBudgetSpec heap block ptr cap physAvail slotsAvail freeStack)
      (Nat.le_refl _)
      (fun _ => by dsimp only [freeBlockBudgetSpec, cxxDeleteBlockSpec]; exact Entails.refl _)
      (fun _ _ => ?_) (hdel ptr cap)
    dsimp only [freeBlockBudgetSpec, cxxDeleteBlockSpec]
    refine Entails.trans ?_
      (sepExists_intro (fun phys' => ⌜physAvail ≤ phys'⌝ ∗ heap phys' slotsAvail)
        (physAvail + Pure.freePhysRefund cap))
    sep_frame
  · refine Entails.trans ?_
      (sepExists_intro (fun phys' => ⌜physAvail ≤ phys'⌝ ∗ heap phys' slotsAvail) physAvail)
    sep_frame

/-! ## 4. `basic_string<char>::operator=(char)` -/

/-- AAPCS64 contract for `std::__1::basic_string<char>::operator=(char)` (`stackNeed := 0`):
    overwrites any SSO or Long string in place with `[c]` and returns `this` (`rb.x0`). -/
@[expose] def libcxxStringAssignCharSpec (block : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb => LibcxxStringAt block rb.x0 bs
  post := fun rb rb' =>
    ⌜rb'.x0 = rb.x0⌝ ∗ LibcxxStringAt block rb.x0 [rb.x1.truncate 8]

#derive_abi_frames libcxxStringAssignCharSpec

/-- `std_1_basic_string_operatorAtom` (`operator=(char)`, 12 insns), proved end-to-end via ProofLib V4. -/
theorem libcxx_string_assign_char_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (bs : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_operatorAtom pl) :
    AbiCallOk onExit (pl.atomAddr std_1_basic_string_operatorAtom.id) ctx
      (libcxxStringAssignCharSpec block bs) := by
  have hVen : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded std_1_basic_string_operatorAtom pl :=
    Entails.trans (by sep_perm : ctx ⊢ emp ∗ ctx)
      (Entails.trans (sepConj_mono_left ctx (AtomSep.ABI.V2.atomVeneersLoaded_of_noRelocs (by decide)))
        (sepConj_elim_left _ _))
  have hLower := Generated.StringAssignCharDecomp.stringAssignChar_lowerSound
    onExit pl ctx emptyV4EnvCtx hcode hVen
  rw [AbiCallOk.def_iff]
  intro rb0 stackCap hsp hcap
  dsimp only [libcxxStringAssignCharSpec, LibcxxStringAt]
  refine Reaches.mono_pre (P' := (LibcxxStringSsoAt rb0.x0 bs ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp stackCap)) ∨ₛ
      ((∃ₛ cap dataPtr, LibcxxStringLongAt block rb0.x0 bs cap dataPtr) ∗
        (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp stackCap)))
    (by rw [← sepOr_sepConj_left]; sep_perm) (Reaches.or_left ?_ ?_)
  · have hReach := reaches_of_v4_noTpidr_frame (F := emp) hsp hcap hLower
      (fun ab => stringAssignChar_sso_wp rb0.x0 rb0.x1 bs)
    refine Reaches.conseq (by sep_perm) (fun pc' => ?_) hReach
    refine sepConj_mono_right _ (sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb'))
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    have hRet : ProofLib.Arm64.V4.readCallConvRets Generated.StringAssignCharDecomp.stringAssignChar_cc rb' =
        [.int .w64 rb'.x0] := rfl
    rw [hRet, sepConj_emp]
    refine pure_sepConj_elim_left fun hEq => ?_
    have hx0 : rb'.x0 = rb0.x0 := by injection hEq with h1; injection h1
    exact pure_sepConj_intro_left hx0 (libcxxStringAt_of_sso block rb0.x0 [rb0.x1.truncate 8])
  · refine Reaches.mono_pre (by rw [sepExists_sepConj_left]; exact Entails.refl _)
      (Reaches.exists_left fun cap => ?_)
    refine Reaches.mono_pre (by rw [sepExists_sepConj_left]; exact Entails.refl _)
      (Reaches.exists_left fun dataPtr => ?_)
    dsimp only [LibcxxStringLongAt]
    refine Reaches.mono_pre (P' := ⌜cap % 2 = 0 ∧ 24 ≤ cap ∧ bs.length < cap ∧
        dataPtr ≠ 0#64 ∧ dataPtr.toNat + cap ≤ USER_VA_LIMIT⌝ ∗ _)
      (by sep_perm)
      (Reaches.pure_left fun ⟨heven, hcap24, hlen, hne, hva⟩ => ?_)
    have hReach := reaches_of_v4_noTpidr_frame
      (P := LibcxxStringLongMemAt rb0.x0 bs cap dataPtr) (F := block dataPtr cap)
      hsp hcap hLower
      (fun ab => stringAssignChar_long_wp rb0.x0 rb0.x1 bs cap dataPtr hcap24 hlen hva)
    refine Reaches.conseq (by dsimp only [LibcxxStringLongMemAt]; sep_perm) (fun pc' => ?_) hReach
    refine sepConj_mono_right _ (sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb'))
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    have hRet : ProofLib.Arm64.V4.readCallConvRets Generated.StringAssignCharDecomp.stringAssignChar_cc rb' =
        [.int .w64 rb'.x0] := rfl
    rw [hRet, sepConj_assoc]
    refine pure_sepConj_elim_left fun hEq => ?_
    have hx0 : rb'.x0 = rb0.x0 := by injection hEq with h1; injection h1
    refine pure_sepConj_intro_left hx0 ?_
    refine Entails.trans ?_
      (libcxxStringAt_of_long block rb0.x0 [rb0.x1.truncate 8] cap dataPtr)
    dsimp only [LibcxxStringLongAt, LibcxxStringLongMemAt]
    sep_frame
    exact ⟨heven, hcap24, by omega, hne, hva⟩

@[fn_spec "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEEaSEc"]
theorem libcxx_string_assign_char_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (bs : List (BitVec 8))
    (hsym : pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEEaSEc" =
      pl.atomAddr std_1_basic_string_operatorAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_operatorAtom pl) :
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEEaSEc")
      ctx (libcxxStringAssignCharSpec block bs) :=
  hsym ▸ libcxx_string_assign_char_atom_ok block bs hcode

/-! ## 5. `basic_string<char>::at(size_t)` (Mutable & Const) -/

/-- AAPCS64 in-bounds contract for `std::__1::basic_string<char>::at(size_t pos)`
    (both mutable and `const` overloads, `stackNeed := 0`). -/
@[expose] def libcxxStringAtSpec (block : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x1.toNat < bs.length⌝ ∗ LibcxxStringAt block rb.x0 bs
  post := fun rb rb' =>
    (⌜rb'.x0 = rb.x0 + 1#64 + rb.x1⌝ ∗ LibcxxStringSsoAt rb.x0 bs) ∨ₛ
    (∃ₛ cap : Nat, ∃ₛ dataPtr : BitVec 64,
      ⌜rb'.x0 = dataPtr + rb.x1⌝ ∗ LibcxxStringLongAt block rb.x0 bs cap dataPtr)

#derive_abi_frames libcxxStringAtSpec

private theorem libcxx_string_at_of_lower {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp}
    (block : BitVec 64 → Nat → SepProp) (bs : List (BitVec 8))
    (hLower : ProofLib.Arm64.V4.Arm64AbiLowerSoundTermNoTpidr onExit entry ctx emptyV4EnvCtx
      Generated.StringAtDecomp.stringAt_cc 0 .sysv Generated.StringAtDecomp.stringAt_l2) :
    AbiCallOk onExit entry ctx (libcxxStringAtSpec block bs) := by
  rw [AbiCallOk.def_iff]
  intro rb0 stackCap hsp hcap
  dsimp only [libcxxStringAtSpec]
  refine Reaches.mono_pre (P' := ⌜rb0.x1.toNat < bs.length⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp stackCap ∗ LibcxxStringAt block rb0.x0 bs))
    (by sep_perm) (Reaches.pure_left fun hpos => ?_)
  dsimp only [LibcxxStringAt]
  refine Reaches.mono_pre (P' := (LibcxxStringSsoAt rb0.x0 bs ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp stackCap)) ∨ₛ
      ((∃ₛ cap dataPtr, LibcxxStringLongAt block rb0.x0 bs cap dataPtr) ∗
        (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp stackCap)))
    (by rw [← sepOr_sepConj_left]; sep_perm) (Reaches.or_left ?_ ?_)
  · dsimp only [LibcxxStringSsoAt]
    refine Reaches.mono_pre (P' := ⌜bs.length ≤ 22⌝ ∗
        (ptsToU8 rb0.x0 .full (BitVec.ofNat 8 (bs.length * 2)) ∗
         ptsTo (rb0.x0 + 1#64) .full bs ∗
         ptsToU8 (rb0.x0 + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
         ptsToUninit (rb0.x0 + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length) ∗
         ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp stackCap))
      (by sep_perm) (Reaches.pure_left fun hlen => ?_)
    refine Reaches.mono_pre (by sep_perm)
      (Reaches.materialize_uninit (rb0.x0 + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length) ?_)
    intro slack hslack
    have hReach := reaches_of_v4_noTpidr_frame
      (P := CoreStringSsoMatAt rb0.x0 bs slack) (F := emp) hsp hcap hLower
      (fun ab => stringAt_sso_wp rb0.x0 rb0.x1 bs slack hpos hlen hslack)
    refine Reaches.conseq (by dsimp only [CoreStringSsoMatAt]; sep_perm) (fun pc' => ?_) hReach
    refine sepConj_mono_right _ (sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb'))
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    have hRet : ProofLib.Arm64.V4.readCallConvRets Generated.StringAtDecomp.stringAt_cc rb' =
        [.int .w64 rb'.x0] := rfl
    rw [hRet, sepConj_emp]
    refine pure_sepConj_elim_left fun hEq => ?_
    have hx0 : rb'.x0 = rb0.x0 + 1#64 + rb0.x1 := by injection hEq with h1; injection h1
    exact Entails.trans (pure_sepConj_intro_left hx0 (Entails.refl _)) (sepOr_intro_left _ _)
  · refine Reaches.mono_pre (by rw [sepExists_sepConj_left]; exact Entails.refl _)
      (Reaches.exists_left fun cap => ?_)
    refine Reaches.mono_pre (by rw [sepExists_sepConj_left]; exact Entails.refl _)
      (Reaches.exists_left fun dataPtr => ?_)
    dsimp only [LibcxxStringLongAt]
    refine Reaches.mono_pre (P' := ⌜cap % 2 = 0 ∧ 24 ≤ cap ∧ bs.length < cap ∧
        dataPtr ≠ 0#64 ∧ dataPtr.toNat + cap ≤ USER_VA_LIMIT⌝ ∗ _)
      (by sep_perm)
      (Reaches.pure_left fun ⟨heven, hcap24, hlen, hne, hva⟩ => ?_)
    have hReach := reaches_of_v4_noTpidr_frame
      (P := LibcxxStringLongMemAt rb0.x0 bs cap dataPtr) (F := block dataPtr cap)
      hsp hcap hLower
      (fun ab => stringAt_long_wp rb0.x0 rb0.x1 bs cap dataPtr hpos hlen hva)
    refine Reaches.conseq (by dsimp only [LibcxxStringLongMemAt]; sep_perm) (fun pc' => ?_) hReach
    refine sepConj_mono_right _ (sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb'))
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    have hRet : ProofLib.Arm64.V4.readCallConvRets Generated.StringAtDecomp.stringAt_cc rb' =
        [.int .w64 rb'.x0] := rfl
    rw [hRet, sepConj_assoc]
    refine pure_sepConj_elim_left fun hEq => ?_
    have hx0 : rb'.x0 = dataPtr + rb0.x1 := by injection hEq with h1; injection h1
    refine Entails.trans ?_ (sepOr_intro_right _ _)
    refine Entails.trans ?_
      (sepExists_intro (fun c => ∃ₛ d, ⌜rb'.x0 = d + rb0.x1⌝ ∗ LibcxxStringLongAt block rb0.x0 bs c d) cap)
    refine Entails.trans ?_
      (sepExists_intro (fun d => ⌜rb'.x0 = d + rb0.x1⌝ ∗ LibcxxStringLongAt block rb0.x0 bs cap d) dataPtr)
    dsimp only [LibcxxStringLongAt, LibcxxStringLongMemAt]
    sep_frame

/-- `std_1_basic_string_atAtom` (mutable `char& at(size_t)`, 15 insns), proved end-to-end via ProofLib V4. -/
theorem libcxx_string_at_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (bs : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_atAtom pl) :
    AbiCallOk onExit (pl.atomAddr std_1_basic_string_atAtom.id) ctx
      (libcxxStringAtSpec block bs) :=
  libcxx_string_at_of_lower block bs (stringAt_lower_live pl ctx emptyV4EnvCtx hcode)

@[fn_spec "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE2atEm"]
theorem libcxx_string_at_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (bs : List (BitVec 8))
    (hsym : pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE2atEm" =
      pl.atomAddr std_1_basic_string_atAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_atAtom pl) :
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE2atEm")
      ctx (libcxxStringAtSpec block bs) :=
  hsym ▸ libcxx_string_at_atom_ok block bs hcode

/-- `string_std_1_basic_string_atAtom` (const `const char& at(size_t) const`, 15 insns), proved end-to-end via ProofLib V4. -/
theorem libcxx_string_at_const_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (bs : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_atAtom pl) :
    AbiCallOk onExit (pl.atomAddr string_std_1_basic_string_atAtom.id) ctx
      (libcxxStringAtSpec block bs) :=
  libcxx_string_at_of_lower block bs (stringAtConst_lower_live pl ctx emptyV4EnvCtx hcode)

@[fn_spec "_ZNKSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE2atEm"]
theorem libcxx_string_at_const_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (bs : List (BitVec 8))
    (hsym : pl.symAddr "_ZNKSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE2atEm" =
      pl.atomAddr string_std_1_basic_string_atAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_atAtom pl) :
    AbiCallOk onExit
      (pl.symAddr "_ZNKSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE2atEm")
      ctx (libcxxStringAtSpec block bs) :=
  hsym ▸ libcxx_string_at_const_atom_ok block bs hcode

/-! ## 6. `basic_string<char>::assign(const char*, size_t)` & `basic_string<char>::resize(size_t, char)` -/

/-- `string_std_1_basic_string_assign_s12Atom` (`assign(const char*, size_t)`, 1 insn):
    polymorphic `b __assign_external(const char*, size_t)` tail-call trampoline. -/
theorem libcxx_string_assign_ptr_len_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_assign_s12Atom pl)
    (hven : pl.veneerAt string_std_1_basic_string_assign_s12Atom.id 0 = none)
    (hdef : pl.undefWeak
      "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKcm" =
      false)
    (hcallee : AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKcm")
      ctx spec) :
    AbiCallOk onExit (pl.atomAddr string_std_1_basic_string_assign_s12Atom.id) ctx spec := by
  rw [AbiCallOk.def_iff]
  intro rb0 stackCap hsp hcap
  have hrel : relocSiteAt string_std_1_basic_string_assign_s12Atom.relocs 0 =
      some ({
        offset := 0,
        kind := .jump26,
        target := .sym "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKcm" true,
        addend := 0
      } : RelocSite) := by decide
  have hStep := step_atom_tail_jump26 (flavor := .sysv) hcode hrel rfl rfl
    (by simpa [LinkPlacement.isUndefWeakTarget] using hdef)
    (by decide) (by decide) hsp hcap
    (by simpa [LinkPlacement.callTarget, LinkPlacement.targetBase, hven] using hcallee)
  simpa [BitVec.add_zero] using hStep

@[fn_spec "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6assignEPKcm"]
theorem libcxx_string_assign_ptr_len_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hsym : pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6assignEPKcm" =
      pl.atomAddr string_std_1_basic_string_assign_s12Atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded string_std_1_basic_string_assign_s12Atom pl)
    (hven : pl.veneerAt string_std_1_basic_string_assign_s12Atom.id 0 = none)
    (hdef : pl.undefWeak
      "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKcm" =
      false)
    (hcallee : AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE17__assign_externalEPKcm")
      ctx spec) :
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6assignEPKcm")
      ctx spec :=
  hsym ▸ libcxx_string_assign_ptr_len_atom_ok hcode hven hdef hcallee

/-- Parametric AAPCS64 contract for `std::__1::basic_string<char>::append(size_t count, char c)`. -/
@[expose] def libcxxStringAppendFillSpec (heapPre heapPost : SepProp)
    (block : BitVec 64 → Nat → SepProp) (bs : List (BitVec 8))
    (countGuard : Nat → Prop := fun _ => True) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜countGuard rb.x1.toNat⌝ ∗ LibcxxStringAt block rb.x0 bs ∗ heapPre
  post := fun rb _ =>
    LibcxxStringAt block rb.x0 (bs ++ List.replicate rb.x1.toNat (rb.x2.truncate 8)) ∗ heapPost

#derive_abi_frames libcxxStringAppendFillSpec

/-- Zero-stack, zero-callee AAPCS64 contract for shrinking `basic_string<char>::resize(n, c)`
    when `n ≤ bs.length` (`stackNeed := 0`). -/
@[expose] def libcxxStringResizeShrinkSpec (block : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x1.toNat ≤ bs.length⌝ ∗ LibcxxStringAt block rb.x0 bs
  post := fun rb _ =>
    LibcxxStringAt block rb.x0 (bs.take rb.x1.toNat)

#derive_abi_frames libcxxStringResizeShrinkSpec

/-- Unified AAPCS64 contract for `std::__1::basic_string<char>::resize(size_t n, char c)`:
    shrinks in place when `n ≤ bs.length` and delegates to `append(n - bs.length, c)` when
    `bs.length < n`. -/
@[expose] def libcxxStringResizeSpec (heapPre heapPost : SepProp)
    (block : BitVec 64 → Nat → SepProp) (bs : List (BitVec 8))
    (countGuard : Nat → Prop := fun _ => True) (appendStack : Nat := 0) : AbiSpec where
  stackNeed := appendStack
  pre := fun rb =>
    ⌜bs.length < rb.x1.toNat → countGuard (rb.x1.toNat - bs.length)⌝ ∗
    LibcxxStringAt block rb.x0 bs ∗ heapPre
  post := fun rb _ =>
    LibcxxStringAt block rb.x0
      (if rb.x1.toNat ≤ bs.length then bs.take rb.x1.toNat
       else bs ++ List.replicate (rb.x1.toNat - bs.length) (rb.x2.truncate 8)) ∗
    heapPost

#derive_abi_frames libcxxStringResizeSpec

/-- `std_1_basic_string_resizeAtom` (`resize(n, c)`, 18 insns) satisfies
    `libcxxStringResizeSpec` (both in-place shrink and `append`-delegating grow),
    proved end-to-end via ProofLib V4. -/
theorem libcxx_string_resize_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heapPre heapPost : SepProp) (block : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8)) (countGuard : Nat → Prop) (appendStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_resizeAtom pl)
    (hven : pl.veneerAt std_1_basic_string_resizeAtom.id 0x20 = none)
    (hdef : pl.undefWeak
      "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6appendEmc" = false)
    (happend : AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6appendEmc")
      ctx (libcxxStringAppendFillSpec heapPre heapPost block bs countGuard appendStack))
    (hheap : heapPre ⊢ heapPost := by exact Entails.refl _) :
    AbiCallOk onExit (pl.atomAddr std_1_basic_string_resizeAtom.id) ctx
      (libcxxStringResizeSpec heapPre heapPost block bs countGuard appendStack) := by
  let envCtx : ProofLib.Arm64.V4.Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun sym ccId spec =>
        sym = 0 ∧ ccId = 1 ∧ spec = v4AppendFillSpec heapPre heapPost block bs countGuard
      callsInd := fun _ _ _ => False }
  have hLower := (Generated.StringResizeDecomp.stringResize_lowerSoundWith onExit pl ctx envCtx
    appendStack (fun _ => appendStack)
    hcode (atomVeneersLoaded_of_single_none hven)
    (fun _ _ => Nat.le_refl _)
    (by
      intro desc calleeCc sig spec hMem hCc hSig hCall
      simp only [Generated.StringResizeDecomp.stringResize_hints, List.mem_singleton] at hMem
      subst hMem
      cases hCc
      change ProofLib.Arm64.V4.callConvToCallSig? lcxxCc3_0 appendStack .sysv = some sig at hSig
      rw [callConvToCallSig?_lcxxCc3_0] at hSig
      cases hSig
      rcases hCall with ⟨_, _, rfl⟩
      exact ⟨hdef, (by
        simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using
          fnSpecAt_of_abiCallOk_bupd_core (callConvToCallSig?_lcxxCc3_0 appendStack) rfl (Nat.le_refl _)
            (fun _ => Entails.refl _)
            (fun _ _ => pure_sepConj_intro_left rfl (Entails.refl _))
            happend)⟩)).forget
  rw [AbiCallOk.def_iff]
  intro rb0 stackCap hsp hcap
  dsimp only [libcxxStringResizeSpec]
  refine Reaches.mono_pre (P' := ⌜bs.length < rb0.x1.toNat → countGuard (rb0.x1.toNat - bs.length)⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp stackCap ∗ LibcxxStringAt block rb0.x0 bs ∗ heapPre))
    (by sep_perm) (Reaches.pure_left fun hguard => ?_)
  dsimp only [LibcxxStringAt]
  refine Reaches.mono_pre (P' := (LibcxxStringSsoAt rb0.x0 bs ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp stackCap ∗ heapPre)) ∨ₛ
      ((∃ₛ cap dataPtr, LibcxxStringLongAt block rb0.x0 bs cap dataPtr) ∗
        (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp stackCap ∗ heapPre)))
    (by rw [← sepOr_sepConj_left]; sep_perm) (Reaches.or_left ?_ ?_)
  · dsimp only [LibcxxStringSsoAt]
    refine Reaches.mono_pre (P' := ⌜bs.length ≤ 22⌝ ∗
        (ptsToU8 rb0.x0 .full (BitVec.ofNat 8 (bs.length * 2)) ∗
         ptsTo (rb0.x0 + 1#64) .full bs ∗
         ptsToU8 (rb0.x0 + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
         ptsToUninit (rb0.x0 + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length) ∗
         ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp stackCap ∗ heapPre))
      (by sep_perm) (Reaches.pure_left fun hlen => ?_)
    refine Reaches.mono_pre (by sep_perm)
      (Reaches.materialize_uninit (rb0.x0 + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length) ?_)
    intro slack hslack
    have hReach := reaches_of_v4_noTpidr_frame
      (P := CoreStringSsoMatAt rb0.x0 bs slack ∗ heapPre) (F := emp) hsp
      (by simpa [Generated.StringResizeDecomp.stringResize_hints, libcxxStringResizeSpec] using hcap) hLower
      (fun ab => stringResize_sso_wp heapPre heapPost block rb0.x0 rb0.x1 rb0.x2 bs slack countGuard
        hlen hslack hguard ⟨rfl, rfl, rfl⟩ hheap)
    refine Reaches.conseq (by dsimp only [CoreStringSsoMatAt]; sep_perm) (fun pc' => ?_) hReach
    refine sepConj_mono_right _ (sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb'))
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    have hRet : ProofLib.Arm64.V4.readCallConvRets Generated.StringResizeDecomp.stringResize_cc rb' = [] := rfl
    rw [hRet, sepConj_emp]
    exact sepConj_elim_right _ _
  · refine Reaches.mono_pre (by rw [sepExists_sepConj_left]; exact Entails.refl _)
      (Reaches.exists_left fun cap => ?_)
    refine Reaches.mono_pre (by rw [sepExists_sepConj_left]; exact Entails.refl _)
      (Reaches.exists_left fun dataPtr => ?_)
    have hReach := reaches_of_v4_noTpidr_frame
      (P := LibcxxStringLongAt block rb0.x0 bs cap dataPtr ∗ heapPre) (F := emp) hsp
      (by simpa [Generated.StringResizeDecomp.stringResize_hints, libcxxStringResizeSpec] using hcap) hLower
      (fun ab => stringResize_long_wp heapPre heapPost block rb0.x0 rb0.x1 rb0.x2 bs cap dataPtr
        countGuard hguard ⟨rfl, rfl, rfl⟩ hheap)
    refine Reaches.conseq (by sep_perm) (fun pc' => ?_) hReach
    refine sepConj_mono_right _ (sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb'))
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    have hRet : ProofLib.Arm64.V4.readCallConvRets Generated.StringResizeDecomp.stringResize_cc rb' = [] := rfl
    rw [hRet, sepConj_emp]
    exact sepConj_elim_right _ _

@[fn_spec "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6resizeEmc"]
theorem libcxx_string_resize_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heapPre heapPost : SepProp) (block : BitVec 64 → Nat → SepProp)
    (bs : List (BitVec 8)) (countGuard : Nat → Prop) (appendStack : Nat)
    (hsym : pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6resizeEmc" =
      pl.atomAddr std_1_basic_string_resizeAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_resizeAtom pl)
    (hven : pl.veneerAt std_1_basic_string_resizeAtom.id 0x20 = none)
    (hdef : pl.undefWeak
      "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6appendEmc" = false)
    (happend : AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6appendEmc")
      ctx (libcxxStringAppendFillSpec heapPre heapPost block bs countGuard appendStack))
    (hheap : heapPre ⊢ heapPost := by exact Entails.refl _) :
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6resizeEmc")
      ctx (libcxxStringResizeSpec heapPre heapPost block bs countGuard appendStack) :=
  hsym ▸ libcxx_string_resize_atom_ok
    heapPre heapPost block bs countGuard appendStack hcode hven hdef happend hheap

/-- Zero-stack, zero-callee specialization of `resize(n, c)` for shrinking (`n ≤ bs.length`),
    proved end-to-end via ProofLib V4. -/
theorem libcxx_string_resize_shrink_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (bs : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_resizeAtom pl) :
    AbiCallOk onExit (pl.atomAddr std_1_basic_string_resizeAtom.id) ctx
      (libcxxStringResizeShrinkSpec block bs) := by
  have hLower := stringResize_lower_noCall (onExit := onExit) pl ctx emptyV4EnvCtx
    (fun _ _ _ h => h) hcode
  rw [AbiCallOk.def_iff]
  intro rb0 stackCap hsp hcap
  dsimp only [libcxxStringResizeShrinkSpec]
  refine Reaches.mono_pre (P' := ⌜rb0.x1.toNat ≤ bs.length⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp stackCap ∗ LibcxxStringAt block rb0.x0 bs))
    (by sep_perm) (Reaches.pure_left fun hle => ?_)
  dsimp only [LibcxxStringAt]
  refine Reaches.mono_pre (P' := (LibcxxStringSsoAt rb0.x0 bs ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp stackCap)) ∨ₛ
      ((∃ₛ cap dataPtr, LibcxxStringLongAt block rb0.x0 bs cap dataPtr) ∗
        (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp stackCap)))
    (by rw [← sepOr_sepConj_left]; sep_perm) (Reaches.or_left ?_ ?_)
  · dsimp only [LibcxxStringSsoAt]
    refine Reaches.mono_pre (P' := ⌜bs.length ≤ 22⌝ ∗
        (ptsToU8 rb0.x0 .full (BitVec.ofNat 8 (bs.length * 2)) ∗
         ptsTo (rb0.x0 + 1#64) .full bs ∗
         ptsToU8 (rb0.x0 + BitVec.ofNat 64 (bs.length + 1)) .full 0#8 ∗
         ptsToUninit (rb0.x0 + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length) ∗
         ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp stackCap))
      (by sep_perm) (Reaches.pure_left fun hlen => ?_)
    refine Reaches.mono_pre (by sep_perm)
      (Reaches.materialize_uninit (rb0.x0 + BitVec.ofNat 64 (bs.length + 2)) (22 - bs.length) ?_)
    intro slack hslack
    have hReach := reaches_of_v4_noTpidr_frame
      (P := CoreStringSsoMatAt rb0.x0 bs slack) (F := emp) hsp hcap hLower
      (fun ab => stringResize_sso_shrink_wp rb0.x0 rb0.x1 rb0.x2 bs slack hle hlen hslack)
    refine Reaches.conseq (by dsimp only [CoreStringSsoMatAt]; sep_perm) (fun pc' => ?_) hReach
    refine sepConj_mono_right _ (sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb'))
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    have hRet : ProofLib.Arm64.V4.readCallConvRets Generated.StringResizeDecomp.stringResize_cc rb' = [] := rfl
    rw [hRet, sepConj_emp]
    exact Entails.trans (sepConj_elim_right _ _)
      (libcxxStringAt_of_sso block rb0.x0 (bs.take rb0.x1.toNat))
  · refine Reaches.mono_pre (by rw [sepExists_sepConj_left]; exact Entails.refl _)
      (Reaches.exists_left fun cap => ?_)
    refine Reaches.mono_pre (by rw [sepExists_sepConj_left]; exact Entails.refl _)
      (Reaches.exists_left fun dataPtr => ?_)
    dsimp only [LibcxxStringLongAt]
    refine Reaches.mono_pre (P' := ⌜cap % 2 = 0 ∧ 24 ≤ cap ∧ bs.length < cap ∧
        dataPtr ≠ 0#64 ∧ dataPtr.toNat + cap ≤ USER_VA_LIMIT⌝ ∗ _)
      (by sep_perm)
      (Reaches.pure_left fun ⟨heven, hcap24, hlen, hne, hva⟩ => ?_)
    have hReach := reaches_of_v4_noTpidr_frame
      (P := LibcxxStringLongMemAt rb0.x0 bs cap dataPtr) (F := block dataPtr cap)
      hsp hcap hLower
      (fun ab => stringResize_long_shrink_wp rb0.x0 rb0.x1 rb0.x2 bs cap dataPtr hle hlen hva)
    refine Reaches.conseq (by dsimp only [LibcxxStringLongMemAt]; sep_perm) (fun pc' => ?_) hReach
    refine sepConj_mono_right _ (sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb'))
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    have hRet : ProofLib.Arm64.V4.readCallConvRets Generated.StringResizeDecomp.stringResize_cc rb' = [] := rfl
    rw [hRet, sepConj_assoc]
    refine Entails.trans (sepConj_elim_right _ _) ?_
    refine Entails.trans ?_
      (libcxxStringAt_of_long block rb0.x0 (bs.take rb0.x1.toNat) cap dataPtr)
    dsimp only [LibcxxStringLongAt, LibcxxStringLongMemAt]
    have htake : (bs.take rb0.x1.toNat).length = rb0.x1.toNat := by simp [hle]
    sep_frame
    exact ⟨heven, hcap24, by omega, hne, hva⟩

theorem libcxx_string_resize_shrink_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (bs : List (BitVec 8))
    (hsym : pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6resizeEmc" =
      pl.atomAddr std_1_basic_string_resizeAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded std_1_basic_string_resizeAtom pl) :
    AbiCallOk onExit
      (pl.symAddr "_ZNSt3__112basic_stringIcNS_11char_traitsIcEENS_9allocatorIcEEE6resizeEmc")
      ctx (libcxxStringResizeShrinkSpec block bs) :=
  hsym ▸ libcxx_string_resize_shrink_atom_ok block bs hcode

end VerifiedLibraries.Libcxx

end
