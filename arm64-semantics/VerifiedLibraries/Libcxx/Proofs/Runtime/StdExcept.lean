/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Logic
public import ProofLib.ABI.V2
public import ProofLib.Core.ObjUnit
public import VerifiedLibraries.Libcxx.Generated.LibcxxAtoms
public import VerifiedLibraries.Libcxx.Proofs.Containers.StdExceptAt

import ProofLib.ABI.DeriveFnSpecs
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics
import VerifiedLibraries.Libcxx.Proofs.ShallowHelpers
import VerifiedLibraries.Libcxx.Proofs.V4.RbTreeAtoms
import VerifiedLibraries.Libcxx.Generated.RuntimeErrorWhatDecomp
import VerifiedLibraries.Libcxx.Generated.LogicErrorWhatDecomp
import VerifiedLibraries.Libcxx.Generated.ExceptionDtorDecomp
import VerifiedLibraries.Libcxx.Generated.RuntimeErrorCopyCtorDecomp

/-!
# LLVM `libc++` `<stdexcept>` & `<exception>` Runtime Proofs (`VerifiedLibraries.Libcxx.Proofs.Runtime.StdExcept`)

Placement-generic ProofLib V4 `Shallow` machine-code proofs (`AbiCallOk`, `FnSpecAt`, and
`@[fn_spec]` symbol theorems) for 4 `stdexcept.cpp` / `exception.cpp` runtime atoms in
`VerifiedLibraries.Libcxx.Generated.LibcxxAtoms`:

1. **`std::runtime_error::what() const`** (`std_runtime_error_whatAtom` /
   `_ZNKSt13runtime_error4whatEv`, `8` B, `2` insns, `0` relocs, `stackNeed = 0`), plus canonical
   zero-reloc byte-matcher `isRuntimeErrorWhatAtom` and `libcxx_runtime_error_what_codeAtom_ok`.
2. **`std::logic_error::what() const`** (`std_logic_error_whatAtom` /
   `_ZNKSt11logic_error4whatEv`, `8` B, `2` insns, `0` relocs, `stackNeed = 0`).
3. **`std::exception::~exception()`** (`std_bad_typeid_bad_typeidAtom` /
   `_ZNSt9exceptionD2Ev` & `_ZNSt9exceptionD1Ev`, `4` B, `1` insn, `0` relocs, `stackNeed = 0`),
   plus canonical zero-reloc byte-matcher `isExceptionDtorAtom` and
   `libcxx_exception_dtor_codeAtom_ok`.
4. **`std::runtime_error::runtime_error(const std::runtime_error&)`**
   (`stdexcept_std_runtime_error_runtime_error_s7Atom` / `_ZNSt13runtime_errorC2ERKS_` &
   `_ZNSt13runtime_errorC1ERKS_`, `32` B, `8` insns, `_ZTVSt13runtime_error + 16` reloc,
   `stackNeed = 0`), with both minimal 3-slice core contract (`runtimeErrorCopyCtorCoreSpec`) and
   full `LibcppRefstringAt` / `RuntimeErrorAt` contract (`runtimeErrorCopyCtorSpec`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Tactics
open ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.Libcxx.Generated.RuntimeErrorWhatDecomp
open VerifiedLibraries.Libcxx.Generated.LogicErrorWhatDecomp
open VerifiedLibraries.Libcxx.Generated.ExceptionDtorDecomp
open VerifiedLibraries.Libcxx.Generated.RuntimeErrorCopyCtorDecomp

/-! ## Internal Helpers -/

private def stdexceptEnvCtx (symFn : SymId → BitVec 64) : Arm64EnvCtx where
  symAddr := symFn
  calls := fun _ _ _ => False
  callsInd := fun _ _ _ => False

private theorem arm64V4Arch_symAddr_eq (e : Arm64EnvCtx) (s : SymId) :
    arm64V4Arch.symAddr e s = e.symAddr s := rfl

private theorem atomVeneersLoaded_of_noCall {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp}
    (h : ∀ r ∈ atom.relocs, r.kind ≠ .call26 ∧ r.kind ≠ .jump26) :
    ctx ⊢ AtomVeneersLoaded atom pl :=
  Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_relocs fun r hr hk => by
    have ⟨h1, h2⟩ := h r hr
    rcases hk with hk | hk
    · exact absurd hk h1
    · exact absurd hk h2)

private theorem readCallConvArgs_runtimeErrorWhat_cc (rb : MachineRegs) :
    readCallConvArgs runtimeErrorWhat_cc rb = [.int .w64 rb.x0] := rfl

private theorem readCallConvRets_runtimeErrorWhat_cc (rb' : MachineRegs) :
    readCallConvRets runtimeErrorWhat_cc rb' = [.int .w64 rb'.x0] := rfl

private theorem readCallConvArgs_logicErrorWhat_cc (rb : MachineRegs) :
    readCallConvArgs logicErrorWhat_cc rb = [.int .w64 rb.x0] := rfl

private theorem readCallConvRets_logicErrorWhat_cc (rb' : MachineRegs) :
    readCallConvRets logicErrorWhat_cc rb' = [.int .w64 rb'.x0] := rfl

private theorem readCallConvArgs_runtimeErrorCopyCtor_cc (rb : MachineRegs) :
    readCallConvArgs runtimeErrorCopyCtor_cc rb = [.int .w64 rb.x0, .int .w64 rb.x1] := rfl

private theorem readCallConvRets_runtimeErrorCopyCtor_cc (rb' : MachineRegs) :
    readCallConvRets runtimeErrorCopyCtor_cc rb' = [] := rfl

private theorem fn1_readArg0 (rb : MachineRegs) :
    CallSpec.a64 ((CallSig.c 1 1 0 .sysv).readArgs rb) 0 = rb.x0 := rfl

private theorem fn1_readRet0 (rb' : MachineRegs) :
    CallSpec.a64 ((CallSig.c 1 1 0 .sysv).readRets rb') 0 = rb'.x0 := rfl

private theorem fn2_readArg0 (rb : MachineRegs) :
    CallSpec.a64 ((CallSig.c 2 0 0 .sysv).readArgs rb) 0 = rb.x0 := rfl

private theorem fn2_readArg1 (rb : MachineRegs) :
    CallSpec.a64 ((CallSig.c 2 0 0 .sysv).readArgs rb) 1 = rb.x1 := rfl

public section

/-! ## 1. `std::runtime_error::what() const` (`_ZNKSt13runtime_error4whatEv`) -/

/-- V2 `CallSpec` for `std::runtime_error::what() const` (`_ZNKSt13runtime_error4whatEv`,
    `stackNeed = 0`): loads and returns the `__libcpp_refstring` pointer at `[this + 8]`. -/
@[expose] def runtimeErrorWhatSpec (dq : Dfrac) (msgPtr : BitVec 64) : CallSpec :=
  .fn1 (stackNeed := 0)
    (pre := fun objPtr => ptsToU64 (objPtr + 8#64) dq msgPtr)
    (post := fun objPtr ret0 => ⌜ret0 = msgPtr⌝ ∗ ptsToU64 (objPtr + 8#64) dq msgPtr)

/-- Decidable (`by decide`) byte, relocation, and alignment matcher for any carved `CodeAtom`
    realizing `ldr x0, [x0, #8]; ret` (`std::runtime_error::what()` / `std::logic_error::what()`). -/
@[expose] def isRuntimeErrorWhatAtom (atom : CodeAtom) : Bool :=
  atom.bytes == std_runtime_error_whatAtom.bytes &&
  atom.relocs.isEmpty &&
  (Nat.max atom.align 4 % 4 == 0)

/-- Placement-generic ProofLib V4 `AbiCallOk` contract for `std_runtime_error_whatAtom`. -/
theorem std_runtime_error_what_abi_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (dq : Dfrac) (msgPtr : BitVec 64)
    (hcode : ctx ⊢ CodeAtomLoaded std_runtime_error_whatAtom pl) :
    AbiCallOk onExit (pl.atomAddr std_runtime_error_whatAtom.id) ctx
      (runtimeErrorWhatSpec dq msgPtr).toAbiSpec := by
  let envCtx : Arm64EnvCtx := stdexceptEnvCtx (fun _ => 0#64)
  have hLower := runtimeErrorWhat_lowerSound onExit pl ctx envCtx hcode
    (atomVeneersLoaded_of_noCall (by decide))
  let v4Spec : V4CallSpec SepProp := {
    cc := 0
    pre := fun args =>
      ∃ₛ objPtr : BitVec 64, ⌜args = [.int .w64 objPtr]⌝ ∗
        ptsToU64 (objPtr + 8#64) dq msgPtr
    post := fun args rets =>
      ∃ₛ objPtr : BitVec 64, ⌜args = [.int .w64 objPtr] ∧ rets = [.int .w64 msgPtr]⌝ ∗
        ptsToU64 (objPtr + 8#64) dq msgPtr
  }
  refine abiCallOk_of_v4_noTpidr (cc := runtimeErrorWhat_cc) (stackNeed := 0)
    (v4Spec := v4Spec) (Nat.le_refl 0) ?_ ?_ hLower ?_
  · intro rb
    dsimp only [runtimeErrorWhatSpec, CallSpec.toAbiSpec, CallSpec.fn1, v4Spec]
    rw [readCallConvArgs_runtimeErrorWhat_cc, fn1_readArg0]
    refine Entails.trans ?_ (sepExists_intro _ rb.x0)
    exact pure_sepConj_intro_left rfl (Entails.refl _)
  · intro rb rb'
    dsimp only [runtimeErrorWhatSpec, CallSpec.toAbiSpec, CallSpec.fn1, v4Spec]
    rw [readCallConvArgs_runtimeErrorWhat_cc, readCallConvRets_runtimeErrorWhat_cc,
      fn1_readArg0, fn1_readRet0]
    refine sepExists_elim fun objPtr => pure_sepConj_elim_left fun ⟨hArg, hRet⟩ => ?_
    injection hArg with h0 _; cases h0
    injection hRet with hr _; cases hr
    exact pure_sepConj_intro_left rfl (Entails.refl _)
  · intro args ab
    rw [show runtimeErrorWhat_l2.allocas = [] from rfl, allocaRes_nil, sepConj_emp]
    dsimp only [v4Spec]
    refine sepExists_elim fun objPtr => pure_sepConj_elim_left fun hArgs => ?_
    subst hArgs
    wp_erased_steps
    conv => rhs; arg 8; whnf
    wp_erased_term
    refine Entails.trans ?_ (bupd_intro _)
    rw [emp_sepConj]
    refine Entails.trans ?_ (sepExists_intro _ objPtr)
    exact pure_sepConj_intro_left ⟨rfl, trivial⟩ (Entails.refl _)

/-- Placement-generic ProofLib V2/V4 `FnSpecAt` contract for `std_runtime_error_whatAtom`. -/
theorem std_runtime_error_what_fnSpecAt {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (dq : Dfrac) (msgPtr : BitVec 64)
    (hcode : ctx ⊢ CodeAtomLoaded std_runtime_error_whatAtom pl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr std_runtime_error_whatAtom.id)
      (runtimeErrorWhatSpec dq msgPtr) :=
  fnSpecAt_of_abiCallOk (std_runtime_error_what_abi_ok dq msgPtr hcode)

/-- Symbol-addressed `@[fn_spec]` theorem for `std::runtime_error::what() const`. -/
@[fn_spec "_ZNKSt13runtime_error4whatEv"]
theorem std_runtime_error_what_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (dq : Dfrac) (msgPtr : BitVec 64)
    (hsym : pl.symAddr "_ZNKSt13runtime_error4whatEv" = pl.atomAddr std_runtime_error_whatAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded std_runtime_error_whatAtom pl) :
    AbiCallOk onExit (pl.symAddr "_ZNKSt13runtime_error4whatEv") ctx
      (runtimeErrorWhatSpec dq msgPtr).toAbiSpec :=
  hsym ▸ std_runtime_error_what_abi_ok dq msgPtr hcode

/-- Byte-matched `AbiCallOk` contract for any carved zero-relocation `CodeAtom` matching
    `isRuntimeErrorWhatAtom` (`ldr x0, [x0, #8]; ret`). -/
theorem libcxx_runtime_error_what_codeAtom_ok {onExit : ProcessOutcome → Prop}
    {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (dq : Dfrac) (msgPtr : BitVec 64)
    (hMatch : isRuntimeErrorWhatAtom atom = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (runtimeErrorWhatSpec dq msgPtr).toAbiSpec := by
  unfold isRuntimeErrorWhatAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hMatch
  obtain ⟨⟨hBytes, hRel⟩, hAlign⟩ := hMatch
  let pl' := remapAtomPl pl atom.id std_runtime_error_whatAtom.id
  have hcode' : ctx ⊢ CodeAtomLoaded std_runtime_error_whatAtom pl' :=
    Entails.trans hcode (codeAtomLoaded_of_zeroReloc_match atom std_runtime_error_whatAtom pl
      hBytes hRel rfl rfl hAlign)
  have hOk := std_runtime_error_what_abi_ok (onExit := onExit) (pl := pl') dq msgPtr hcode'
  rwa [remapAtomPl_atomAddr_self] at hOk

/-- Byte-matched `FnSpecAt` contract for any carved zero-relocation `CodeAtom` matching
    `isRuntimeErrorWhatAtom`. -/
theorem libcxx_runtime_error_what_codeAtom_fnSpecAt {onExit : ProcessOutcome → Prop}
    {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (dq : Dfrac) (msgPtr : BitVec 64)
    (hMatch : isRuntimeErrorWhatAtom atom = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id) (runtimeErrorWhatSpec dq msgPtr) :=
  fnSpecAt_of_abiCallOk (libcxx_runtime_error_what_codeAtom_ok dq msgPtr hMatch hcode)

/-! ## 2. `std::logic_error::what() const` (`_ZNKSt11logic_error4whatEv`) -/

/-- V2 `CallSpec` for `std::logic_error::what() const` (`_ZNKSt11logic_error4whatEv`,
    `stackNeed = 0`): loads and returns the `__libcpp_refstring` pointer at `[this + 8]`. -/
@[expose] def logicErrorWhatSpec (dq : Dfrac) (msgPtr : BitVec 64) : CallSpec :=
  .fn1 (stackNeed := 0)
    (pre := fun objPtr => ptsToU64 (objPtr + 8#64) dq msgPtr)
    (post := fun objPtr ret0 => ⌜ret0 = msgPtr⌝ ∗ ptsToU64 (objPtr + 8#64) dq msgPtr)

/-- Placement-generic ProofLib V4 `AbiCallOk` contract for `std_logic_error_whatAtom`. -/
theorem std_logic_error_what_abi_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (dq : Dfrac) (msgPtr : BitVec 64)
    (hcode : ctx ⊢ CodeAtomLoaded std_logic_error_whatAtom pl) :
    AbiCallOk onExit (pl.atomAddr std_logic_error_whatAtom.id) ctx
      (logicErrorWhatSpec dq msgPtr).toAbiSpec := by
  let envCtx : Arm64EnvCtx := stdexceptEnvCtx (fun _ => 0#64)
  have hLower := logicErrorWhat_lowerSound onExit pl ctx envCtx hcode
    (atomVeneersLoaded_of_noCall (by decide))
  let v4Spec : V4CallSpec SepProp := {
    cc := 0
    pre := fun args =>
      ∃ₛ objPtr : BitVec 64, ⌜args = [.int .w64 objPtr]⌝ ∗
        ptsToU64 (objPtr + 8#64) dq msgPtr
    post := fun args rets =>
      ∃ₛ objPtr : BitVec 64, ⌜args = [.int .w64 objPtr] ∧ rets = [.int .w64 msgPtr]⌝ ∗
        ptsToU64 (objPtr + 8#64) dq msgPtr
  }
  refine abiCallOk_of_v4_noTpidr (cc := logicErrorWhat_cc) (stackNeed := 0)
    (v4Spec := v4Spec) (Nat.le_refl 0) ?_ ?_ hLower ?_
  · intro rb
    dsimp only [logicErrorWhatSpec, CallSpec.toAbiSpec, CallSpec.fn1, v4Spec]
    rw [readCallConvArgs_logicErrorWhat_cc, fn1_readArg0]
    refine Entails.trans ?_ (sepExists_intro _ rb.x0)
    exact pure_sepConj_intro_left rfl (Entails.refl _)
  · intro rb rb'
    dsimp only [logicErrorWhatSpec, CallSpec.toAbiSpec, CallSpec.fn1, v4Spec]
    rw [readCallConvArgs_logicErrorWhat_cc, readCallConvRets_logicErrorWhat_cc,
      fn1_readArg0, fn1_readRet0]
    refine sepExists_elim fun objPtr => pure_sepConj_elim_left fun ⟨hArg, hRet⟩ => ?_
    injection hArg with h0 _; cases h0
    injection hRet with hr _; cases hr
    exact pure_sepConj_intro_left rfl (Entails.refl _)
  · intro args ab
    rw [show logicErrorWhat_l2.allocas = [] from rfl, allocaRes_nil, sepConj_emp]
    dsimp only [v4Spec]
    refine sepExists_elim fun objPtr => pure_sepConj_elim_left fun hArgs => ?_
    subst hArgs
    wp_erased_steps
    conv => rhs; arg 8; whnf
    wp_erased_term
    refine Entails.trans ?_ (bupd_intro _)
    rw [emp_sepConj]
    refine Entails.trans ?_ (sepExists_intro _ objPtr)
    exact pure_sepConj_intro_left ⟨rfl, trivial⟩ (Entails.refl _)

/-- Placement-generic ProofLib V2/V4 `FnSpecAt` contract for `std_logic_error_whatAtom`. -/
theorem std_logic_error_what_fnSpecAt {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (dq : Dfrac) (msgPtr : BitVec 64)
    (hcode : ctx ⊢ CodeAtomLoaded std_logic_error_whatAtom pl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr std_logic_error_whatAtom.id)
      (logicErrorWhatSpec dq msgPtr) :=
  fnSpecAt_of_abiCallOk (std_logic_error_what_abi_ok dq msgPtr hcode)

/-- Symbol-addressed `@[fn_spec]` theorem for `std::logic_error::what() const`. -/
@[fn_spec "_ZNKSt11logic_error4whatEv"]
theorem std_logic_error_what_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (dq : Dfrac) (msgPtr : BitVec 64)
    (hsym : pl.symAddr "_ZNKSt11logic_error4whatEv" = pl.atomAddr std_logic_error_whatAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded std_logic_error_whatAtom pl) :
    AbiCallOk onExit (pl.symAddr "_ZNKSt11logic_error4whatEv") ctx
      (logicErrorWhatSpec dq msgPtr).toAbiSpec :=
  hsym ▸ std_logic_error_what_abi_ok dq msgPtr hcode

/-! ## 3. `std::exception::~exception()` (`_ZNSt9exceptionD2Ev` / `_ZNSt9exceptionD1Ev`) -/

/-- V2 `CallSpec` for `std::exception::~exception()` (`_ZNSt9exceptionD2Ev` / `D1`,
    `stackNeed = 0`): 1-instruction `ret` no-op. -/
@[expose] def exceptionDtorSpec : CallSpec :=
  .fn1_void (stackNeed := 0) (pre := fun _ => emp) (post := fun _ => emp)

/-- Decidable (`by decide`) byte, relocation, and alignment matcher for any carved `CodeAtom`
    realizing `ret` (`std::exception::~exception()`). -/
@[expose] def isExceptionDtorAtom (atom : CodeAtom) : Bool :=
  atom.bytes == std_bad_typeid_bad_typeidAtom.bytes &&
  atom.relocs.isEmpty &&
  (Nat.max atom.align 4 % 4 == 0)

/-- Placement-generic ProofLib V4 `AbiCallOk` contract for `std_bad_typeid_bad_typeidAtom`
    (`std::exception::~exception()` D2/D1 and identically folded standard exception destructors). -/
theorem std_exception_dtor_abi_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded std_bad_typeid_bad_typeidAtom pl) :
    AbiCallOk onExit (pl.atomAddr std_bad_typeid_bad_typeidAtom.id) ctx
      exceptionDtorSpec.toAbiSpec := by
  let envCtx : Arm64EnvCtx := stdexceptEnvCtx (fun _ => 0#64)
  have hLower := exceptionDtor_lowerSound onExit pl ctx envCtx hcode
    (atomVeneersLoaded_of_noCall (by decide))
  let v4Spec : V4CallSpec SepProp := {
    cc := 0
    pre := fun _ => emp
    post := fun _ _ => emp
  }
  refine abiCallOk_of_v4_noTpidr (cc := exceptionDtor_cc) (stackNeed := 0)
    (v4Spec := v4Spec) (Nat.le_refl 0)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hLower ?_
  intro args ab
  rw [show exceptionDtor_l2.allocas = [] from rfl, allocaRes_nil]
  wp_erased_steps
  dsimp only [v4Spec]
  exact Entails.trans (by sep_perm) (bupd_intro _)

/-- Placement-generic ProofLib V2/V4 `FnSpecAt` contract for `std_bad_typeid_bad_typeidAtom`. -/
theorem std_exception_dtor_fnSpecAt {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded std_bad_typeid_bad_typeidAtom pl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr std_bad_typeid_bad_typeidAtom.id) exceptionDtorSpec :=
  fnSpecAt_of_abiCallOk (std_exception_dtor_abi_ok hcode)

/-- Symbol-addressed `@[fn_spec]` theorem for `std::exception::~exception()` (D2 base destructor). -/
@[fn_spec "_ZNSt9exceptionD2Ev"]
theorem std_exception_dtor_d2_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hsym : pl.symAddr "_ZNSt9exceptionD2Ev" = pl.atomAddr std_bad_typeid_bad_typeidAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded std_bad_typeid_bad_typeidAtom pl) :
    AbiCallOk onExit (pl.symAddr "_ZNSt9exceptionD2Ev") ctx exceptionDtorSpec.toAbiSpec :=
  hsym ▸ std_exception_dtor_abi_ok hcode

/-- Symbol-addressed `@[fn_spec]` theorem for `std::exception::~exception()` (D1 complete destructor). -/
@[fn_spec "_ZNSt9exceptionD1Ev"]
theorem std_exception_dtor_d1_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hsym : pl.symAddr "_ZNSt9exceptionD1Ev" = pl.atomAddr std_bad_typeid_bad_typeidAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded std_bad_typeid_bad_typeidAtom pl) :
    AbiCallOk onExit (pl.symAddr "_ZNSt9exceptionD1Ev") ctx exceptionDtorSpec.toAbiSpec :=
  hsym ▸ std_exception_dtor_abi_ok hcode

/-- Byte-matched `AbiCallOk` contract for any carved zero-relocation `CodeAtom` matching
    `isExceptionDtorAtom` (`ret`). -/
theorem libcxx_exception_dtor_codeAtom_ok {onExit : ProcessOutcome → Prop}
    {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hMatch : isExceptionDtorAtom atom = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx exceptionDtorSpec.toAbiSpec := by
  unfold isExceptionDtorAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hMatch
  obtain ⟨⟨hBytes, hRel⟩, hAlign⟩ := hMatch
  let pl' := remapAtomPl pl atom.id std_bad_typeid_bad_typeidAtom.id
  have hcode' : ctx ⊢ CodeAtomLoaded std_bad_typeid_bad_typeidAtom pl' :=
    Entails.trans hcode (codeAtomLoaded_of_zeroReloc_match atom std_bad_typeid_bad_typeidAtom pl
      hBytes hRel rfl rfl hAlign)
  have hOk := std_exception_dtor_abi_ok (onExit := onExit) (pl := pl') hcode'
  rwa [remapAtomPl_atomAddr_self] at hOk

/-- Byte-matched `FnSpecAt` contract for any carved zero-relocation `CodeAtom` matching
    `isExceptionDtorAtom`. -/
theorem libcxx_exception_dtor_codeAtom_fnSpecAt {onExit : ProcessOutcome → Prop}
    {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hMatch : isExceptionDtorAtom atom = true)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id) exceptionDtorSpec :=
  fnSpecAt_of_abiCallOk (libcxx_exception_dtor_codeAtom_ok hMatch hcode)

/-! ## 4. `std::runtime_error::runtime_error(const std::runtime_error&)` (`C2` / `C1`) -/

/-- Minimal 3-slice V2 `CallSpec` for `std::runtime_error(const std::runtime_error&)`
    (`stackNeed = 0`): writes `[dst + 0] := vtbl + 16`, `[dst + 8] := msgPtr`, and increments
    `[msgPtr - 8]` by `1#32`. -/
@[expose] def runtimeErrorCopyCtorCoreSpec (pl : LinkPlacement) (dqSrc : Dfrac)
    (msgPtr : BitVec 64) (rc : BitVec 32) : CallSpec :=
  .fn2_void (stackNeed := 0)
    (pre := fun dstPtr srcPtr =>
      ptsToUninit dstPtr 16 ∗
      ptsToU64 (srcPtr + 8#64) dqSrc msgPtr ∗
      ptsToU32 (msgPtr + 0xfffffffffffffff8#64) .full rc)
    (post := fun dstPtr srcPtr =>
      RuntimeErrorAt pl dstPtr msgPtr ∗
      ptsToU64 (srcPtr + 8#64) dqSrc msgPtr ∗
      ptsToU32 (msgPtr + 0xfffffffffffffff8#64) .full (rc + 1#32))

/-- V2 `CallSpec` for `std::runtime_error::runtime_error(const std::runtime_error&)`
    (`_ZNSt13runtime_errorC2ERKS_` / `C1`, `stackNeed = 0`) over `LibcppRefstringAt` and
    `RuntimeErrorAt`. Increments the `__libcpp_refstring` refcount `[msgPtr - 8]` by `1#32`. -/
@[expose] def runtimeErrorCopyCtorSpec (pl : LinkPlacement)
    (block : BitVec 64 → Nat → SepProp) (dqSrc : Dfrac)
    (msgPtr : BitVec 64) (rc : BitVec 32) (bs : List (BitVec 8)) : CallSpec :=
  .fn2_void (stackNeed := 0)
    (pre := fun dstPtr srcPtr =>
      ⌜dstPtr.toNat + 16 ≤ 2 ^ 64⌝ ∗
      ptsToUninit dstPtr 16 ∗
      ptsToU64 (srcPtr + 8#64) dqSrc msgPtr ∗
      LibcppRefstringAt block msgPtr rc bs)
    (post := fun dstPtr srcPtr =>
      RuntimeErrorAt pl dstPtr msgPtr ∗
      ptsToU64 (srcPtr + 8#64) dqSrc msgPtr ∗
      LibcppRefstringAt block msgPtr (rc + 1#32) bs)

/-- Minimal-footprint ProofLib V4 `Shallow` `AbiCallOk` contract for
    `stdexcept_std_runtime_error_runtime_error_s7Atom` (`std::runtime_error` copy constructor). -/
theorem std_runtime_error_copy_ctor_core_abi_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (dqSrc : Dfrac) (msgPtr : BitVec 64) (rc : BitVec 32)
    (hcode : ctx ⊢ CodeAtomLoaded stdexcept_std_runtime_error_runtime_error_s7Atom pl) :
    AbiCallOk onExit (pl.atomAddr stdexcept_std_runtime_error_runtime_error_s7Atom.id) ctx
      (runtimeErrorCopyCtorCoreSpec pl dqSrc msgPtr rc).toAbiSpec := by
  let vtblAddr := pl.symAddr "_ZTVSt13runtime_error" + 16#64
  let envCtx : Arm64EnvCtx := stdexceptEnvCtx (fun _ => vtblAddr)
  have hLower := runtimeErrorCopyCtor_lowerSound onExit pl ctx envCtx hcode
    (atomVeneersLoaded_of_noCall (by decide))
    (by
      intro d hd
      simp only [runtimeErrorCopyCtor_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      subst hd
      simp [envCtx, stdexceptEnvCtx, vtblAddr, LinkPlacement.resolveTarget,
        LinkPlacement.targetBase])
  let v4Spec : V4CallSpec SepProp := {
    cc := 0
    pre := fun args =>
      ∃ₛ dstPtr : BitVec 64, ∃ₛ srcPtr : BitVec 64,
        ⌜args = [.int .w64 dstPtr, .int .w64 srcPtr]⌝ ∗
        ptsToUninit dstPtr 16 ∗
        ptsToU64 (srcPtr + 8#64) dqSrc msgPtr ∗
        ptsToU32 (msgPtr + 0xfffffffffffffff8#64) .full rc
    post := fun args rets =>
      ∃ₛ dstPtr : BitVec 64, ∃ₛ srcPtr : BitVec 64,
        ⌜args = [.int .w64 dstPtr, .int .w64 srcPtr] ∧ rets = []⌝ ∗
        RuntimeErrorAt pl dstPtr msgPtr ∗
        ptsToU64 (srcPtr + 8#64) dqSrc msgPtr ∗
        ptsToU32 (msgPtr + 0xfffffffffffffff8#64) .full (rc + 1#32)
  }
  refine abiCallOk_of_v4_noTpidr (cc := runtimeErrorCopyCtor_cc) (stackNeed := 0)
    (v4Spec := v4Spec) (Nat.le_refl 0) ?_ ?_ hLower ?_
  · intro rb
    dsimp only [runtimeErrorCopyCtorCoreSpec, CallSpec.toAbiSpec, CallSpec.fn2_void, v4Spec]
    rw [readCallConvArgs_runtimeErrorCopyCtor_cc, fn2_readArg0, fn2_readArg1]
    refine Entails.trans ?_ (sepExists_intro _ rb.x0)
    refine Entails.trans ?_ (sepExists_intro _ rb.x1)
    exact pure_sepConj_intro_left rfl (Entails.refl _)
  · intro rb rb'
    dsimp only [runtimeErrorCopyCtorCoreSpec, CallSpec.toAbiSpec, CallSpec.fn2_void, v4Spec]
    rw [readCallConvArgs_runtimeErrorCopyCtor_cc, readCallConvRets_runtimeErrorCopyCtor_cc,
      fn2_readArg0, fn2_readArg1]
    refine sepExists_elim fun dstPtr => sepExists_elim fun srcPtr =>
      pure_sepConj_elim_left fun ⟨hArgs, _⟩ => ?_
    injection hArgs with h0 h1
    injection h1 with h1 _
    cases h0; cases h1
    exact Entails.refl _
  · intro args ab
    rw [show runtimeErrorCopyCtor_l2.allocas = [] from rfl, allocaRes_nil, sepConj_emp]
    dsimp only [v4Spec]
    refine sepExists_elim fun dstPtr => sepExists_elim fun srcPtr =>
      pure_sepConj_elim_left fun hArgs => ?_
    subst hArgs
    have hSplit : ptsToUninit dstPtr 16 =
        (ptsToUninit dstPtr 8 ∗ ptsToUninit (dstPtr + 8#64) 8) := by
      rw [show (16 : Nat) = 8 + 8 from rfl, ← ptsToUninit_add (by omega)]
    rw [hSplit]
    wp_erased_steps
    conv => rhs; arg 8; whnf
    wp_erased_term
    rw [arm64V4Arch_symAddr_eq]
    refine Entails.trans ?_ (bupd_intro _)
    rw [emp_sepConj]
    refine Entails.trans ?_ (sepExists_intro _ dstPtr)
    refine Entails.trans ?_ (sepExists_intro _ srcPtr)
    refine pure_sepConj_intro_left ⟨rfl, trivial⟩ ?_
    unfold RuntimeErrorAt ptsToU64 ptsToU32
    dsimp only [envCtx, stdexceptEnvCtx, vtblAddr]
    sep_perm

/-- Placement-generic ProofLib V4 `AbiCallOk` contract for
    `stdexcept_std_runtime_error_runtime_error_s7Atom` over `LibcppRefstringAt` and
    `RuntimeErrorAt`, derived from `std_runtime_error_copy_ctor_core_abi_ok` + `Reaches.frame`. -/
theorem std_runtime_error_copy_ctor_abi_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (dqSrc : Dfrac)
    (msgPtr : BitVec 64) (rc : BitVec 32) (bs : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded stdexcept_std_runtime_error_runtime_error_s7Atom pl) :
    AbiCallOk onExit (pl.atomAddr stdexcept_std_runtime_error_runtime_error_s7Atom.id) ctx
      (runtimeErrorCopyCtorSpec pl block dqSrc msgPtr rc bs).toAbiSpec := by
  have hCore := std_runtime_error_copy_ctor_core_abi_ok (onExit := onExit) (pl := pl) (ctx := ctx)
    dqSrc msgPtr rc hcode
  intro rb cap hsp hcap
  let R : SepProp :=
    ⌜msgPtr - 24#64 ≠ 0#64 ∧ (msgPtr - 24#64).toNat % 16 = 0 ∧ 0#8 ∉ bs ∧
      (msgPtr - 24#64).toNat + (bs.length + 25) ≤ USER_VA_LIMIT ∧
      (msgPtr - 24#64).toNat + (bs.length + 25) ≤ 2 ^ 64⌝ ∗
    ptsToU64 (msgPtr - 24#64) .full (BitVec.ofNat 64 bs.length) ∗
    ptsToU64 (msgPtr - 24#64 + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
    ptsToUninit (msgPtr - 24#64 + 20#64) 4 ∗
    ptsTo msgPtr .full (bs ++ [0#8]) ∗
    block (msgPtr - 24#64) (bs.length + 25)
  have hfr := Reaches.frame (R := R) (hCore rb cap hsp hcap)
  refine Reaches.conseq ?_ ?_ hfr
  · dsimp only [runtimeErrorCopyCtorSpec, runtimeErrorCopyCtorCoreSpec, CallSpec.toAbiSpec,
      CallSpec.fn2_void]
    rw [fn2_readArg0, fn2_readArg1]
    unfold LibcppRefstringAt
    rw [libcppRefstring_rc_addr msgPtr]
    dsimp only [R]
    refine Entails.trans
      (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
        (sepConj_mono (affine_elim _) Entails.rfl)))) (by sep_perm)
  · intro pc'
    dsimp only [runtimeErrorCopyCtorSpec, runtimeErrorCopyCtorCoreSpec, CallSpec.toAbiSpec,
      CallSpec.fn2_void]
    rw [fn2_readArg0, fn2_readArg1]
    unfold LibcppRefstringAt
    rw [libcppRefstring_rc_addr msgPtr]
    dsimp only [R]
    rw [sepConj_assoc]
    refine sepConj_mono Entails.rfl ?_
    rw [sepExists_sepConj_left]
    exact sepExists_mono fun _ => by sep_perm

/-- Placement-generic ProofLib V2/V4 `FnSpecAt` contract for
    `stdexcept_std_runtime_error_runtime_error_s7Atom` (`std::runtime_error` copy constructor). -/
theorem std_runtime_error_copy_ctor_fnSpecAt {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (dqSrc : Dfrac)
    (msgPtr : BitVec 64) (rc : BitVec 32) (bs : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded stdexcept_std_runtime_error_runtime_error_s7Atom pl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr stdexcept_std_runtime_error_runtime_error_s7Atom.id)
      (runtimeErrorCopyCtorSpec pl block dqSrc msgPtr rc bs) :=
  fnSpecAt_of_abiCallOk (std_runtime_error_copy_ctor_abi_ok block dqSrc msgPtr rc bs hcode)

/-- Symbol-addressed `@[fn_spec]` theorem for `std::runtime_error(const std::runtime_error&)`
    (C2 base constructor). -/
@[fn_spec "_ZNSt13runtime_errorC2ERKS_"]
theorem std_runtime_error_copy_ctor_c2_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (dqSrc : Dfrac)
    (msgPtr : BitVec 64) (rc : BitVec 32) (bs : List (BitVec 8))
    (hsym : pl.symAddr "_ZNSt13runtime_errorC2ERKS_" =
      pl.atomAddr stdexcept_std_runtime_error_runtime_error_s7Atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded stdexcept_std_runtime_error_runtime_error_s7Atom pl) :
    AbiCallOk onExit (pl.symAddr "_ZNSt13runtime_errorC2ERKS_") ctx
      (runtimeErrorCopyCtorSpec pl block dqSrc msgPtr rc bs).toAbiSpec :=
  hsym ▸ std_runtime_error_copy_ctor_abi_ok block dqSrc msgPtr rc bs hcode

/-- Symbol-addressed `@[fn_spec]` theorem for `std::runtime_error(const std::runtime_error&)`
    (C1 complete constructor). -/
@[fn_spec "_ZNSt13runtime_errorC1ERKS_"]
theorem std_runtime_error_copy_ctor_c1_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (dqSrc : Dfrac)
    (msgPtr : BitVec 64) (rc : BitVec 32) (bs : List (BitVec 8))
    (hsym : pl.symAddr "_ZNSt13runtime_errorC1ERKS_" =
      pl.atomAddr stdexcept_std_runtime_error_runtime_error_s7Atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded stdexcept_std_runtime_error_runtime_error_s7Atom pl) :
    AbiCallOk onExit (pl.symAddr "_ZNSt13runtime_errorC1ERKS_") ctx
      (runtimeErrorCopyCtorSpec pl block dqSrc msgPtr rc bs).toAbiSpec :=
  hsym ▸ std_runtime_error_copy_ctor_abi_ok block dqSrc msgPtr rc bs hcode

end

end VerifiedLibraries.Libcxx
