/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Interfaces
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import VerifiedLibraries.Musl.Generated.InitStubV4
import VerifiedLibraries.Musl.Generated.InitSspStubV4
import VerifiedLibraries.Musl.Generated.FuncsOnExitStubV4
import VerifiedLibraries.Musl.Proofs.ShallowHelpers

/-!
# Musl No-Op Stubs (`_init`, `__init_ssp`, `__funcs_on_exit`, `_fini`, `__stdio_exit`)

Verifies musl's 1-instruction `ret` hook atoms (`initAtom`, `init_sspAtom`, `funcs_on_exitAtom`)
against `dummyNoopSpec` using out-of-source generated `NoTpidr` V4 certificates
(`Generated/{InitStubV4,InitSspStubV4,FuncsOnExitStubV4}`) and `Shallow.RegionLiftTerm`, and
registers `@[fn_spec]` entries for their exported symbol aliases.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.Musl.Proofs

private def dummyNoopV4Spec : V4CallSpec SepProp where
  cc := 0
  pre := fun _ => emp
  post := fun _ _ => emp

private theorem dummyNoop_of_lower {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {fn : V4Fn}
    (hAlloc : fn.allocas = [])
    (hBlk : fn.blocks[0]? = some { params := [], ops := [], term := .ret [] })
    (hEntry : fn.entry = 0)
    (hLower : Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx cc 0 .sysv fn) :
    AbiCallOk onExit entry ctx dummyNoopSpec := by
  have hAbi : AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc 0 dummyNoopV4Spec) := by
    refine abiCallOk_of_regionLiftTerm_noTpidr_noAllocas
      (U := Unit) (stSpec := ShallowState.unit (L := AtomSep.IPM.instIpmLogicAtomSep))
      (rv := { entry := 0, bodyBlocks := [0], exits := [] })
      (pre := fun _ _ => True) (exitPost := fun _ _ _ => False)
      hAlloc hEntry.symm rfl hLower
      (fun _ => by
        let w0 : WorldState Unit := ⟨⟨[], fun _ => []⟩, ()⟩
        refine Entails.trans ?_ (sepExists_intro _ w0)
        refine pure_sepConj_intro_left trivial ?_
        rw [interpWorld_unit_eq (L := AtomSep.IPM.instIpmLogicAtomSep)]
        exact Entails.refl _)
      (fun _ ab => regionLiftTerm_single_erased hBlk fun args w F _ _ => by
        wp_erased_steps
        exact Entails.trans (affine_elim _) (Entails.refl _))
  exact AbiCallOk.conseq (Nat.le_refl 0) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hAbi

public section

/-- `initAtom` (`_init` / `dummy`) satisfies `dummyNoopSpec`. -/
theorem init_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr initAtom.id) (CodeAtomLoaded initAtom pl) dummyNoopSpec :=
  dummyNoop_of_lower rfl rfl rfl
    (VerifiedLibraries.Musl.Generated.InitStubV4.initStub_lowerSound onExit pl
      (CodeAtomLoaded initAtom pl)
      (Arm64EnvCtx.empty (fun _ => 0#64) VerifiedLibraries.Musl.Generated.InitStubV4.initStub_ccTable)
      (Entails.refl _) (Entails.trans (affine_elim _) (atomVeneersLoaded_of_noRelocs rfl)))

@[fn_spec "_init"]
theorem init_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "_init" = pl.atomAddr initAtom.id) :
    AbiCallOk onExit (pl.symAddr "_init") (CodeAtomLoaded initAtom pl) dummyNoopSpec := by
  rw [hsym]; exact init_atom_ok onExit pl

/-- `init_sspAtom` (`__init_ssp` / `dummy1`) satisfies `dummyNoopSpec`. -/
theorem init_ssp_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr init_sspAtom.id) (CodeAtomLoaded init_sspAtom pl)
      dummyNoopSpec :=
  dummyNoop_of_lower rfl rfl rfl
    (VerifiedLibraries.Musl.Generated.InitSspStubV4.initSspStub_lowerSound onExit pl
      (CodeAtomLoaded init_sspAtom pl)
      (Arm64EnvCtx.empty (fun _ => 0#64) VerifiedLibraries.Musl.Generated.InitSspStubV4.initSspStub_ccTable)
      (Entails.refl _) (Entails.trans (affine_elim _) (atomVeneersLoaded_of_noRelocs rfl)))

@[fn_spec "__init_ssp"]
theorem init_ssp_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "__init_ssp" = pl.atomAddr init_sspAtom.id) :
    AbiCallOk onExit (pl.symAddr "__init_ssp") (CodeAtomLoaded init_sspAtom pl)
      dummyNoopSpec := by
  rw [hsym]; exact init_ssp_atom_ok onExit pl

/-- `funcs_on_exitAtom` (`__funcs_on_exit` / `_fini` / `__stdio_exit`) satisfies `dummyNoopSpec`. -/
theorem funcs_on_exit_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr funcs_on_exitAtom.id) (CodeAtomLoaded funcs_on_exitAtom pl)
      dummyNoopSpec :=
  dummyNoop_of_lower rfl rfl rfl
    (VerifiedLibraries.Musl.Generated.FuncsOnExitStubV4.funcsOnExitStub_lowerSound onExit pl
      (CodeAtomLoaded funcs_on_exitAtom pl)
      (Arm64EnvCtx.empty (fun _ => 0#64) VerifiedLibraries.Musl.Generated.FuncsOnExitStubV4.funcsOnExitStub_ccTable)
      (Entails.refl _) (Entails.trans (affine_elim _) (atomVeneersLoaded_of_noRelocs rfl)))

@[fn_spec "__funcs_on_exit"]
theorem funcs_on_exit_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "__funcs_on_exit" = pl.atomAddr funcs_on_exitAtom.id) :
    AbiCallOk onExit (pl.symAddr "__funcs_on_exit") (CodeAtomLoaded funcs_on_exitAtom pl)
      dummyNoopSpec := by
  rw [hsym]; exact funcs_on_exit_atom_ok onExit pl

@[fn_spec "_fini"]
theorem fini_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "_fini" = pl.atomAddr funcs_on_exitAtom.id) :
    AbiCallOk onExit (pl.symAddr "_fini") (CodeAtomLoaded funcs_on_exitAtom pl)
      dummyNoopSpec := by
  rw [hsym]; exact funcs_on_exit_atom_ok onExit pl

@[fn_spec "__stdio_exit"]
theorem stdio_exit_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "__stdio_exit" = pl.atomAddr funcs_on_exitAtom.id) :
    AbiCallOk onExit (pl.symAddr "__stdio_exit") (CodeAtomLoaded funcs_on_exitAtom pl)
      dummyNoopSpec := by
  rw [hsym]; exact funcs_on_exit_atom_ok onExit pl

end

end VerifiedLibraries.Musl
