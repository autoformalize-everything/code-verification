/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
public import VerifiedLibraries.MuslRust.Proofs.Contracts

/-!
# MuslRust `__set_thread_area` Proof (`VerifiedLibraries.MuslRust.Proofs.Startup.SetThreadArea`)

Verifies `set_thread_areaAtom` (`msr TPIDR_EL0, x0; mov w0, #0; ret`) against `setThreadAreaSpec`
using direct `Reaches` step rules (since `msr TPIDR_EL0, x0` mutates `tpidrOwn .full`, outside
`Arm64L0Machine`'s fixed `tpidrOwn .discarded`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.MuslRust

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink

/-- `set_thread_areaAtom` satisfies `setThreadAreaSpec oldTp`. -/
theorem set_thread_area_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (oldTp : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr set_thread_areaAtom.id)
      (CodeAtomLoaded set_thread_areaAtom pl) (setThreadAreaSpec oldTp) := by
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [setThreadAreaSpec]
  have hpc0 : pl.atomAddr set_thread_areaAtom.id =
      pl.atomAddr set_thread_areaAtom.id + BitVec.ofNat 64 0 := by simp
  rw [hpc0]
  -- Step 1 (+0x00): `msr TPIDR_EL0, x0`
  have hw0 := codeAtomLoaded_word_noReloc (atom := set_thread_areaAtom) (pl := pl) (off := 0)
    (by decide) (by decide) (by decide) (by decide)
  refine Reaches.assert_pure
    (Entails.trans (sepConj_elim_left _ _) (Entails.trans hw0 (sepConj_elim_left _ _)))
    fun hAl0 => ?_
  have hcode0 : CodeAtomLoaded set_thread_areaAtom pl ⊢
      codeAt (pl.atomAddr set_thread_areaAtom.id + BitVec.ofNat 64 0)
        (leBytes32 (word32OfBytesLE set_thread_areaAtom.bytes 0)) :=
    Entails.trans hw0 (sepConj_elim_right _ _)
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded set_thread_areaAtom pl ∗ regsOwn rb ∗ tpidrOwn .full oldTp ∗
      StackBelow rb.sp 0)
    (by sep_perm) ?_
  refine Reaches.step_msr_tpidr_in_ctx hcode0 hAl0
    (by decide : Arm64.decode (word32OfBytesLE set_thread_areaAtom.bytes 0) =
      some (.sysReg false 0x5e82#15 (.gpr 0#5))) ?_
  have hpc4 : pl.atomAddr set_thread_areaAtom.id + BitVec.ofNat 64 0 + 4#64 =
      pl.atomAddr set_thread_areaAtom.id + BitVec.ofNat 64 4 := by bv_omega
  rw [hpc4]
  -- Step 2 (+0x04): `mov w0, #0`
  let rb1 : MachineRegs := { rb with x0 := 0#64 }
  have hpc8 : pl.atomAddr set_thread_areaAtom.id + BitVec.ofNat 64 4 + 4#64 =
      pl.atomAddr set_thread_areaAtom.id + BitVec.ofNat 64 8 := by bv_omega
  refine step_atom_pure_noReloc (atom := set_thread_areaAtom) (pl := pl) (off := 4)
    (Entails.refl _) (by decide) (by decide) (by decide) (by decide)
    (by decide : Arm64.decode (word32OfBytesLE set_thread_areaAtom.bytes 4) =
      some (.moveWide .W32 .MOVZ (.gpr 0#5) 0#16 0))
    (by
      change some (pl.atomAddr set_thread_areaAtom.id + BitVec.ofNat 64 4 + 4#64,
        rb.writeReg32 (.gpr 0#5) (BitVec.zeroExtend 32 0#16)) =
        some (pl.atomAddr set_thread_areaAtom.id + BitVec.ofNat 64 8, rb1)
      rw [hpc8]; rfl) ?_
  -- Step 3 (+0x08): `ret`
  refine step_atom_pure_noReloc (atom := set_thread_areaAtom) (pl := pl) (off := 8)
    (Entails.refl _) (by decide) (by decide) (by decide) (by decide)
    (by decide : Arm64.decode (word32OfBytesLE set_thread_areaAtom.bytes 8) =
      some (.ret (.gpr 30#5)))
    (by rfl) ?_
  -- Postcondition at `pc = rb.x30`
  have hcs : CalleeSavedPreserved rb rb1 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine Reaches.mono_pre ?_ (Reaches.refl_post onExit _ _)
  refine pure_sepConj_intro_left rfl ?_
  have hr0 : rb.readReg64 (Reg.gpr 0#5) = rb.x0 := rfl
  rw [hr0]
  refine Entails.trans (by sep_perm : _ ⊢
      (regsOwn rb1 ∗ StackBelow rb.sp 0 ∗ tpidrOwn .full rb.x0 ∗ emp) ∗
      CodeAtomLoaded set_thread_areaAtom pl) ?_
  refine Entails.trans (sepConj_elim_left _ _) ?_
  refine Entails.trans ?_ (sepExists_intro _ rb1)
  refine pure_sepConj_intro_left hcs ?_
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (pure_intro rfl)))

@[fn_spec "__set_thread_area"]
theorem set_thread_area_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (oldTp : BitVec 64)
    (hsym : pl.symAddr "__set_thread_area" = pl.atomAddr set_thread_areaAtom.id) :
    AbiCallOk onExit (pl.symAddr "__set_thread_area")
      (CodeAtomLoaded set_thread_areaAtom pl) (setThreadAreaSpec oldTp) := by
  rw [hsym]
  exact set_thread_area_atom_ok onExit pl oldTp

end VerifiedLibraries.MuslRust
end
