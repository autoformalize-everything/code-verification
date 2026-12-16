/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Upper
public import VerifiedLibraries.RustStd.Proofs.CcTable
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Generated.Io.ErrorV4

/-!
# V4 L1/L2 Lowering Certificates for `std::sys::io::error::unix` (`Io.ErrorV4`)

Exports kernel-verified L2 IR (`is_interrupted_l2`, `decode_error_kind_l2`) and
placement-generic lowering soundness (`is_interrupted_lower_l2`, `decode_error_kind_lower_l2`)
for `is_interrupted` and jump-table `decode_error_kind`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.Io.ErrorV4

open Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L2 ProofLib.Arm64.V4
open VerifiedLibraries.RustStd

/-! ## 1. `is_interrupted` -/

private theorem ctx_entails_emp (P : SepProp) : P ⊢ emp := by
  have h := sepConj_elim_right P emp
  rwa [sepConj_emp] at h

theorem is_interrupted_lower_l2
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded rNvNtNtNtNtCsiKaSbYLw9fL_3std3sys2io5error4unix14is_interruptedAtom pl) :
    Arm64AbiLowerSoundTermTpidr onExit
      (pl.atomAddr rNvNtNtNtNtCsiKaSbYLw9fL_3std3sys2io5error4unix14is_interruptedAtom.id)
      ctx envCtx cc1_1 0 .sysv is_interrupted_l2 := by
  have hL1 := arm64AtomBridge_abiLowerSoundTermTpidr onExit
    rNvNtNtNtNtCsiKaSbYLw9fL_3std3sys2io5error4unix14is_interruptedAtom pl ctx
    rustStdCallConvTable cc1_1 is_interrupted_hints is_interrupted_l1 envCtx
    rfl (by intro l hl; exact hl) hCode
    (Entails.trans (ctx_entails_emp ctx) (atomVeneersLoaded_of_noRelocs rfl))
    is_interrupted_cert1
    (by intro _ _ _ _ h; cases h)
  have hL1' : Arm64AbiLowerSoundTermTpidr onExit
      (pl.atomAddr rNvNtNtNtNtCsiKaSbYLw9fL_3std3sys2io5error4unix14is_interruptedAtom.id)
      ctx envCtx cc1_1 0 .sysv is_interrupted_l1 := hL1
  have hRef : FnRefinesTerm arm64V4Arch .erased emp
      (AtomSep.IPM.instIsPersistentEmp (L := arm64V4Arch.logic)).persistent is_interrupted_l2 is_interrupted_l1 :=
    checkRaise_sound_term arm64V4Arch .erased emp
      (AtomSep.IPM.instIsPersistentEmp (L := arm64V4Arch.logic)).persistent
      is_interrupted_l1 is_interrupted_l2 L2Hints.default
      (by intro _ _ h; cases h) (by intro _ _ h; cases h) is_interrupted_cert2
  exact Arm64AbiLowerSoundTermTpidr.of_refines (fnLo := is_interrupted_l1) rfl
    (ctx_entails_emp ctx) hRef hL1'

/-! ## 2. `decode_error_kind` (sharded Cert 1 across 77 blocks) -/

private abbrev dkAtom : CodeAtom :=
  rNvNtNtNtNtCsiKaSbYLw9fL_3std3sys2io5error4unix17decode_error_kindAtom

private abbrev dkMcfg0 : MachCFG Arm64.Instr :=
  mcfgOfBase 0#64 decode_error_kind_l1.entry decode_error_kind_hints.blocks

private abbrev dkInitSlots : List Int :=
  frameChunksInitSlots (-(decode_error_kind_hints.frameSize : Int)) decode_error_kind_hints.chunks

theorem decode_error_kind_lower_l2
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded rNvNtNtNtNtCsiKaSbYLw9fL_3std3sys2io5error4unix17decode_error_kindAtom pl)
    (hSym0 : envCtx.symAddr 0 = pl.atomAddr std_rNvNtNtNtNtCsiKaSbYLw9fL_3std3sys2io5error4unix17decode_error_kindAtomId)
    (hSym1 : envCtx.symAddr 1 = pl.atomAddr rNvNtNtNtNtCsiKaSbYLw9fL_3std3sys2io5error4unix17decode_error_kindAtom.id) :
    Arm64AbiLowerSoundTermTpidr onExit
      (pl.atomAddr rNvNtNtNtNtCsiKaSbYLw9fL_3std3sys2io5error4unix17decode_error_kindAtom.id)
      ctx envCtx cc1_1 0 .sysv decode_error_kind_l2 := by
  have hVen : ctx ⊢ AtomVeneersLoaded dkAtom pl :=
    Entails.trans (ctx_entails_emp ctx) (atomVeneersLoaded_of_noCallRelocs (by decide))
  have hL1 := arm64AtomBridge_abiLowerSoundTermTpidr onExit
    dkAtom pl ctx rustStdCallConvTable cc1_1 decode_error_kind_hints decode_error_kind_l1 envCtx
    rfl (by intro l hl; exact hl) hCode hVen decode_error_kind_cert1
    (by intro _ _ _ _ h; cases h)
    (by
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · dsimp only [LinkPlacement.resolveTarget]
        change envCtx.symAddr 0 + 0#64 = pl.atomAddr std_rNvNtNtNtNtCsiKaSbYLw9fL_3std3sys2io5error4unix17decode_error_kindAtomId + 0#64 + 0#64
        rw [hSym0]; simp only [BitVec.add_zero]
      · rcases List.mem_cons.mp hd with rfl | hd
        · dsimp only [LinkPlacement.resolveTarget]
          change envCtx.symAddr 1 + 0#64 = pl.atomAddr dkAtom.id + 0#64 + 0#64
          rw [hSym1]; simp only [BitVec.add_zero]
        · cases hd)
  have hL1' : Arm64AbiLowerSoundTermTpidr onExit
      (pl.atomAddr rNvNtNtNtNtCsiKaSbYLw9fL_3std3sys2io5error4unix17decode_error_kindAtom.id)
      ctx envCtx cc1_1 0 .sysv decode_error_kind_l1 := hL1
  have hRef : FnRefinesTerm arm64V4Arch .erased emp
      (AtomSep.IPM.instIsPersistentEmp (L := arm64V4Arch.logic)).persistent decode_error_kind_l2 decode_error_kind_l1 :=
    checkRaise_sound_term arm64V4Arch .erased emp
      (AtomSep.IPM.instIsPersistentEmp (L := arm64V4Arch.logic)).persistent
      decode_error_kind_l1 decode_error_kind_l2 L2Hints.default
      (by intro _ _ h; cases h) (by intro _ _ h; cases h) decode_error_kind_cert2
  exact Arm64AbiLowerSoundTermTpidr.of_refines (fnLo := decode_error_kind_l1) rfl
    (ctx_entails_emp ctx) hRef hL1'

end VerifiedLibraries.RustStd.Io.ErrorV4
