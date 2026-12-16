/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.Arm64.V4.Upper
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Proofs.CcTable
public import VerifiedLibraries.RustStd.Generated.Str.FromUtf8V4

/-!
# V4 Lowering Certificate for `core::str::converts::from_utf8` (`VerifiedLibraries.RustStd.Proofs.Str.FromUtf8V4`)

Self-checked ProofLib V4 Cert 1 (`checkArm64Atom`) + Cert 2 (`checkRaise .erased`) lowering of
`rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom` (`156` insns, `55` blocks, `0` stack frame,
`1` `.rodata` `ADRP+ADD` reference to `UTF8_CHAR_WIDTH`). Exports `@[expose] def fromUtf8_l2` and
`theorem fromUtf8_lower_l2`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.Str.FromUtf8V4

open Arm64.Process
open AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L1 ProofLib.V4.L2 ProofLib.Arm64.V4
open VerifiedLibraries.RustStd

private def fromUtf8_saved : PreservedMap Arm64Loc :=
  [(.x 19, .inReg), (.x 20, .inReg), (.x 21, .inReg), (.x 22, .inReg), (.x 23, .inReg), (.x 24, .inReg), (.x 25, .inReg), (.x 26, .inReg), (.x 27, .inReg), (.x 28, .inReg), (.x 29, .inReg), (.v 8, .inReg), (.v 9, .inReg), (.v 10, .inReg), (.v 11, .inReg), (.v 12, .inReg), (.v 13, .inReg), (.v 14, .inReg), (.v 15, .inReg)]

public section

end

public theorem fromUtf8_lower_l2
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom pl)
    (hTab : envCtx.symAddr 0 =
      pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom.id) :
    Arm64AbiLowerSoundTermTpidr onExit
      (pl.atomAddr rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom.id)
      ctx envCtx ccSret2 0 .sysv fromUtf8_l2 := by
  have hVen : ctx ⊢ AtomVeneersLoaded rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom pl :=
    Entails.trans (by sep_frame) (atomVeneersLoaded_of_noCallRelocs (by decide))
  have hL1 : Arm64AbiLowerSoundTermTpidr onExit
      (pl.atomAddr rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom.id)
      ctx envCtx ccSret2 0 .sysv fromUtf8_l1 :=
    arm64AtomBridge_abiLowerSoundTermTpidr onExit
      rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom pl ctx
      rustStdCallConvTable ccSret2 fromUtf8_hints fromUtf8_l1 envCtx
      rfl
      (fun _ hl => by simpa [ccSret2, aapcs64Sret, aapcs64CallConv, mkArm64CallConv] using hl)
      hCode hVen fromUtf8_cert1
      (fun _ _ _ _ h => by cases h)
      (fun desc hdesc => by
        simp only [fromUtf8_hints, List.mem_cons, List.not_mem_nil, or_false] at hdesc
        subst hdesc
        dsimp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
        have hid : ({ unit := "core", idx := 122 } : AtomId) =
            lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom.id := rfl
        rw [hid, hTab]
        simp)
  have hRef : FnRefinesTerm arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
      fromUtf8_l2 fromUtf8_l1 :=
    checkRaise_sound_term arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
      fromUtf8_l1 fromUtf8_l2 L2Hints.default
      (fun _ _ h => by cases h)
      (fun _ _ h => by cases h)
      fromUtf8_cert2
  exact Arm64AbiLowerSoundTermTpidr.of_refines (fnHi := fromUtf8_l2) (fnLo := fromUtf8_l1)
    rfl (by sep_frame : ctx ⊢ emp) hRef hL1

end VerifiedLibraries.RustStd.Str.FromUtf8V4
