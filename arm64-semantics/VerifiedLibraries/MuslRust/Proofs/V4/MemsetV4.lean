/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Arm64AtomBridge
public import VerifiedLibraries.MuslRust.Generated.MemsetV4
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
public import VerifiedLibraries.MuslRust.Proofs.V4.CcTable
import VerifiedLibraries.MuslRust.Proofs.V4.MuslAtomBridge
import ProofLib.Core.V4.L2.Raise

/-!
# ProofLib V4 Lowering Wrapper for `memsetAtom`

Placement-generic cyclic lowering wrapper over the out-of-source synthesized certificates in
`VerifiedLibraries.MuslRust.Generated.MemsetV4` (`Proofs/Build/decompile.toml`, `v4_mode = "musl"`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust.V4

open AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L1 ProofLib.V4.L2 ProofLib.Arm64.V4
open VerifiedLibraries.MuslRust

public section

theorem memset_lower_l2 {onExit : Arm64.Process.ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded memsetAtom pl) :
    Arm64AbiLowerSoundTermTpidr onExit (pl.atomAddr memsetAtom.id) ctx envCtx cc3_1 0 .sysv
      memset_l2 := by
  have hEmp : ctx ⊢ (emp : SepProp) := by sep_cancel
  have hVen : ctx ⊢ AtomVeneersLoaded memsetAtom pl :=
    Entails.trans hEmp (atomVeneersLoaded_of_noRelocs rfl)
  have hL1 : Arm64AbiLowerSoundTermTpidr onExit (pl.atomAddr memsetAtom.id) ctx envCtx
      cc3_1 0 .sysv memset_l1 :=
    muslAtomBridge_abiLowerSoundTermTpidr onExit memsetAtom pl ctx muslCcTable cc3_1
      memset_hints memset_l1 envCtx rfl (fun _ h => h) hCode hVen memset_cert1
      (fun _ _ _ _ h => nomatch h)
  have hPersEmp : arm64V4Arch.logic.Persistent (emp : SepProp) :=
    (inferInstance : SepPersistent emp)
  have hRef : FnRefinesTerm arm64V4Arch .erased (emp : SepProp)
      hPersEmp memset_l2 memset_l1 :=
    checkRaise_sound_term arm64V4Arch .erased emp hPersEmp
      memset_l1 memset_l2 L2Hints.default
      (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) memset_cert2
  exact Arm64AbiLowerSoundTermTpidr.of_refines (fnLo := memset_l1) rfl hEmp hRef hL1

end -- public section

end VerifiedLibraries.MuslRust.V4
