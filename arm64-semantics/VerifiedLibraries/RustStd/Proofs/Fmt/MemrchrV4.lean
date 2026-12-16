/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Upper
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Proofs.CcTable
public import VerifiedLibraries.RustStd.Generated.Fmt.MemrchrV4
import ProofLib.Core.V4.L2.Raise

set_option autoImplicit false

namespace VerifiedLibraries.RustStd

open Arm64.Process AtomSep AtomSep.ObjLink ProofLib.V4 ProofLib.Arm64.V4

public section

end

private theorem memrchr_noTls : fnUsesTlsBase memrchr_l1 = false := by
  decide +kernel

private theorem memrchr_liveVeneers (pl : LinkPlacement) :
    (emp : SepProp) ⊢ AtomLiveVeneersLoaded
      rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom memrchr_hints pl :=
  atomLiveVeneersLoaded_of_relocs fun r hr hkind hlive => by
    exfalso
    have hnone : (rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom.relocs.all fun r =>
        !((r.kind == .call26 || r.kind == .jump26) &&
          memrchr_hints.blocks.any fun b => !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4))) = true := by
      decide +kernel
    have h1 := List.all_eq_true.mp hnone r hr
    rcases hlive with ⟨b, hb, hnd, hle, hlt⟩
    have hany : (memrchr_hints.blocks.any fun b => !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) = true :=
      List.any_eq_true.mpr ⟨b, hb, by simp [hnd, hle, hlt]⟩
    rcases hkind with hk | hk <;> simp [hk, hany] at h1

public section

theorem memrchr_lower_l2
    {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded
      rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom pl) :
    Arm64AbiLowerSoundTermNoTpidr onExit
      (pl.atomAddr rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom.id)
      ctx envCtx cc3_2 16 .sysv memrchr_l2 := by
  have hVen : ctx ⊢ AtomLiveVeneersLoaded
      rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom memrchr_hints pl :=
    Entails.trans (affine_elim ctx) (memrchr_liveVeneers pl)
  have hL1 := arm64AtomBridge_abiLowerSoundTermNoTpidr_liveVeneers onExit
    rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom pl ctx
    rustStdCallConvTable cc3_2 memrchr_hints memrchr_l1 envCtx
    rfl (fun _ h => h) memrchr_noTls hCode hVen memrchr_cert1
    (fun _ _ _ _ h => by cases h)
  have hPers : arm64V4Arch.logic.Persistent (emp : SepProp) :=
    (AtomSep.IPM.instIsPersistentEmp (L := arm64V4Arch.logic)).1
  have hRef : ProofLib.V4.FnRefinesTerm arm64V4Arch .erased emp hPers
      memrchr_l2 memrchr_l1 :=
    ProofLib.V4.L2.checkRaise_sound_term arm64V4Arch .erased emp hPers
      memrchr_l1 memrchr_l2 ProofLib.V4.L2.L2Hints.default
      (fun _ _ h => by cases h) (fun _ _ h => by cases h) memrchr_cert2
  exact Arm64AbiLowerSoundTermNoTpidr.of_refines (fnLo := memrchr_l1) rfl
    (affine_elim ctx) hRef hL1

end

end VerifiedLibraries.RustStd
