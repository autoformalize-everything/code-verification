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
public import VerifiedLibraries.RustStd.Generated.Fmt.FmtInnerU64V4
import ProofLib.Core.V4.L2.Raise

set_option autoImplicit false

namespace VerifiedLibraries.RustStd

open Arm64.Process AtomSep AtomSep.ObjLink ProofLib.V4 ProofLib.Arm64.V4

public section

end

private theorem fmtInnerU64_noTls : fnUsesTlsBase fmtInnerU64_l1 = false := by
  decide +kernel

private theorem fmtInnerU64_liveVeneers (pl : LinkPlacement) :
    (emp : SepProp) ⊢ AtomLiveVeneersLoaded
      rNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy10_fmt_innerAtom fmtInnerU64_hints pl :=
  atomLiveVeneersLoaded_of_relocs fun r hr hkind hlive => by
    exfalso
    have hnone : (rNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy10_fmt_innerAtom.relocs.all fun r =>
        !((r.kind == .call26 || r.kind == .jump26) &&
          fmtInnerU64_hints.blocks.any fun b => !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4))) = true := by
      decide +kernel
    have h1 := List.all_eq_true.mp hnone r hr
    rcases hlive with ⟨b, hb, hnd, hle, hlt⟩
    have hany : (fmtInnerU64_hints.blocks.any fun b => !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) = true :=
      List.any_eq_true.mpr ⟨b, hb, by simp [hnd, hle, hlt]⟩
    rcases hkind with hk | hk <;> simp [hk, hany] at h1

public section

theorem fmtInnerU64_lower_l2
    {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded
      rNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy10_fmt_innerAtom pl)
    (hLut : envCtx.symAddr 0 = pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203AtomId) :
    Arm64AbiLowerSoundTermNoTpidr onExit
      (pl.atomAddr rNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy10_fmt_innerAtom.id)
      ctx envCtx cc3_1 16 .sysv fmtInnerU64_l2 := by
  have hVen : ctx ⊢ AtomLiveVeneersLoaded
      rNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy10_fmt_innerAtom fmtInnerU64_hints pl :=
    Entails.trans (affine_elim ctx) (fmtInnerU64_liveVeneers pl)
  have hL1 := arm64AtomBridge_abiLowerSoundTermNoTpidr_liveVeneers onExit
    rNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy10_fmt_innerAtom pl ctx
    rustStdCallConvTable cc3_1 fmtInnerU64_hints fmtInnerU64_l1 envCtx
    rfl (fun _ h => h) fmtInnerU64_noTls hCode hVen fmtInnerU64_cert1
    (fun _ _ _ _ h => by cases h)
    (fun desc hMem => by
      simp only [fmtInnerU64_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      subst hMem
      simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203AtomId] using hLut)
  have hPers : arm64V4Arch.logic.Persistent (emp : SepProp) :=
    (AtomSep.IPM.instIsPersistentEmp (L := arm64V4Arch.logic)).1
  have hRef : ProofLib.V4.FnRefinesTerm arm64V4Arch .erased emp hPers
      fmtInnerU64_l2 fmtInnerU64_l1 :=
    ProofLib.V4.L2.checkRaise_sound_term arm64V4Arch .erased emp hPers
      fmtInnerU64_l1 fmtInnerU64_l2 ProofLib.V4.L2.L2Hints.default
      (fun _ _ h => by cases h) (fun _ _ h => by cases h) fmtInnerU64_cert2
  exact Arm64AbiLowerSoundTermNoTpidr.of_refines (fnLo := fmtInnerU64_l1) rfl
    (affine_elim ctx) hRef hL1

end

end VerifiedLibraries.RustStd
