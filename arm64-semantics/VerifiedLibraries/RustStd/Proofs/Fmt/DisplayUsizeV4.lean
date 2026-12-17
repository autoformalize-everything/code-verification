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
public import VerifiedLibraries.RustStd.Generated.Fmt.DisplayUsizeV4
import ProofLib.Core.V4.L2.Raise

set_option autoImplicit false

namespace VerifiedLibraries.RustStd

open Arm64.Process AtomSep AtomSep.ObjLink ProofLib.V4 ProofLib.Arm64.V4

public section

end

private theorem displayUsize_noTls : fnUsesTlsBase displayUsize_l1 = false := by
  decide +kernel

public section

theorem displayUsize_lower_l2
    {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (padStack : Nat) (h16 : 16 ≤ padStack)
    (hCode : ctx ⊢ CodeAtomLoaded
      rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom pl)
    (hVenInner : pl.veneerAt
      rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id 0x2c = none)
    (hVenPad : pl.veneerAt
      rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id 0x48 = none)
    (hInner : ∀ (sig : AtomSep.ABI.V2.CallSig) (spec : V4CallSpec SepProp),
      callConvToCallSig? cc3_1 16 .sysv = some sig →
      envCtx.calls 0 (ccId_gpr 3 1) spec →
      ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit
        (pl.atomAddr rNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy10_fmt_innerAtomId)
        (V4CallSpec.toCallSpec sig spec))
    (hPad : ∀ (sig : AtomSep.ABI.V2.CallSig) (spec : V4CallSpec SepProp),
      callConvToCallSig? cc6_1 padStack .sysv = some sig →
      envCtx.calls 1 (ccId_gpr 6 1) spec →
      pl.isUndefWeakTarget (.sym "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral" false) = false ∧
      (ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit
        (pl.resolveTarget (.sym "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral" false) 0)
        (V4CallSpec.toCallSpec sig spec))) :
    Arm64AbiLowerSoundTermNoTpidr onExit
      (pl.atomAddr rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id)
      ctx envCtx cc2_1 (80 + padStack) .sysv displayUsize_l2 := by
  have hVen : ctx ⊢ AtomLiveVeneersLoaded
      rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom displayUsize_hints pl :=
    Entails.trans (affine_elim ctx) (atomLiveVeneersLoaded_of_relocs fun r hr hkind _ => by
      have hall : (rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.relocs.all fun r =>
          !(r.kind == .call26 || r.kind == .jump26) || r.offset == 0x2c || r.offset == 0x48) = true := by
        decide +kernel
      have h1 := List.all_eq_true.mp hall r hr
      rcases hkind with hk | hk <;> simp [hk] at h1
      · rcases h1 with ha | hb
        · rw [ha]; exact hVenInner
        · rw [hb]; exact hVenPad
      · rcases h1 with ha | hb
        · rw [ha]; exact hVenInner
        · rw [hb]; exact hVenPad)
  have hL1 := (arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit
    rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom pl ctx
    rustStdCallConvTable cc2_1 displayUsize_hints displayUsize_l1 envCtx
    padStack (fun d => if d.sym == 0 then 16 else padStack) rfl (fun _ h => h)
    displayUsize_noTls hCode hVen displayUsize_cert1
    (fun d hMem => by
      simp only [displayUsize_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl
      · exact h16
      · exact Nat.le_refl _)
    (fun desc calleeCc sig spec hMem hCc hSig hCall => by
      simp only [displayUsize_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl
      · have hcc : calleeCc = cc3_1 := by
          simpa [rustStdCallConvTable, ccId_gpr] using hCc.symm
        subst hcc
        exact ⟨rfl, by
          simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, rNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy10_fmt_innerAtomId] using
            hInner sig spec hSig hCall⟩
      · have hcc : calleeCc = cc6_1 := by
          simpa [rustStdCallConvTable, ccId_gpr] using hCc.symm
        subst hcc
        exact hPad sig spec hSig hCall)).forget
  have hPers : arm64V4Arch.logic.Persistent (emp : SepProp) :=
    (AtomSep.IPM.instIsPersistentEmp (L := arm64V4Arch.logic)).1
  have hRef : ProofLib.V4.FnRefinesTerm arm64V4Arch .erased emp hPers
      displayUsize_l2 displayUsize_l1 :=
    ProofLib.V4.L2.checkRaise_sound_term arm64V4Arch .erased emp hPers
      displayUsize_l1 displayUsize_l2 ProofLib.V4.L2.L2Hints.default
      (fun _ _ h => by cases h) (fun _ _ h => by cases h) displayUsize_cert2
  exact Arm64AbiLowerSoundTermNoTpidr.of_refines (fnLo := displayUsize_l1) rfl
    (affine_elim ctx) hRef hL1

end

end VerifiedLibraries.RustStd
