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
public import VerifiedLibraries.RustStd.Generated.Fmt.DisplaySignedV4
import ProofLib.Core.V4.L2.Raise

set_option autoImplicit false

namespace VerifiedLibraries.RustStd

open Arm64.Process AtomSep AtomSep.ObjLink ProofLib.V4 ProofLib.Arm64.V4

public section

end

public section

end

public section

end

private theorem displayI64_noTls : fnUsesTlsBase displayI64_l1 = false := by
  decide +kernel

private theorem displayI16_noTls : fnUsesTlsBase displayI16_l1 = false := by
  decide +kernel

private theorem displayI32_noTls : fnUsesTlsBase displayI32_l1 = false := by
  decide +kernel

public section

theorem displayI64_lower_l2
    {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (padStack : Nat) (h16 : 16 ≤ padStack)
    (hCode : ctx ⊢ CodeAtomLoaded
      rNvXse_NtNtNtCs2kXltWtc1W_4core3fmt3num3impxNtB9_7Display3fmtAtom pl)
    (hVen : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded
      rNvXse_NtNtNtCs2kXltWtc1W_4core3fmt3num3impxNtB9_7Display3fmtAtom pl)
    (hFmtInner : ∀ (sig : AtomSep.ABI.V2.CallSig) (spec : V4CallSpec SepProp),
      callConvToCallSig? cc3_1 16 .sysv = some sig →
      envCtx.calls 0 (ccId_gpr 3 1) spec →
      pl.isUndefWeakTarget (.atom rNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy10_fmt_innerAtomId 0) = false ∧
      (ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit
        (pl.resolveTarget (.atom rNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy10_fmt_innerAtomId 0) 0)
        (V4CallSpec.toCallSpec sig spec)))
    (hPad : ∀ (sig : AtomSep.ABI.V2.CallSig) (spec : V4CallSpec SepProp),
      callConvToCallSig? cc6_1 padStack .sysv = some sig →
      envCtx.calls 1 (ccId_gpr 6 1) spec →
      pl.isUndefWeakTarget (.sym "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral" false) = false ∧
      (ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit
        (pl.resolveTarget (.sym "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral" false) 0)
        (V4CallSpec.toCallSpec sig spec))) :
    Arm64AbiLowerSoundTermNoTpidr onExit
      (pl.atomAddr rNvXse_NtNtNtCs2kXltWtc1W_4core3fmt3num3impxNtB9_7Display3fmtAtom.id)
      ctx envCtx cc2_1 (80 + padStack) .sysv displayI64_l2 := by
  have hL1 := (arm64AtomBridge_abiLowerSoundTermNoTpidrWith_noTls onExit
    rNvXse_NtNtNtCs2kXltWtc1W_4core3fmt3num3impxNtB9_7Display3fmtAtom pl ctx
    rustStdCallConvTable cc2_1 displayI64_hints displayI64_l1 envCtx
    padStack (fun d => if d.sym == 0 then 16 else padStack) rfl (fun _ h => h)
    displayI64_noTls hCode hVen displayI64_cert1
    (fun d hMem => by
      simp only [displayI64_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl
      · simpa using h16
      · simp)
    (fun desc calleeCc sig spec hMem hCc hSig hCall => by
      simp only [displayI64_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl
      · have hcc : calleeCc = cc3_1 := by
          simpa [rustStdCallConvTable, ccId_gpr] using hCc.symm
        subst hcc
        exact hFmtInner sig spec (by simpa using hSig) hCall
      · have hcc : calleeCc = cc6_1 := by
          simpa [rustStdCallConvTable, ccId_gpr] using hCc.symm
        subst hcc
        exact hPad sig spec (by simpa using hSig) hCall)
    (fun _ h => by cases h)).forget
  have hPers : arm64V4Arch.logic.Persistent (emp : SepProp) :=
    (AtomSep.IPM.instIsPersistentEmp (L := arm64V4Arch.logic)).1
  have hRef : ProofLib.V4.FnRefinesTerm arm64V4Arch .erased emp hPers
      displayI64_l2 displayI64_l1 :=
    ProofLib.V4.L2.checkRaise_sound_term arm64V4Arch .erased emp hPers
      displayI64_l1 displayI64_l2 ProofLib.V4.L2.L2Hints.default
      (fun _ _ h => by cases h) (fun _ _ h => by cases h) displayI64_cert2
  exact Arm64AbiLowerSoundTermNoTpidr.of_refines (fnLo := displayI64_l1) rfl
    (affine_elim ctx) hRef hL1

theorem displayI16_lower_l2
    {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (padStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded rNvXs4_NtNtNtCs2kXltWtc1W_4core3fmt3num3impsNtB9_7Display3fmtAtom pl)
    (hVen : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded rNvXs4_NtNtNtCs2kXltWtc1W_4core3fmt3num3impsNtB9_7Display3fmtAtom pl)
    (hLut : envCtx.symAddr 1 = pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203AtomId)
    (hPad : ∀ (sig : AtomSep.ABI.V2.CallSig) (spec : V4CallSpec SepProp),
      callConvToCallSig? cc6_1 padStack .sysv = some sig →
      envCtx.calls 0 (ccId_gpr 6 1) spec →
      pl.isUndefWeakTarget (.sym "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral" false) = false ∧
      (ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit
        (pl.resolveTarget (.sym "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral" false) 0)
        (V4CallSpec.toCallSpec sig spec))) :
    Arm64AbiLowerSoundTermNoTpidr onExit
      (pl.atomAddr rNvXs4_NtNtNtCs2kXltWtc1W_4core3fmt3num3impsNtB9_7Display3fmtAtom.id)
      ctx envCtx cc2_1 (32 + padStack) .sysv displayI16_l2 := by
  have hL1 := (arm64AtomBridge_abiLowerSoundTermNoTpidrWith_noTls onExit
    rNvXs4_NtNtNtCs2kXltWtc1W_4core3fmt3num3impsNtB9_7Display3fmtAtom pl ctx rustStdCallConvTable cc2_1 displayI16_hints displayI16_l1 envCtx
    padStack (fun _ => padStack) rfl (fun _ h => h)
    displayI16_noTls hCode hVen displayI16_cert1
    (fun _ _ => Nat.le_refl _)
    (fun desc calleeCc sig spec hMem hCc hSig hCall => by
      simp only [displayI16_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      subst hMem
      have hcc : calleeCc = cc6_1 := by
        simpa [rustStdCallConvTable, ccId_gpr] using hCc.symm
      subst hcc
      exact hPad sig spec hSig hCall)
    (fun desc hMem => by
      simp only [displayI16_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      subst hMem
      simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203AtomId] using hLut)).forget
  have hPers : arm64V4Arch.logic.Persistent (emp : SepProp) :=
    (AtomSep.IPM.instIsPersistentEmp (L := arm64V4Arch.logic)).1
  have hRef : ProofLib.V4.FnRefinesTerm arm64V4Arch .erased emp hPers
      displayI16_l2 displayI16_l1 :=
    ProofLib.V4.L2.checkRaise_sound_term arm64V4Arch .erased emp hPers
      displayI16_l1 displayI16_l2 ProofLib.V4.L2.L2Hints.default
      (fun _ _ h => by cases h) (fun _ _ h => by cases h) displayI16_cert2
  exact Arm64AbiLowerSoundTermNoTpidr.of_refines (fnLo := displayI16_l1) rfl
    (affine_elim ctx) hRef hL1

theorem displayI32_lower_l2
    {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (padStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded rNvXs9_NtNtNtCs2kXltWtc1W_4core3fmt3num3implNtB9_7Display3fmtAtom pl)
    (hVen : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded rNvXs9_NtNtNtCs2kXltWtc1W_4core3fmt3num3implNtB9_7Display3fmtAtom pl)
    (hLut : envCtx.symAddr 1 = pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203AtomId)
    (hPad : ∀ (sig : AtomSep.ABI.V2.CallSig) (spec : V4CallSpec SepProp),
      callConvToCallSig? cc6_1 padStack .sysv = some sig →
      envCtx.calls 0 (ccId_gpr 6 1) spec →
      pl.isUndefWeakTarget (.sym "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral" false) = false ∧
      (ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit
        (pl.resolveTarget (.sym "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral" false) 0)
        (V4CallSpec.toCallSpec sig spec))) :
    Arm64AbiLowerSoundTermNoTpidr onExit
      (pl.atomAddr rNvXs9_NtNtNtCs2kXltWtc1W_4core3fmt3num3implNtB9_7Display3fmtAtom.id)
      ctx envCtx cc2_1 (32 + padStack) .sysv displayI32_l2 := by
  have hL1 := (arm64AtomBridge_abiLowerSoundTermNoTpidrWith_noTls onExit
    rNvXs9_NtNtNtCs2kXltWtc1W_4core3fmt3num3implNtB9_7Display3fmtAtom pl ctx rustStdCallConvTable cc2_1 displayI32_hints displayI32_l1 envCtx
    padStack (fun _ => padStack) rfl (fun _ h => h)
    displayI32_noTls hCode hVen displayI32_cert1
    (fun _ _ => Nat.le_refl _)
    (fun desc calleeCc sig spec hMem hCc hSig hCall => by
      simp only [displayI32_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      subst hMem
      have hcc : calleeCc = cc6_1 := by
        simpa [rustStdCallConvTable, ccId_gpr] using hCc.symm
      subst hcc
      exact hPad sig spec hSig hCall)
    (fun desc hMem => by
      simp only [displayI32_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      subst hMem
      simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203AtomId] using hLut)).forget
  have hPers : arm64V4Arch.logic.Persistent (emp : SepProp) :=
    (AtomSep.IPM.instIsPersistentEmp (L := arm64V4Arch.logic)).1
  have hRef : ProofLib.V4.FnRefinesTerm arm64V4Arch .erased emp hPers
      displayI32_l2 displayI32_l1 :=
    ProofLib.V4.L2.checkRaise_sound_term arm64V4Arch .erased emp hPers
      displayI32_l1 displayI32_l2 ProofLib.V4.L2.L2Hints.default
      (fun _ _ h => by cases h) (fun _ _ h => by cases h) displayI32_cert2
  exact Arm64AbiLowerSoundTermNoTpidr.of_refines (fnLo := displayI32_l1) rfl
    (affine_elim ctx) hRef hL1

end

end VerifiedLibraries.RustStd
