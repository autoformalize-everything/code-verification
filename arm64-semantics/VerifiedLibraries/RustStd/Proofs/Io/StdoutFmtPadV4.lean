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
public import VerifiedLibraries.RustStd.Generated.Io.StdoutFmtPadV4
import VerifiedLibraries.RustStd.Proofs.Io.StdoutV4Helpers

set_option autoImplicit false

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L2 ProofLib.Arm64.V4

/-! ## 1. `core::fmt::Formatter::pad_integral` -/

private theorem stdoutFmtPadIntegral_l2_allocas : stdoutFmtPadIntegral_l2.allocas = stdoutFmtPadIntegral_l1.allocas := rfl

public theorem stdoutFmtPadIntegral_lower_l2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    (hCode : ctx ⊢ CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl)
    (hVen_wp : pl.veneerAt rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88 = none)
    (hCallWp : ∀ spec, envCtx.calls 0 (ccId_gpr 5 1) spec →
      ctx ⊢ FnSpecAt onExit
        (pl.atomAddr rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom.id)
        (V4CallSpec.toCallSpec (CallSig.c 5 1 144 .sysv) spec))
    (hCallInd : ∀ fnPtr spec, envCtx.callsInd fnPtr (ccId_gpr 3 1) spec →
      ctx ⊢ FnSpecAt onExit fnPtr
        (V4CallSpec.toCallSpec (CallSig.c 3 1 256 .sysv) spec)) :
    Arm64AbiLowerSoundTermNoTpidr onExit
      (pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id)
      ctx envCtx cc6_1 256 .sysv stdoutFmtPadIntegral_l2 := by
  have hVen : ctx ⊢ AtomLiveVeneersLoaded
      rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom stdoutFmtPadIntegral_hints pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp)
      (StdoutV4.atomLiveVeneersLoaded_of_allowed _ _ _ [0x88] (by decide)
        (by intro off hoff; simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff; subst hoff; exact hVen_wp))
  have hL1 : Arm64AbiLowerSoundTermNoTpidr onExit
      (pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id)
      ctx envCtx cc6_1 (stdoutFmtPadIntegral_hints.frameSize + 144) .sysv stdoutFmtPadIntegral_l1 :=
    (arm64AtomBridge_abiLowerSoundTermNoTpidrWithTailBounds onExit
      rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl ctx
      rustStdCallConvTable cc6_1 stdoutFmtPadIntegral_hints stdoutFmtPadIntegral_l1 envCtx 144 (fun d => d.stackNeed)
      rfl (fun _ h => h) (by decide) hCode hVen stdoutFmtPadIntegral_cert1
      (by intro d hd _; simp only [stdoutFmtPadIntegral_hints, List.mem_cons, List.not_mem_nil, or_false] at hd; subst hd; decide)
      (by intro d hd _; simp only [stdoutFmtPadIntegral_hints, List.mem_cons, List.not_mem_nil, or_false] at hd; subst hd; decide)
      (by
        intro desc calleeCc sig spec hmem hcc hsig hcall
        simp only [stdoutFmtPadIntegral_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
        subst hmem; dsimp only at hcc hsig hcall ⊢
        have hccEq : calleeCc = cc5_1 := Option.some.inj (hcc.symm.trans rfl)
        subst hccEq
        have hsigEq : sig = CallSig.c 5 1 144 .sysv := Option.some.inj (hsig.symm.trans (callConvToCallSig?_cc5_1 _ _))
        subst hsigEq
        refine ⟨rfl, ?_⟩
        have hEq : pl.resolveTarget (.atom { unit := "core", idx := 47 } 0) 0 = pl.atomAddr rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom.id := by simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]; rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; rfl
        rw [hEq]; exact hCallWp spec hcall)
      (by intro d hd; simp [stdoutFmtPadIntegral_hints] at hd)
      (fun d => d.stackNeed)
      (by intro d hd hle; simp only [stdoutFmtPadIntegral_hints, List.mem_cons, List.not_mem_nil, or_false] at hd; subst hd; exact absurd hle (by decide))
      (by intro d hd _; simp only [stdoutFmtPadIntegral_hints, List.mem_cons, List.not_mem_nil, or_false] at hd; subst hd; decide)
      (by
        intro desc calleeCc sig fnPtr spec hmem hcc hsig hcall
        simp only [stdoutFmtPadIntegral_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
        subst hmem; dsimp only at hcc hsig hcall ⊢
        have hccEq : calleeCc = cc3_1 := Option.some.inj (hcc.symm.trans rfl)
        subst hccEq
        have hsigEq : sig = CallSig.c 3 1 256 .sysv := Option.some.inj (hsig.symm.trans (callConvToCallSig?_cc3_1 _ _))
        subst hsigEq
        exact hCallInd fnPtr spec hcall)).forget
  have hRef : FnRefinesTerm arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      stdoutFmtPadIntegral_l2 stdoutFmtPadIntegral_l1 :=
    checkRaise_sound_term arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      stdoutFmtPadIntegral_l1 stdoutFmtPadIntegral_l2 {} (by intro _ _ h; cases h) (by intro _ _ h; cases h)
      stdoutFmtPadIntegral_cert2
  exact Arm64AbiLowerSoundTermNoTpidr.of_refines stdoutFmtPadIntegral_l2_allocas (Entails.rfl) hRef hL1

/-! ## 2. `<u64/usize as core::fmt::Display>::fmt` -/

@[expose] public def displayU64Chunks : List FrameChunk :=
  [.localAlloca 0 32, .saved, .saved, .saved, .pad 8, .saved, .saved]

private theorem displayU64_l2_allocas : displayU64_l2.allocas = displayU64_l1.allocas := rfl

public theorem displayU64_lower_l2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    (hCode : ctx ⊢ CodeAtomLoaded rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom pl)
    (hVen_inner : pl.veneerAt rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id 0x2c = none)
    (hVen_pad : pl.veneerAt rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id 0x48 = none)
    (hCallInner : ∀ spec, envCtx.calls 0 (ccId_gpr 3 1) spec →
      ctx ⊢ FnSpecAt onExit
        (pl.atomAddr rNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy10_fmt_innerAtom.id)
        (V4CallSpec.toCallSpec (CallSig.c 3 1 64 .sysv) spec))
    (hCallPad : ∀ spec, envCtx.calls 1 (ccId_gpr 6 1) spec →
      pl.isUndefWeakTarget (.sym "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral" false) = false ∧
      ctx ⊢ FnSpecAt onExit
        (pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral")
        (V4CallSpec.toCallSpec (CallSig.c 6 1 256 .sysv) spec)) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit
      (pl.atomAddr rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id)
      ctx envCtx cc2_1 336 .sysv (FrameChunksAbLayout 80 displayU64Chunks) displayU64_l2 := by
  have hVen : ctx ⊢ AtomLiveVeneersLoaded
      rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom displayU64_hints pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp)
      (StdoutV4.atomLiveVeneersLoaded_of_allowed _ _ _ [0x2c, 0x48] (by decide)
        (by intro off hoff; simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff; rcases hoff with rfl | rfl; exact hVen_inner; exact hVen_pad))
  have hL1 : Arm64AbiLowerSoundTermNoTpidrWith onExit
      (pl.atomAddr rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id)
      ctx envCtx cc2_1 (displayU64_hints.frameSize + 256) .sysv
      (FrameChunksAbLayout displayU64_hints.frameSize displayU64_hints.chunks) displayU64_l1 :=
    arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit
      rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom pl ctx
      rustStdCallConvTable cc2_1 displayU64_hints displayU64_l1 envCtx 256 (fun d => d.stackNeed)
      rfl (fun _ h => h) (by decide) hCode hVen displayU64_cert1
      (by intro d hd; simp only [displayU64_hints, List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl <;> decide)
      (by
        intro desc calleeCc sig spec hmem hcc hsig hcall
        simp only [displayU64_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl <;> dsimp only at hcc hsig hcall ⊢
        · have hccEq : calleeCc = cc3_1 := Option.some.inj (hcc.symm.trans rfl)
          subst hccEq
          have hsigEq : sig = CallSig.c 3 1 64 .sysv := Option.some.inj (hsig.symm.trans (callConvToCallSig?_cc3_1 _ _))
          subst hsigEq
          refine ⟨rfl, ?_⟩
          have hEq : pl.resolveTarget (.atom { unit := "core", idx := 27 } 0) 0 = pl.atomAddr rNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy10_fmt_innerAtom.id := by simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]; rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; rfl
          rw [hEq]; exact hCallInner spec hcall
        · have hccEq : calleeCc = cc6_1 := Option.some.inj (hcc.symm.trans rfl)
          subst hccEq
          have hsigEq : sig = CallSig.c 6 1 256 .sysv := Option.some.inj (hsig.symm.trans (callConvToCallSig?_cc6_1 _ _))
          subst hsigEq
          have hEq : pl.resolveTarget (.sym "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral" false) 0 = pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral" := by simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]; rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
          rw [hEq]; exact hCallPad spec hcall)
      (by intro d hd; simp [displayU64_hints] at hd)
  have hRef : FnRefinesTerm arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      displayU64_l2 displayU64_l1 :=
    checkRaise_sound_term arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      displayU64_l1 displayU64_l2 {} (by intro _ _ h; cases h) (by intro _ _ h; cases h)
      displayU64_cert2
  exact Arm64AbiLowerSoundTermNoTpidrWith.of_refines displayU64_l2_allocas (Entails.rfl) hRef hL1

end VerifiedLibraries.RustStd
