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
public import VerifiedLibraries.RustStd.Generated.Io.StdoutFmtWriteV4

set_option autoImplicit false

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L2 ProofLib.Arm64.V4

/-! ## `core::fmt::write` -/

@[expose] public def coreFmtWriteChunks : List FrameChunk :=
  [.localAlloca 0 32, .saved, .saved, .saved, .saved, .saved, .saved,
   .saved, .saved, .saved, .saved]

private theorem coreFmtWrite_l2_allocas : coreFmtWrite_l2.allocas = coreFmtWrite_l1.allocas := rfl

public theorem coreFmtWrite_lower_l2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    (hCode : ctx ⊢ CodeAtomLoaded rNvNtCs2kXltWtc1W_4core3fmt5writeAtom pl)
    (hCallDisp : ∀ fnPtr spec, envCtx.callsInd fnPtr (ccId_gpr 2 1) spec →
      ctx ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec (CallSig.c 2 1 336 .sysv) spec))
    (hCallWriteStr : ∀ fnPtr spec, envCtx.callsInd fnPtr (ccId_gpr 3 1) spec →
      ctx ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec (CallSig.c 3 1 256 .sysv) spec)) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit
      (pl.atomAddr rNvNtCs2kXltWtc1W_4core3fmt5writeAtom.id)
      ctx envCtx cc4_1 448 .sysv (FrameChunksAbLayout 112 coreFmtWriteChunks) coreFmtWrite_l2 := by
  have hVen : ctx ⊢ AtomLiveVeneersLoaded rNvNtCs2kXltWtc1W_4core3fmt5writeAtom coreFmtWrite_hints pl :=
    Entails.trans (Entails.trans (by sep_cancel : ctx ⊢ emp) (atomVeneersLoaded_of_noCallRelocs (by decide)))
      atomLiveVeneersLoaded_of_atomVeneersLoaded
  have hL1 : Arm64AbiLowerSoundTermNoTpidrWith onExit
      (pl.atomAddr rNvNtCs2kXltWtc1W_4core3fmt5writeAtom.id)
      ctx envCtx cc4_1 (coreFmtWrite_hints.frameSize + 336) .sysv
      (FrameChunksAbLayout coreFmtWrite_hints.frameSize coreFmtWrite_hints.chunks) coreFmtWrite_l1 :=
    arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit
      rNvNtCs2kXltWtc1W_4core3fmt5writeAtom pl ctx
      rustStdCallConvTable cc4_1 coreFmtWrite_hints coreFmtWrite_l1 envCtx 336 (fun d => d.stackNeed)
      rfl (fun _ h => h) (by decide) hCode hVen coreFmtWrite_cert1
      (by intro d hd; simp [coreFmtWrite_hints] at hd)
      (by intro d _ _ _ hd; simp [coreFmtWrite_hints] at hd)
      (by intro d hd; simp [coreFmtWrite_hints] at hd)
      (fun d => d.stackNeed)
      (by intro d hd; simp only [coreFmtWrite_hints, List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl <;> decide)
      (by
        intro desc calleeCc sig fnPtr spec hmem hcc hsig hcall
        simp only [coreFmtWrite_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl <;> dsimp only at hcc hsig hcall ⊢
        · have hccEq : calleeCc = cc2_1 := Option.some.inj (hcc.symm.trans rfl)
          subst hccEq
          have hsigEq : sig = CallSig.c 2 1 336 .sysv := Option.some.inj (hsig.symm.trans (callConvToCallSig?_cc2_1 _ _))
          subst hsigEq
          exact hCallDisp fnPtr spec hcall
        · have hccEq : calleeCc = cc3_1 := Option.some.inj (hcc.symm.trans rfl)
          subst hccEq
          have hsigEq : sig = CallSig.c 3 1 256 .sysv := Option.some.inj (hsig.symm.trans (callConvToCallSig?_cc3_1 _ _))
          subst hsigEq
          exact hCallWriteStr fnPtr spec hcall)
  have hRef : FnRefinesTerm arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      coreFmtWrite_l2 coreFmtWrite_l1 :=
    checkRaise_sound_term arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      coreFmtWrite_l1 coreFmtWrite_l2 {} (by intro _ _ h; cases h) (by intro _ _ h; cases h)
      coreFmtWrite_cert2
  exact Arm64AbiLowerSoundTermNoTpidrWith.of_refines coreFmtWrite_l2_allocas (Entails.rfl) hRef hL1

end VerifiedLibraries.RustStd
