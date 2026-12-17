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
public import VerifiedLibraries.RustStd.Generated.Rt.StackOverflowActiveV4

import ProofLib.Core.V4.L2.Raise

set_option autoImplicit false

namespace VerifiedLibraries.RustStd

open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open AtomSep.ABI.V2
open ProofLib.V4
open ProofLib.V4.L2
open ProofLib.Arm64.V4

private theorem dropActive_ctx_entails_emp (ctx : SepProp) [SepPersistent ctx] : ctx ⊢ emp :=
  affine_elim ctx

public section

theorem dropHandlerActive_lower_l2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    (hCode : ctx ⊢ CodeAtomLoaded
      rNvNtNtNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix14stack_overflow3imp12drop_handlerAtom pl)
    (hGot : ctx ⊢ GotSlotFrozen pl
      (.sym "_RNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count18GLOBAL_PANIC_COUNT" false))
    (hven_28 : pl.veneerAt
      rNvNtNtNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix14stack_overflow3imp12drop_handlerAtom.id 0x28 = none)
    (hven_58 : pl.veneerAt
      rNvNtNtNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix14stack_overflow3imp12drop_handlerAtom.id 0x58 = none)
    (hven_64 : pl.veneerAt
      rNvNtNtNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix14stack_overflow3imp12drop_handlerAtom.id 0x64 = none)
    (hven_68 : pl.veneerAt
      rNvNtNtNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix14stack_overflow3imp12drop_handlerAtom.id 0x68 = none)
    (hven_84 : pl.veneerAt
      rNvNtNtNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix14stack_overflow3imp12drop_handlerAtom.id 0x84 = none)
    (hven_c8 : pl.veneerAt
      rNvNtNtNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix14stack_overflow3imp12drop_handlerAtom.id 0xc8 = none)
    (hven_2d4 : pl.veneerAt
      rNvNtNtNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix14stack_overflow3imp12drop_handlerAtom.id 0x2d4 = none)
    (hSym0 : envCtx.symAddr 0 =
      pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0AtomId)
    (hSym1 : envCtx.symAddr 1 =
      pl.gotSlot (.sym "_RNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count18GLOBAL_PANIC_COUNT" false))
    (hCall0 : ∀ spec : V4CallSpec SepProp, envCtx.calls 0 (ccId_gpr 1 1) spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "getauxval")
        (V4CallSpec.toCallSpec (CallSig.c 1 1 32 .sysv) spec))
    (hCall1 : ∀ spec : V4CallSpec SepProp, envCtx.calls 1 (ccId_gpr 2 1) spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "sigaltstack")
        (V4CallSpec.toCallSpec (CallSig.c 2 1 48 .sysv) spec))
    (hCall2 : ∀ spec : V4CallSpec SepProp, envCtx.calls 2 (ccId_gpr 2 1) spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "munmap")
        (V4CallSpec.toCallSpec (CallSig.c 2 1 64 .sysv) spec))
    (hCall3 : ∀ spec : V4CallSpec SepProp, envCtx.calls 3 (ccId_gpr 0 1) spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "__errno_location")
        (V4CallSpec.toCallSpec (CallSig.c 0 1 0 .sysv) spec))
    (hCall4 : ∀ spec : V4CallSpec SepProp, envCtx.calls 4 (ccId_gpr 3 1) spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "__aarch64_cas4_acq")
        (V4CallSpec.toCallSpec (CallSig.c 3 1 0 .sysv) spec))
    (hCall5 : ∀ spec : V4CallSpec SepProp, envCtx.calls 5 (ccId_gpr 3 1) spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "__aarch64_cas8_acq")
        (V4CallSpec.toCallSpec (CallSig.c 3 1 0 .sysv) spec))
    (hCall6 : ∀ spec : V4CallSpec SepProp, envCtx.calls 6 (ccId_gpr 2 1) spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "__aarch64_swp4_rel")
        (V4CallSpec.toCallSpec (CallSig.c 2 1 0 .sysv) spec)) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit
      (pl.atomAddr rNvNtNtNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix14stack_overflow3imp12drop_handlerAtom.id)
      ctx envCtx cc1_0 304 .sysv
      (FrameChunksAbLayout 240
        [.pad 8, .localAlloca 0 24, .pad 56, .localAlloca 1 24, .pad 48,
         .saved, .saved, .saved, .saved, .saved, .saved, .saved, .saved, .saved, .saved])
      dropHandlerActive_l2 := by
  have hVenLoaded : ctx ⊢ AtomLiveVeneersLoaded
      rNvNtNtNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix14stack_overflow3imp12drop_handlerAtom
      dropHandlerActive_hints pl :=
    Entails.trans (dropActive_ctx_entails_emp ctx)
      (atomLiveVeneersLoaded_of_relocs fun r hmem hk hlive => by
        have hor : r.offset = 0x28 ∨ r.offset = 0x58 ∨ r.offset = 0x64 ∨
            r.offset = 0x68 ∨ r.offset = 0x84 ∨ r.offset = 0xc8 ∨ r.offset = 0x2d4 :=
          (by decide : ∀ r ∈ rNvNtNtNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix14stack_overflow3imp12drop_handlerAtom.relocs,
            (r.kind = .call26 ∨ r.kind = .jump26) →
            (∃ b ∈ dropHandlerActive_hints.blocks, b.dead = false ∧ b.off ≤ r.offset ∧ r.offset < b.off + b.insnsLen * 4) →
            r.offset = 0x28 ∨ r.offset = 0x58 ∨ r.offset = 0x64 ∨
            r.offset = 0x68 ∨ r.offset = 0x84 ∨ r.offset = 0xc8 ∨ r.offset = 0x2d4) r hmem hk hlive
        rcases hor with h | h | h | h | h | h | h <;> rw [h]
        · exact hven_28
        · exact hven_58
        · exact hven_64
        · exact hven_68
        · exact hven_84
        · exact hven_c8
        · exact hven_2d4)
  have hL1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit
    rNvNtNtNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix14stack_overflow3imp12drop_handlerAtom
    pl ctx rustStdCallConvTable cc1_0 dropHandlerActive_hints dropHandlerActive_l1
    envCtx 64 (fun d => if d.sym == 0 then 32 else d.stackNeed)
    rfl (fun l hl => hl) (by decide) hCode hVenLoaded dropHandlerActive_cert1
    (by
      intro d hd
      simp only [dropHandlerActive_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    (by
      intro desc calleeCc sig spec hmem hcc hsig hcall
      simp only [dropHandlerActive_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have hcc' : calleeCc = cc1_1 := Option.some.inj (by simpa [rustStdCallConvTable] using hcc.symm)
        subst hcc'
        have hsig' : sig = CallSig.c 1 1 32 .sysv := by simpa using hsig.symm
        subst hsig'
        refine ⟨by simp [LinkPlacement.isUndefWeakTarget], ?_⟩
        simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase,
          show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        exact hCall0 spec hcall
      · have hcc' : calleeCc = cc2_1 := Option.some.inj (by simpa [rustStdCallConvTable] using hcc.symm)
        subst hcc'
        have hsig' : sig = CallSig.c 2 1 48 .sysv := by simpa using hsig.symm
        subst hsig'
        refine ⟨by simp [LinkPlacement.isUndefWeakTarget], ?_⟩
        simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase,
          show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        exact hCall1 spec hcall
      · have hcc' : calleeCc = cc2_1 := Option.some.inj (by simpa [rustStdCallConvTable] using hcc.symm)
        subst hcc'
        have hsig' : sig = CallSig.c 2 1 64 .sysv := by simpa using hsig.symm
        subst hsig'
        refine ⟨by simp [LinkPlacement.isUndefWeakTarget], ?_⟩
        simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase,
          show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        exact hCall2 spec hcall
      · have hcc' : calleeCc = cc0_1 := Option.some.inj (by simpa [rustStdCallConvTable] using hcc.symm)
        subst hcc'
        have hsig' : sig = CallSig.c 0 1 0 .sysv := by simpa using hsig.symm
        subst hsig'
        refine ⟨by simp [LinkPlacement.isUndefWeakTarget], ?_⟩
        simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase,
          show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        exact hCall3 spec hcall
      · have hcc' : calleeCc = cc3_1 := Option.some.inj (by simpa [rustStdCallConvTable] using hcc.symm)
        subst hcc'
        have hsig' : sig = CallSig.c 3 1 0 .sysv := by simpa using hsig.symm
        subst hsig'
        refine ⟨by simp [LinkPlacement.isUndefWeakTarget], ?_⟩
        simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase,
          show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        exact hCall4 spec hcall
      · have hcc' : calleeCc = cc3_1 := Option.some.inj (by simpa [rustStdCallConvTable] using hcc.symm)
        subst hcc'
        have hsig' : sig = CallSig.c 3 1 0 .sysv := by simpa using hsig.symm
        subst hsig'
        refine ⟨by simp [LinkPlacement.isUndefWeakTarget], ?_⟩
        simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase,
          show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        exact hCall5 spec hcall
      · have hcc' : calleeCc = cc2_1 := Option.some.inj (by simpa [rustStdCallConvTable] using hcc.symm)
        subst hcc'
        have hsig' : sig = CallSig.c 2 1 0 .sysv := by simpa using hsig.symm
        subst hsig'
        refine ⟨by simp [LinkPlacement.isUndefWeakTarget], ?_⟩
        simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase,
          show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        exact hCall6 spec hcall)
    (by
      intro desc hmem
      simp only [dropHandlerActive_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl <;>
        (simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.add_zero]; rw [hSym0]; rfl))
    (fun d => d.stackNeed)
    (by intro desc hmem; simp [dropHandlerActive_hints] at hmem)
    (by intro desc _ _ _ _ hmem; simp [dropHandlerActive_hints] at hmem)
    (by
      intro desc hmem
      simp only [dropHandlerActive_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl
      refine ⟨?_, hGot⟩
      rw [hSym1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero])
    (by intro desc hmem; simp [dropHandlerActive_hints] at hmem)
  exact Arm64AbiLowerSoundTermNoTpidrWith.of_refines (fnLo := dropHandlerActive_l1) rfl
    (dropActive_ctx_entails_emp ctx)
    (checkRaise_sound_term arm64V4Arch .erased emp (inferInstance : SepPersistent emp)
      dropHandlerActive_l1 dropHandlerActive_l2 L2Hints.default
      (fun _ _ hmem => nomatch hmem) (fun _ _ hlu => by simp [rawTableLookup, L2Hints.default] at hlu)
      dropHandlerActive_cert2)
    hL1

end

end VerifiedLibraries.RustStd
