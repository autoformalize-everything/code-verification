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
public import VerifiedLibraries.RustStd.Generated.Rt.StackOverflowMakeV4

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

private theorem makeMain_ctx_entails_emp (ctx : SepProp) [SepPersistent ctx] : ctx ⊢ emp :=
  affine_elim ctx

public section

theorem makeHandlerMain_lower_l2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    (hCode : ctx ⊢ CodeAtomLoaded
      rNvNtNtNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix14stack_overflow3imp12make_handlerAtom pl)
    (hven_c8 : pl.veneerAt
      rNvNtNtNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix14stack_overflow3imp12make_handlerAtom.id 0xc8 = none)
    (hven_dc : pl.veneerAt
      rNvNtNtNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix14stack_overflow3imp12make_handlerAtom.id 0xdc = none)
    (hven_110 : pl.veneerAt
      rNvNtNtNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix14stack_overflow3imp12make_handlerAtom.id 0x110 = none)
    (hven_128 : pl.veneerAt
      rNvNtNtNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix14stack_overflow3imp12make_handlerAtom.id 0x128 = none)
    (hven_148 : pl.veneerAt
      rNvNtNtNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix14stack_overflow3imp12make_handlerAtom.id 0x148 = none)
    (hSym0 : envCtx.symAddr 0 =
      pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0AtomId)
    (hCall0 : ∀ spec : V4CallSpec SepProp, envCtx.calls 0 (ccId_gpr 2 1) spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "sigaltstack")
        (V4CallSpec.toCallSpec (CallSig.c 2 1 48 .sysv) spec))
    (hCall1 : ∀ spec : V4CallSpec SepProp, envCtx.calls 1 (ccId_gpr 1 1) spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "getauxval")
        (V4CallSpec.toCallSpec (CallSig.c 1 1 32 .sysv) spec))
    (hCall2 : ∀ spec : V4CallSpec SepProp, envCtx.calls 2 (ccId_gpr 6 1) spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "mmap")
        (V4CallSpec.toCallSpec (CallSig.c 6 1 64 .sysv) spec))
    (hCall3 : ∀ spec : V4CallSpec SepProp, envCtx.calls 3 (ccId_gpr 3 1) spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "mprotect")
        (V4CallSpec.toCallSpec (CallSig.c 3 1 48 .sysv) spec)) :
    Arm64AbiLowerSoundTermNoTpidrWithMin onExit
      (pl.atomAddr rNvNtNtNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix14stack_overflow3imp12make_handlerAtom.id)
      ctx envCtx cc1_1 208 .sysv
      (FrameChunksAbLayoutMin 208 144
        [.localAlloca 0 24, .pad 72, .saved, .saved, .saved, .pad 8, .saved, .saved])
      makeHandlerMain_l2 := by
  have hVenLoaded : ctx ⊢ AtomLiveVeneersLoaded
      rNvNtNtNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix14stack_overflow3imp12make_handlerAtom
      makeHandlerMain_hints pl :=
    Entails.trans (makeMain_ctx_entails_emp ctx)
      (atomLiveVeneersLoaded_of_relocs fun r hmem hk hlive => by
        have hor : r.offset = 0xc8 ∨ r.offset = 0xdc ∨ r.offset = 0x110 ∨
            r.offset = 0x128 ∨ r.offset = 0x148 :=
          (by decide : ∀ r ∈ rNvNtNtNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix14stack_overflow3imp12make_handlerAtom.relocs,
            (r.kind = .call26 ∨ r.kind = .jump26) →
            (∃ b ∈ makeHandlerMain_hints.blocks, b.dead = false ∧ b.off ≤ r.offset ∧ r.offset < b.off + b.insnsLen * 4) →
            r.offset = 0xc8 ∨ r.offset = 0xdc ∨ r.offset = 0x110 ∨
            r.offset = 0x128 ∨ r.offset = 0x148) r hmem hk hlive
        rcases hor with h | h | h | h | h <;> rw [h]
        · exact hven_c8
        · exact hven_dc
        · exact hven_110
        · exact hven_128
        · exact hven_148)
  have hL1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_minSp_liveVeneers onExit
    rNvNtNtNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix14stack_overflow3imp12make_handlerAtom
    pl ctx rustStdCallConvTable cc1_1 makeHandlerMain_hints makeHandlerMain_l1
    envCtx 64 (fun d => if d.sym == 1 then 32 else if d.sym == 3 then 48 else d.stackNeed)
    rfl (fun l hl => hl) (by decide) hCode hVenLoaded makeHandlerMain_cert1
    (by
      intro d hd
      simp only [makeHandlerMain_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl <;> decide)
    (by
      intro desc calleeCc sig spec hmem hcc hsig hcall
      simp only [makeHandlerMain_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl
      · have hcc' : calleeCc = cc2_1 := Option.some.inj (by simpa [rustStdCallConvTable] using hcc.symm)
        subst hcc'
        have hsig' : sig = CallSig.c 2 1 48 .sysv := by simpa using hsig.symm
        subst hsig'
        refine ⟨by simp [LinkPlacement.isUndefWeakTarget], ?_⟩
        simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase,
          show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        exact hCall0 spec hcall
      · have hcc' : calleeCc = cc1_1 := Option.some.inj (by simpa [rustStdCallConvTable] using hcc.symm)
        subst hcc'
        have hsig' : sig = CallSig.c 1 1 32 .sysv := by simpa using hsig.symm
        subst hsig'
        refine ⟨by simp [LinkPlacement.isUndefWeakTarget], ?_⟩
        simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase,
          show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        exact hCall1 spec hcall
      · have hcc' : calleeCc = cc6_1 := Option.some.inj (by simpa [rustStdCallConvTable] using hcc.symm)
        subst hcc'
        have hsig' : sig = CallSig.c 6 1 64 .sysv := by simpa using hsig.symm
        subst hsig'
        refine ⟨by simp [LinkPlacement.isUndefWeakTarget], ?_⟩
        simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase,
          show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        exact hCall2 spec hcall
      · have hcc' : calleeCc = cc3_1 := Option.some.inj (by simpa [rustStdCallConvTable] using hcc.symm)
        subst hcc'
        have hsig' : sig = CallSig.c 3 1 48 .sysv := by simpa using hsig.symm
        subst hsig'
        refine ⟨by simp [LinkPlacement.isUndefWeakTarget], ?_⟩
        simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase,
          show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        exact hCall3 spec hcall)
    (by
      intro desc hmem
      simp only [makeHandlerMain_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl <;>
        (simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.add_zero]; rw [hSym0]; rfl))
    (fun d => d.stackNeed)
    (by intro desc hmem; simp [makeHandlerMain_hints] at hmem)
    (by intro desc _ _ _ _ hmem; simp [makeHandlerMain_hints] at hmem)
    (by intro desc hmem; simp [makeHandlerMain_hints] at hmem)
    (by intro desc hmem; simp [makeHandlerMain_hints] at hmem)
  exact Arm64AbiLowerSoundTermNoTpidrWithMin.of_refines (fnLo := makeHandlerMain_l1) rfl
    (makeMain_ctx_entails_emp ctx)
    (checkRaise_sound_term arm64V4Arch .erased emp (inferInstance : SepPersistent emp)
      makeHandlerMain_l1 makeHandlerMain_l2 L2Hints.default
      (fun _ _ hmem => nomatch hmem) (fun _ _ hlu => by simp [rawTableLookup, L2Hints.default] at hlu)
      makeHandlerMain_cert2)
    hL1

end

end VerifiedLibraries.RustStd
