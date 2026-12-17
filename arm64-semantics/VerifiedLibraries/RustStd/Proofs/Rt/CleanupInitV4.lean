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
public import VerifiedLibraries.RustStd.Generated.Rt.CleanupInitV4

import ProofLib.Core.V4.L2.Raise

/-!
# ProofLib V4 Certificates for `Cleanup` Initialized-STDOUT Path (`CleanupInitV4`)

Certifies L0→L1 (`checkArm64Atom`) and L1→L2 (`checkRaise`) lowering for `rtCleanupClosureAtom`
on the initialized-`STDOUT` path (including static-ELF 4-instruction TLSDESC relaxation and
single-instruction `ADRP`/`.ldst64Lo12` relocations).
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd

open AsmCore Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L2 ProofLib.Arm64.V4

private theorem cleanupInit_ctx_entails_emp (ctx : SepProp) [SepPersistent ctx] : ctx ⊢ emp :=
  affine_elim ctx

public section

theorem rtCleanupClosureInit_lower_l2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx} (dropGlueStack dropStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded
      rNCINvMs0_NtNtCsiKaSbYLw9fL_3std4sync4onceNtB8_4Once9call_onceNCNvNtBc_2rt7cleanup0E0BcAtom pl)
    (hven_ec : pl.veneerAt
      rNCINvMs0_NtNtCsiKaSbYLw9fL_3std4sync4onceNtB8_4Once9call_onceNCNvNtBc_2rt7cleanup0E0BcAtom.id 0xec = none)
    (hven_138 : pl.veneerAt
      rNCINvMs0_NtNtCsiKaSbYLw9fL_3std4sync4onceNtB8_4Once9call_onceNCNvNtBc_2rt7cleanup0E0BcAtom.id 0x138 = none)
    (hven_178 : pl.veneerAt
      rNCINvMs0_NtNtCsiKaSbYLw9fL_3std4sync4onceNtB8_4Once9call_onceNCNvNtBc_2rt7cleanup0E0BcAtom.id 0x178 = none)
    (hven_18c : pl.veneerAt
      rNCINvMs0_NtNtCsiKaSbYLw9fL_3std4sync4onceNtB8_4Once9call_onceNCNvNtBc_2rt7cleanup0E0BcAtom.id 0x18c = none)
    (hSym0 : envCtx.symAddr 0 = pl.atomAddr rNvNtNtCsiKaSbYLw9fL_3std2io5stdio6STDOUTAtomId)
    (hSym1 : envCtx.symAddr 1 = pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0AtomId)
    (hSym2 : envCtx.symAddr 2 = pl.symAddr "_RNvNtNtNtCsiKaSbYLw9fL_3std6thread7current2id2ID" &&& 0xffffffff#64)
    (hCall0 : ∀ spec : V4CallSpec SepProp, envCtx.calls 0 (ccId_gpr 3 1) spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "__aarch64_cas4_acq")
        (V4CallSpec.toCallSpec (CallSig.c 3 1 0 .sysv) spec))
    (hCall1 : ∀ spec : V4CallSpec SepProp, envCtx.calls 1 (ccId_gpr 1 0) spec →
      ctx ⊢ FnSpecAt onExit
        (pl.atomAddr rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtNtNtCsiKaSbYLw9fL_3std2io8buffered10linewriter10LineWriterNtNtBH_5stdio9StdoutRawEEBJAtomId)
        (V4CallSpec.toCallSpec (CallSig.c 1 0 dropGlueStack .sysv) spec))
    (hCall2 : ∀ spec : V4CallSpec SepProp, envCtx.calls 2 (ccId_gpr 2 1) spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "__aarch64_swp4_rel")
        (V4CallSpec.toCallSpec (CallSig.c 2 1 0 .sysv) spec))
    (hCall3 : ∀ spec : V4CallSpec SepProp, envCtx.calls 3 (ccId_gpr 1 0) spec →
      ctx ⊢ FnSpecAt onExit
        (pl.atomAddr rNvNtNtNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix14stack_overflow3imp12drop_handlerAtomId)
        (V4CallSpec.toCallSpec (CallSig.c 1 0 dropStack .sysv) spec)) :
    Arm64AbiLowerSoundTermTpidrWith onExit
      (pl.atomAddr rNCINvMs0_NtNtCsiKaSbYLw9fL_3std4sync4onceNtB8_4Once9call_onceNCNvNtBc_2rt7cleanup0E0BcAtom.id)
      ctx envCtx cc1_0 (96 + Nat.max dropGlueStack dropStack) .sysv
      (FrameChunksAbLayout 96 [.localAlloca 0 32, .saved, .saved, .saved, .localAlloca 1 8, .saved, .saved, .saved, .saved])
      rtCleanupClosureInit_l2 := by
  have hVenLoaded : ctx ⊢ AtomLiveVeneersLoaded
      rNCINvMs0_NtNtCsiKaSbYLw9fL_3std4sync4onceNtB8_4Once9call_onceNCNvNtBc_2rt7cleanup0E0BcAtom
      rtCleanupClosureInit_hints pl :=
    Entails.trans (cleanupInit_ctx_entails_emp ctx)
      (atomLiveVeneersLoaded_of_relocs fun r hmem hk hlive => by
        have hor : r.offset = 0xec ∨ r.offset = 0x138 ∨ r.offset = 0x178 ∨ r.offset = 0x18c :=
          (by decide : ∀ r ∈ rNCINvMs0_NtNtCsiKaSbYLw9fL_3std4sync4onceNtB8_4Once9call_onceNCNvNtBc_2rt7cleanup0E0BcAtom.relocs,
            (r.kind = .call26 ∨ r.kind = .jump26) →
            (∃ b ∈ rtCleanupClosureInit_hints.blocks, b.dead = false ∧ b.off ≤ r.offset ∧ r.offset < b.off + b.insnsLen * 4) →
            r.offset = 0xec ∨ r.offset = 0x138 ∨ r.offset = 0x178 ∨ r.offset = 0x18c) r hmem hk hlive
        rcases hor with h | h | h | h <;> rw [h]
        · exact hven_ec
        · exact hven_138
        · exact hven_178
        · exact hven_18c)
  have hL1 := arm64AtomBridge_abiLowerSoundTermTpidrWith_liveVeneers onExit
    rNCINvMs0_NtNtCsiKaSbYLw9fL_3std4sync4onceNtB8_4Once9call_onceNCNvNtBc_2rt7cleanup0E0BcAtom
    pl ctx rustStdCallConvTable cc1_0 rtCleanupClosureInit_hints rtCleanupClosureInit_l1
    envCtx (Nat.max dropGlueStack dropStack)
    (fun d => if d.sym == 0 then 0 else if d.sym == 1 then dropGlueStack else if d.sym == 2 then 0 else dropStack)
    rfl (fun l hl => hl) hCode hVenLoaded rtCleanupClosureInit_cert1
    (by
      intro d hd
      simp only [rtCleanupClosureInit_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl
      · exact Nat.zero_le _
      · exact Nat.le_max_left _ _
      · exact Nat.zero_le _
      · exact Nat.le_max_right _ _)
    (by
      intro desc calleeCc sig spec hmem hcc hsig hcall
      simp only [rtCleanupClosureInit_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl
      · have hcc' : calleeCc = cc3_1 := Option.some.inj (by simpa [rustStdCallConvTable] using hcc.symm)
        subst hcc'
        have hsig' : sig = CallSig.c 3 1 0 .sysv := by simpa using hsig.symm
        subst hsig'
        refine ⟨by simp [LinkPlacement.isUndefWeakTarget], ?_⟩
        simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase,
          show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        exact hCall0 spec hcall
      · have hcc' : calleeCc = cc1_0 := Option.some.inj (by simpa [rustStdCallConvTable] using hcc.symm)
        subst hcc'
        have hsig' : sig = CallSig.c 1 0 dropGlueStack .sysv := by simpa using hsig.symm
        subst hsig'
        refine ⟨by simp [LinkPlacement.isUndefWeakTarget], ?_⟩
        simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase,
          show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        exact hCall1 spec hcall
      · have hcc' : calleeCc = cc2_1 := Option.some.inj (by simpa [rustStdCallConvTable] using hcc.symm)
        subst hcc'
        have hsig' : sig = CallSig.c 2 1 0 .sysv := by simpa using hsig.symm
        subst hsig'
        refine ⟨by simp [LinkPlacement.isUndefWeakTarget], ?_⟩
        simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase,
          show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        exact hCall2 spec hcall
      · have hcc' : calleeCc = cc1_0 := Option.some.inj (by simpa [rustStdCallConvTable] using hcc.symm)
        subst hcc'
        have hsig' : sig = CallSig.c 1 0 dropStack .sysv := by simpa using hsig.symm
        subst hsig'
        refine ⟨by simp [LinkPlacement.isUndefWeakTarget], ?_⟩
        simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase,
          show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        exact hCall3 spec hcall)
    (by
      intro desc hmem
      simp only [rtCleanupClosureInit_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.add_zero]; rw [hSym0]; rfl
      · simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.add_zero]; rw [hSym0]; rfl
      · simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.add_zero]; rw [hSym0]; rfl
      · simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.add_zero]; rw [hSym0]; rfl
      · simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.add_zero]; rw [hSym0]; rfl
      · simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.add_zero]; rw [hSym1]; rfl)
    (fun d => d.stackNeed)
    (by intro desc hmem; simp [rtCleanupClosureInit_hints] at hmem)
    (by intro desc _ _ _ _ hmem; simp [rtCleanupClosureInit_hints] at hmem)
    (by intro desc hmem; simp [rtCleanupClosureInit_hints] at hmem)
    (by
      intro desc hmem
      simp only [rtCleanupClosureInit_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl
      dsimp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
      rw [hSym2, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.add_zero])
  exact Arm64AbiLowerSoundTermTpidrWith.of_refines (fnLo := rtCleanupClosureInit_l1) rfl
    (cleanupInit_ctx_entails_emp ctx)
    (checkRaise_sound_term arm64V4Arch .erased emp (inferInstance : SepPersistent emp)
      rtCleanupClosureInit_l1 rtCleanupClosureInit_l2 L2Hints.default
      (fun _ _ hmem => nomatch hmem) (fun _ _ hlu => by simp [rawTableLookup, L2Hints.default] at hlu)
      rtCleanupClosureInit_cert2)
    hL1

end

end VerifiedLibraries.RustStd
