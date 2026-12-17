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
public import VerifiedLibraries.RustStd.Generated.Io.StdinReadToEndV4

/-!
# ProofLib V4 Certificate for `<Stdin as Read>::read_to_end` (`VerifiedLibraries.RustStd.Proofs.Io.StdinReadToEndV4`)
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L1 ProofLib.Arm64.V4

abbrev stdinReadToEndAtomV4 : CodeAtom :=
  rNvXs3_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_5StdinNtB7_4Read11read_to_endAtom

abbrev stdinReadToEndBufReaderAtomIdV4 : AtomId :=
  rNvXs3_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufreaderINtB5_9BufReaderNtNtB9_5stdio8StdinRawENtB9_4Read11read_to_endBbAtomId

abbrev stdinReadToEndPanicSymV4 : String :=
  "_RNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count18GLOBAL_PANIC_COUNT"

private theorem stdinReadToEnd_live_any {off : Nat} (h : isLiveAtomOffset stdinReadToEnd_hints off) :
    (stdinReadToEnd_hints.blocks.any fun b =>
      !b.dead && decide (b.off ≤ off ∧ off < b.off + b.insnsLen * 4)) = true := by
  rcases h with ⟨b, hb, hd, hlo, hhi⟩
  exact List.any_eq_true.mpr ⟨b, hb, by simp [hd, hlo, hhi]⟩

private theorem stdinReadToEnd_live_call_off :
    ∀ r ∈ stdinReadToEndAtomV4.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      (stdinReadToEnd_hints.blocks.any fun b =>
        !b.dead && decide (b.off ≤ r.offset ∧ r.offset < b.off + b.insnsLen * 4)) = true →
      r.offset = 0x28 ∨ r.offset = 0x58 ∨ r.offset = 0x7c := by
  decide

theorem stdinReadToEnd_lower_l2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    (brStackNeed : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded stdinReadToEndAtomV4 pl)
    (hVenCas : pl.veneerAt stdinReadToEndAtomV4.id 0x28 = none)
    (hVenBr : pl.veneerAt stdinReadToEndAtomV4.id 0x58 = none)
    (hVenSwp : pl.veneerAt stdinReadToEndAtomV4.id 0x7c = none)
    (hGotPanic : envCtx.symAddr 3 = pl.gotSlot (.sym stdinReadToEndPanicSymV4 false) ∧
      (ctx ⊢ GotSlotFrozen pl (.sym stdinReadToEndPanicSymV4 false)))
    (hCas : ∀ spec : V4CallSpec SepProp, envCtx.calls 0 (ccId_gpr 3 1) spec →
      pl.isUndefWeakTarget (.sym "__aarch64_cas4_acq" false) = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.symAddr "__aarch64_cas4_acq")
        (V4CallSpec.toCallSpec (CallSig.c 3 1 0 .sysv) spec)))
    (hBr : ∀ spec : V4CallSpec SepProp, envCtx.calls 1 (ccId_gpr 2 2) spec →
      pl.isUndefWeakTarget (.atom stdinReadToEndBufReaderAtomIdV4 0) = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.atomAddr stdinReadToEndBufReaderAtomIdV4)
        (V4CallSpec.toCallSpec (CallSig.c 2 2 brStackNeed .sysv) spec)))
    (hSwp : ∀ spec : V4CallSpec SepProp, envCtx.calls 2 (ccId_gpr 2 1) spec →
      pl.isUndefWeakTarget (.sym "__aarch64_swp4_rel" false) = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.symAddr "__aarch64_swp4_rel")
        (V4CallSpec.toCallSpec (CallSig.c 2 1 0 .sysv) spec))) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr stdinReadToEndAtomV4.id) ctx envCtx
      cc2_2 (64 + brStackNeed) .sysv stdinReadToEnd_l2 := by
  have hVen : ctx ⊢ AtomLiveVeneersLoaded stdinReadToEndAtomV4 stdinReadToEnd_hints pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp) <| atomLiveVeneersLoaded_of_relocs fun r hr hk hlive => by
      rcases stdinReadToEnd_live_call_off r hr hk (stdinReadToEnd_live_any hlive) with h | h | h <;> rw [h]
      · exact hVenCas
      · exact hVenBr
      · exact hVenSwp
  let cStack : Arm64AtomCalleeDesc → Nat := fun d => if d.sym == 1 then brStackNeed else 0
  have h1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit stdinReadToEndAtomV4 pl ctx
    rustStdCallConvTable cc2_2 stdinReadToEnd_hints stdinReadToEnd_l1 envCtx
    brStackNeed cStack
    rfl (fun _ h => h) rfl hCode hVen stdinReadToEnd_cert1
    (fun d hd => by
      simp only [stdinReadToEnd_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl <;> simp [cStack])
    (fun desc calleeCc sig spec hmem hcc hsig hcall => by
      simp only [stdinReadToEnd_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl
      · have hccEq : calleeCc = cc3_1 := Option.some.inj hcc.symm
        subst hccEq
        have hsigEq : CallSig.c 3 1 0 .sysv = sig := by simpa [cStack] using hsig
        subst hsigEq
        simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hCas spec hcall
      · have hccEq : calleeCc = cc2_2 := Option.some.inj hcc.symm
        subst hccEq
        have hsigEq : CallSig.c 2 2 brStackNeed .sysv = sig := by simpa [cStack] using hsig
        subst hsigEq
        have hid : ({ unit := "std", idx := 71 } : AtomId) = stdinReadToEndBufReaderAtomIdV4 := rfl
        simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, hid] using hBr spec hcall
      · have hccEq : calleeCc = cc2_1 := Option.some.inj hcc.symm
        subst hccEq
        have hsigEq : CallSig.c 2 1 0 .sysv = sig := by simpa [cStack] using hsig
        subst hsigEq
        simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hSwp spec hcall)
    (hGotPairs := fun desc hd => by
      simp only [stdinReadToEnd_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl
      simpa [stdinReadToEndPanicSymV4] using hGotPanic)
  have h1' := Arm64AbiLowerSoundTermNoTpidrWith.forget h1
  have hPers : arm64V4Arch.logic.Persistent (emp : SepProp) := (inferInstance : SepPersistent emp)
  have href := ProofLib.V4.L2.checkRaise_sound_term arm64V4Arch .erased emp
    hPers stdinReadToEnd_l1 stdinReadToEnd_l2 ProofLib.V4.L2.L2Hints.default
    (fun _ _ h => by cases h) (fun _ _ h => by cases h)
    stdinReadToEnd_cert2
  have hfs : stdinReadToEnd_hints.frameSize = 64 := rfl
  rw [hfs] at h1'
  exact Arm64AbiLowerSoundTermNoTpidr.of_refines (fnLo := stdinReadToEnd_l1) rfl (by sep_cancel : ctx ⊢ emp) href h1'

end VerifiedLibraries.RustStd

end
