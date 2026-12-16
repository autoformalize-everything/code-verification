/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Upper
public import VerifiedLibraries.RustStd.Proofs.CcTable
public import VerifiedLibraries.RustStd.Proofs.Float.Dec2FltBase
public import VerifiedLibraries.RustStd.Generated.Float.Dec2FltParseV4
import ProofLib.Core.V4.L2.Raise

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L1 ProofLib.V4.L2 ProofLib.Arm64.V4

private theorem parseDecimalSeq_live_call_offsets :
    ∀ r ∈ parseDecimalSeqAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      isLiveAtomOffset parseDecimalSeq_hints r.offset →
      r.offset = 0x34 ∨ r.offset = 0x3a0 ∨ r.offset = 0x3b0 := by
  dsimp only [isLiveAtomOffset]
  decide

theorem parseDecimalSeq_lower_l2 (onExit : Arm64.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (envCtx : Arm64EnvCtx)
    (hpl : Dec2FltDecimalPlacement pl)
    (hCode : ctx ⊢ CodeAtomLoaded parseDecimalSeqAtom pl)
    (hMemset : ∀ spec, envCtx.calls 0 (ccId_gpr 3 1) spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "memset") (V4CallSpec.toCallSpec (CallSig.c 3 1 0 .sysv) spec))
    (hMemcpy : ∀ spec, envCtx.calls 1 (ccId_gpr 3 1) spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "memcpy") (V4CallSpec.toCallSpec (CallSig.c 3 1 0 .sysv) spec)) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr parseDecimalSeqAtom.id) ctx envCtx
      ccSret2 848 .sysv parseDecimalSeq_l2 := by
  have hVen : ctx ⊢ AtomLiveVeneersLoaded parseDecimalSeqAtom parseDecimalSeq_hints pl :=
    Entails.trans (by sep_perm : ctx ⊢ ctx ∗ emp)
      (Entails.trans (sepConj_elim_right _ _)
        (atomLiveVeneersLoaded_of_relocs fun r hr hk hl => by
          rcases parseDecimalSeq_live_call_offsets r hr hk hl with h | h | h <;> rw [h]
          · exact hpl.ven_parse_dec_0x34
          · exact hpl.ven_parse_dec_0x3a0
          · exact hpl.ven_parse_dec_0x3b0))
  have hLower1 := arm64AtomBridge_abiLowerSoundTermNoTpidr_liveVeneers onExit
    parseDecimalSeqAtom pl ctx rustStdCallConvTable ccSret2 parseDecimalSeq_hints
    parseDecimalSeq_l1 envCtx rfl (fun _ h => h) (by decide) hCode hVen parseDecimalSeq_cert1
    (by
      intro d cCc sig spec hd hcc hsig hcall
      simp only [parseDecimalSeq_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · dsimp only at hcc hsig hcall
        have hlu : rustStdCallConvTable.lookup 16 = some cc3_1 := rfl
        rw [hlu] at hcc; injection hcc with hcce; subst hcce
        simp only [callConvToCallSig?_cc3_1] at hsig
        injection hsig with hsige; subst hsige
        exact ⟨rfl, by simpa [LinkPlacement.resolveTarget] using hMemset spec hcall⟩
      · dsimp only at hcc hsig hcall
        have hlu : rustStdCallConvTable.lookup 16 = some cc3_1 := rfl
        rw [hlu] at hcc; injection hcc with hcce; subst hcce
        simp only [callConvToCallSig?_cc3_1] at hsig
        injection hsig with hsige; subst hsige
        exact ⟨rfl, by simpa [LinkPlacement.resolveTarget] using hMemcpy spec hcall⟩)
  exact Arm64AbiLowerSoundTermNoTpidr.of_refines (fnLo := parseDecimalSeq_l1) rfl (Entails.refl ctx)
    (checkRaise_sound_term arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      parseDecimalSeq_l1 parseDecimalSeq_l2 L2Hints.default
      (fun _ _ h => nomatch h)
      (rawTableConsistent_empty arm64V4Arch) parseDecimalSeq_cert2)
    hLower1

end VerifiedLibraries.RustStd
