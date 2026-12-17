/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Upper
public import VerifiedLibraries.RustStd.Proofs.CcTable
public import VerifiedLibraries.RustStd.Proofs.Float.Dec2FltLemire
public import VerifiedLibraries.RustStd.Generated.Float.Dec2FltFromStrV4
import ProofLib.Core.V4.L2.Raise

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L1 ProofLib.V4.L2 ProofLib.Arm64.V4

private theorem f64FromStr_live_call_offsets :
    ∀ r ∈ f64FromStrAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      isLiveAtomOffset f64FromStr_hints r.offset →
      r.offset = 0x05c ∨ r.offset = 0x104 ∨ r.offset = 0x120 ∨ r.offset = 0x1e0 ∨
      r.offset = 0x1fc ∨ r.offset = 0x2a8 ∨ r.offset = 0x30c ∨ r.offset = 0x350 ∨
      r.offset = 0x374 ∨ r.offset = 0x438 ∨ r.offset = 0x440 := by
  dsimp only [isLiveAtomOffset]
  decide

theorem f64FromStr_lower_l2 (onExit : Arm64.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (envCtx : Arm64EnvCtx) (hpl : Dec2FltLemirePlacement pl)
    (hCode : ctx ⊢ CodeAtomLoaded f64FromStrAtom pl)
    (hParseNum : ∀ spec, envCtx.calls 0 (ccId_sret 2) spec →
      ctx ⊢ FnSpecAt onExit
        (pl.symAddr "_RNvNtNtNtNtCs2kXltWtc1W_4core3num3imp7dec2flt5parse12parse_number")
        (V4CallSpec.toCallSpec (aapcs64SretCallSig 2 16) spec))
    (hCompFloat : ∀ spec, envCtx.calls 1 (ccId_gpr 2 2) spec →
      ctx ⊢ FnSpecAt onExit
        (pl.atomAddr dec2fltComputeFloatAtom.id)
        (V4CallSpec.toCallSpec (CallSig.c 2 2 0 .sysv) spec))
    (hParseDec : ∀ spec, envCtx.calls 2 (ccId_sret 2) spec →
      ctx ⊢ FnSpecAt onExit
        (pl.symAddr "_RNvNtNtNtNtCs2kXltWtc1W_4core3num3imp7dec2flt11decimal_seq17parse_decimal_seq")
        (V4CallSpec.toCallSpec (aapcs64SretCallSig 2 848) spec))
    (hRightShift : ∀ spec, envCtx.calls 3 (ccId_gpr 2 0) spec →
      ctx ⊢ FnSpecAt onExit
        (pl.symAddr "_RNvMs_NtNtNtNtCs2kXltWtc1W_4core3num3imp7dec2flt11decimal_seqNtB4_10DecimalSeq11right_shift")
        (V4CallSpec.toCallSpec (CallSig.c 2 0 16 .sysv) spec))
    (hLeftShift : ∀ spec, envCtx.calls 4 (ccId_gpr 2 0) spec →
      ctx ⊢ FnSpecAt onExit
        (pl.symAddr "_RNvMs_NtNtNtNtCs2kXltWtc1W_4core3num3imp7dec2flt11decimal_seqNtB4_10DecimalSeq10left_shift")
        (V4CallSpec.toCallSpec (CallSig.c 2 0 16 .sysv) spec))
    (hRound : ∀ spec, envCtx.calls 5 (ccId_gpr 1 1) spec →
      ctx ⊢ FnSpecAt onExit
        (pl.symAddr "_RNvMs_NtNtNtNtCs2kXltWtc1W_4core3num3imp7dec2flt11decimal_seqNtB4_10DecimalSeq5round")
        (V4CallSpec.toCallSpec (CallSig.c 1 1 0 .sysv) spec))
    (hPow10F64 : envCtx.symAddr 10 = pl.atomAddr pow10F64_346Atom.id)
    (hIntPow10 : envCtx.symAddr 11 = pl.atomAddr intPow10_0Atom.id)
    (hOneE22 : envCtx.symAddr 12 = pl.atomAddr oneE22Atom.id)
    (hShiftTab : envCtx.symAddr 13 = pl.atomAddr shiftTable32Atom.id) :
    Arm64AbiLowerSoundTermNoTpidrMod16 onExit (pl.atomAddr f64FromStrAtom.id) ctx envCtx
      ccSret2 1728 .sysv (fun _ => 0) f64FromStr_l2 := by
  have hVen : ctx ⊢ AtomLiveVeneersLoaded f64FromStrAtom f64FromStr_hints pl :=
    Entails.trans (by sep_perm : ctx ⊢ ctx ∗ emp)
      (Entails.trans (sepConj_elim_right _ _)
        (atomLiveVeneersLoaded_of_relocs fun r hr hk hl => by
          rcases f64FromStr_live_call_offsets r hr hk hl with
            h | h | h | h | h | h | h | h | h | h | h <;> rw [h]
          · exact hpl.ven_from_str_0x05c
          · exact hpl.ven_from_str_0x104
          · exact hpl.ven_from_str_0x120
          · exact hpl.ven_from_str_0x1e0
          · exact hpl.ven_from_str_0x1fc
          · exact hpl.ven_from_str_0x2a8
          · exact hpl.ven_from_str_0x30c
          · exact hpl.ven_from_str_0x350
          · exact hpl.ven_from_str_0x374
          · exact hpl.ven_from_str_0x438
          · exact hpl.ven_from_str_0x440))
  have hLower1 := arm64AtomBridge_abiLowerSoundTermNoTpidrMod16_liveVeneers onExit
    f64FromStrAtom pl ctx rustStdCallConvTable ccSret2 f64FromStr_hints
    f64FromStr_l1 envCtx rfl (fun _ h => h) (by decide) hCode hVen f64FromStr_cert1
    (by
      intro d cCc sig spec hd hcc hsig hcall
      simp only [f64FromStr_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
      · dsimp only at hcc hsig hcall
        have hlu : rustStdCallConvTable.lookup 52 = some ccSret2 := rfl
        rw [hlu] at hcc; injection hcc with hcce; subst hcce
        simp only [callConvToCallSig?_ccSret2] at hsig
        injection hsig with hsige; subst hsige
        exact ⟨rfl, by simpa [LinkPlacement.resolveTarget] using hParseNum spec hcall⟩
      · dsimp only at hcc hsig hcall
        have hlu : rustStdCallConvTable.lookup 12 = some cc2_2 := rfl
        rw [hlu] at hcc; injection hcc with hcce; subst hcce
        simp only [callConvToCallSig?_cc2_2] at hsig
        injection hsig with hsige; subst hsige
        have hId : ({ unit := "core", idx := 2 } : AtomId) = dec2fltComputeFloatAtom.id := rfl
        refine ⟨rfl, ?_⟩
        simpa [LinkPlacement.resolveTarget, hId] using hCompFloat spec hcall
      · dsimp only at hcc hsig hcall
        have hlu : rustStdCallConvTable.lookup 52 = some ccSret2 := rfl
        rw [hlu] at hcc; injection hcc with hcce; subst hcce
        simp only [callConvToCallSig?_ccSret2] at hsig
        injection hsig with hsige; subst hsige
        exact ⟨rfl, by simpa [LinkPlacement.resolveTarget] using hParseDec spec hcall⟩
      · dsimp only at hcc hsig hcall
        have hlu : rustStdCallConvTable.lookup 10 = some cc2_0 := rfl
        rw [hlu] at hcc; injection hcc with hcce; subst hcce
        simp only [callConvToCallSig?_cc2_0] at hsig
        injection hsig with hsige; subst hsige
        exact ⟨rfl, by simpa [LinkPlacement.resolveTarget] using hRightShift spec hcall⟩
      · dsimp only at hcc hsig hcall
        have hlu : rustStdCallConvTable.lookup 10 = some cc2_0 := rfl
        rw [hlu] at hcc; injection hcc with hcce; subst hcce
        simp only [callConvToCallSig?_cc2_0] at hsig
        injection hsig with hsige; subst hsige
        exact ⟨rfl, by simpa [LinkPlacement.resolveTarget] using hLeftShift spec hcall⟩
      · dsimp only at hcc hsig hcall
        have hlu : rustStdCallConvTable.lookup 6 = some cc1_1 := rfl
        rw [hlu] at hcc; injection hcc with hcce; subst hcce
        simp only [callConvToCallSig?_cc1_1] at hsig
        injection hsig with hsige; subst hsige
        exact ⟨rfl, by simpa [LinkPlacement.resolveTarget] using hRound spec hcall⟩)
    (by
      intro d hd
      simp only [f64FromStr_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl <;>
        (simp [hPow10F64, hIntPow10, hOneE22, hShiftTab, LinkPlacement.resolveTarget]; rfl))
  have hMod : (fun s => (Int.emod (frameChunkAllocaOff f64FromStr_hints.frameSize f64FromStr_hints.chunks s) 16).toNat) =
      (fun _ => 0) := by
    funext s
    cases s with
    | zero => decide
    | succ n =>
      dsimp only [frameChunkAllocaOff, f64FromStr_hints, frameChunkAllocaOffAux]
      split <;> decide
  rw [hMod] at hLower1
  exact Arm64AbiLowerSoundTermNoTpidrMod16.of_refines (fnLo := f64FromStr_l1) rfl (Entails.refl ctx)
    (checkRaise_sound_term arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      f64FromStr_l1 f64FromStr_l2 L2Hints.default
      (fun _ _ h => nomatch h)
      (rawTableConsistent_empty arm64V4Arch) f64FromStr_cert2)
    hLower1

end VerifiedLibraries.RustStd
