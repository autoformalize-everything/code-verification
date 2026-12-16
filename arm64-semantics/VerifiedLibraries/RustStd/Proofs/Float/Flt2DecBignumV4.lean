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
public import VerifiedLibraries.RustStd.Proofs.Float.Flt2DecV4Common
public import VerifiedLibraries.RustStd.Generated.Float.Flt2DecBignumV4

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.FloatV4

open AtomSep AtomSep.ObjLink AtomSep.ABI.V2 ProofLib.V4 ProofLib.V4.L2 ProofLib.Arm64.V4
open VerifiedLibraries.RustStd

@[expose] def dragonMulPow10_liveAtom : CodeAtom :=
  sliceCodeAtomPrefix rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon9mul_pow10Atom 452


@[expose] def dragonMulPow10_callees : List Arm64AtomCalleeDesc :=
  [{ sym := 0,
     target := AtomSep.ObjLink.TargetRef.sym
                 "_RNvMs2_NtNtNtCs2kXltWtc1W_4core3num3imp6bignumNtB5_8Big32x4010mul_digits"
                 false,
     addend := 0,
     ccId := 16,
     stackNeed := 176,
     flavor := AtomSep.AbiFlavor.sysv },
   { sym := 1,
     target := AtomSep.ObjLink.TargetRef.sym
                 "_RNvMs2_NtNtNtCs2kXltWtc1W_4core3num3imp6bignumNtB5_8Big32x408mul_pow2"
                 false,
     addend := 0,
     ccId := 11,
     stackNeed := 48,
     flavor := AtomSep.AbiFlavor.sysv }]

@[expose] def dragonMulPow10_dataRefs : List Arm64DataRefDesc :=
  [{ sym := 2, target := AtomSep.ObjLink.TargetRef.atom { unit := "core", idx := 170 } 0, addend := 0, symAddend := 0 },
   { sym := 3, target := AtomSep.ObjLink.TargetRef.atom { unit := "core", idx := 171 } 0, addend := 0, symAddend := 0 },
   { sym := 4, target := AtomSep.ObjLink.TargetRef.atom { unit := "core", idx := 172 } 0, addend := 0, symAddend := 0 },
   { sym := 5, target := AtomSep.ObjLink.TargetRef.atom { unit := "core", idx := 173 } 0, addend := 0, symAddend := 0 },
   { sym := 6, target := AtomSep.ObjLink.TargetRef.atom { unit := "core", idx := 174 } 0, addend := 0, symAddend := 0 },
   { sym := 7, target := AtomSep.ObjLink.TargetRef.atom { unit := "core", idx := 175 } 0, addend := 0, symAddend := 0 }]

theorem dragonMulPow10_lower_l2 (onExit : Arm64.Process.ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded (sliceCodeAtomPrefix rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon9mul_pow10Atom 452) pl)
    (hVen : ctx ⊢ AtomVeneersLoaded (sliceCodeAtomPrefix rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon9mul_pow10Atom 452) pl)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ dragonMulPow10_callees →
      rustStdCallConvTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc desc.stackNeed desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ dragonMulPow10_dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ h; cases h) :
    Arm64AbiLowerSoundTermTpidr onExit (pl.atomAddr (sliceCodeAtomPrefix rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon9mul_pow10Atom 452).id) ctx envCtx cc2_1
      (208) .sysv dragonMulPow10_l2 := by
  have hL1 := arm64AtomBridge_abiLowerSoundTermTpidr onExit dragonMulPow10_liveAtom pl ctx
    rustStdCallConvTable cc2_1 dragonMulPow10_hints dragonMulPow10_l1 envCtx
    rfl (fun _ h => h) hCode hVen dragonMulPow10_cert1 hCalls hDataRefs
  change Arm64AbiLowerSoundTermTpidr onExit (pl.atomAddr dragonMulPow10_liveAtom.id) ctx envCtx cc2_1
    208 .sysv dragonMulPow10_l1 at hL1
  exact arm64_lower_of_checkRaise hL1 dragonMulPow10_cert2

end VerifiedLibraries.RustStd.FloatV4
