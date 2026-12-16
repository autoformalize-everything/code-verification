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
public import VerifiedLibraries.RustStd.Generated.Float.Flt2DecBigMulPow2V4

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.FloatV4

open AtomSep AtomSep.ObjLink AtomSep.ABI.V2 ProofLib.V4 ProofLib.V4.L2 ProofLib.Arm64.V4
open VerifiedLibraries.RustStd

@[expose] def bigMulPow2_liveAtom : CodeAtom :=
  sliceCodeAtomPrefix rNvMs2_NtNtNtCs2kXltWtc1W_4core3num3imp6bignumNtB5_8Big32x408mul_pow2Atom 428


@[expose] def bigMulPow2_callees : List Arm64AtomCalleeDesc :=
  [{ sym := 0,
     target := AtomSep.ObjLink.TargetRef.sym "memset" false,
     addend := 0,
     ccId := 16,
     stackNeed := 0,
     flavor := AtomSep.AbiFlavor.sysv }]

@[expose] def bigMulPow2_dataRefs : List Arm64DataRefDesc :=
  []

theorem bigMulPow2_lower_l2 (onExit : Arm64.Process.ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded (sliceCodeAtomPrefix rNvMs2_NtNtNtCs2kXltWtc1W_4core3num3imp6bignumNtB5_8Big32x408mul_pow2Atom 428) pl)
    (hVen : ctx ⊢ AtomVeneersLoaded (sliceCodeAtomPrefix rNvMs2_NtNtNtCs2kXltWtc1W_4core3num3imp6bignumNtB5_8Big32x408mul_pow2Atom 428) pl)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ bigMulPow2_callees →
      rustStdCallConvTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc desc.stackNeed desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hDataRefs : ∀ (desc : Arm64DataRefDesc), desc ∈ bigMulPow2_dataRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
        pl.resolveTarget desc.target desc.addend := by intro _ h; cases h) :
    Arm64AbiLowerSoundTermTpidr onExit (pl.atomAddr (sliceCodeAtomPrefix rNvMs2_NtNtNtCs2kXltWtc1W_4core3num3imp6bignumNtB5_8Big32x408mul_pow2Atom 428).id) ctx envCtx cc2_1
      (48) .sysv bigMulPow2_l2 := by
  have hL1 := arm64AtomBridge_abiLowerSoundTermTpidr onExit bigMulPow2_liveAtom pl ctx
    rustStdCallConvTable cc2_1 bigMulPow2_hints bigMulPow2_l1 envCtx
    rfl (fun _ h => h) hCode hVen bigMulPow2_cert1 hCalls hDataRefs
  change Arm64AbiLowerSoundTermTpidr onExit (pl.atomAddr bigMulPow2_liveAtom.id) ctx envCtx cc2_1
    48 .sysv bigMulPow2_l1 at hL1
  exact arm64_lower_of_checkRaise hL1 bigMulPow2_cert2

end VerifiedLibraries.RustStd.FloatV4
