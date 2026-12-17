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
public import VerifiedLibraries.RustStd.Generated.Float.Flt2DecDragonV4
/-!
# V4 L2 IR & Lowering Certificate for `dragon::format_shortest`
(`VerifiedLibraries.RustStd.Proofs.Float.Flt2DecDragonV4`)

Exports `@[expose] def dragon_callees`, `@[expose] def dragon_l2`, and `dragon_lower_l2`
(certified by generated sharded Cert 1 + Cert 2 `checkRaise` in `Generated/Float/Flt2DecDragonV4`,
zero `tpidrOwn`, zero `SepNoTpidr`).
-/

set_option autoImplicit false
set_option maxRecDepth 100000

public section

namespace VerifiedLibraries.RustStd.FloatV4

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2 ProofLib.V4 ProofLib.Arm64.V4
open VerifiedLibraries.RustStd

@[expose] def dragon_liveAtom : CodeAtom :=
  sliceCodeAtomPrefix
    rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon15format_shortestAtom 0xa30


@[expose] def dragon_callees : List Arm64AtomCalleeDesc := [
  { sym := 0
    target := .sym "_RNvMs2_NtNtNtCs2kXltWtc1W_4core3num3imp6bignumNtB5_8Big32x408mul_pow2" false
    ccId := ccId_gpr 2 1
    stackNeed := 48 },
  { sym := 1
    target := .sym "_RNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon9mul_pow10" false
    ccId := ccId_gpr 2 1
    stackNeed := 208 },
  { sym := 2
    target := .sym "memset" false
    ccId := ccId_gpr 3 1
    stackNeed := 0 }
]

private theorem dragon_l1_noTls : fnUsesTlsBase dragon_l1 = false := by
  decide +kernel

theorem dragon_lower_l2
    (onExit : Arm64.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctx : SepProp) [hPers : SepPersistent ctx]
    (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded
      (sliceCodeAtomPrefix rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon15format_shortestAtom 0xa30) pl)
    (hVen : ctx ⊢ AtomVeneersLoaded
      (sliceCodeAtomPrefix rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon15format_shortestAtom 0xa30) pl)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ dragon_callees →
      rustStdCallConvTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc desc.stackNeed desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec))) :
    Arm64AbiLowerSoundTermNoTpidr onExit
      (pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy6dragon15format_shortestAtom.id)
      ctx envCtx ccSret3 1712 .sysv dragon_l2 := by
  have hL1 : Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr dragon_liveAtom.id)
      ctx envCtx ccSret3 1712 .sysv dragon_l1 :=
    arm64AtomBridge_abiLowerSoundTermNoTpidr_noTls onExit dragon_liveAtom pl ctx
      rustStdCallConvTable ccSret3 dragon_hints dragon_l1 envCtx
      rfl (fun _ h => h) dragon_l1_noTls hCode hVen dragon_cert1 hCalls
  have hRef : ProofLib.V4.FnRefinesTerm arm64V4Arch .erased ctx hPers
      dragon_l2 dragon_l1 :=
    ProofLib.V4.L2.checkRaise_sound_term arm64V4Arch .erased ctx hPers
      dragon_l1 dragon_l2 ProofLib.V4.L2.L2Hints.default
      (ProofLib.V4.L2.rodataCtxOk_nil arm64V4Arch ctx) (by intro _ _ h; cases h) dragon_cert2
  exact Arm64AbiLowerSoundTermNoTpidr.of_refines (fnHi := dragon_l2) (fnLo := dragon_l1)
    rfl Entails.rfl hRef hL1

end VerifiedLibraries.RustStd.FloatV4

end
