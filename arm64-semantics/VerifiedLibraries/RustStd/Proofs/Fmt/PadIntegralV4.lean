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
public import VerifiedLibraries.RustStd.Generated.Fmt.PadIntegralV4
import ProofLib.Core.V4.L2.Raise

/-!
# ProofLib V4 Certificates for `Formatter::pad_integral` & Full `write_prefix` (`PadIntegralV4`)

Kernel-checked Cert 1 (`checkArm64Atom`) and Cert 2 (`checkRaise`) certificates for:
- `rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom` (full, with
  `BLR` `write_char` + `BR` tail-call `write_str`)
- `rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom` (unpadded paths,
  `deadOffsets := [0xe4, 0xfc, 0x208, 0x234]`, with live veneer `0x88` and `BR` tail-call `write_str`)

Exports only `writePrefixFull_l2`, `writePrefixFull_lower_l2`, `padIntegral_l2`, and `padIntegral_lower_l2`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open ProofLib.V4 ProofLib.Arm64.V4

public section

end

public section

end

private theorem writePrefixFull_noTls : fnUsesTlsBase writePrefixFull_l1 = false := by
  decide +kernel

private theorem writePrefixFull_noRelocs :
    ∀ r ∈ rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) → False := by
  decide +kernel

private theorem padIntegral_noTls : fnUsesTlsBase padIntegral_l1 = false := by
  decide +kernel

private theorem padIntegral_live_relocs :
    ∀ r ∈ rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) →
      (padIntegral_hints.blocks.any fun b =>
        !b.dead && decide (b.off ≤ r.offset ∧ r.offset < b.off + b.insnsLen * 4)) = true →
      r.offset = 0x88 := by
  decide +kernel

public section

theorem writePrefixFull_lower_l2
    {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (maxCalleeStack writeCharStack writeStrStack : Nat)
    (hCharLe : writeCharStack ≤ maxCalleeStack)
    (hStrLe : writeStrStack ≤ 48 + maxCalleeStack)
    (hCode : ctx ⊢ CodeAtomLoaded
      rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl)
    (hCallsChar : ∀ (sig : AtomSep.ABI.V2.CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      callConvToCallSig? cc2_1 writeCharStack .sysv = some sig →
      envCtx.callsInd fnPtr (ccId_gpr 2 1) spec →
      ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec))
    (hCallsStr : ∀ (sig : AtomSep.ABI.V2.CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      callConvToCallSig? cc3_1 writeStrStack .sysv = some sig →
      envCtx.callsInd fnPtr (ccId_gpr 3 1) spec →
      ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec)) :
    Arm64AbiLowerSoundTermNoTpidr onExit
      (pl.atomAddr rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom.id)
      ctx envCtx cc5_1 (48 + maxCalleeStack) .sysv writePrefixFull_l2 := by
  have hVen : ctx ⊢ AtomLiveVeneersLoaded
      rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom
      writePrefixFull_hints pl :=
    Entails.trans (affine_elim ctx) (atomLiveVeneersLoaded_of_relocs fun r hr hkind _ =>
      False.elim (writePrefixFull_noRelocs r hr hkind))
  have hL1 := (arm64AtomBridge_abiLowerSoundTermNoTpidrWithTailBounds onExit
    rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl ctx
    rustStdCallConvTable cc5_1 writePrefixFull_hints writePrefixFull_l1 envCtx
    maxCalleeStack (fun d => d.stackNeed) rfl (fun _ h => h) writePrefixFull_noTls
    hCode hVen writePrefixFull_cert1
    (fun _ h => by cases h)
    (fun _ h => by cases h)
    (fun _ _ _ _ h => by cases h)
    (fun _ h => by cases h)
    (indCalleeStack := fun d => if d.ccId == ccId_gpr 2 1 then writeCharStack else writeStrStack)
    (hIndStackLe := fun d hMem hLe0 => by
      simp only [writePrefixFull_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl
      · simpa [ccId_gpr] using hCharLe
      · simp [writePrefixFull_hints] at hLe0)
    (hTailIndStackLe := fun d hMem _ => by
      simp only [writePrefixFull_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl
      · simpa [ccId_gpr] using Nat.le_trans hCharLe (Nat.le_add_left _ _)
      · simpa [ccId_gpr, writePrefixFull_hints] using hStrLe)
    (hCallsInd := fun desc calleeCc sig fnPtr spec hMem hCc hSig hCall => by
      simp only [writePrefixFull_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl
      · have hcc : calleeCc = cc2_1 := by simpa [rustStdCallConvTable, ccId_gpr] using hCc.symm
        subst hcc; exact hCallsChar sig fnPtr spec (by simpa [ccId_gpr] using hSig) hCall
      · have hcc : calleeCc = cc3_1 := by simpa [rustStdCallConvTable, ccId_gpr] using hCc.symm
        subst hcc; exact hCallsStr sig fnPtr spec (by simpa [ccId_gpr] using hSig) hCall)).forget
  have hPers : arm64V4Arch.logic.Persistent (emp : SepProp) :=
    (AtomSep.IPM.instIsPersistentEmp (L := arm64V4Arch.logic)).1
  have hRef : ProofLib.V4.FnRefinesTerm arm64V4Arch .erased emp hPers
      writePrefixFull_l2 writePrefixFull_l1 :=
    ProofLib.V4.L2.checkRaise_sound_term arm64V4Arch .erased emp hPers
      writePrefixFull_l1 writePrefixFull_l2 ProofLib.V4.L2.L2Hints.default
      (fun _ _ h => by cases h) (fun _ _ h => by cases h) writePrefixFull_cert2
  exact Arm64AbiLowerSoundTermNoTpidr.of_refines (fnLo := writePrefixFull_l1) rfl
    (affine_elim ctx) hRef hL1

theorem padIntegral_lower_l2
    {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (maxCalleeStack wpStack writeStrStack : Nat)
    (hWpLe : wpStack ≤ maxCalleeStack)
    (hStrLe : writeStrStack ≤ 112 + maxCalleeStack)
    (hCode : ctx ⊢ CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl)
    (hVenWp : pl.veneerAt rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88 = none)
    (hCallWp : ∀ (sig : AtomSep.ABI.V2.CallSig) (spec : V4CallSpec SepProp),
      callConvToCallSig? cc5_1 wpStack .sysv = some sig →
      envCtx.calls 0 (ccId_gpr 5 1) spec →
      pl.isUndefWeakTarget (.atom rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtomId 0) = false ∧
      (ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit
        (pl.resolveTarget (.atom rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtomId 0) 0)
        (V4CallSpec.toCallSpec sig spec)))
    (hCallsStr : ∀ (sig : AtomSep.ABI.V2.CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      callConvToCallSig? cc3_1 writeStrStack .sysv = some sig →
      envCtx.callsInd fnPtr (ccId_gpr 3 1) spec →
      ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec)) :
    Arm64AbiLowerSoundTermNoTpidr onExit
      (pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id)
      ctx envCtx cc6_1 (112 + maxCalleeStack) .sysv padIntegral_l2 := by
  have hVen : ctx ⊢ AtomLiveVeneersLoaded
      rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom padIntegral_hints pl :=
    Entails.trans (affine_elim ctx) (atomLiveVeneersLoaded_of_relocs fun r hr hkind hlive => by
      rcases hlive with ⟨b, hbMem, hbDead, hlo, hhi⟩
      have hany : (padIntegral_hints.blocks.any fun b =>
          !b.dead && decide (b.off ≤ r.offset ∧ r.offset < b.off + b.insnsLen * 4)) = true :=
        List.any_eq_true.mpr ⟨b, hbMem, by simp [hbDead, hlo, hhi]⟩
      rw [padIntegral_live_relocs r hr hkind hany]; exact hVenWp)
  have hL1 := (arm64AtomBridge_abiLowerSoundTermNoTpidrWithTailBounds onExit
    rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl ctx
    rustStdCallConvTable cc6_1 padIntegral_hints padIntegral_l1 envCtx
    maxCalleeStack (fun _ => wpStack) rfl (fun _ h => h) padIntegral_noTls
    hCode hVen padIntegral_cert1
    (fun _ _ _ => hWpLe)
    (fun _ _ _ => Nat.le_trans hWpLe (Nat.le_add_left _ _))
    (fun desc calleeCc sig spec hMem hCc hSig hCall => by
      simp only [padIntegral_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      subst hMem
      have hcc : calleeCc = cc5_1 := by simpa [rustStdCallConvTable, ccId_gpr] using hCc.symm
      subst hcc; exact hCallWp sig spec hSig hCall)
    (fun _ h => by cases h)
    (indCalleeStack := fun _ => writeStrStack)
    (hIndStackLe := fun d hMem hLe0 => by
      simp only [padIntegral_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      subst hMem; simp [padIntegral_hints] at hLe0)
    (hTailIndStackLe := fun _ _ _ => hStrLe)
    (hCallsInd := fun desc calleeCc sig fnPtr spec hMem hCc hSig hCall => by
      simp only [padIntegral_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      subst hMem
      have hcc : calleeCc = cc3_1 := by simpa [rustStdCallConvTable, ccId_gpr] using hCc.symm
      subst hcc; exact hCallsStr sig fnPtr spec hSig hCall)).forget
  have hPers : arm64V4Arch.logic.Persistent (emp : SepProp) :=
    (AtomSep.IPM.instIsPersistentEmp (L := arm64V4Arch.logic)).1
  have hRef : ProofLib.V4.FnRefinesTerm arm64V4Arch .erased emp hPers
      padIntegral_l2 padIntegral_l1 :=
    ProofLib.V4.L2.checkRaise_sound_term arm64V4Arch .erased emp hPers
      padIntegral_l1 padIntegral_l2 ProofLib.V4.L2.L2Hints.default
      (fun _ _ h => by cases h) (fun _ _ h => by cases h) padIntegral_cert2
  exact Arm64AbiLowerSoundTermNoTpidr.of_refines (fnLo := padIntegral_l1) rfl
    (affine_elim ctx) hRef hL1

end

end VerifiedLibraries.RustStd
