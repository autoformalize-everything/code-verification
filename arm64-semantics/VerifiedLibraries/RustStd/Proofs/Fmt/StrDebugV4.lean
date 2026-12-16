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
public import VerifiedLibraries.RustStd.Generated.Fmt.StrDebugV4
import ProofLib.Core.V4.L2.Raise

/-!
# ProofLib V4 Certificate for `<str as core::fmt::Debug>::fmt` (`StrDebugV4`)

Kernel-checked Cert 1 (sharded `checkArm64Atom`, 5 shards) and Cert 2 (`checkRaise`) certificates
for `rNvXsh_NtCs2kXltWtc1W_4core3fmteNtB5_5Debug3fmtAtom` (`deadOffsets := [0x2bc, 0x344]`).
Exports only `strDebug_l2` and `strDebug_lower_l2`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open ProofLib.V4 ProofLib.Arm64.V4

public section

end

private theorem strDebug_noTls : fnUsesTlsBase strDebug_l1 = false := by
  decide +kernel

private theorem strDebug_live_relocs :
    ∀ r ∈ rNvXsh_NtCs2kXltWtc1W_4core3fmteNtB5_5Debug3fmtAtom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) →
      (strDebug_hints.blocks.any fun b =>
        !b.dead && decide (b.off ≤ r.offset ∧ r.offset < b.off + b.insnsLen * 4)) = true →
      r.offset = 0x13c := by
  decide +kernel

private theorem add_intToBv64_mod16 (sp0 : BitVec 64) (off : Int) (h : sp0.toNat % 16 = 0) :
    (sp0 + ProofLib.V4.L1.intToBv64 off).toNat % 16 = (Int.emod off 16).toNat := by
  have h1 : (sp0 + ProofLib.V4.L1.intToBv64 off).toNat % 16 =
      (sp0.toNat + (ProofLib.V4.L1.intToBv64 off).toNat) % 16 := by
    rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2 ^ 64)]
  rw [h1, Nat.add_mod, h, Nat.zero_add, Nat.mod_mod]
  unfold ProofLib.V4.L1.intToBv64
  rw [BitVec.toNat_ofInt]
  have hge : 0 ≤ off % (2 ^ 64 : Int) := Int.emod_nonneg _ (by decide)
  have hge16 : 0 ≤ off % (16 : Int) := Int.emod_nonneg _ (by decide)
  have hmod : (off % (2 ^ 64 : Int)) % 16 = off % 16 := Int.emod_emod_of_dvd off (by decide)
  change (off % (2 ^ 64 : Int)).toNat % 16 = (off % (16 : Int)).toNat
  omega

public section

theorem strDebug_lower_l2
    {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (escStack writeStrStack writeCharStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded rNvXsh_NtCs2kXltWtc1W_4core3fmteNtB5_5Debug3fmtAtom pl)
    (hVenEsc : pl.veneerAt rNvXsh_NtCs2kXltWtc1W_4core3fmteNtB5_5Debug3fmtAtom.id 0x13c = none)
    (hCallEsc : ∀ (sig : AtomSep.ABI.V2.CallSig) (spec : V4CallSpec SepProp),
      callConvToCallSig? cc3_0 escStack .sysv = some sig →
      envCtx.calls 0 (ccId_gpr 3 0) spec →
      pl.isUndefWeakTarget (.atom rNvMNtNtCs2kXltWtc1W_4core4char7methodsc16escape_debug_extAtomId 0) = false ∧
      (ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit
        (pl.resolveTarget (.atom rNvMNtNtCs2kXltWtc1W_4core4char7methodsc16escape_debug_extAtomId 0) 0)
        (V4CallSpec.toCallSpec sig spec)))
    (hCallsChar : ∀ (sig : AtomSep.ABI.V2.CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      callConvToCallSig? cc2_1 writeCharStack .sysv = some sig →
      envCtx.callsInd fnPtr (ccId_gpr 2 1) spec →
      ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec))
    (hCallsStr : ∀ (sig : AtomSep.ABI.V2.CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      callConvToCallSig? cc3_1 writeStrStack .sysv = some sig →
      envCtx.callsInd fnPtr (ccId_gpr 3 1) spec →
      ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec)) :
    Arm64AbiLowerSoundTermNoTpidrMod16 onExit
      (pl.atomAddr rNvXsh_NtCs2kXltWtc1W_4core3fmteNtB5_5Debug3fmtAtom.id)
      ctx envCtx cc3_1 (144 + Nat.max escStack (Nat.max writeStrStack writeCharStack)) .sysv
      (fun _ => 0) strDebug_l2 := by
  have hVen : ctx ⊢ AtomLiveVeneersLoaded
      rNvXsh_NtCs2kXltWtc1W_4core3fmteNtB5_5Debug3fmtAtom strDebug_hints pl :=
    Entails.trans (affine_elim ctx) (atomLiveVeneersLoaded_of_relocs fun r hr hkind hlive => by
      rcases hlive with ⟨b, hbMem, hbDead, hlo, hhi⟩
      have hany : (strDebug_hints.blocks.any fun b =>
          !b.dead && decide (b.off ≤ r.offset ∧ r.offset < b.off + b.insnsLen * 4)) = true :=
        List.any_eq_true.mpr ⟨b, hbMem, by simp [hbDead, hlo, hhi]⟩
      rw [strDebug_live_relocs r hr hkind hany]; exact hVenEsc)
  have hL1With := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit
    rNvXsh_NtCs2kXltWtc1W_4core3fmteNtB5_5Debug3fmtAtom pl ctx rustStdCallConvTable cc3_1
    strDebug_hints strDebug_l1 envCtx
    (Nat.max escStack (Nat.max writeStrStack writeCharStack)) (fun _ => escStack)
    rfl (fun _ h => h) strDebug_noTls hCode hVen strDebug_cert1
    (fun _ _ => Nat.le_max_left _ _)
    (fun desc calleeCc sig spec hMem hCc hSig hCall => by
      simp only [strDebug_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      subst hMem
      have hcc : calleeCc = cc3_0 := by simpa [rustStdCallConvTable, ccId_gpr] using hCc.symm
      subst hcc; exact hCallEsc sig spec hSig hCall)
    (fun _ h => by cases h)
    (indCalleeStack := fun d => if d.ccId == ccId_gpr 2 1 then writeCharStack else writeStrStack)
    (hIndStackLe := fun d hMem => by
      simp only [strDebug_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl
      · simpa [ccId_gpr] using Nat.le_trans (Nat.le_max_right writeStrStack writeCharStack) (Nat.le_max_right _ _)
      · simpa [ccId_gpr] using Nat.le_trans (Nat.le_max_left writeStrStack writeCharStack) (Nat.le_max_right _ _)
      · simpa [ccId_gpr] using Nat.le_trans (Nat.le_max_right writeStrStack writeCharStack) (Nat.le_max_right _ _)
      · simpa [ccId_gpr] using Nat.le_trans (Nat.le_max_left writeStrStack writeCharStack) (Nat.le_max_right _ _)
      · simpa [ccId_gpr] using Nat.le_trans (Nat.le_max_left writeStrStack writeCharStack) (Nat.le_max_right _ _)
      · simpa [ccId_gpr] using Nat.le_trans (Nat.le_max_right writeStrStack writeCharStack) (Nat.le_max_right _ _))
    (hCallsInd := fun desc calleeCc sig fnPtr spec hMem hCc hSig hCall => by
      simp only [strDebug_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl
      · have hcc : calleeCc = cc2_1 := by simpa [rustStdCallConvTable, ccId_gpr] using hCc.symm
        subst hcc; exact hCallsChar sig fnPtr spec (by simpa [ccId_gpr] using hSig) hCall
      · have hcc : calleeCc = cc3_1 := by simpa [rustStdCallConvTable, ccId_gpr] using hCc.symm
        subst hcc; exact hCallsStr sig fnPtr spec (by simpa [ccId_gpr] using hSig) hCall
      · have hcc : calleeCc = cc2_1 := by simpa [rustStdCallConvTable, ccId_gpr] using hCc.symm
        subst hcc; exact hCallsChar sig fnPtr spec (by simpa [ccId_gpr] using hSig) hCall
      · have hcc : calleeCc = cc3_1 := by simpa [rustStdCallConvTable, ccId_gpr] using hCc.symm
        subst hcc; exact hCallsStr sig fnPtr spec (by simpa [ccId_gpr] using hSig) hCall
      · have hcc : calleeCc = cc3_1 := by simpa [rustStdCallConvTable, ccId_gpr] using hCc.symm
        subst hcc; exact hCallsStr sig fnPtr spec (by simpa [ccId_gpr] using hSig) hCall
      · have hcc : calleeCc = cc2_1 := by simpa [rustStdCallConvTable, ccId_gpr] using hCc.symm
        subst hcc; exact hCallsChar sig fnPtr spec (by simpa [ccId_gpr] using hSig) hCall)
  have hL1 : Arm64AbiLowerSoundTermNoTpidrMod16 onExit
      (pl.atomAddr rNvXsh_NtCs2kXltWtc1W_4core3fmteNtB5_5Debug3fmtAtom.id)
      ctx envCtx cc3_1 (144 + Nat.max escStack (Nat.max writeStrStack writeCharStack)) .sysv
      (fun _ => 0) strDebug_l1 := by
    intro tp rb cap post tailPost hSpAl hCap
    obtain ⟨ab, ⟨sp0, hSp0Al, rfl⟩, hReach⟩ := hL1With tp rb cap post tailPost hSpAl hCap
    refine ⟨_, fun s => ?_, hReach⟩
    have hm := add_intToBv64_mod16 sp0 (frameChunkAllocaOff strDebug_hints.frameSize strDebug_hints.chunks s) hSp0Al
    have heq : (Int.emod (frameChunkAllocaOff strDebug_hints.frameSize strDebug_hints.chunks s) 16).toNat = 0 := by
      cases s with
      | zero => decide
      | succ n =>
        simp [frameChunkAllocaOff, frameChunkAllocaOffAux, strDebug_hints]
        decide
    rw [heq] at hm; exact hm
  have hPers : arm64V4Arch.logic.Persistent (emp : SepProp) :=
    (AtomSep.IPM.instIsPersistentEmp (L := arm64V4Arch.logic)).1
  have hRef : ProofLib.V4.FnRefinesTerm arm64V4Arch .erased emp hPers
      strDebug_l2 strDebug_l1 :=
    ProofLib.V4.L2.checkRaise_sound_term arm64V4Arch .erased emp hPers
      strDebug_l1 strDebug_l2 ProofLib.V4.L2.L2Hints.default
      (fun _ _ h => by cases h) (fun _ _ h => by cases h) strDebug_cert2
  exact Arm64AbiLowerSoundTermNoTpidrWith.of_refines (fnLo := strDebug_l1) rfl
    (affine_elim ctx) hRef hL1

end

end VerifiedLibraries.RustStd
