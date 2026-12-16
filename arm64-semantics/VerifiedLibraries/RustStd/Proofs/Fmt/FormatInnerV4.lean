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
public import VerifiedLibraries.RustStd.Generated.Fmt.FormatInnerV4
import ProofLib.Core.V4.L2.Raise

/-!
# ProofLib V4 Certificate for `alloc::fmt::format::format_inner` (`FormatInnerV4`)

Kernel-checked Cert 1 (sharded `checkArm64Atom`) and Cert 2 (`checkRaise`) certificates for
`rNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_innerAtom` (`deadOffsets := [0x154, 0x17c, 0x180, 0x18c]`).
Exports only `formatInner_l2` and `formatInner_lower_l2`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open ProofLib.V4 ProofLib.Arm64.V4

public section

end

private theorem formatInner_noTls : fnUsesTlsBase formatInner_l1 = false := by
  decide +kernel

private theorem formatInner_live_relocs :
    ∀ r ∈ rNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_innerAtom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) →
      (formatInner_hints.blocks.any fun b =>
        !b.dead && decide (b.off ≤ r.offset ∧ r.offset < b.off + b.insnsLen * 4)) = true →
      (r.offset = 0xe8 ∨ r.offset = 0xf8 ∨ r.offset = 0x124) := by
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

theorem formatInner_lower_l2
    {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (allocStack fmtWriteStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded rNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_innerAtom pl)
    (hVenNoAlloc : pl.veneerAt rNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_innerAtom.id 0xe8 = none)
    (hVenAlloc : pl.veneerAt rNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_innerAtom.id 0xf8 = none)
    (hVenWrite : pl.veneerAt rNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_innerAtom.id 0x124 = none)
    (hVtable : envCtx.symAddr 3 = pl.atomAddr lanon_d9d3cc0569bd3fb98ad6d8d5fdbbd918_34AtomId)
    (hNoAlloc : ∀ (sig : AtomSep.ABI.V2.CallSig) (spec : V4CallSpec SepProp),
      callConvToCallSig? cc0_0 0 .sysv = some sig →
      envCtx.calls 0 (ccId_gpr 0 0) spec →
      pl.isUndefWeakTarget (.sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false) = false ∧
      (ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit
        (pl.resolveTarget (.sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false) 0)
        (V4CallSpec.toCallSpec sig spec)))
    (hAlloc : ∀ (sig : AtomSep.ABI.V2.CallSig) (spec : V4CallSpec SepProp),
      callConvToCallSig? cc2_1 allocStack .sysv = some sig →
      envCtx.calls 1 (ccId_gpr 2 1) spec →
      pl.isUndefWeakTarget (.sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false) = false ∧
      (ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit
        (pl.resolveTarget (.sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false) 0)
        (V4CallSpec.toCallSpec sig spec)))
    (hWrite : ∀ (sig : AtomSep.ABI.V2.CallSig) (spec : V4CallSpec SepProp),
      callConvToCallSig? cc4_1 fmtWriteStack .sysv = some sig →
      envCtx.calls 2 (ccId_gpr 4 1) spec →
      pl.isUndefWeakTarget (.sym "_RNvNtCs2kXltWtc1W_4core3fmt5write" false) = false ∧
      (ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit
        (pl.resolveTarget (.sym "_RNvNtCs2kXltWtc1W_4core3fmt5write" false) 0)
        (V4CallSpec.toCallSpec sig spec))) :
    Arm64AbiLowerSoundTermNoTpidrMod16 onExit
      (pl.atomAddr rNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_innerAtom.id)
      ctx envCtx ccSret2 (96 + Nat.max allocStack fmtWriteStack) .sysv (fun s => if s == 0 then 8 else 0) formatInner_l2 := by
  have hVen : ctx ⊢ AtomLiveVeneersLoaded rNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_innerAtom formatInner_hints pl :=
    Entails.trans (affine_elim ctx) (atomLiveVeneersLoaded_of_relocs fun r hr hkind hlive => by
      rcases hlive with ⟨b, hbMem, hbDead, hlo, hhi⟩
      have hany : (formatInner_hints.blocks.any fun b =>
          !b.dead && decide (b.off ≤ r.offset ∧ r.offset < b.off + b.insnsLen * 4)) = true :=
        List.any_eq_true.mpr ⟨b, hbMem, by simp [hbDead, hlo, hhi]⟩
      rcases formatInner_live_relocs r hr hkind hany with h1 | h2 | h3
      · rw [h1]; exact hVenNoAlloc
      · rw [h2]; exact hVenAlloc
      · rw [h3]; exact hVenWrite)
  have hL1With := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit
    rNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_innerAtom pl ctx rustStdCallConvTable ccSret2
    formatInner_hints formatInner_l1 envCtx
    (Nat.max allocStack fmtWriteStack)
    (fun d => if d.sym == 0 then 0 else if d.sym == 1 then allocStack else fmtWriteStack)
    rfl (fun _ h => h) formatInner_noTls hCode hVen formatInner_cert1
    (fun d hMem => by
      simp only [formatInner_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl
      · simp
      · simpa using Nat.le_max_left allocStack fmtWriteStack
      · simpa using Nat.le_max_right allocStack fmtWriteStack)
    (fun desc calleeCc sig spec hMem hCc hSig hCall => by
      simp only [formatInner_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl
      · have hcc : calleeCc = cc0_0 := by simpa [rustStdCallConvTable, ccId_gpr] using hCc.symm
        subst hcc; exact hNoAlloc sig spec (by simpa using hSig) hCall
      · have hcc : calleeCc = cc2_1 := by simpa [rustStdCallConvTable, ccId_gpr] using hCc.symm
        subst hcc; exact hAlloc sig spec (by simpa using hSig) hCall
      · have hcc : calleeCc = cc4_1 := by simpa [rustStdCallConvTable, ccId_gpr] using hCc.symm
        subst hcc; exact hWrite sig spec (by simpa using hSig) hCall)
    (fun desc hMem => by
      simp only [formatInner_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      subst hMem
      simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase,
        lanon_d9d3cc0569bd3fb98ad6d8d5fdbbd918_34AtomId] using hVtable)
  have hL1 : Arm64AbiLowerSoundTermNoTpidrMod16 onExit
      (pl.atomAddr rNvNvNtCshlmZ2E5RoO1_5alloc3fmt6format12format_innerAtom.id)
      ctx envCtx ccSret2 (96 + Nat.max allocStack fmtWriteStack) .sysv (fun s => if s == 0 then 8 else 0) formatInner_l1 := by
    intro tp rb cap post tailPost hSpAl hCap
    obtain ⟨ab, ⟨sp0, hSp0Al, rfl⟩, hReach⟩ := hL1With tp rb cap post tailPost hSpAl hCap
    refine ⟨_, fun s => ?_, hReach⟩
    have hm := add_intToBv64_mod16 sp0 (frameChunkAllocaOff formatInner_hints.frameSize formatInner_hints.chunks s) hSp0Al
    have heq : (Int.emod (frameChunkAllocaOff formatInner_hints.frameSize formatInner_hints.chunks s) 16).toNat =
        if s == 0 then 8 else 0 := by
      cases s with
      | zero => decide
      | succ n =>
        simp [frameChunkAllocaOff, frameChunkAllocaOffAux, formatInner_hints]
        decide
    rw [heq] at hm; exact hm
  have hPers : arm64V4Arch.logic.Persistent (emp : SepProp) :=
    (AtomSep.IPM.instIsPersistentEmp (L := arm64V4Arch.logic)).1
  have hRef : ProofLib.V4.FnRefinesTerm arm64V4Arch .erased emp hPers
      formatInner_l2 formatInner_l1 :=
    ProofLib.V4.L2.checkRaise_sound_term arm64V4Arch .erased emp hPers
      formatInner_l1 formatInner_l2 ProofLib.V4.L2.L2Hints.default
      (fun _ _ h => by cases h) (fun _ _ h => by cases h) formatInner_cert2
  exact Arm64AbiLowerSoundTermNoTpidrWith.of_refines (fnLo := formatInner_l1) rfl
    (affine_elim ctx) hRef hL1

end

end VerifiedLibraries.RustStd
