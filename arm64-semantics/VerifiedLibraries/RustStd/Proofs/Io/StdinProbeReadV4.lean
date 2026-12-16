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
public import VerifiedLibraries.RustStd.Generated.Io.StdinProbeReadV4

/-!
# ProofLib V4 Certificate for `small_probe_read::<Stdin>` (`StdinProbeReadV4`)
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L1 ProofLib.Arm64.V4

abbrev smallProbeReadAtomV4 : CodeAtom :=
  rINvNvNtCsiKaSbYLw9fL_3std2io19default_read_to_end16small_probe_readNtNtNtNtB6_3sys5stdio4unix5StdinEB6Atom

abbrev doReserveAtomIdV4 : AtomId :=
  rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsiKaSbYLw9fL_3stdAtomId

@[expose] def stdinSmallProbeRead_chunks : List FrameChunk :=
  [.localAlloca 0 48, .saved, .saved, .saved, .pad 8, .saved, .saved, .saved, .saved, .saved, .saved, .saved, .saved]

private theorem stdinSmallProbeRead_live_any {off : Nat} (h : isLiveAtomOffset stdinSmallProbeRead_hints off) :
    (stdinSmallProbeRead_hints.blocks.any fun b =>
      !b.dead && decide (b.off ≤ off ∧ off < b.off + b.insnsLen * 4)) = true := by
  rcases h with ⟨b, hb, hd, hlo, hhi⟩
  exact List.any_eq_true.mpr ⟨b, hb, by simp [hd, hlo, hhi]⟩

private theorem stdinSmallProbeRead_live_call_off :
    ∀ r ∈ smallProbeReadAtomV4.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      (stdinSmallProbeRead_hints.blocks.any fun b =>
        !b.dead && decide (b.off ≤ r.offset ∧ r.offset < b.off + b.insnsLen * 4)) = true →
      r.offset = 0x38 ∨ r.offset = 0x78 ∨ r.offset = 0x154 := by
  decide

theorem stdinSmallProbeRead_lower_l2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    (resStackNeed : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded smallProbeReadAtomV4 pl)
    (hVenRead : pl.veneerAt smallProbeReadAtomV4.id 0x38 = none)
    (hVenMemcpy : pl.veneerAt smallProbeReadAtomV4.id 0x78 = none)
    (hVenRes : pl.veneerAt smallProbeReadAtomV4.id 0x154 = none)
    (hRead : ∀ spec : V4CallSpec SepProp, envCtx.calls 0 (ccId_gpr 3 1) spec →
      pl.isUndefWeakTarget (.sym "read" false) = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.symAddr "read")
        (V4CallSpec.toCallSpec (CallSig.c 3 1 32 .sysv) spec)))
    (hMemcpy : ∀ spec : V4CallSpec SepProp, envCtx.calls 1 (ccId_gpr 3 1) spec →
      pl.isUndefWeakTarget (.sym "memcpy" false) = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.symAddr "memcpy")
        (V4CallSpec.toCallSpec (CallSig.c 3 1 0 .sysv) spec)))
    (hRes : ∀ spec : V4CallSpec SepProp, envCtx.calls 2 (ccId_gpr 5 0) spec →
      pl.isUndefWeakTarget (.atom doReserveAtomIdV4 0) = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.atomAddr doReserveAtomIdV4)
        (V4CallSpec.toCallSpec (CallSig.c 5 0 resStackNeed .sysv) spec))) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr smallProbeReadAtomV4.id) ctx envCtx
      cc1_2 (144 + Nat.max 32 resStackNeed) .sysv
      (FrameChunksAbLayout 144 stdinSmallProbeRead_chunks) stdinSmallProbeRead_l2 := by
  have hVen : ctx ⊢ AtomLiveVeneersLoaded smallProbeReadAtomV4 stdinSmallProbeRead_hints pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp) <| atomLiveVeneersLoaded_of_relocs fun r hr hk hlive => by
      rcases stdinSmallProbeRead_live_call_off r hr hk (stdinSmallProbeRead_live_any hlive) with h | h | h <;> rw [h]
      · exact hVenRead
      · exact hVenMemcpy
      · exact hVenRes
  let cStack : Arm64AtomCalleeDesc → Nat := fun d =>
    if d.sym == 0 then 32 else if d.sym == 1 then 0 else resStackNeed
  have h1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit smallProbeReadAtomV4 pl ctx
    rustStdCallConvTable cc1_2 stdinSmallProbeRead_hints stdinSmallProbeRead_l1 envCtx
    (Nat.max 32 resStackNeed) cStack
    rfl (fun _ h => h) rfl hCode hVen stdinSmallProbeRead_cert1
    (fun d hd => by
      simp only [stdinSmallProbeRead_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl
      · exact Nat.le_max_left 32 resStackNeed
      · exact Nat.zero_le _
      · exact Nat.le_max_right 32 resStackNeed)
    (fun desc calleeCc sig spec hmem hcc hsig hcall => by
      simp only [stdinSmallProbeRead_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl
      · have hccEq : calleeCc = cc3_1 := Option.some.inj hcc.symm
        subst hccEq
        have hsigEq : CallSig.c 3 1 32 .sysv = sig := by simpa [cStack] using hsig
        subst hsigEq
        simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hRead spec hcall
      · have hccEq : calleeCc = cc3_1 := Option.some.inj hcc.symm
        subst hccEq
        have hsigEq : CallSig.c 3 1 0 .sysv = sig := by simpa [cStack] using hsig
        subst hsigEq
        simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hMemcpy spec hcall
      · have hccEq : calleeCc = cc5_0 := Option.some.inj hcc.symm
        subst hccEq
        have hsigEq : CallSig.c 5 0 resStackNeed .sysv = sig := by simpa [cStack] using hsig
        subst hsigEq
        have hid : ({ unit := "std", idx := 20 } : AtomId) = doReserveAtomIdV4 := rfl
        simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, hid] using hRes spec hcall)
  have hPers : arm64V4Arch.logic.Persistent (emp : SepProp) := (inferInstance : SepPersistent emp)
  have href := ProofLib.V4.L2.checkRaise_sound_term arm64V4Arch .erased emp
    hPers stdinSmallProbeRead_l1 stdinSmallProbeRead_l2
    ProofLib.V4.L2.L2Hints.default
    (fun _ _ h => by cases h) (fun _ _ h => by cases h)
    stdinSmallProbeRead_cert2
  have hfs : stdinSmallProbeRead_hints.frameSize = 144 := rfl
  have hch : stdinSmallProbeRead_hints.chunks = stdinSmallProbeRead_chunks := rfl
  rw [hfs, hch] at h1
  exact Arm64AbiLowerSoundTermNoTpidrWith.of_refines (fnLo := stdinSmallProbeRead_l1) rfl (by sep_cancel : ctx ⊢ emp) href h1

end VerifiedLibraries.RustStd

end
