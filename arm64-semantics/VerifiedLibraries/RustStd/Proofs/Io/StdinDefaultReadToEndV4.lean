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
public import VerifiedLibraries.RustStd.Generated.Io.StdinDefaultReadToEndV4

/-!
# ProofLib V4 Certificate for `default_read_to_end::<Stdin>` (`StdinDefaultReadToEndV4`)
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L1 ProofLib.Arm64.V4

abbrev defaultReadAtomV4 : CodeAtom :=
  rINvNtCsiKaSbYLw9fL_3std2io19default_read_to_endNtNtNtNtB4_3sys5stdio4unix5StdinEB4Atom

abbrev smallProbeAtomIdV4 : AtomId :=
  rINvNvNtCsiKaSbYLw9fL_3std2io19default_read_to_end16small_probe_readNtNtNtNtB6_3sys5stdio4unix5StdinEB6AtomId

abbrev finishGrowAtomIdV4_dr : AtomId :=
  rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtomId

@[expose] def stdinDefaultReadToEnd_chunks : List FrameChunk :=
  [.localAlloca 0 48, .saved, .saved, .saved, .saved, .saved, .saved, .saved, .saved, .saved, .saved, .saved, .saved]

private theorem stdinDefaultReadToEnd_live_any {off : Nat} (h : isLiveAtomOffset stdinDefaultReadToEnd_hints off) :
    (stdinDefaultReadToEnd_hints.blocks.any fun b =>
      !b.dead && decide (b.off ≤ off ∧ off < b.off + b.insnsLen * 4)) = true := by
  rcases h with ⟨b, hb, hd, hlo, hhi⟩
  exact List.any_eq_true.mpr ⟨b, hb, by simp [hd, hlo, hhi]⟩

private theorem stdinDefaultReadToEnd_live_call_off :
    ∀ r ∈ defaultReadAtomV4.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      (stdinDefaultReadToEnd_hints.blocks.any fun b =>
        !b.dead && decide (b.off ≤ r.offset ∧ r.offset < b.off + b.insnsLen * 4)) = true →
      r.offset = 0x90 ∨ r.offset = 0x150 ∨ r.offset = 0x220 := by
  decide

theorem stdinDefaultReadToEnd_lower_l2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    (probeStackNeed fgStackNeed : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded defaultReadAtomV4 pl)
    (hVenProbe : pl.veneerAt defaultReadAtomV4.id 0x90 = none)
    (hVenRead : pl.veneerAt defaultReadAtomV4.id 0x150 = none)
    (hVenFg : pl.veneerAt defaultReadAtomV4.id 0x220 = none)
    (hSym3 : envCtx.symAddr 3 = pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_71AtomId)
    (hProbe : ∀ spec : V4CallSpec SepProp, envCtx.calls 0 (ccId_gpr 1 2) spec →
      pl.isUndefWeakTarget (.atom smallProbeAtomIdV4 0) = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.atomAddr smallProbeAtomIdV4)
        (V4CallSpec.toCallSpec (CallSig.c 1 2 probeStackNeed .sysv) spec)))
    (hRead : ∀ spec : V4CallSpec SepProp, envCtx.calls 1 (ccId_gpr 3 1) spec →
      pl.isUndefWeakTarget (.sym "read" false) = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.symAddr "read")
        (V4CallSpec.toCallSpec (CallSig.c 3 1 32 .sysv) spec)))
    (hFg : ∀ spec : V4CallSpec SepProp, envCtx.calls 2 (ccId_gpr 6 0) spec →
      pl.isUndefWeakTarget (.atom finishGrowAtomIdV4_dr 0) = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.atomAddr finishGrowAtomIdV4_dr)
        (V4CallSpec.toCallSpec (CallSig.c 6 0 fgStackNeed .sysv) spec))) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr defaultReadAtomV4.id) ctx envCtx
      cc3_2 (144 + Nat.max probeStackNeed (Nat.max 32 fgStackNeed)) .sysv
      (FrameChunksAbLayout 144 stdinDefaultReadToEnd_chunks) stdinDefaultReadToEnd_l2 := by
  have hVen : ctx ⊢ AtomLiveVeneersLoaded defaultReadAtomV4 stdinDefaultReadToEnd_hints pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp) <| atomLiveVeneersLoaded_of_relocs fun r hr hk hlive => by
      rcases stdinDefaultReadToEnd_live_call_off r hr hk (stdinDefaultReadToEnd_live_any hlive) with h | h | h <;> rw [h]
      · exact hVenProbe
      · exact hVenRead
      · exact hVenFg
  let cStack : Arm64AtomCalleeDesc → Nat := fun d =>
    if d.sym == 0 then probeStackNeed else if d.sym == 1 then 32 else fgStackNeed
  have h1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit defaultReadAtomV4 pl ctx
    rustStdCallConvTable cc3_2 stdinDefaultReadToEnd_hints stdinDefaultReadToEnd_l1 envCtx
    (Nat.max probeStackNeed (Nat.max 32 fgStackNeed)) cStack
    rfl (fun _ h => h) rfl hCode hVen stdinDefaultReadToEnd_cert1
    (fun d hd => by
      simp only [stdinDefaultReadToEnd_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (Nat.le_max_left 32 fgStackNeed) (Nat.le_max_right _ _)
      · exact Nat.le_trans (Nat.le_max_right 32 fgStackNeed) (Nat.le_max_right _ _))
    (fun desc calleeCc sig spec hmem hcc hsig hcall => by
      simp only [stdinDefaultReadToEnd_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl
      · have hccEq : calleeCc = cc1_2 := Option.some.inj hcc.symm
        subst hccEq
        have hsigEq : CallSig.c 1 2 probeStackNeed .sysv = sig := by simpa [cStack] using hsig
        subst hsigEq
        have hid : ({ unit := "std", idx := 21 } : AtomId) = smallProbeAtomIdV4 := rfl
        simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, hid] using hProbe spec hcall
      · have hccEq : calleeCc = cc3_1 := Option.some.inj hcc.symm
        subst hccEq
        have hsigEq : CallSig.c 3 1 32 .sysv = sig := by simpa [cStack] using hsig
        subst hsigEq
        simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hRead spec hcall
      · have hccEq : calleeCc = cc6_0 := Option.some.inj hcc.symm
        subst hccEq
        have hsigEq : CallSig.c 6 0 fgStackNeed .sysv = sig := by simpa [cStack] using hsig
        subst hsigEq
        have hid : ({ unit := "std", idx := 43 } : AtomId) = finishGrowAtomIdV4_dr := rfl
        simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, hid] using hFg spec hcall)
    (fun desc hd => by
      simp only [stdinDefaultReadToEnd_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl
      simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, hSym3, lanon_1699e6c0cf99637dfdb5a66151c647f0_71AtomId])
  have hPers : arm64V4Arch.logic.Persistent (emp : SepProp) := (inferInstance : SepPersistent emp)
  have href := ProofLib.V4.L2.checkRaise_sound_term arm64V4Arch .erased emp
    hPers stdinDefaultReadToEnd_l1 stdinDefaultReadToEnd_l2
    ProofLib.V4.L2.L2Hints.default
    (fun _ _ h => by cases h) (fun _ _ h => by cases h)
    stdinDefaultReadToEnd_cert2
  have hfs : stdinDefaultReadToEnd_hints.frameSize = 144 := rfl
  have hch : stdinDefaultReadToEnd_hints.chunks = stdinDefaultReadToEnd_chunks := rfl
  rw [hfs, hch] at h1
  exact Arm64AbiLowerSoundTermNoTpidrWith.of_refines (fnLo := stdinDefaultReadToEnd_l1) rfl (by sep_cancel : ctx ⊢ emp) href h1

end VerifiedLibraries.RustStd

end
