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
public import VerifiedLibraries.RustStd.Generated.Io.StdinBufReaderV4

/-!
# ProofLib V4 Certificate for `<BufReader<StdinRaw> as Read>::read_to_end` (`StdinBufReaderV4`)
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L1 ProofLib.Arm64.V4

abbrev bufReaderAtomV4 : CodeAtom :=
  rNvXs3_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufreaderINtB5_9BufReaderNtNtB9_5stdio8StdinRawENtB9_4Read11read_to_endBbAtom

abbrev defaultReadAtomIdV4 : AtomId :=
  rINvNtCsiKaSbYLw9fL_3std2io19default_read_to_endNtNtNtNtB4_3sys5stdio4unix5StdinEB4AtomId

private abbrev finishGrowAtomIdV4 : AtomId :=
  rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtomId

@[local simp] private theorem bv64_ofInt_zero : BitVec.ofInt 64 0 = 0#64 := rfl

private theorem bufReader_live_any {off : Nat} (h : isLiveAtomOffset bufReaderStdinReadToEnd_hints off) :
    (bufReaderStdinReadToEnd_hints.blocks.any fun b =>
      !b.dead && decide (b.off ≤ off ∧ off < b.off + b.insnsLen * 4)) = true := by
  rcases h with ⟨b, hb, hd, hlo, hhi⟩
  exact List.any_eq_true.mpr ⟨b, hb, by simp [hd, hlo, hhi]⟩

private theorem bufReader_live_call_off :
    ∀ r ∈ bufReaderAtomV4.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      (bufReaderStdinReadToEnd_hints.blocks.any fun b =>
        !b.dead && decide (b.off ≤ r.offset ∧ r.offset < b.off + b.insnsLen * 4)) = true →
      r.offset = 0xe8 := by
  decide

theorem bufReaderStdinReadToEnd_lower_l2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    (drStackNeed : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded bufReaderAtomV4 pl)
    (hVenDr : pl.veneerAt bufReaderAtomV4.id 0xe8 = none)
    (hDr : ∀ spec : V4CallSpec SepProp, envCtx.calls 0 (ccId_gpr 2 2) spec →
      pl.isUndefWeakTarget (.atom defaultReadAtomIdV4 0) = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.atomAddr defaultReadAtomIdV4)
        (V4CallSpec.toCallSpec (CallSig.c 2 2 drStackNeed .sysv) spec))) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr bufReaderAtomV4.id) ctx envCtx
      cc2_2 (128 + drStackNeed) .sysv bufReaderStdinReadToEnd_l2 := by
  have hVen : ctx ⊢ AtomLiveVeneersLoaded bufReaderAtomV4 bufReaderStdinReadToEnd_hints pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp) <| atomLiveVeneersLoaded_of_relocs fun r hr hk hlive => by
      rw [bufReader_live_call_off r hr hk (bufReader_live_any hlive)]
      exact hVenDr
  have h1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit bufReaderAtomV4 pl ctx
    rustStdCallConvTable cc2_2 bufReaderStdinReadToEnd_hints bufReaderStdinReadToEnd_l1 envCtx
    drStackNeed (fun _ => drStackNeed)
    rfl (fun _ h => h) rfl hCode hVen bufReaderStdinReadToEnd_cert1
    (fun _ _ => Nat.le_refl _)
    (fun desc calleeCc sig spec hmem hcc hsig hcall => by
      simp only [bufReaderStdinReadToEnd_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl
      have hccEq : calleeCc = cc2_2 := Option.some.inj hcc.symm
      subst hccEq
      have hsigEq : CallSig.c 2 2 drStackNeed .sysv = sig := by simpa using hsig
      subst hsigEq
      have hid : ({ unit := "std", idx := 17 } : AtomId) = defaultReadAtomIdV4 := rfl
      simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, hid, bv64_ofInt_zero, BitVec.add_zero]
      exact hDr spec hcall)
  have h1' := Arm64AbiLowerSoundTermNoTpidrWith.forget h1
  have hPers : arm64V4Arch.logic.Persistent (emp : SepProp) := (inferInstance : SepPersistent emp)
  have href := ProofLib.V4.L2.checkRaise_sound_term arm64V4Arch .erased emp
    hPers bufReaderStdinReadToEnd_l1 bufReaderStdinReadToEnd_l2
    ProofLib.V4.L2.L2Hints.default
    (fun _ _ h => by cases h) (fun _ _ h => by cases h)
    bufReaderStdinReadToEnd_cert2
  have hfs : bufReaderStdinReadToEnd_hints.frameSize = 128 := rfl
  rw [hfs] at h1'
  exact Arm64AbiLowerSoundTermNoTpidr.of_refines (fnLo := bufReaderStdinReadToEnd_l1) rfl (by sep_cancel : ctx ⊢ emp) href h1'

end VerifiedLibraries.RustStd

end
