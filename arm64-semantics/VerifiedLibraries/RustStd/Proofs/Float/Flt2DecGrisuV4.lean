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
public import VerifiedLibraries.RustStd.Generated.Float.Flt2DecGrisuV4
import ProofLib.Core.V4.L2

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.FloatV4

open AtomSep AtomSep.ObjLink AtomSep.ABI.V2 ProofLib.V4 ProofLib.V4.L2 ProofLib.Arm64.V4
open VerifiedLibraries.RustStd

@[expose] def grisu_liveAtom : CodeAtom :=
  rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy5grisu19format_shortest_optAtom


@[expose] def grisu_gotRefs : List Arm64GotPairDesc :=
  [{ sym := 0,
     target := AtomSep.ObjLink.TargetRef.sym
       "_RNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy5grisu12CACHED_POW10" false,
     addend := 0,
     symAddend := 0 }]

private theorem grisu_noLiveCallRelocs :
    ∀ r ∈ grisu_liveAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      isLiveAtomOffset grisu_hints r.offset → False := by
  intro r hr hkind hlive
  have hall : grisu_liveAtom.relocs.all
      (fun r => (r.kind != .call26 && r.kind != .jump26) ||
        grisu_hints.blocks.all (fun b => b.dead || !(b.off ≤ r.offset && r.offset < b.off + 4 * b.insnsLen))) = true := by
    decide +kernel
  have h := List.all_eq_true.mp hall r hr
  simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne] at h
  rcases h with ⟨h1, h2⟩ | hdead
  · rcases hkind with hc | hj
    · exact absurd hc h1
    · exact absurd hj h2
  · rcases hlive with ⟨b, hb_mem, hb_live, hlo, hhi⟩
    have hb := List.all_eq_true.mp hdead b hb_mem
    simp only [hb_live, Bool.false_or, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not] at hb
    rcases hb with h | h <;> omega

theorem grisu_lower_l2 (onExit : Arm64.Process.ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [hP : SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy5grisu19format_shortest_optAtom pl)
    (hGotRefs : ∀ (desc : Arm64GotPairDesc), desc ∈ grisu_gotRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧
      (ctx ⊢ GotSlotFrozen pl desc.target)) :
    Arm64AbiLowerSoundTermNoTpidr onExit
      (pl.atomAddr rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy5grisu19format_shortest_optAtom.id)
      ctx envCtx ccSret3 112 .sysv grisu_l2 := by
  have hVen : ctx ⊢ AtomLiveVeneersLoaded grisu_liveAtom grisu_hints pl := by
    refine Entails.trans (Entails.trans (by sep_perm : ctx ⊢ emp ∗ ctx) (sepConj_elim_left _ _)) ?_
    refine atomLiveVeneersLoaded_of_relocs fun r hr hk hl =>
      False.elim (grisu_noLiveCallRelocs r hr hk hl)
  have hL1 := arm64AtomBridge_abiLowerSoundTermNoTpidr_liveVeneers onExit grisu_liveAtom pl ctx
    rustStdCallConvTable ccSret3 grisu_hints grisu_l1 envCtx
    rfl (fun _ h => h) (by decide +kernel) hCode hVen grisu_cert1
    (by intro _ _ _ _ h; cases h)
    (by intro _ h; cases h)
    (by intro _ _ _ _ _ h; cases h)
    hGotRefs
  change Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr grisu_liveAtom.id) ctx envCtx ccSret3
    112 .sysv grisu_l1 at hL1
  have hRef : ProofLib.V4.FnRefinesTerm arm64V4Arch .erased ctx hP grisu_l2 grisu_l1 :=
    ProofLib.V4.L2.checkRaise_sound_term arm64V4Arch .erased ctx hP grisu_l1 grisu_l2
      ProofLib.V4.L2.L2Hints.default
      (by intro _ _ h; cases h)
      (by simp [ProofLib.V4.L2.RawTableConsistent, ProofLib.V4.L2.rawTableLookup, ProofLib.V4.L2.L2Hints.default])
      grisu_cert2
  exact Arm64AbiLowerSoundTermNoTpidr.of_refines (fnLo := grisu_l1) rfl Entails.rfl hRef hL1

end VerifiedLibraries.RustStd.FloatV4
