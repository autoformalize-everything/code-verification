/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Upper
public import VerifiedLibraries.RustStd.Proofs.CcTable
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Generated.Sync.OnceV4
import ProofLib.Core.V4.L2.Raise

/-!
# ProofLib V4 L1/L2 Certificate for `std::sys::sync::once::futex::Once::call` (`VerifiedLibraries.RustStd.Proofs.Sync.OnceV4`)

Isolated Cert 1 (`checkArm64Atom`) and Cert 2 (`checkRaise`) lowering certificate for
`rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom` (`604` B).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.SyncV4

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L2 ProofLib.Arm64.V4
open VerifiedLibraries.RustStd

abbrev onceCallAtom :=
  rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom

private def isLiveOffBool (hints : Arm64AtomHints) (off : Nat) : Bool :=
  hints.blocks.any (fun b => !b.dead && decide (b.off ≤ off) && decide (off < b.off + b.insnsLen * 4))

private theorem isLiveOffBool_of_isLive {hints : Arm64AtomHints} {off : Nat}
    (h : isLiveAtomOffset hints off) : isLiveOffBool hints off = true := by
  rcases h with ⟨b, hb, hnd, hlo, hhi⟩
  exact List.any_eq_true.mpr ⟨b, hb, by simp [hnd, hlo, hhi]⟩

private theorem onceCall_live_call_offsets :
    onceCallAtom.relocs.all (fun r =>
      !((r.kind == .call26 || r.kind == .jump26) && isLiveOffBool onceCall_hints r.offset) ||
      (r.offset == 0x60 || r.offset == 0x124 || r.offset == 0x1f4)) = true := by
  decide

/-- `NoTpidr` + `LiveVeneers` + symbolic `indCalleeStack` lowering soundness for `Once::call`
    (`onceCallAtom`), requiring veneer hypotheses only on `0x60`, `0x124`, and `0x1f4`. -/
theorem onceCall_lower_incomplete_l2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    (closureStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded onceCallAtom pl)
    (hVenCas1 : pl.veneerAt onceCallAtom.id 0x60 = none)
    (hVenCas2 : pl.veneerAt onceCallAtom.id 0x1f4 = none)
    (hVenSwp : pl.veneerAt onceCallAtom.id 0x124 = none)
    (hCas : ∀ spec : V4CallSpec SepProp,
      envCtx.calls 0 (ccId_gpr 3 1) spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "__aarch64_cas4_acq")
        (V4CallSpec.toCallSpec (CallSig.c 3 1 0 .sysv) spec))
    (hSwp : ∀ spec : V4CallSpec SepProp,
      envCtx.calls 1 (ccId_gpr 2 1) spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "__aarch64_swp4_rel")
        (V4CallSpec.toCallSpec (CallSig.c 2 1 0 .sysv) spec))
    (hInd : ∀ (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      envCtx.callsInd fnPtr (ccId_gpr 2 0) spec →
      ctx ⊢ FnSpecAt onExit fnPtr
        (V4CallSpec.toCallSpec (CallSig.c 2 0 closureStack .sysv) spec)) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr onceCallAtom.id) ctx envCtx
      cc5_0 (96 + closureStack) .sysv onceCall_l2 := by
  have hVen' : ctx ⊢ AtomLiveVeneersLoaded onceCallAtom onceCall_hints pl := by
    refine Entails.trans (affine_elim ctx) (atomLiveVeneersLoaded_of_relocs ?_)
    intro r hr hk hlive
    have hall := List.all_eq_true.mp onceCall_live_call_offsets r hr
    have hk' : (r.kind == .call26 || r.kind == .jump26) = true := by
      rcases hk with h | h <;> simp [h]
    have hlive' : isLiveOffBool onceCall_hints r.offset = true := isLiveOffBool_of_isLive hlive
    simp only [hk', hlive', Bool.and_true, Bool.not_true, Bool.false_or, Bool.or_eq_true,
      beq_iff_eq] at hall
    rcases hall with (h1 | h2) | h3
    · rw [h1]; exact hVenCas1
    · rw [h2]; exact hVenSwp
    · rw [h3]; exact hVenCas2
  have hL1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit onceCallAtom pl ctx
    rustStdCallConvTable cc5_0 onceCall_hints onceCall_l1 envCtx
    closureStack (fun _ => 0) rfl (fun _ hl => hl) (by decide)
    hCode hVen' onceCall_cert1 (fun _ _ => Nat.zero_le _)
    (fun desc calleeCc sig spec hmem hcc hsig hcall => by
      simp only [onceCall_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · have hccEq : calleeCc = cc3_1 := by simpa [rustStdCallConvTable] using hcc.symm
        subst hccEq
        have hsigEq : sig = CallSig.c 3 1 0 .sysv := by
          simpa [callConvToCallSig?_cc3_1] using hsig.symm
        subst hsigEq
        refine ⟨rfl, ?_⟩
        simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hCas spec hcall
      · have hccEq : calleeCc = cc2_1 := by simpa [rustStdCallConvTable] using hcc.symm
        subst hccEq
        have hsigEq : sig = CallSig.c 2 1 0 .sysv := by
          simpa [callConvToCallSig?_cc2_1] using hsig.symm
        subst hsigEq
        refine ⟨rfl, ?_⟩
        simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hSwp spec hcall)
    (indCalleeStack := fun _ => closureStack)
    (hIndStackLe := fun _ _ => Nat.le_refl _)
    (hCallsInd := fun desc calleeCc sig fnPtr spec hmem hcc hsig hcall => by
      simp only [onceCall_hints, List.mem_singleton] at hmem
      subst hmem
      have hccEq : calleeCc = cc2_0 := by simpa [rustStdCallConvTable] using hcc.symm
      subst hccEq
      have hsigEq : sig = CallSig.c 2 0 closureStack .sysv := by
        simpa [callConvToCallSig?_cc2_0] using hsig.symm
      subst hsigEq
      exact hInd fnPtr spec hcall)
  have hRef : FnRefinesTerm arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
      onceCall_l2 onceCall_l1 :=
    checkRaise_sound_term arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
      onceCall_l1 onceCall_l2 L2Hints.default (by simp [L2Hints.default, RodataCtxOk])
      (by intro _ _ h; simp [L2Hints.default, rawTableLookup] at h) onceCall_cert2
  have hL2 := Arm64AbiLowerSoundTermNoTpidr.of_refines (fnHi := onceCall_l2)
    (fnLo := onceCall_l1) rfl (affine_elim ctx) hRef hL1.forget
  simpa [onceCall_hints] using hL2

private theorem onceCallComplete_no_live_calls :
    onceCallAtom.relocs.all (fun r =>
      !((r.kind == .call26 || r.kind == .jump26) &&
        isLiveOffBool onceCallComplete_hints r.offset)) = true := by
  decide

/-- `NoTpidr` + `LiveVeneers` lowering soundness for the already-completed fast path of
    `Once::call`, requiring ZERO veneer hypotheses. -/
theorem onceCallComplete_lower_l2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    (hCode : ctx ⊢ CodeAtomLoaded onceCallAtom pl) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr onceCallAtom.id) ctx envCtx
      cc5_0 96 .sysv onceCallComplete_l2 := by
  have hVen' : ctx ⊢ AtomLiveVeneersLoaded onceCallAtom onceCallComplete_hints pl := by
    refine Entails.trans (affine_elim ctx) (atomLiveVeneersLoaded_of_relocs ?_)
    intro r hr hk hlive
    have hall := List.all_eq_true.mp onceCallComplete_no_live_calls r hr
    have hk' : (r.kind == .call26 || r.kind == .jump26) = true := by
      rcases hk with h | h <;> simp [h]
    have hlive' : isLiveOffBool onceCallComplete_hints r.offset = true :=
      isLiveOffBool_of_isLive hlive
    simp only [hk', hlive', Bool.and_true, Bool.not_true] at hall
    cases hall
  have hL1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit onceCallAtom pl ctx
    rustStdCallConvTable cc5_0 onceCallComplete_hints onceCallComplete_l1 envCtx
    0 (fun _ => 0) rfl (fun _ hl => hl) (by decide)
    hCode hVen' onceCallComplete_cert1 (fun _ h => by simp [onceCallComplete_hints] at h)
    (fun _ _ _ _ h => by simp [onceCallComplete_hints] at h)
  have hRef : FnRefinesTerm arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
      onceCallComplete_l2 onceCallComplete_l1 :=
    checkRaise_sound_term arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
      onceCallComplete_l1 onceCallComplete_l2 L2Hints.default (by simp [L2Hints.default, RodataCtxOk])
      (by intro _ _ h; simp [L2Hints.default, rawTableLookup] at h) onceCallComplete_cert2
  have hL2 := Arm64AbiLowerSoundTermNoTpidr.of_refines (fnHi := onceCallComplete_l2)
    (fnLo := onceCallComplete_l1) rfl (affine_elim ctx) hRef hL1.forget
  simpa [onceCallComplete_hints] using hL2

end VerifiedLibraries.RustStd.SyncV4
end

