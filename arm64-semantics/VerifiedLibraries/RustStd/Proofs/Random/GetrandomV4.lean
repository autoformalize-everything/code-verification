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
public import VerifiedLibraries.RustStd.Generated.Random.GetrandomV4
import ProofLib.Core.V4.L2.Raise

/-!
# ProofLib V4 L1/L2 Certificate for `std::sys::random::linux::getrandom` (`VerifiedLibraries.RustStd.Proofs.Random.GetrandomV4`)

Isolated Cert 1 (`checkArm64Atom`) and Cert 2 (`checkRaise`) lowering certificate for
`rNvNtNtNtCsiKaSbYLw9fL_3std3sys6random5linux9getrandomAtom` (`1556` B) on the static-musl
fast `SYS_getrandom` path (`GETRANDOM_AVAILABLE != 0`, weak `"getrandom"` GOT slot null).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.RandomV4

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L2 ProofLib.Arm64.V4
open VerifiedLibraries.RustStd

abbrev getrandomV4Atom :=
  rNvNtNtNtCsiKaSbYLw9fL_3std3sys6random5linux9getrandomAtom

abbrev getrandomAvailV4Atom :=
  rNvNvNtNtNtCsiKaSbYLw9fL_3std3sys6random5linux9getrandom19GETRANDOM_AVAILABLE_0Atom

private def isLiveOffBool (hints : Arm64AtomHints) (off : Nat) : Bool :=
  hints.blocks.any (fun b => !b.dead && decide (b.off ≤ off) && decide (off < b.off + b.insnsLen * 4))

private theorem isLiveOffBool_of_isLive {hints : Arm64AtomHints} {off : Nat}
    (h : isLiveAtomOffset hints off) : isLiveOffBool hints off = true := by
  rcases h with ⟨b, hb, hnd, hlo, hhi⟩
  exact List.any_eq_true.mpr ⟨b, hb, by simp [hnd, hlo, hhi]⟩

private theorem getrandom_live_call_offsets :
    getrandomV4Atom.relocs.all (fun r =>
      !((r.kind == .call26 || r.kind == .jump26) && isLiveOffBool getrandom_hints r.offset) ||
      (r.offset == 0x110 || r.offset == 0x28c)) = true := by
  decide

/-- `NoTpidr` + `LiveVeneers` + single-insn data/GOT lowering soundness for
    `std::sys::random::linux::getrandom`, requiring veneer hypotheses only on `0x110` and `0x28c`. -/
theorem getrandom_lower_l2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    (syscallStackNeed : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded getrandomV4Atom pl)
    (hGot : ctx ⊢ GotSlotFrozen pl (.sym "getrandom" true))
    (hVen110 : pl.veneerAt getrandomV4Atom.id 0x110 = none)
    (hVen28c : pl.veneerAt getrandomV4Atom.id 0x28c = none)
    (hSym1 : envCtx.symAddr 1 = pl.atomAddr getrandomAvailV4Atom.id)
    (hSym2 : envCtx.symAddr 2 = pl.atomAddr getrandomAvailV4Atom.id + 4#64)
    (hSym3 : envCtx.symAddr 3 = pl.gotSlot (.sym "getrandom" true))
    (hSyscall : ∀ spec : V4CallSpec SepProp,
      envCtx.calls 0 (ccId_gpr 4 1) spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "syscall")
        (V4CallSpec.toCallSpec (CallSig.c 4 1 syscallStackNeed .sysv) spec)) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr getrandomV4Atom.id) ctx envCtx
      cc3_0 (544 + syscallStackNeed) .sysv getrandom_l2 := by
  have hVen' : ctx ⊢ AtomLiveVeneersLoaded getrandomV4Atom getrandom_hints pl := by
    refine Entails.trans (affine_elim ctx) (atomLiveVeneersLoaded_of_relocs ?_)
    intro r hr hk hlive
    have hall := List.all_eq_true.mp getrandom_live_call_offsets r hr
    have hk' : (r.kind == .call26 || r.kind == .jump26) = true := by
      rcases hk with h | h <;> simp [h]
    have hlive' : isLiveOffBool getrandom_hints r.offset = true := isLiveOffBool_of_isLive hlive
    simp only [hk', hlive', Bool.and_true, Bool.not_true, Bool.false_or, Bool.or_eq_true,
      beq_iff_eq] at hall
    rcases hall with h1 | h2
    · rw [h1]; exact hVen110
    · rw [h2]; exact hVen28c
  have hL1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit getrandomV4Atom pl ctx
    rustStdCallConvTable cc3_0 getrandom_hints getrandom_l1 envCtx
    syscallStackNeed (fun _ => syscallStackNeed) rfl (fun _ hl => hl) (by decide)
    hCode hVen' getrandom_cert1 (fun _ _ => Nat.le_refl _)
    (fun desc calleeCc sig spec hmem hcc hsig hcall => by
      simp only [getrandom_hints, List.mem_singleton] at hmem
      subst hmem
      have hccEq : calleeCc = cc4_1 := by simpa [rustStdCallConvTable] using hcc.symm
      subst hccEq
      have hsigEq : sig = CallSig.c 4 1 syscallStackNeed .sysv := by
        simpa [callConvToCallSig?_cc4_1] using hsig.symm
      subst hsigEq
      refine ⟨rfl, ?_⟩
      simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hSyscall spec hcall)
    (fun desc hmem => by
      simp only [getrandom_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      have hid : getrandomAvailV4Atom.id = { unit := "std", idx := 208 } := rfl
      rcases hmem with rfl | rfl
      · simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, ← hid] using hSym1
      · simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, ← hid] using hSym2)
    (hGotPairs := fun desc hmem => by
      simp only [getrandom_hints, List.mem_singleton] at hmem
      subst hmem
      exact ⟨by simpa using hSym3, hGot⟩)
  have hRef : FnRefinesTerm arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
      getrandom_l2 getrandom_l1 :=
    checkRaise_sound_term arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
      getrandom_l1 getrandom_l2 L2Hints.default (by simp [L2Hints.default, RodataCtxOk])
      (by intro _ _ h; simp [L2Hints.default, rawTableLookup] at h) getrandom_cert2
  have hL2 := Arm64AbiLowerSoundTermNoTpidr.of_refines (fnHi := getrandom_l2)
    (fnLo := getrandom_l1) rfl (affine_elim ctx) hRef hL1.forget
  simpa [getrandom_hints] using hL2

end VerifiedLibraries.RustStd.RandomV4
end
