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
public import VerifiedLibraries.RustStd.Generated.Random.HashmapKeysV4
import ProofLib.Core.V4.L2.Raise

/-!
# ProofLib V4 L1/L2 Certificate for `std::sys::random::linux::hashmap_random_keys` (`VerifiedLibraries.RustStd.Proofs.Random.HashmapKeysV4`)

Isolated Cert 1 (`checkArm64Atom`) and Cert 2 (`checkRaise`) lowering certificate for
`rNvNtNtNtCsiKaSbYLw9fL_3std3sys6random5linux19hashmap_random_keysAtom`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.RandomV4

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L2 ProofLib.Arm64.V4
open VerifiedLibraries.RustStd

private theorem hashmapKeys_reloc_cases {r : RelocSite}
    (hr : r ∈ rNvNtNtNtCsiKaSbYLw9fL_3std3sys6random5linux19hashmap_random_keysAtom.relocs) :
    r.offset = 0x1c := by
  have : r ∈ [
      { offset := 0x1c, kind := .call26,
        target := .atom rNvNtNtNtCsiKaSbYLw9fL_3std3sys6random5linux9getrandomAtomId 0,
        addend := 0 }] := hr
  simp only [List.mem_singleton] at this
  subst this; rfl

theorem hashmapKeys_lower_l2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    (getrandomStackNeed : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded
      rNvNtNtNtCsiKaSbYLw9fL_3std3sys6random5linux19hashmap_random_keysAtom pl)
    (hVen : pl.veneerAt
      rNvNtNtNtCsiKaSbYLw9fL_3std3sys6random5linux19hashmap_random_keysAtom.id 0x1c = none)
    (hGetrandom : ∀ spec, envCtx.calls 0 (ccId_gpr 3 0) spec →
      ctx ⊢ FnSpecAt onExit
        (pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys6random5linux9getrandomAtom.id)
        (V4CallSpec.toCallSpec (CallSig.c 3 0 getrandomStackNeed .sysv) spec)) :
    Arm64AbiLowerSoundTermTpidr onExit
      (pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys6random5linux19hashmap_random_keysAtom.id)
      ctx envCtx cc0_2 (32 + getrandomStackNeed) .sysv hashmapKeys_l2 := by
  have hVenAll : ctx ⊢ AtomVeneersLoaded
      rNvNtNtNtCsiKaSbYLw9fL_3std3sys6random5linux19hashmap_random_keysAtom pl := by
    refine Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_relocs ?_)
    intro r hr _
    rw [hashmapKeys_reloc_cases hr]
    exact hVen
  have hL1 := arm64AtomBridge_abiLowerSoundTermTpidrWith onExit
    rNvNtNtNtCsiKaSbYLw9fL_3std3sys6random5linux19hashmap_random_keysAtom pl ctx
    rustStdCallConvTable cc0_2 hashmapKeys_hints hashmapKeys_l1 envCtx
    getrandomStackNeed (fun _ => getrandomStackNeed) rfl (fun _ hl => hl)
    hCode hVenAll hashmapKeys_cert1
    (fun _ _ => Nat.le_refl _)
    (fun desc calleeCc sig spec hmem hcc hsig hcall => by
      simp only [hashmapKeys_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      subst hmem
      have hccEq : calleeCc = cc3_0 := by simpa [rustStdCallConvTable] using hcc.symm
      subst hccEq
      have hsigEq : sig = CallSig.c 3 0 getrandomStackNeed .sysv := by
        simpa [callConvToCallSig?_cc3_0] using hsig.symm
      subst hsigEq
      refine ⟨rfl, ?_⟩
      have hres : pl.resolveTarget (.atom { unit := "std", idx := 56 } 0) 0 =
          pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys6random5linux9getrandomAtom.id := by
        simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
        change pl.atomAddr { unit := "std", idx := 56 } + 0#64 + 0#64 = _
        rw [BitVec.add_zero, BitVec.add_zero]; rfl
      rw [hres]; exact hGetrandom spec hcall)
  have hRef : FnRefinesTerm arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
      hashmapKeys_l2 hashmapKeys_l1 :=
    checkRaise_sound_term arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
      hashmapKeys_l1 hashmapKeys_l2 L2Hints.default (by simp [L2Hints.default, RodataCtxOk])
      (by intro _ _ h; simp [L2Hints.default, rawTableLookup] at h) hashmapKeys_cert2
  have hL2 := Arm64AbiLowerSoundTermTpidr.of_refines (fnHi := hashmapKeys_l2)
    (fnLo := hashmapKeys_l1) rfl (affine_elim ctx) hRef hL1.forget
  simpa [hashmapKeys_hints] using hL2

end VerifiedLibraries.RustStd.RandomV4
end
