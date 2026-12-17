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
public import VerifiedLibraries.RustStd.Generated.Env.ArgsOsV4

/-!
# ProofLib V4 L1/L2 Certificate for `std::env::args_os` (`VerifiedLibraries.RustStd.Proofs.Env.ArgsOsV4`)

Isolated Cert 1 (`checkArm64Atom`) and Cert 2 (`checkRaise`) lowering certificate for
`rNvNtCsiKaSbYLw9fL_3std3env7args_osAtom` (`480` B).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.EnvV4

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L2 ProofLib.Arm64.V4
open VerifiedLibraries.RustStd

abbrev argsOsV4Atom := rNvNtCsiKaSbYLw9fL_3std3env7args_osAtom

/-- `NoTpidr` + `LiveVeneers` + single-insn data-ref lowering soundness for `std::env::args_os`. -/
theorem argsOs_lower_l2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    (allocStackNeed : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded argsOsV4Atom pl)
    (hVen : ∀ off : Nat, pl.veneerAt argsOsV4Atom.id off = none)
    (hSym10 : envCtx.symAddr 10 =
      pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0AtomId + 24#64)
    (hSym11 : envCtx.symAddr 11 =
      pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0AtomId + 32#64)
    (hShim : ∀ spec : V4CallSpec SepProp,
      envCtx.calls 0 (ccId_gpr 0 0) spec →
      ctx ⊢ FnSpecAt onExit
        (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
        (V4CallSpec.toCallSpec (CallSig.c 0 0 0 .sysv) spec))
    (hAlloc : ∀ spec : V4CallSpec SepProp,
      envCtx.calls 1 (ccId_gpr 2 1) spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc")
        (V4CallSpec.toCallSpec (CallSig.c 2 1 allocStackNeed .sysv) spec))
    (hStrlen : ∀ spec : V4CallSpec SepProp,
      envCtx.calls 2 (ccId_gpr 1 1) spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "strlen")
        (V4CallSpec.toCallSpec (CallSig.c 1 1 0 .sysv) spec))
    (hMemcpy : ∀ spec : V4CallSpec SepProp,
      envCtx.calls 3 (ccId_gpr 3 1) spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "memcpy")
        (V4CallSpec.toCallSpec (CallSig.c 3 1 0 .sysv) spec)) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr argsOsV4Atom.id) ctx envCtx
      ccSret0 (128 + allocStackNeed) .sysv argsOs_l2 := by
  have hVen' : ctx ⊢ AtomLiveVeneersLoaded argsOsV4Atom argsOs_hints pl :=
    Entails.trans (affine_elim ctx) (atomLiveVeneersLoaded_of_relocs (fun r _ _ _ => hVen r.offset))
  let calleeStack : Arm64AtomCalleeDesc → Nat := fun d =>
    if d.sym == 1 then allocStackNeed else 0
  have hL1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit argsOsV4Atom pl ctx
    rustStdCallConvTable ccSret0 argsOs_hints argsOs_l1 envCtx
    allocStackNeed calleeStack rfl (fun _ hl => hl) (by decide)
    hCode hVen' argsOs_cert1
    (fun d hd => by
      simp only [argsOs_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl <;> simp [calleeStack])
    (fun desc calleeCc sig spec hmem hcc hsig hcall => by
      simp only [argsOs_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl
      · have hccEq : calleeCc = cc0_0 := by simpa [rustStdCallConvTable] using hcc.symm
        subst hccEq
        have hsigEq : sig = CallSig.c 0 0 0 .sysv := by
          simpa [calleeStack, callConvToCallSig?_cc0_0] using hsig.symm
        subst hsigEq
        refine ⟨rfl, ?_⟩
        simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hShim spec hcall
      · have hccEq : calleeCc = cc2_1 := by simpa [rustStdCallConvTable] using hcc.symm
        subst hccEq
        have hsigEq : sig = CallSig.c 2 1 allocStackNeed .sysv := by
          simpa [calleeStack, callConvToCallSig?_cc2_1] using hsig.symm
        subst hsigEq
        refine ⟨rfl, ?_⟩
        simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hAlloc spec hcall
      · have hccEq : calleeCc = cc1_1 := by simpa [rustStdCallConvTable] using hcc.symm
        subst hccEq
        have hsigEq : sig = CallSig.c 1 1 0 .sysv := by
          simpa [calleeStack, callConvToCallSig?_cc1_1] using hsig.symm
        subst hsigEq
        refine ⟨rfl, ?_⟩
        simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hStrlen spec hcall
      · have hccEq : calleeCc = cc3_1 := by simpa [rustStdCallConvTable] using hcc.symm
        subst hccEq
        have hsigEq : sig = CallSig.c 3 1 0 .sysv := by
          simpa [calleeStack, callConvToCallSig?_cc3_1] using hsig.symm
        subst hsigEq
        refine ⟨rfl, ?_⟩
        simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hMemcpy spec hcall)
    (fun desc hmem => by
      simp only [argsOs_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      have hid : rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0AtomId =
          { unit := "std", idx := 209 } := rfl
      rcases hmem with rfl | rfl
      · simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, ← hid] using hSym10
      · simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, ← hid] using hSym11)
  have hRef : FnRefinesTerm arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
      argsOs_l2 argsOs_l1 :=
    checkRaise_sound_term arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
      argsOs_l1 argsOs_l2 L2Hints.default (by simp [L2Hints.default, RodataCtxOk])
      (by intro _ _ h; simp [L2Hints.default, rawTableLookup] at h) argsOs_cert2
  have hL2 := Arm64AbiLowerSoundTermNoTpidr.of_refines (fnHi := argsOs_l2)
    (fnLo := argsOs_l1) rfl (affine_elim ctx) hRef hL1.forget
  simpa [argsOs_hints] using hL2

end VerifiedLibraries.RustStd.EnvV4
end
