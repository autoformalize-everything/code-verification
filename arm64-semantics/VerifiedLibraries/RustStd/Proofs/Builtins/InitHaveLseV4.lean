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
public import VerifiedLibraries.RustStd.Generated.Builtins.InitHaveLseV4
import ProofLib.Core.V4.L2.Raise

/-!
# V4 L1/L2 Certificates for `init_have_lse_atomics` (`VerifiedLibraries.RustStd.Proofs.Builtins.InitHaveLseV4`)

Isolated Cert 1 (`checkArm64Atom`) and Cert 2 (`checkRaise`) certificates for
`init_have_lse_atomicsAtom`. Keeps `hints`, `l1`, `cert1`, and `cert2` private and exports only
`@[expose] def initHaveLse_l2` and `initHaveLse_lower_l2`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd

open Arm64.Process
open AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L1 ProofLib.V4.L2 ProofLib.Arm64.V4

private theorem initHaveLse_noTls : fnUsesTlsBase initHaveLse_l1 = false := by
  decide +kernel

public section

/-- Placement-generic `tpidr`-free V4 L2 lowering theorem for `init_have_lse_atomicsAtom`. -/
theorem initHaveLse_lower_l2 {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded init_have_lse_atomicsAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded init_have_lse_atomicsAtom pl)
    (hSym1 : envCtx.symAddr 1 = pl.atomAddr aarch64_have_lse_atomicsAtom.id)
    (hGetauxval : ∀ spec, envCtx.calls 0 (ccId_gpr 1 1) spec →
      pl.isUndefWeakTarget (.sym "getauxval" false) = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.symAddr "getauxval")
        (V4CallSpec.toCallSpec (CallSig.c 1 1 32 .sysv) spec))) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr init_have_lse_atomicsAtom.id)
      ctx envCtx cc0_0 48 .sysv initHaveLse_l2 := by
  have hL1 : Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr init_have_lse_atomicsAtom.id)
      ctx envCtx cc0_0 48 .sysv initHaveLse_l1 :=
    arm64AtomBridge_abiLowerSoundTermNoTpidr_noTls onExit init_have_lse_atomicsAtom pl ctx
      rustStdCallConvTable cc0_0 initHaveLse_hints initHaveLse_l1 envCtx
      rfl (by intro l hl; exact hl) initHaveLse_noTls hCode hVen initHaveLse_cert1
      (by
        intro desc calleeCc sig spec hmem hcc hsig hcall
        simp only [initHaveLse_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
        subst hmem
        have hccEq : calleeCc = cc1_1 := Option.some.inj (hcc.symm.trans rfl)
        subst hccEq
        have hsigEq : sig = CallSig.c 1 1 32 .sysv := Option.some.inj (hsig.symm.trans rfl)
        subst hsigEq
        simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hGetauxval spec hcall)
      (by
        intro desc hmem
        simp only [initHaveLse_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
        subst hmem
        simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.add_zero] using
          hSym1.trans (congrArg pl.atomAddr (by decide : aarch64_have_lse_atomicsAtom.id = _)))
  have hPers : arm64V4Arch.logic.Persistent emp :=
    (AtomSep.IPM.instIsPersistentEmp (L := arm64V4Arch.logic)).1
  have hRef : FnRefinesTerm arm64V4Arch .erased emp hPers initHaveLse_l2 initHaveLse_l1 :=
    checkRaise_sound_term arm64V4Arch .erased emp hPers
      initHaveLse_l1 initHaveLse_l2 L2Hints.default
      (by intro _ _ h; cases h) (by intro _ _ h; cases h) initHaveLse_cert2
  exact Arm64AbiLowerSoundTermNoTpidr.of_refines (fnLo := initHaveLse_l1) (hPers := hPers)
    rfl (affine_elim _) hRef hL1

end

end VerifiedLibraries.RustStd
