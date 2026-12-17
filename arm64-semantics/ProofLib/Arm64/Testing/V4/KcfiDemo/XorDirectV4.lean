/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.V4.Core.IR
public import ProofLib.Core.V4.Core.CallConv
public import ProofLib.Arm64.V4.Arm64AtomBridge
public import ProofLib.Core.V4.L2.Raise
public import ProofLib.Arm64.Testing.V4.KcfiDemo.KcfiDemoAtoms

/-!
# Placement-Generic ProofLib V4 AtomBridge Certificate for `xor_direct`

Auto-generated deterministically by `tools/vdec` (`v4_atom_bridge = true`).
- Blocks: 1, frame: 0B, maxCalleeStack: 0B, callees: 0, syms: 0.
-/

set_option autoImplicit false
set_option linter.unusedVariables false

namespace ProofLib.Arm64.Testing.V4.KcfiDemo.XorDirectV4

open ProofLib.V4 ProofLib.V4.L1 ProofLib.Arm64.V4
open ProofLib.Arm64.Testing.V4.KcfiDemo

/-- Entry AAPCS64 calling convention for `xor_direct` (`CallConv Arm64Loc`). -/
@[expose] public def xor_direct_cc : CallConv Arm64Loc := {
  argLocs := [Arm64Loc.x0, Arm64Loc.x1],
  retLocs := [Arm64Loc.x0],
  preservedLocs := Arm64Loc.aapcs64Preserved,
  argTys := [(.int .w64), (.int .w64)],
  retTys := [(.int .w64)],
  stackAlign := 16,
  callerReturnSlot := false
}

/-- Data-driven `CallConv` entries for `xor_direct`. -/
@[expose] public def xor_direct_ccEntries : List (CallConvId × CallConv Arm64Loc) := [
  (0, xor_direct_cc),
]

/-- Data-driven `CallConvTable` for `xor_direct`. -/
@[expose] public def xor_direct_ccTable : CallConvTable Arm64Loc :=
  { lookup := fun id => (xor_direct_ccEntries.find? fun p => p.1 == id).map Prod.snd }

/-- Placement-generic `Arm64AtomHints` for `xor_direct` (`checkArm64Atom`). -/
@[expose] public def xor_direct_hints : Arm64AtomHints := {
  frameSize := 0,
  maxCalleeStack := 0,
  chunks := [],
  spills := [],
  callees := [],
  blocks := [
    { off := 0x0, insnsLen := 2, entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0, Arm64Loc.x1], spOff := (0), saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp xor_direct_cc, retState := .inReg, freeSlots := [], dead := false },
  ]
}

/-- Lowered De Bruijn L1 `V4Fn` for `xor_direct`. -/
@[expose] public def xor_direct_l1 : V4Fn := {
  cc := 0,
  entry := 0,
  allocas := [],
  blocks := [
    { params := [(.int .w64), (.int .w64)],
      ops := [
        Op.pure (.bin .xor .w64) [0, 1],
      ],
      term := Term.ret [0] },
  ]
}

/-- Kernel-checked placement-generic Cert 1 certificate (`checkArm64Atom`) for `xor_direct`. -/
public theorem xor_direct_atom_ok :
    checkArm64Atom (xor_directAtom) xor_direct_ccTable xor_direct_hints xor_direct_l1 = true := by
  decide +kernel

/-- Kernel-checked `NoTpidr` certificate (`checkAtomNoTpidr`) for `xor_direct`. -/
public theorem xor_direct_no_tpidr :
    checkAtomNoTpidr (xor_directAtom) xor_direct_hints = true := by
  decide +kernel

/-- Combined `checkArm64AtomNoTpidr` certificate for `xor_direct`. -/
public theorem xor_direct_atom_no_tpidr_ok :
    checkArm64AtomNoTpidr (xor_directAtom) xor_direct_ccTable xor_direct_hints xor_direct_l1 = true :=
  Bool.and_eq_true_iff.mpr ⟨xor_direct_atom_ok, xor_direct_no_tpidr⟩

/-- Raised L2 `V4Fn` for `xor_direct` (`raiseFn .erased xor_direct_l1 L2Hints.default`). -/
@[expose] public def xor_direct_l2 : V4Fn :=
  ProofLib.V4.L2.raiseFn .erased xor_direct_l1 ProofLib.V4.L2.L2Hints.default

/-- Placement-generic cyclic V4 lowering soundness for `xor_direct` (`xor_direct_l2`). -/
public theorem xor_direct_lowerSound
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : AtomSep.ObjLink.LinkPlacement)
    (ctx : AtomSep.SepProp) [hPers : AtomSep.SepPersistent ctx]
    (envCtx : Arm64EnvCtx)
    (hCode : AtomSep.Entails ctx (AtomSep.ObjLink.CodeAtomLoaded (xor_directAtom) pl))
    (hVen : AtomSep.Entails ctx (AtomSep.ABI.V2.AtomVeneersLoaded (xor_directAtom) pl))
    : Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr (xor_directAtom).id) ctx envCtx
        xor_direct_cc (xor_direct_hints.frameSize + xor_direct_hints.maxCalleeStack) .sysv xor_direct_l2 :=
  Arm64AbiLowerSoundTermNoTpidr.of_refines (fnHi := xor_direct_l2) (fnLo := xor_direct_l1) (hPers := hPers) rfl (AtomSep.Entails.refl ctx)
    (ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased ctx hPers xor_direct_l1
      ProofLib.V4.L2.L2Hints.default
      (ProofLib.V4.L2.rodataCtxOk_nil arm64V4Arch ctx)
      (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch))
    (arm64AtomBridge_abiLowerSoundTermNoTpidr onExit (xor_directAtom) pl ctx
    xor_direct_ccTable xor_direct_cc xor_direct_hints xor_direct_l1 envCtx
    rfl (fun _ h => h) hCode hVen xor_direct_atom_ok xor_direct_no_tpidr (fun _ _ _ _ h => nomatch h))

end ProofLib.Arm64.Testing.V4.KcfiDemo.XorDirectV4
