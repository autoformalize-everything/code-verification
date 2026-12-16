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
# Placement-Generic ProofLib V4 AtomBridge Certificate for `add_op`

Auto-generated deterministically by `tools/vdec` (`v4_atom_bridge = true`).
- Blocks: 1, frame: 0B, maxCalleeStack: 0B, callees: 0, syms: 0.
-/

set_option autoImplicit false
set_option linter.unusedVariables false

namespace ProofLib.Arm64.Testing.V4.KcfiDemo.AddOpV4

open ProofLib.V4 ProofLib.V4.L1 ProofLib.Arm64.V4
open ProofLib.Arm64.Testing.V4.KcfiDemo

/-- Entry AAPCS64 calling convention for `add_op` (`CallConv Arm64Loc`). -/
@[expose] public def add_op_cc : CallConv Arm64Loc := {
  argLocs := [Arm64Loc.x0, Arm64Loc.x1],
  retLocs := [Arm64Loc.x0],
  preservedLocs := Arm64Loc.aapcs64Preserved,
  argTys := [(.int .w64), (.int .w64)],
  retTys := [(.int .w64)],
  stackAlign := 16,
  callerReturnSlot := false
}

/-- Data-driven `CallConv` entries for `add_op`. -/
@[expose] public def add_op_ccEntries : List (CallConvId × CallConv Arm64Loc) := [
  (0, add_op_cc),
]

/-- Data-driven `CallConvTable` for `add_op`. -/
@[expose] public def add_op_ccTable : CallConvTable Arm64Loc :=
  { lookup := fun id => (add_op_ccEntries.find? fun p => p.1 == id).map Prod.snd }

/-- Placement-generic `Arm64AtomHints` for `add_op` (`checkArm64Atom`). -/
@[expose] public def add_op_hints : Arm64AtomHints := {
  frameSize := 0,
  maxCalleeStack := 0,
  chunks := [],
  spills := [],
  callees := [],
  blocks := [
    { off := 0x4, insnsLen := 2, entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0, Arm64Loc.x1], spOff := (0), saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp add_op_cc, retState := .inReg, freeSlots := [], dead := false },
  ],
  entryOff := 0x4
}

/-- Lowered De Bruijn L1 `V4Fn` for `add_op`. -/
@[expose] public def add_op_l1 : V4Fn := {
  cc := 0,
  entry := 0,
  allocas := [],
  blocks := [
    { params := [(.int .w64), (.int .w64)],
      ops := [
        Op.pure (.bin .add .w64) [0, 1],
      ],
      term := Term.ret [0] },
  ]
}

/-- Kernel-checked placement-generic Cert 1 certificate (`checkArm64AtomAt`) for `add_op`. -/
public theorem add_op_atom_ok :
    checkArm64AtomAt (add_opAtom) add_op_ccTable add_op_hints add_op_l1 = true := by
  decide +kernel

/-- Kernel-checked `NoTpidr` certificate (`checkAtomNoTpidr`) for `add_op`. -/
public theorem add_op_no_tpidr :
    checkAtomNoTpidr (add_opAtom) add_op_hints = true := by
  decide +kernel

/-- Combined `checkArm64AtomNoTpidrAt` certificate for `add_op`. -/
public theorem add_op_atom_no_tpidr_ok :
    checkArm64AtomNoTpidrAt (add_opAtom) add_op_ccTable add_op_hints add_op_l1 = true :=
  Bool.and_eq_true_iff.mpr ⟨add_op_atom_ok, add_op_no_tpidr⟩

/-- Raised L2 `V4Fn` for `add_op` (`raiseFn .erased add_op_l1 L2Hints.default`). -/
@[expose] public def add_op_l2 : V4Fn :=
  ProofLib.V4.L2.raiseFn .erased add_op_l1 ProofLib.V4.L2.L2Hints.default

/-- Placement-generic cyclic V4 lowering soundness for `add_op` (`add_op_l2`). -/
public theorem add_op_lowerSound
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : AtomSep.ObjLink.LinkPlacement)
    (ctx : AtomSep.SepProp) [hPers : AtomSep.SepPersistent ctx]
    (envCtx : Arm64EnvCtx)
    (hCode : AtomSep.Entails ctx (AtomSep.ObjLink.CodeAtomLoaded (add_opAtom) pl))
    (hVen : AtomSep.Entails ctx (AtomSep.ABI.V2.AtomVeneersLoaded (add_opAtom) pl))
    : Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr (add_opAtom).id + BitVec.ofNat 64 0x4) ctx envCtx
        add_op_cc (add_op_hints.frameSize + add_op_hints.maxCalleeStack) .sysv add_op_l2 :=
  Arm64AbiLowerSoundTermNoTpidr.of_refines (fnHi := add_op_l2) (fnLo := add_op_l1) (hPers := hPers) rfl (AtomSep.Entails.refl ctx)
    (ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased ctx hPers add_op_l1
      ProofLib.V4.L2.L2Hints.default
      (ProofLib.V4.L2.rodataCtxOk_nil arm64V4Arch ctx)
      (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch))
    (arm64AtomBridge_abiLowerSoundTermNoTpidrAt onExit (add_opAtom) pl ctx
    add_op_ccTable add_op_cc add_op_hints add_op_l1 envCtx
    rfl (fun _ h => h) hCode hVen add_op_atom_ok add_op_no_tpidr (fun _ _ _ _ h => nomatch h))

end ProofLib.Arm64.Testing.V4.KcfiDemo.AddOpV4
