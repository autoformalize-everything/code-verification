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
# Placement-Generic ProofLib V4 AtomBridge Certificate for `apply_tail`

Auto-generated deterministically by `tools/vdec` (`v4_atom_bridge = true`).
- Blocks: 3, frame: 0B, maxCalleeStack: 0B, callees: 0, syms: 0.
-/

set_option autoImplicit false
set_option linter.unusedVariables false

namespace ProofLib.Arm64.Testing.V4.KcfiDemo.ApplyTailV4

open ProofLib.V4 ProofLib.V4.L1 ProofLib.Arm64.V4
open ProofLib.Arm64.Testing.V4.KcfiDemo

/-- Entry AAPCS64 calling convention for `apply_tail` (`CallConv Arm64Loc`). -/
@[expose] public def apply_tail_cc : CallConv Arm64Loc := {
  argLocs := [Arm64Loc.x0, Arm64Loc.x1, Arm64Loc.x2],
  retLocs := [Arm64Loc.x0],
  preservedLocs := Arm64Loc.aapcs64Preserved,
  argTys := [(.int .w64), (.int .w64), (.int .w64)],
  retTys := [(.int .w64)],
  stackAlign := 16,
  callerReturnSlot := false
}

/-- Data-driven `CallConv` entries for `apply_tail`. -/
@[expose] public def apply_tail_ccEntries : List (CallConvId × CallConv Arm64Loc) := [
  (0, apply_tail_cc),
  (1, {
    argLocs := [Arm64Loc.x0, Arm64Loc.x1],
    retLocs := [Arm64Loc.x0],
    preservedLocs := Arm64Loc.aapcs64Preserved,
    argTys := [(.int .w64), (.int .w64)],
    retTys := [(.int .w64)],
    stackAlign := 16,
    callerReturnSlot := false
  }),
]

/-- Data-driven `CallConvTable` for `apply_tail`. -/
@[expose] public def apply_tail_ccTable : CallConvTable Arm64Loc :=
  { lookup := fun id => (apply_tail_ccEntries.find? fun p => p.1 == id).map Prod.snd }

/-- Placement-generic `Arm64AtomHints` for `apply_tail` (`checkArm64Atom`). -/
@[expose] public def apply_tail_hints : Arm64AtomHints := {
  frameSize := 0,
  maxCalleeStack := 0,
  chunks := [],
  spills := [],
  callees := [],
  blocks := [
    { off := 0x4, insnsLen := 8, entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0, Arm64Loc.x1, Arm64Loc.x2], spOff := (0), saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp apply_tail_cc, retState := .inReg, freeSlots := [], dead := false },
    { off := 0x24, insnsLen := 1, entryLocs := [], spOff := (0), saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp apply_tail_cc, retState := .inReg, freeSlots := [], dead := false },
    { off := 0x28, insnsLen := 1, entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0, Arm64Loc.x1, Arm64Loc.x3], spOff := (0), saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp apply_tail_cc, retState := .inReg, freeSlots := [], dead := false },
  ],
  indCalls := [
    { offset := 0x28, ccId := 1, flavor := .sysv, isTail := true },
  ],
  entryOff := 0x4
}

/-- Lowered De Bruijn L1 `V4Fn` for `apply_tail`. -/
@[expose] public def apply_tail_l1 : V4Fn := {
  cc := 0,
  entry := 0,
  allocas := [],
  blocks := [
    { params := [(.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .or .w64) [0, 3],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .or .w64) [0, 4],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .or .w64) [0, 5],
        Op.pure (.const .w64 (18446744073709551612#64)) [],
        Op.pure (.bin .add .w64) [5, 0],
        Op.load .w32 0,
        Op.pure (.zext .w32 .w64) [0],
        Op.undef (.int .w64),
        Op.pure (.trunc .w64 .w32) [0],
        Op.pure (.const .w32 (25068#32)) [],
        Op.pure (.insertBits .w32 0 16) [1, 0],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.trunc .w64 .w32) [0],
        Op.pure (.const .w32 (33456#32)) [],
        Op.pure (.insertBits .w32 16 16) [1, 0],
        Op.pure (.zext .w32 .w64) [0],
        Op.pure (.trunc .w64 .w32) [9],
        Op.pure (.trunc .w64 .w32) [1],
        Op.pure (.bin .sub .w32) [1, 0],
        Op.pure (.const .w32 (0#32)) [],
        Op.pure (.cmp .slt .w32) [1, 0],
        Op.pure (.cmp .eq .w32) [2, 1],
        Op.pure (.cmp .uge .w32) [5, 4],
        Op.pure (.ovf .subS .w32) [6, 5],
      ],
      term := Term.condBr 2 2 [23, 21, 25] 1 [] },
    { params := [],
      ops := [
      ],
      term := Term.unreachable },
    { params := [(.int .w64), (.int .w64), (.int .w64)],
      ops := [
      ],
      term := Term.tailCallInd 0 1 [2, 1] },
  ]
}

/-- Kernel-checked placement-generic Cert 1 certificate (`checkArm64AtomAt`) for `apply_tail`. -/
public theorem apply_tail_atom_ok :
    checkArm64AtomAt (apply_tailAtom) apply_tail_ccTable apply_tail_hints apply_tail_l1 = true := by
  decide +kernel

/-- Kernel-checked `NoTpidr` certificate (`checkAtomNoTpidr`) for `apply_tail`. -/
public theorem apply_tail_no_tpidr :
    checkAtomNoTpidr (apply_tailAtom) apply_tail_hints = true := by
  decide +kernel

/-- Combined `checkArm64AtomNoTpidrAt` certificate for `apply_tail`. -/
public theorem apply_tail_atom_no_tpidr_ok :
    checkArm64AtomNoTpidrAt (apply_tailAtom) apply_tail_ccTable apply_tail_hints apply_tail_l1 = true :=
  Bool.and_eq_true_iff.mpr ⟨apply_tail_atom_ok, apply_tail_no_tpidr⟩

/-- Raised L2 `V4Fn` for `apply_tail` (`raiseFn .erased apply_tail_l1 L2Hints.default`). -/
@[expose] public def apply_tail_l2 : V4Fn :=
  ProofLib.V4.L2.raiseFn .erased apply_tail_l1 ProofLib.V4.L2.L2Hints.default

/-- Placement-generic cyclic V4 lowering soundness for `apply_tail` (`apply_tail_l2`). -/
public theorem apply_tail_lowerSound
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : AtomSep.ObjLink.LinkPlacement)
    (ctx : AtomSep.SepProp) [hPers : AtomSep.SepPersistent ctx]
    (envCtx : Arm64EnvCtx)
    (hCode : AtomSep.Entails ctx (AtomSep.ObjLink.CodeAtomLoaded (apply_tailAtom) pl))
    (hVen : AtomSep.Entails ctx (AtomSep.ABI.V2.AtomVeneersLoaded (apply_tailAtom) pl))
    (hIndCalls : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (targetPc : BitVec 64) (spec : V4CallSpec AtomSep.SepProp),
      desc ∈ apply_tail_hints.indCalls →
      apply_tail_ccTable.lookup desc.ccId = some calleeCc →
      envCtx.callsInd targetPc desc.ccId spec →
      ∃ (indStack : Nat) (sig : AtomSep.ABI.V2.CallSig),
        indStack ≤ (if desc.isTail then apply_tail_hints.frameSize + apply_tail_hints.maxCalleeStack else apply_tail_hints.maxCalleeStack) ∧
        callConvToCallSig? calleeCc indStack desc.flavor = some sig ∧
        AtomSep.Entails ctx (AtomSep.ABI.V2.FnSpecAt onExit targetPc
          (V4CallSpec.toCallSpec sig spec)))
    : Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr (apply_tailAtom).id + BitVec.ofNat 64 0x4) ctx envCtx
        apply_tail_cc (apply_tail_hints.frameSize + apply_tail_hints.maxCalleeStack) .sysv apply_tail_l2 :=
  Arm64AbiLowerSoundTermNoTpidr.of_refines (fnHi := apply_tail_l2) (fnLo := apply_tail_l1) (hPers := hPers) rfl (AtomSep.Entails.refl ctx)
    (ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased ctx hPers apply_tail_l1
      ProofLib.V4.L2.L2Hints.default
      (ProofLib.V4.L2.rodataCtxOk_nil arm64V4Arch ctx)
      (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch))
    (arm64AtomBridge_abiLowerSoundTermNoTpidrAt onExit (apply_tailAtom) pl ctx
    apply_tail_ccTable apply_tail_cc apply_tail_hints apply_tail_l1 envCtx
    rfl (fun _ h => h) hCode hVen apply_tail_atom_ok apply_tail_no_tpidr (fun _ _ _ _ h => nomatch h) (hIndCalls := hIndCalls))

end ProofLib.Arm64.Testing.V4.KcfiDemo.ApplyTailV4
