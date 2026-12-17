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
# Placement-Generic ProofLib V4 AtomBridge Certificate for `apply_twice`

Auto-generated deterministically by `tools/vdec` (`v4_atom_bridge = true`).
- Blocks: 5, frame: 48B, maxCalleeStack: 0B, callees: 1, syms: 0.
-/

set_option autoImplicit false
set_option linter.unusedVariables false

namespace ProofLib.Arm64.Testing.V4.KcfiDemo.ApplyTwiceV4

open ProofLib.V4 ProofLib.V4.L1 ProofLib.Arm64.V4
open ProofLib.Arm64.Testing.V4.KcfiDemo

/-- Entry AAPCS64 calling convention for `apply_twice` (`CallConv Arm64Loc`). -/
@[expose] public def apply_twice_cc : CallConv Arm64Loc := {
  argLocs := [Arm64Loc.x0, Arm64Loc.x1, Arm64Loc.x2],
  retLocs := [Arm64Loc.x0],
  preservedLocs := Arm64Loc.aapcs64Preserved,
  argTys := [(.int .w64), (.int .w64), (.int .w64)],
  retTys := [(.int .w64)],
  stackAlign := 16,
  callerReturnSlot := false
}

/-- Data-driven `CallConv` entries for `apply_twice`. -/
@[expose] public def apply_twice_ccEntries : List (CallConvId × CallConv Arm64Loc) := [
  (0, apply_twice_cc),
  (1, {
    argLocs := [Arm64Loc.x0, Arm64Loc.x1],
    retLocs := [Arm64Loc.x0],
    preservedLocs := Arm64Loc.aapcs64Preserved,
    argTys := [(.int .w64), (.int .w64)],
    retTys := [(.int .w64)],
    stackAlign := 16,
    callerReturnSlot := false
  }),
  (2, {
    argLocs := [Arm64Loc.x0, Arm64Loc.x1],
    retLocs := [Arm64Loc.x0],
    preservedLocs := Arm64Loc.aapcs64Preserved,
    argTys := [(.int .w64), (.int .w64)],
    retTys := [(.int .w64)],
    stackAlign := 16,
    callerReturnSlot := false
  }),
]

/-- Data-driven `CallConvTable` for `apply_twice`. -/
@[expose] public def apply_twice_ccTable : CallConvTable Arm64Loc :=
  { lookup := fun id => (apply_twice_ccEntries.find? fun p => p.1 == id).map Prod.snd }

/-- Placement-generic `Arm64AtomHints` for `apply_twice` (`checkArm64Atom`). -/
@[expose] public def apply_twice_hints : Arm64AtomHints := {
  frameSize := 48,
  maxCalleeStack := 0,
  chunks := [.saved, .saved, .saved, .pad 8, .saved, .saved],
  spills := [],
  callees := [
    { sym := 0, target := .atom xor_directAtomId 0, addend := (0), ccId := 2, stackNeed := 0, flavor := .sysv },
  ],
  blocks := [
    { off := 0x4, insnsLen := 14, entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0, Arm64Loc.x1, Arm64Loc.x2], spOff := (0), saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp apply_twice_cc, retState := .inReg, freeSlots := [(-48), (-40), (-32), (-16), (-8)], dead := false },
    { off := 0x3c, insnsLen := 1, entryLocs := [], spOff := (-48), saved := [(Arm64Loc.x19, .spilled (-8) .w64), (Arm64Loc.x20, .spilled (-16) .w64), (Arm64Loc.x21, .spilled (-32) .w64), (Arm64Loc.x22, .inReg), (Arm64Loc.x23, .inReg), (Arm64Loc.x24, .inReg), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .spilled (-48) .w64), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)], retState := .spilled (-40) .w64, freeSlots := [], dead := false },
    { off := 0x40, insnsLen := 7, entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0, Arm64Loc.x1, Arm64Loc.x19, Arm64Loc.x20, Arm64Loc.x21], spOff := (-48), saved := [(Arm64Loc.x19, .spilled (-8) .w64), (Arm64Loc.x20, .spilled (-16) .w64), (Arm64Loc.x21, .spilled (-32) .w64), (Arm64Loc.x22, .inReg), (Arm64Loc.x23, .inReg), (Arm64Loc.x24, .inReg), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .spilled (-48) .w64), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)], retState := .spilled (-40) .w64, freeSlots := [], dead := false },
    { off := 0x5c, insnsLen := 1, entryLocs := [], spOff := (-48), saved := [(Arm64Loc.x19, .spilled (-8) .w64), (Arm64Loc.x20, .spilled (-16) .w64), (Arm64Loc.x21, .spilled (-32) .w64), (Arm64Loc.x22, .inReg), (Arm64Loc.x23, .inReg), (Arm64Loc.x24, .inReg), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .spilled (-48) .w64), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)], retState := .spilled (-40) .w64, freeSlots := [], dead := false },
    { off := 0x60, insnsLen := 10, entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0, Arm64Loc.x1, Arm64Loc.x19, Arm64Loc.x20, Arm64Loc.x21], spOff := (-48), saved := [(Arm64Loc.x19, .spilled (-8) .w64), (Arm64Loc.x20, .spilled (-16) .w64), (Arm64Loc.x21, .spilled (-32) .w64), (Arm64Loc.x22, .inReg), (Arm64Loc.x23, .inReg), (Arm64Loc.x24, .inReg), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .spilled (-48) .w64), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)], retState := .spilled (-40) .w64, freeSlots := [], dead := false },
  ],
  indCalls := [
    { offset := 0x40, ccId := 1, flavor := .sysv, isTail := false },
    { offset := 0x60, ccId := 1, flavor := .sysv, isTail := false },
  ],
  entryOff := 0x4
}

/-- Lowered De Bruijn L1 `V4Fn` for `apply_twice`. -/
@[expose] public def apply_twice_l1 : V4Fn := {
  cc := 0,
  entry := 0,
  allocas := [],
  blocks := [
    { params := [(.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.allocaAddr 0 (0)) [],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .or .w64) [0, 3],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .or .w64) [0, 6],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .or .w64) [0, 7],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .or .w64) [0, 8],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .or .w64) [0, 10],
        Op.pure (.const .w64 (18446744073709551612#64)) [],
        Op.pure (.bin .add .w64) [7, 0],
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
      term := Term.condBr 2 2 [25, 23, 21, 29, 27] 1 [] },
    { params := [],
      ops := [
      ],
      term := Term.unreachable },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.callInd 0 1 [4, 3],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .or .w64) [0, 4],
        Op.pure (.const .w64 (18446744073709551612#64)) [],
        Op.pure (.bin .add .w64) [4, 0],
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
      term := Term.condBr 2 4 [23, 21, 26, 25, 24] 3 [] },
    { params := [],
      ops := [
      ],
      term := Term.unreachable },
    { params := [(.int .w64), (.int .w64), (.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.callInd 0 1 [4, 3],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .or .w64) [0, 1],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .or .w64) [0, 5],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .or .w64) [0, 8],
        Op.call 0 2 [2, 0],
        Op.pure (.bin .add .w64) [0, 5],
      ],
      term := Term.ret [0] },
  ]
}

/-- Kernel-checked placement-generic Cert 1 certificate (`checkArm64AtomAt`) for `apply_twice`. -/
public theorem apply_twice_atom_ok :
    checkArm64AtomAt (apply_twiceAtom) apply_twice_ccTable apply_twice_hints apply_twice_l1 = true := by
  decide +kernel

/-- Kernel-checked `NoTpidr` certificate (`checkAtomNoTpidr`) for `apply_twice`. -/
public theorem apply_twice_no_tpidr :
    checkAtomNoTpidr (apply_twiceAtom) apply_twice_hints = true := by
  decide +kernel

/-- Combined `checkArm64AtomNoTpidrAt` certificate for `apply_twice`. -/
public theorem apply_twice_atom_no_tpidr_ok :
    checkArm64AtomNoTpidrAt (apply_twiceAtom) apply_twice_ccTable apply_twice_hints apply_twice_l1 = true :=
  Bool.and_eq_true_iff.mpr ⟨apply_twice_atom_ok, apply_twice_no_tpidr⟩

/-- Raised L2 `V4Fn` for `apply_twice` (`raiseFn .erased apply_twice_l1 L2Hints.default`). -/
@[expose] public def apply_twice_l2 : V4Fn :=
  ProofLib.V4.L2.raiseFn .erased apply_twice_l1 ProofLib.V4.L2.L2Hints.default

/-- Placement-generic cyclic V4 lowering soundness for `apply_twice` (`apply_twice_l2`). -/
public theorem apply_twice_lowerSound
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : AtomSep.ObjLink.LinkPlacement)
    (ctx : AtomSep.SepProp) [hPers : AtomSep.SepPersistent ctx]
    (envCtx : Arm64EnvCtx)
    (hCode : AtomSep.Entails ctx (AtomSep.ObjLink.CodeAtomLoaded (apply_twiceAtom) pl))
    (hVen : AtomSep.Entails ctx (AtomSep.ABI.V2.AtomVeneersLoaded (apply_twiceAtom) pl))
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : AtomSep.ABI.V2.CallSig) (spec : V4CallSpec AtomSep.SepProp),
      desc ∈ apply_twice_hints.callees →
      apply_twice_ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc desc.stackNeed desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      AtomSep.Entails ctx (AtomSep.ABI.V2.FnSpecAt onExit
        (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hIndCalls : ∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (targetPc : BitVec 64) (spec : V4CallSpec AtomSep.SepProp),
      desc ∈ apply_twice_hints.indCalls →
      apply_twice_ccTable.lookup desc.ccId = some calleeCc →
      envCtx.callsInd targetPc desc.ccId spec →
      ∃ (indStack : Nat) (sig : AtomSep.ABI.V2.CallSig),
        indStack ≤ (if desc.isTail then apply_twice_hints.frameSize + apply_twice_hints.maxCalleeStack else apply_twice_hints.maxCalleeStack) ∧
        callConvToCallSig? calleeCc indStack desc.flavor = some sig ∧
        AtomSep.Entails ctx (AtomSep.ABI.V2.FnSpecAt onExit targetPc
          (V4CallSpec.toCallSpec sig spec)))
    : Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr (apply_twiceAtom).id + BitVec.ofNat 64 0x4) ctx envCtx
        apply_twice_cc (apply_twice_hints.frameSize + apply_twice_hints.maxCalleeStack) .sysv apply_twice_l2 :=
  Arm64AbiLowerSoundTermNoTpidr.of_refines (fnHi := apply_twice_l2) (fnLo := apply_twice_l1) (hPers := hPers) rfl (AtomSep.Entails.refl ctx)
    (ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased ctx hPers apply_twice_l1
      ProofLib.V4.L2.L2Hints.default
      (ProofLib.V4.L2.rodataCtxOk_nil arm64V4Arch ctx)
      (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch))
    (arm64AtomBridge_abiLowerSoundTermNoTpidrAt onExit (apply_twiceAtom) pl ctx
    apply_twice_ccTable apply_twice_cc apply_twice_hints apply_twice_l1 envCtx
    rfl (fun _ h => h) hCode hVen apply_twice_atom_ok apply_twice_no_tpidr hCalls (hIndCalls := hIndCalls))

end ProofLib.Arm64.Testing.V4.KcfiDemo.ApplyTwiceV4
