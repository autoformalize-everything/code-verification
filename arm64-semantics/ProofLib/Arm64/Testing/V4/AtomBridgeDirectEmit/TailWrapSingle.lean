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
public import ProofLib.Arm64.Testing.V4.AtomBridgeDirectEmit.Atoms

/-!
# Placement-Generic ProofLib V4 AtomBridge Certificate for `tailWrap`

Auto-generated deterministically by `tools/vdec` (`v4_atom_bridge = true`).
- Blocks: 3, frame: 0B, maxCalleeStack: 64B, callees: 1, syms: 1.
-/

set_option autoImplicit false
set_option linter.unusedVariables false

namespace ProofLib.Arm64.Testing.V4.AtomBridgeDirectEmit.TailWrapSingle

open ProofLib.V4 ProofLib.V4.L1 ProofLib.Arm64.V4
open ProofLib.Arm64.Testing.V4.AtomBridgeDirectEmit.Atoms

/-- Entry AAPCS64 calling convention for `tailWrap` (`CallConv Arm64Loc`). -/
@[expose] public def tailWrap_cc : CallConv Arm64Loc := {
  argLocs := [Arm64Loc.x0, Arm64Loc.x1, Arm64Loc.x2],
  retLocs := [Arm64Loc.x0],
  preservedLocs := Arm64Loc.aapcs64Preserved,
  argTys := [(.int .w64), (.int .w64), (.int .w64)],
  retTys := [(.int .w64)],
  stackAlign := 16,
  callerReturnSlot := false
}

/-- Data-driven `CallConv` entries for `tailWrap`. -/
@[expose] public def tailWrap_ccEntries : List (CallConvId × CallConv Arm64Loc) := [
  (0, tailWrap_cc),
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

/-- Data-driven `CallConvTable` for `tailWrap`. -/
@[expose] public def tailWrap_ccTable : CallConvTable Arm64Loc :=
  { lookup := fun id => (tailWrap_ccEntries.find? fun p => p.1 == id).map Prod.snd }

/-- Placement-generic `Arm64AtomHints` for `tailWrap` (`checkArm64Atom`). -/
@[expose] public def tailWrap_hints : Arm64AtomHints := {
  frameSize := 0,
  maxCalleeStack := 64,
  chunks := [],
  spills := [],
  callees := [
    { sym := 1, target := .atom tailTargetAtomId 0, addend := (0), ccId := 1, stackNeed := 32, flavor := .sysv },
  ],
  blocks := [
    { off := 0x0, insnsLen := 1, entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0, Arm64Loc.x1, Arm64Loc.x2], spOff := (0), saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp tailWrap_cc, retState := .inReg, freeSlots := [], dead := false },
    { off := 0x4, insnsLen := 4, entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0, Arm64Loc.x2], spOff := (0), saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp tailWrap_cc, retState := .inReg, freeSlots := [], dead := false },
    { off := 0x14, insnsLen := 0, entryLocs := [], spOff := (0), saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp tailWrap_cc, retState := .inReg, freeSlots := [], dead := true },
  ],
  syms := [
    { sym := 0, target := .atom roDataAtomId 0, addend := (4) },
  ]
}

/-- Lowered De Bruijn L1 `V4Fn` for `tailWrap`. -/
@[expose] public def tailWrap_l1 : V4Fn := {
  cc := 0,
  entry := 0,
  allocas := [],
  blocks := [
    { params := [(.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .eq .w64) [3, 0],
      ],
      term := Term.condBr 0 2 [] 1 [4, 2] },
    { params := [(.int .w64), (.int .w64)],
      ops := [
        Op.pure (.symAddr 0 (0)) [],
        Op.pure (.bin .add .w64) [2, 1],
      ],
      term := Term.tailCall 1 1 [0, 1] },
    { params := [],
      ops := [
      ],
      term := Term.unreachable },
  ]
}

/-- Kernel-checked placement-generic Cert 1 certificate (`checkArm64Atom`) for `tailWrap`. -/
public theorem tailWrap_atom_ok :
    checkArm64Atom (tailWrapAtom) tailWrap_ccTable tailWrap_hints tailWrap_l1 = true := by
  decide +kernel

/-- Raised L2 `V4Fn` for `tailWrap` (`raiseFn .erased tailWrap_l1 L2Hints.default`). -/
@[expose] public def tailWrap_l2 : V4Fn :=
  ProofLib.V4.L2.raiseFn .erased tailWrap_l1 ProofLib.V4.L2.L2Hints.default

/-- Placement-generic cyclic V4 lowering soundness for `tailWrap` (`tailWrap_l2`). -/
public theorem tailWrap_lowerSound
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : AtomSep.ObjLink.LinkPlacement)
    (ctx : AtomSep.SepProp) [hPers : AtomSep.SepPersistent ctx]
    (envCtx : Arm64EnvCtx)
    (hCode : AtomSep.Entails ctx (AtomSep.ObjLink.CodeAtomLoaded (tailWrapAtom) pl))
    (hVen : AtomSep.Entails ctx (AtomSep.ABI.V2.AtomVeneersLoaded (tailWrapAtom) pl))
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : AtomSep.ABI.V2.CallSig) (spec : V4CallSpec AtomSep.SepProp),
      desc ∈ tailWrap_hints.callees →
      tailWrap_ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc desc.stackNeed desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      AtomSep.Entails ctx (AtomSep.ABI.V2.FnSpecAt onExit
        (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hSyms : ∀ desc ∈ tailWrap_hints.syms,
      envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend)
    : Arm64AbiLowerSoundTermTpidr onExit (pl.atomAddr (tailWrapAtom).id) ctx envCtx
        tailWrap_cc (tailWrap_hints.frameSize + tailWrap_hints.maxCalleeStack) .sysv tailWrap_l2 :=
  Arm64AbiLowerSoundTermTpidr.of_refines (fnHi := tailWrap_l2) (fnLo := tailWrap_l1) (hPers := hPers) rfl (AtomSep.Entails.refl ctx)
    (ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased ctx hPers tailWrap_l1
      ProofLib.V4.L2.L2Hints.default
      (ProofLib.V4.L2.rodataCtxOk_nil arm64V4Arch ctx)
      (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch))
    (arm64AtomBridge_abiLowerSoundTermTpidr_syms onExit (tailWrapAtom) pl ctx
    tailWrap_ccTable tailWrap_cc tailWrap_hints tailWrap_l1 envCtx
    rfl (fun _ h => h) hCode hVen tailWrap_atom_ok hCalls hSyms)

/-- Placement-generic cyclic V4 lowering soundness exposing `FrameChunksAbLayout` and symbolic callee stacks for `tailWrap` (`tailWrap_l2`). -/
public theorem tailWrap_lowerSoundWith
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : AtomSep.ObjLink.LinkPlacement)
    (ctx : AtomSep.SepProp) [hPers : AtomSep.SepPersistent ctx]
    (envCtx : Arm64EnvCtx)
    (maxCalleeStack : Nat)
    (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hCode : AtomSep.Entails ctx (AtomSep.ObjLink.CodeAtomLoaded (tailWrapAtom) pl))
    (hVen : AtomSep.Entails ctx (AtomSep.ABI.V2.AtomVeneersLoaded (tailWrapAtom) pl))
    (hStackLe : ∀ d ∈ tailWrap_hints.callees, calleeStack d ≤ maxCalleeStack)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : AtomSep.ABI.V2.CallSig) (spec : V4CallSpec AtomSep.SepProp),
      desc ∈ tailWrap_hints.callees →
      tailWrap_ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      AtomSep.Entails ctx (AtomSep.ABI.V2.FnSpecAt onExit
        (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hSyms : ∀ desc ∈ tailWrap_hints.syms,
      envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend)
    : Arm64AbiLowerSoundTermTpidrWith onExit (pl.atomAddr (tailWrapAtom).id) ctx envCtx
        tailWrap_cc (tailWrap_hints.frameSize + maxCalleeStack) .sysv
        (FrameChunksAbLayout tailWrap_hints.frameSize tailWrap_hints.chunks) tailWrap_l2 :=
  Arm64AbiLowerSoundTermTpidrWith.of_refines (fnHi := tailWrap_l2) (fnLo := tailWrap_l1) (hPers := hPers) rfl (AtomSep.Entails.refl ctx)
    (ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased ctx hPers tailWrap_l1
      ProofLib.V4.L2.L2Hints.default
      (ProofLib.V4.L2.rodataCtxOk_nil arm64V4Arch ctx)
      (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch))
    (arm64AtomBridge_abiLowerSoundTermTpidrWith onExit (tailWrapAtom) pl ctx
    tailWrap_ccTable tailWrap_cc tailWrap_hints tailWrap_l1 envCtx maxCalleeStack calleeStack
    rfl (fun _ h => h) hCode hVen tailWrap_atom_ok hStackLe hCalls (hSyms := hSyms))

end ProofLib.Arm64.Testing.V4.AtomBridgeDirectEmit.TailWrapSingle
