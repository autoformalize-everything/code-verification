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
# Placement-Generic ProofLib V4 AtomBridge Certificate for `bridgeDemo`

Auto-generated deterministically by `tools/vdec` (`v4_atom_bridge = true`).
- Blocks: 4, frame: 32B, maxCalleeStack: 32B, callees: 1, syms: 1.
-/

set_option autoImplicit false
set_option linter.unusedVariables false

namespace ProofLib.Arm64.Testing.V4.AtomBridgeDirectEmit.BridgeDemoSingle

open ProofLib.V4 ProofLib.V4.L1 ProofLib.Arm64.V4
open ProofLib.Arm64.Testing.V4.AtomBridgeDirectEmit.Atoms

/-- Entry AAPCS64 calling convention for `bridgeDemo` (`CallConv Arm64Loc`). -/
@[expose] public def bridgeDemo_cc : CallConv Arm64Loc := {
  argLocs := [Arm64Loc.x0],
  retLocs := [Arm64Loc.x0],
  preservedLocs := Arm64Loc.aapcs64Preserved,
  argTys := [(.int .w64)],
  retTys := [(.int .w64)],
  stackAlign := 16,
  callerReturnSlot := false
}

/-- Data-driven `CallConv` entries for `bridgeDemo`. -/
@[expose] public def bridgeDemo_ccEntries : List (CallConvId × CallConv Arm64Loc) := [
  (0, bridgeDemo_cc),
  (1, {
    argLocs := [Arm64Loc.x0],
    retLocs := [Arm64Loc.x0],
    preservedLocs := Arm64Loc.aapcs64Preserved,
    argTys := [(.int .w64)],
    retTys := [(.int .w64)],
    stackAlign := 16,
    callerReturnSlot := false
  }),
]

/-- Data-driven `CallConvTable` for `bridgeDemo`. -/
@[expose] public def bridgeDemo_ccTable : CallConvTable Arm64Loc :=
  { lookup := fun id => (bridgeDemo_ccEntries.find? fun p => p.1 == id).map Prod.snd }

/-- Placement-generic `Arm64AtomHints` for `bridgeDemo` (`checkArm64Atom`). -/
@[expose] public def bridgeDemo_hints : Arm64AtomHints := {
  frameSize := 32,
  maxCalleeStack := 32,
  chunks := [.localAlloca 0 16, .saved, .saved],
  spills := [{ slot := 0, offsetFromEntrySp := (-32), size := 16 }],
  callees := [
    { sym := 1, target := .atom helperAtomId 0, addend := (0), ccId := 1, stackNeed := 32, flavor := .sysv },
  ],
  blocks := [
    { off := 0x0, insnsLen := 4, entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0], spOff := (0), saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp bridgeDemo_cc, retState := .inReg, freeSlots := [(-16), (-8)], dead := false },
    { off := 0x10, insnsLen := 4, entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0], spOff := (-32), saved := [(Arm64Loc.x19, .inReg), (Arm64Loc.x20, .inReg), (Arm64Loc.x21, .inReg), (Arm64Loc.x22, .inReg), (Arm64Loc.x23, .inReg), (Arm64Loc.x24, .inReg), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .spilled (-16) .w64), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)], retState := .spilled (-8) .w64, freeSlots := [], dead := false },
    { off := 0x20, insnsLen := 1, entryLocs := [], spOff := (-32), saved := [(Arm64Loc.x19, .inReg), (Arm64Loc.x20, .inReg), (Arm64Loc.x21, .inReg), (Arm64Loc.x22, .inReg), (Arm64Loc.x23, .inReg), (Arm64Loc.x24, .inReg), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .spilled (-16) .w64), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)], retState := .spilled (-8) .w64, freeSlots := [], dead := false },
    { off := 0x24, insnsLen := 3, entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0], spOff := (-32), saved := [(Arm64Loc.x19, .inReg), (Arm64Loc.x20, .inReg), (Arm64Loc.x21, .inReg), (Arm64Loc.x22, .inReg), (Arm64Loc.x23, .inReg), (Arm64Loc.x24, .inReg), (Arm64Loc.x25, .inReg), (Arm64Loc.x26, .inReg), (Arm64Loc.x27, .inReg), (Arm64Loc.x28, .inReg), (Arm64Loc.x29, .spilled (-16) .w64), (Arm64Loc.v8, .inReg), (Arm64Loc.v9, .inReg), (Arm64Loc.v10, .inReg), (Arm64Loc.v11, .inReg), (Arm64Loc.v12, .inReg), (Arm64Loc.v13, .inReg), (Arm64Loc.v14, .inReg), (Arm64Loc.v15, .inReg)], retState := .spilled (-8) .w64, freeSlots := [], dead := false },
  ],
  syms := [
    { sym := 0, target := .sym "kData" false, addend := (0) },
  ]
}

/-- Lowered De Bruijn L1 `V4Fn` for `bridgeDemo`. -/
@[expose] public def bridgeDemo_l1 : V4Fn := {
  cc := 0,
  entry := 0,
  allocas := [{ size := 16, align := 16 }],
  blocks := [
    { params := [(.int .w64)],
      ops := [
        Op.pure (.allocaAddr 0 (0)) [],
        Op.store .w64 0 1,
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .eq .w64) [2, 0],
      ],
      term := Term.condBr 0 2 [] 1 [3] },
    { params := [(.int .w64)],
      ops := [
        Op.pure (.symAddr 0 (0)) [],
        Op.call 1 1 [1],
      ],
      term := Term.br 3 [0] },
    { params := [],
      ops := [
        Op.pure (.allocaAddr 0 (0)) [],
        Op.load .w64 0,
      ],
      term := Term.br 3 [0] },
    { params := [(.int .w64)],
      ops := [
      ],
      term := Term.ret [0] },
  ]
}

/-- Kernel-checked placement-generic Cert 1 certificate (`checkArm64Atom`) for `bridgeDemo`. -/
public theorem bridgeDemo_atom_ok :
    checkArm64Atom (bridgeDemoAtom) bridgeDemo_ccTable bridgeDemo_hints bridgeDemo_l1 = true := by
  decide +kernel

/-- Kernel-checked `NoTpidr` certificate (`checkAtomNoTpidr`) for `bridgeDemo`. -/
public theorem bridgeDemo_no_tpidr :
    checkAtomNoTpidr (bridgeDemoAtom) bridgeDemo_hints = true := by
  decide +kernel

/-- Combined `checkArm64AtomNoTpidr` certificate for `bridgeDemo`. -/
public theorem bridgeDemo_atom_no_tpidr_ok :
    checkArm64AtomNoTpidr (bridgeDemoAtom) bridgeDemo_ccTable bridgeDemo_hints bridgeDemo_l1 = true :=
  Bool.and_eq_true_iff.mpr ⟨bridgeDemo_atom_ok, bridgeDemo_no_tpidr⟩

/-- Raised L2 `V4Fn` for `bridgeDemo` (`raiseFn .erased bridgeDemo_l1 L2Hints.default`). -/
@[expose] public def bridgeDemo_l2 : V4Fn :=
  ProofLib.V4.L2.raiseFn .erased bridgeDemo_l1 ProofLib.V4.L2.L2Hints.default

/-- Placement-generic cyclic V4 lowering soundness for `bridgeDemo` (`bridgeDemo_l2`). -/
public theorem bridgeDemo_lowerSound
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : AtomSep.ObjLink.LinkPlacement)
    (ctx : AtomSep.SepProp) [hPers : AtomSep.SepPersistent ctx]
    (envCtx : Arm64EnvCtx)
    (hCode : AtomSep.Entails ctx (AtomSep.ObjLink.CodeAtomLoaded (bridgeDemoAtom) pl))
    (hVen : AtomSep.Entails ctx (AtomSep.ABI.V2.AtomVeneersLoaded (bridgeDemoAtom) pl))
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : AtomSep.ABI.V2.CallSig) (spec : V4CallSpec AtomSep.SepProp),
      desc ∈ bridgeDemo_hints.callees →
      bridgeDemo_ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc desc.stackNeed desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      AtomSep.Entails ctx (AtomSep.ABI.V2.FnSpecAt onExit
        (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hSyms : ∀ desc ∈ bridgeDemo_hints.syms,
      envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend)
    : Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr (bridgeDemoAtom).id) ctx envCtx
        bridgeDemo_cc (bridgeDemo_hints.frameSize + bridgeDemo_hints.maxCalleeStack) .sysv bridgeDemo_l2 :=
  Arm64AbiLowerSoundTermNoTpidr.of_refines (fnHi := bridgeDemo_l2) (fnLo := bridgeDemo_l1) (hPers := hPers) rfl (AtomSep.Entails.refl ctx)
    (ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased ctx hPers bridgeDemo_l1
      ProofLib.V4.L2.L2Hints.default
      (ProofLib.V4.L2.rodataCtxOk_nil arm64V4Arch ctx)
      (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch))
    (arm64AtomBridge_abiLowerSoundTermNoTpidr onExit (bridgeDemoAtom) pl ctx
    bridgeDemo_ccTable bridgeDemo_cc bridgeDemo_hints bridgeDemo_l1 envCtx
    rfl (fun _ h => h) hCode hVen bridgeDemo_atom_ok bridgeDemo_no_tpidr hCalls (hSyms := hSyms))

/-- Placement-generic cyclic V4 lowering soundness exposing `FrameChunksAbLayout` and symbolic callee stacks for `bridgeDemo` (`bridgeDemo_l2`). -/
public theorem bridgeDemo_lowerSoundWith
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : AtomSep.ObjLink.LinkPlacement)
    (ctx : AtomSep.SepProp) [hPers : AtomSep.SepPersistent ctx]
    (envCtx : Arm64EnvCtx)
    (maxCalleeStack : Nat)
    (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hCode : AtomSep.Entails ctx (AtomSep.ObjLink.CodeAtomLoaded (bridgeDemoAtom) pl))
    (hVen : AtomSep.Entails ctx (AtomSep.ABI.V2.AtomVeneersLoaded (bridgeDemoAtom) pl))
    (hStackLe : ∀ d ∈ bridgeDemo_hints.callees, calleeStack d ≤ maxCalleeStack)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : AtomSep.ABI.V2.CallSig) (spec : V4CallSpec AtomSep.SepProp),
      desc ∈ bridgeDemo_hints.callees →
      bridgeDemo_ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      AtomSep.Entails ctx (AtomSep.ABI.V2.FnSpecAt onExit
        (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hSyms : ∀ desc ∈ bridgeDemo_hints.syms,
      envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend)
    : Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr (bridgeDemoAtom).id) ctx envCtx
        bridgeDemo_cc (bridgeDemo_hints.frameSize + maxCalleeStack) .sysv
        (FrameChunksAbLayout bridgeDemo_hints.frameSize bridgeDemo_hints.chunks) bridgeDemo_l2 :=
  Arm64AbiLowerSoundTermNoTpidrWith.of_refines (fnHi := bridgeDemo_l2) (fnLo := bridgeDemo_l1) (hPers := hPers) rfl (AtomSep.Entails.refl ctx)
    (ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased ctx hPers bridgeDemo_l1
      ProofLib.V4.L2.L2Hints.default
      (ProofLib.V4.L2.rodataCtxOk_nil arm64V4Arch ctx)
      (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch))
    (arm64AtomBridge_abiLowerSoundTermNoTpidrWith onExit (bridgeDemoAtom) pl ctx
    bridgeDemo_ccTable bridgeDemo_cc bridgeDemo_hints bridgeDemo_l1 envCtx maxCalleeStack calleeStack
    rfl (fun _ h => h) hCode hVen bridgeDemo_atom_ok bridgeDemo_no_tpidr hStackLe hCalls (hSyms := hSyms))

end ProofLib.Arm64.Testing.V4.AtomBridgeDirectEmit.BridgeDemoSingle
