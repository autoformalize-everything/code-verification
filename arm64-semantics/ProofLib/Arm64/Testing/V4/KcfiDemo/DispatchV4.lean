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
# Placement-Generic ProofLib V4 AtomBridge Certificate for `dispatch`

Auto-generated deterministically by `tools/vdec` (`v4_atom_bridge = true`).
- Blocks: 1, frame: 48B, maxCalleeStack: 0B, callees: 2, syms: 2.
-/

set_option autoImplicit false
set_option linter.unusedVariables false

namespace ProofLib.Arm64.Testing.V4.KcfiDemo.DispatchV4

open ProofLib.V4 ProofLib.V4.L1 ProofLib.Arm64.V4
open ProofLib.Arm64.Testing.V4.KcfiDemo

/-- Entry AAPCS64 calling convention for `dispatch` (`CallConv Arm64Loc`). -/
@[expose] public def dispatch_cc : CallConv Arm64Loc := {
  argLocs := [Arm64Loc.x0, Arm64Loc.x1, Arm64Loc.x2],
  retLocs := [Arm64Loc.x0],
  preservedLocs := Arm64Loc.aapcs64Preserved,
  argTys := [(.int .w64), (.int .w64), (.int .w64)],
  retTys := [(.int .w64)],
  stackAlign := 16,
  callerReturnSlot := false
}

/-- Data-driven `CallConv` entries for `dispatch`. -/
@[expose] public def dispatch_ccEntries : List (CallConvId × CallConv Arm64Loc) := [
  (0, dispatch_cc),
  (1, {
    argLocs := [Arm64Loc.x0, Arm64Loc.x1, Arm64Loc.x2],
    retLocs := [Arm64Loc.x0],
    preservedLocs := Arm64Loc.aapcs64Preserved,
    argTys := [(.int .w64), (.int .w64), (.int .w64)],
    retTys := [(.int .w64)],
    stackAlign := 16,
    callerReturnSlot := false
  }),
]

/-- Data-driven `CallConvTable` for `dispatch`. -/
@[expose] public def dispatch_ccTable : CallConvTable Arm64Loc :=
  { lookup := fun id => (dispatch_ccEntries.find? fun p => p.1 == id).map Prod.snd }

/-- Placement-generic `Arm64AtomHints` for `dispatch` (`checkArm64Atom`). -/
@[expose] public def dispatch_hints : Arm64AtomHints := {
  frameSize := 48,
  maxCalleeStack := 0,
  chunks := [.saved, .saved, .saved, .saved, .saved, .saved],
  spills := [],
  callees := [
    { sym := 2, target := .sym "apply_tail" false, addend := (0), ccId := 1, stackNeed := 0, flavor := .sysv },
    { sym := 3, target := .sym "apply_twice" false, addend := (0), ccId := 1, stackNeed := 0, flavor := .sysv },
  ],
  blocks := [
    { off := 0x4, insnsLen := 24, entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.x0, Arm64Loc.x1, Arm64Loc.x2], spOff := (0), saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp dispatch_cc, retState := .inReg, freeSlots := [(-48), (-40), (-32), (-24), (-16), (-8)], dead := false },
  ],
  syms := [
    { sym := 0, target := .sym "add_op" false, addend := (0) },
    { sym := 1, target := .atom sub_opAtomId 0, addend := (4) },
  ],
  entryOff := 0x4
}

/-- Lowered De Bruijn L1 `V4Fn` for `dispatch`. -/
@[expose] public def dispatch_l1 : V4Fn := {
  cc := 0,
  entry := 0,
  allocas := [],
  blocks := [
    { params := [(.int .w64), (.int .w64), (.int .w64)],
      ops := [
        Op.pure (.allocaAddr 0 (0)) [],
        Op.pure (.symAddr 0 (0)) [],
        Op.pure (.const .w64 (1#64)) [],
        Op.pure (.bin .and .w64) [5, 0],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.cmp .slt .w64) [1, 0],
        Op.pure (.cmp .eq .w64) [2, 1],
        Op.pure (.constBool false) [],
        Op.pure (.symAddr 1 (0)) [],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .or .w64) [0, 10],
        Op.pure (.select (.int .w64)) [4, 2, 9],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .or .w64) [0, 14],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .or .w64) [0, 3],
        Op.call 2 1 [0, 17, 16],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .or .w64) [0, 1],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .or .w64) [0, 8],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .or .w64) [0, 8],
        Op.pure (.const .w64 (0#64)) [],
        Op.pure (.bin .or .w64) [0, 13],
        Op.call 3 1 [4, 2, 0],
        Op.pure (.bin .add .w64) [0, 7],
      ],
      term := Term.ret [0] },
  ]
}

/-- Kernel-checked placement-generic Cert 1 certificate (`checkArm64AtomAt`) for `dispatch`. -/
public theorem dispatch_atom_ok :
    checkArm64AtomAt (dispatchAtom) dispatch_ccTable dispatch_hints dispatch_l1 = true := by
  decide +kernel

/-- Kernel-checked `NoTpidr` certificate (`checkAtomNoTpidr`) for `dispatch`. -/
public theorem dispatch_no_tpidr :
    checkAtomNoTpidr (dispatchAtom) dispatch_hints = true := by
  decide +kernel

/-- Combined `checkArm64AtomNoTpidrAt` certificate for `dispatch`. -/
public theorem dispatch_atom_no_tpidr_ok :
    checkArm64AtomNoTpidrAt (dispatchAtom) dispatch_ccTable dispatch_hints dispatch_l1 = true :=
  Bool.and_eq_true_iff.mpr ⟨dispatch_atom_ok, dispatch_no_tpidr⟩

/-- Raised L2 `V4Fn` for `dispatch` (`raiseFn .erased dispatch_l1 L2Hints.default`). -/
@[expose] public def dispatch_l2 : V4Fn :=
  ProofLib.V4.L2.raiseFn .erased dispatch_l1 ProofLib.V4.L2.L2Hints.default

/-- Placement-generic cyclic V4 lowering soundness for `dispatch` (`dispatch_l2`). -/
public theorem dispatch_lowerSound
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : AtomSep.ObjLink.LinkPlacement)
    (ctx : AtomSep.SepProp) [hPers : AtomSep.SepPersistent ctx]
    (envCtx : Arm64EnvCtx)
    (hCode : AtomSep.Entails ctx (AtomSep.ObjLink.CodeAtomLoaded (dispatchAtom) pl))
    (hVen : AtomSep.Entails ctx (AtomSep.ABI.V2.AtomVeneersLoaded (dispatchAtom) pl))
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : AtomSep.ABI.V2.CallSig) (spec : V4CallSpec AtomSep.SepProp),
      desc ∈ dispatch_hints.callees →
      dispatch_ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc desc.stackNeed desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      AtomSep.Entails ctx (AtomSep.ABI.V2.FnSpecAt onExit
        (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hSyms : ∀ desc ∈ dispatch_hints.syms,
      envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend)
    : Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr (dispatchAtom).id + BitVec.ofNat 64 0x4) ctx envCtx
        dispatch_cc (dispatch_hints.frameSize + dispatch_hints.maxCalleeStack) .sysv dispatch_l2 :=
  Arm64AbiLowerSoundTermNoTpidr.of_refines (fnHi := dispatch_l2) (fnLo := dispatch_l1) (hPers := hPers) rfl (AtomSep.Entails.refl ctx)
    (ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased ctx hPers dispatch_l1
      ProofLib.V4.L2.L2Hints.default
      (ProofLib.V4.L2.rodataCtxOk_nil arm64V4Arch ctx)
      (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch))
    (arm64AtomBridge_abiLowerSoundTermNoTpidrAt onExit (dispatchAtom) pl ctx
    dispatch_ccTable dispatch_cc dispatch_hints dispatch_l1 envCtx
    rfl (fun _ h => h) hCode hVen dispatch_atom_ok dispatch_no_tpidr hCalls (hSyms := hSyms))

/-- Placement-generic cyclic V4 lowering soundness exposing `FrameChunksAbLayout` and symbolic callee stacks for `dispatch` (`dispatch_l2`). -/
public theorem dispatch_lowerSoundWith
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : AtomSep.ObjLink.LinkPlacement)
    (ctx : AtomSep.SepProp) [hPers : AtomSep.SepPersistent ctx]
    (envCtx : Arm64EnvCtx)
    (maxCalleeStack : Nat)
    (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hCode : AtomSep.Entails ctx (AtomSep.ObjLink.CodeAtomLoaded (dispatchAtom) pl))
    (hVen : AtomSep.Entails ctx (AtomSep.ABI.V2.AtomVeneersLoaded (dispatchAtom) pl))
    (hStackLe : ∀ d ∈ dispatch_hints.callees, calleeStack d ≤ maxCalleeStack)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : AtomSep.ABI.V2.CallSig) (spec : V4CallSpec AtomSep.SepProp),
      desc ∈ dispatch_hints.callees →
      dispatch_ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      AtomSep.Entails ctx (AtomSep.ABI.V2.FnSpecAt onExit
        (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hSyms : ∀ desc ∈ dispatch_hints.syms,
      envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend)
    : Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr (dispatchAtom).id + BitVec.ofNat 64 0x4) ctx envCtx
        dispatch_cc (dispatch_hints.frameSize + maxCalleeStack) .sysv
        (FrameChunksAbLayout dispatch_hints.frameSize dispatch_hints.chunks) dispatch_l2 :=
  Arm64AbiLowerSoundTermNoTpidrWith.of_refines (fnHi := dispatch_l2) (fnLo := dispatch_l1) (hPers := hPers) rfl (AtomSep.Entails.refl ctx)
    (ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased ctx hPers dispatch_l1
      ProofLib.V4.L2.L2Hints.default
      (ProofLib.V4.L2.rodataCtxOk_nil arm64V4Arch ctx)
      (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch))
    (arm64AtomBridge_abiLowerSoundTermNoTpidrWithAt onExit (dispatchAtom) pl ctx
    dispatch_ccTable dispatch_cc dispatch_hints dispatch_l1 envCtx maxCalleeStack calleeStack
    rfl (fun _ h => h) hCode hVen dispatch_atom_ok dispatch_no_tpidr hStackLe hCalls (hSyms := hSyms))

end ProofLib.Arm64.Testing.V4.KcfiDemo.DispatchV4
