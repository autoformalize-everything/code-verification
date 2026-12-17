/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.Core.V4.Core.IR
import ProofLib.Core.V4.Core.CallConv
import ProofLib.Core.V4.L1.Prologue
import ProofLib.Core.V4.L1.StateRel
import ProofLib.Core.V4.L2.Raise
import ProofLib.Core.V4.Shallow.Origins
import ProofLib.Arm64.V4.Arm64Loc
import ProofLib.Arm64.V4.Arm64Raw
import ProofLib.Arm64.V4.Arm64AtomBridge
import ProofLib.Arm64.Testing.V4.AtomBridgeDirectEmit.Atoms
import ProofLib.Arm64.Testing.V4.AtomBridgeDirectEmit.BridgeDemoSingle
import ProofLib.Arm64.Testing.V4.AtomBridgeDirectEmit.BridgeDemoSharded
import ProofLib.Arm64.Testing.V4.AtomBridgeDirectEmit.TailWrapSingle

/-!
# Direct `tools/vdec` `Arm64AtomBridge` E2E & Exposed `DecidableEq` Kernel Tests

End-to-end kernel verification for two ProofLib V4 ergonomics guarantees (`0` `Arm64AtomSynth`,
`0` `maxHeartbeats` overrides, `0` TCB):
1. **Direct `tools/vdec` `Arm64AtomBridge` emission**: imports real Lean 4.35 `module` certificates
   emitted by `arm64-decompile --v4-atom-bridge --v4-no-tpidr --v4-emit-with` (single-file and
   2-sharded, with local stack alloca, `stp/ldp x29, x30`, `ADRP+ADD` `syms`, `.call26` + `.jump26`
   tail calls, dead cold block elision, L2 `raiseFn`, `checkAtomNoTpidr`, and `FrameChunksAbLayout`
   + polymorphic callee stacks) and verifies Cert 1 (`checkArm64Atom`), Cert 2 (`checkRaise`),
   `NoTpidr`, and lowering soundness theorems depend only on standard axioms.
2. **Exposed `DecidableEq` on V4 cert ASTs**: verifies `decide +kernel` directly reduces
   cross-module `=` and `≠` on V4 Core and AArch64 certificate AST types under Lean 4.35 `module`
   isolation.
-/

set_option autoImplicit false

open ProofLib.V4
open ProofLib.V4.L1
open ProofLib.V4.L2
open ProofLib.V4.Shallow
open ProofLib.Arm64.V4
open ProofLib.Arm64.Testing.V4.AtomBridgeDirectEmit.Atoms
open ProofLib.Arm64.Testing.V4.AtomBridgeDirectEmit.BridgeDemoSingle
open ProofLib.Arm64.Testing.V4.AtomBridgeDirectEmit.BridgeDemoSharded
open ProofLib.Arm64.Testing.V4.AtomBridgeDirectEmit.TailWrapSingle

namespace ProofLib.Arm64.Testing.V4.AtomBridgeDirectEmitTests

/-! ## 1. Direct Emitted Cert 1 + Cert 2 + `NoTpidr` + `With` Verification -/

theorem bridgeDemo_single_cert2_checkRaise :
    checkRaise .erased bridgeDemo_l1 L2Hints.default bridgeDemo_l2 = true := by
  decide +kernel

theorem bridgeDemo_sharded_cert2_checkRaise :
    checkRaise .erased bridgeDemoSharded_l1 L2Hints.default bridgeDemoSharded_l2 = true := by
  decide +kernel

theorem tailWrap_single_cert2_checkRaise :
    checkRaise .erased tailWrap_l1 L2Hints.default tailWrap_l2 = true := by
  decide +kernel

/-- Single-file and 2-sharded direct emissions agree on L1, L2, and `Arm64AtomHints` by `decide +kernel`. -/
theorem bridgeDemo_single_eq_sharded :
    bridgeDemo_l1 = bridgeDemoSharded_l1 ∧
    bridgeDemo_l2 = bridgeDemoSharded_l2 ∧
    bridgeDemo_hints = bridgeDemoSharded_hints := by
  decide +kernel

/-- Confirm directly emitted `bridgeDemo` certificates carry the expected local alloca, `syms`,
    `callees`, and `NoTpidr` proofs. -/
theorem bridgeDemo_metadata_checks :
    bridgeDemo_hints.frameSize = 32 ∧
    bridgeDemo_hints.chunks = [.localAlloca 0 16, .saved, .saved] ∧
    bridgeDemo_hints.callees.length = 1 ∧
    bridgeDemo_hints.syms.length = 1 := by
  decide +kernel

/-- Confirm directly emitted `tailWrap` certificates carry the dead cold block, `+4` symbol addend,
    and `.jump26` tail-call stack metadata. -/
theorem tailWrap_metadata_checks :
    tailWrap_hints.frameSize = 0 ∧
    tailWrap_hints.maxCalleeStack = 64 ∧
    tailWrap_hints.blocks.any (fun b => b.dead) = true ∧
    tailWrap_hints.syms = [{ sym := 0, target := .atom roDataAtomId 0, addend := 4 }] := by
  decide +kernel

/-- Direct `NoTpidr` + `With` (`FrameChunksAbLayout`) theorem type-checks cleanly with symbolic
    callee stack budget `symStack`. -/
theorem bridgeDemo_symbolic_stack_instantiation
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : AtomSep.ObjLink.LinkPlacement)
    (ctx : AtomSep.SepProp) [AtomSep.SepPersistent ctx]
    (envCtx : Arm64EnvCtx)
    (symStack : Nat)
    (hCode : AtomSep.Entails ctx (AtomSep.ObjLink.CodeAtomLoaded bridgeDemoAtom pl))
    (hVen : AtomSep.Entails ctx (AtomSep.ABI.V2.AtomVeneersLoaded bridgeDemoAtom pl))
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : AtomSep.ABI.V2.CallSig) (spec : V4CallSpec AtomSep.SepProp),
      desc ∈ bridgeDemo_hints.callees →
      bridgeDemo_ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc symStack desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      AtomSep.Entails ctx (AtomSep.ABI.V2.FnSpecAt onExit
        (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hSyms : ∀ desc ∈ bridgeDemo_hints.syms,
      envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr bridgeDemoAtom.id) ctx envCtx
      bridgeDemo_cc (bridgeDemo_hints.frameSize + symStack) .sysv
      (FrameChunksAbLayout bridgeDemo_hints.frameSize bridgeDemo_hints.chunks) bridgeDemo_l2 :=
  bridgeDemo_lowerSoundWith onExit pl ctx envCtx symStack (fun _ => symStack)
    hCode hVen (fun _ _ => Nat.le_refl symStack) hCalls hSyms

/-! ## 2. Cross-Module `@[expose]` `DecidableEq` Kernel Reduction Regression Tests -/

/-- `decide +kernel` directly reduces `=` and `≠` on `ProofLib.Core.V4` AST types across
    Lean 4.35 `module` boundaries. -/
theorem core_v4_ast_decidable_eq_kernel :
    (W.w64 = W.w64) ∧ (W.w32 ≠ W.w64) ∧
    (MemW.w128 = MemW.w128) ∧ (MemW.w8 ≠ MemW.w64) ∧
    (Ty.int .w64 = Ty.int .w64) ∧ (Ty.bool ≠ Ty.v128) ∧
    (Val.int .w64 7#64 = Val.int .w64 7#64) ∧ (Val.bool true ≠ Val.bool false) ∧
    (CorePureOp.bin .add .w64 = CorePureOp.bin .add .w64) ∧
    (CorePureOp.cmp .eq .w64 ≠ CorePureOp.cmp .ne .w64) ∧
    (Op.load .w64 0 = Op.load .w64 0) ∧ (Op.undef .bool ≠ Op.assert 0) ∧
    (Term.ret [0] = Term.ret [0]) ∧ (Term.unreachable ≠ Term.ret []) ∧
    (LeakModel.erased ≠ LeakModel.traced) ∧
    (SavedLocState.spilled (-16) .w64 = SavedLocState.spilled (-16) .w64) ∧
    (SavedLocState.inReg ≠ SavedLocState.spilled (-8) .w64) ∧
    (L2PassKind.deadCodeElim = L2PassKind.deadCodeElim) ∧
    (L2Hints.default = L2Hints.default) ∧
    (SpillSlotDesc.mk 0 (-32) 16 = SpillSlotDesc.mk 0 (-32) 16) ∧
    (Extent.mk 0x1000#64 64 = Extent.mk 0x1000#64 64) := by
  decide +kernel

/-- `decide +kernel` directly reduces `=` and `≠` on `ProofLib.Arm64.V4` AST types across
    Lean 4.35 `module` boundaries. -/
theorem arm64_v4_ast_decidable_eq_kernel :
    (Arm64Loc.x0 = Arm64Loc.x0) ∧ (Arm64Loc.x0 ≠ Arm64Loc.sp) ∧
    (Arm64Loc.flagZ ≠ Arm64Loc.flagC) ∧
    (Arm64RawId.umulh = Arm64RawId.umulh) ∧ (Arm64RawId.umulh ≠ Arm64RawId.smulh) ∧
    (FrameChunk.localAlloca 0 16 = FrameChunk.localAlloca 0 16) ∧
    (FrameChunk.saved ≠ FrameChunk.pad 8) ∧
    (bridgeDemo_cc = bridgeDemoSharded_cc) ∧
    (bridgeDemo_hints ≠ tailWrap_hints) ∧
    (bridgeDemo_l1 ≠ tailWrap_l1) := by
  decide +kernel

/-! ## 3. Standard-Axiom Audits -/

/-- info: 'ProofLib.Arm64.Testing.V4.AtomBridgeDirectEmit.BridgeDemoSingle.bridgeDemo_atom_ok' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms bridgeDemo_atom_ok

/-- info: 'ProofLib.Arm64.Testing.V4.AtomBridgeDirectEmit.BridgeDemoSingle.bridgeDemo_no_tpidr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms bridgeDemo_no_tpidr

/-- info: 'ProofLib.Arm64.Testing.V4.AtomBridgeDirectEmit.BridgeDemoSingle.bridgeDemo_lowerSoundWith' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms bridgeDemo_lowerSoundWith

/-- info: 'ProofLib.Arm64.Testing.V4.AtomBridgeDirectEmit.BridgeDemoSharded.bridgeDemoSharded_atom_ok' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms bridgeDemoSharded_atom_ok

/-- info: 'ProofLib.Arm64.Testing.V4.AtomBridgeDirectEmit.BridgeDemoSharded.bridgeDemoSharded_lowerSoundWith' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms bridgeDemoSharded_lowerSoundWith

/-- info: 'ProofLib.Arm64.Testing.V4.AtomBridgeDirectEmit.TailWrapSingle.tailWrap_lowerSoundWith' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms tailWrap_lowerSoundWith

end ProofLib.Arm64.Testing.V4.AtomBridgeDirectEmitTests
