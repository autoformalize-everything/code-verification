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
public import ProofLib.Arm64.Testing.V4.AtomBridgeDirectEmit.BridgeDemoSharded.Meta
import ProofLib.Arm64.Testing.V4.AtomBridgeDirectEmit.BridgeDemoSharded.Shard0
import ProofLib.Arm64.Testing.V4.AtomBridgeDirectEmit.BridgeDemoSharded.Shard1

/-!
# Placement-Generic ProofLib V4 AtomBridge Top for `bridgeDemoSharded` (2 shards)
-/

set_option autoImplicit false
set_option linter.unusedVariables false

namespace ProofLib.Arm64.Testing.V4.AtomBridgeDirectEmit.BridgeDemoSharded

open ProofLib.V4 ProofLib.V4.L1 ProofLib.Arm64.V4
open ProofLib.Arm64.Testing.V4.AtomBridgeDirectEmit.Atoms

private theorem bridgeDemoSharded_atom_header_ok :
    checkArm64AtomHeader (bridgeDemoAtom) bridgeDemoSharded_ccTable bridgeDemoSharded_hints bridgeDemoSharded_l1 = true := by
  decide +kernel

/-- Sharded placement-generic Cert 1 certificate (`checkArm64Atom`) for `bridgeDemoSharded`. -/
public theorem bridgeDemoSharded_atom_ok :
    checkArm64Atom (bridgeDemoAtom) bridgeDemoSharded_ccTable bridgeDemoSharded_hints bridgeDemoSharded_l1 = true :=
  checkArm64Atom_of_header_and_blocks (bridgeDemoAtom) bridgeDemoSharded_ccTable bridgeDemoSharded_cc bridgeDemoSharded_hints bridgeDemoSharded_l1
    rfl bridgeDemoSharded_atom_header_ok (checkArm64AtomBlocksSlice_append (bridgeDemoAtom) bridgeDemoSharded_ccTable bridgeDemoSharded_cc bridgeDemoSharded_hints bridgeDemoSharded_l1 0 2 2 (bridgeDemoSharded_atom_shard0_ok) (bridgeDemoSharded_atom_shard1_ok))

private theorem bridgeDemoSharded_no_tpidr_slice_append (i n m : Nat)
    (h1 : ((bridgeDemoSharded_hints.blocks.drop i).take n).all
      (fun bh => if bh.dead then true else checkAtomNoTpidrBlockInsns (bridgeDemoAtom) bh.insnsLen bh.off) = true)
    (h2 : ((bridgeDemoSharded_hints.blocks.drop (i + n)).take m).all
      (fun bh => if bh.dead then true else checkAtomNoTpidrBlockInsns (bridgeDemoAtom) bh.insnsLen bh.off) = true) :
    ((bridgeDemoSharded_hints.blocks.drop i).take (n + m)).all
      (fun bh => if bh.dead then true else checkAtomNoTpidrBlockInsns (bridgeDemoAtom) bh.insnsLen bh.off) = true := by
  have hsplit : (bridgeDemoSharded_hints.blocks.drop i).take (n + m) =
      (bridgeDemoSharded_hints.blocks.drop i).take n ++ (bridgeDemoSharded_hints.blocks.drop (i + n)).take m := by
    rw [List.take_add, List.drop_drop, Nat.add_comm]
  rw [hsplit, List.all_append, h1, h2]
  rfl

/-- Sharded `NoTpidr` certificate (`checkAtomNoTpidr`) for `bridgeDemoSharded`. -/
public theorem bridgeDemoSharded_no_tpidr :
    checkAtomNoTpidr (bridgeDemoAtom) bridgeDemoSharded_hints = true := by
  unfold checkAtomNoTpidr
  have hLen : bridgeDemoSharded_hints.blocks.length = 4 := rfl
  have hAll : ((bridgeDemoSharded_hints.blocks.drop 0).take 4).all
      (fun bh => if bh.dead then true else checkAtomNoTpidrBlockInsns (bridgeDemoAtom) bh.insnsLen bh.off) = true :=
    bridgeDemoSharded_no_tpidr_slice_append 0 2 2 (bridgeDemoSharded_no_tpidr_shard0) (bridgeDemoSharded_no_tpidr_shard1)
  rw [← hLen, List.drop_zero, List.take_length] at hAll
  exact hAll

/-- Combined `checkArm64AtomNoTpidr` certificate for `bridgeDemoSharded`. -/
public theorem bridgeDemoSharded_atom_no_tpidr_ok :
    checkArm64AtomNoTpidr (bridgeDemoAtom) bridgeDemoSharded_ccTable bridgeDemoSharded_hints bridgeDemoSharded_l1 = true :=
  Bool.and_eq_true_iff.mpr ⟨bridgeDemoSharded_atom_ok, bridgeDemoSharded_no_tpidr⟩

/-- Raised L2 `V4Fn` for `bridgeDemoSharded` (`raiseFn .erased bridgeDemoSharded_l1 L2Hints.default`). -/
@[expose] public def bridgeDemoSharded_l2 : V4Fn :=
  ProofLib.V4.L2.raiseFn .erased bridgeDemoSharded_l1 ProofLib.V4.L2.L2Hints.default

/-- Placement-generic cyclic V4 lowering soundness for `bridgeDemoSharded` (`bridgeDemoSharded_l2`). -/
public theorem bridgeDemoSharded_lowerSound
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : AtomSep.ObjLink.LinkPlacement)
    (ctx : AtomSep.SepProp) [hPers : AtomSep.SepPersistent ctx]
    (envCtx : Arm64EnvCtx)
    (hCode : AtomSep.Entails ctx (AtomSep.ObjLink.CodeAtomLoaded (bridgeDemoAtom) pl))
    (hVen : AtomSep.Entails ctx (AtomSep.ABI.V2.AtomVeneersLoaded (bridgeDemoAtom) pl))
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : AtomSep.ABI.V2.CallSig) (spec : V4CallSpec AtomSep.SepProp),
      desc ∈ bridgeDemoSharded_hints.callees →
      bridgeDemoSharded_ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc desc.stackNeed desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      AtomSep.Entails ctx (AtomSep.ABI.V2.FnSpecAt onExit
        (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hSyms : ∀ desc ∈ bridgeDemoSharded_hints.syms,
      envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend)
    : Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr (bridgeDemoAtom).id) ctx envCtx
        bridgeDemoSharded_cc (bridgeDemoSharded_hints.frameSize + bridgeDemoSharded_hints.maxCalleeStack) .sysv bridgeDemoSharded_l2 :=
  Arm64AbiLowerSoundTermNoTpidr.of_refines (fnHi := bridgeDemoSharded_l2) (fnLo := bridgeDemoSharded_l1) (hPers := hPers) rfl (AtomSep.Entails.refl ctx)
    (ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased ctx hPers bridgeDemoSharded_l1
      ProofLib.V4.L2.L2Hints.default
      (ProofLib.V4.L2.rodataCtxOk_nil arm64V4Arch ctx)
      (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch))
    (arm64AtomBridge_abiLowerSoundTermNoTpidr onExit (bridgeDemoAtom) pl ctx
    bridgeDemoSharded_ccTable bridgeDemoSharded_cc bridgeDemoSharded_hints bridgeDemoSharded_l1 envCtx
    rfl (fun _ h => h) hCode hVen bridgeDemoSharded_atom_ok bridgeDemoSharded_no_tpidr hCalls (hSyms := hSyms))

/-- Placement-generic cyclic V4 lowering soundness exposing `FrameChunksAbLayout` and symbolic callee stacks for `bridgeDemoSharded` (`bridgeDemoSharded_l2`). -/
public theorem bridgeDemoSharded_lowerSoundWith
    (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (pl : AtomSep.ObjLink.LinkPlacement)
    (ctx : AtomSep.SepProp) [hPers : AtomSep.SepPersistent ctx]
    (envCtx : Arm64EnvCtx)
    (maxCalleeStack : Nat)
    (calleeStack : Arm64AtomCalleeDesc → Nat)
    (hCode : AtomSep.Entails ctx (AtomSep.ObjLink.CodeAtomLoaded (bridgeDemoAtom) pl))
    (hVen : AtomSep.Entails ctx (AtomSep.ABI.V2.AtomVeneersLoaded (bridgeDemoAtom) pl))
    (hStackLe : ∀ d ∈ bridgeDemoSharded_hints.callees, calleeStack d ≤ maxCalleeStack)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : AtomSep.ABI.V2.CallSig) (spec : V4CallSpec AtomSep.SepProp),
      desc ∈ bridgeDemoSharded_hints.callees →
      bridgeDemoSharded_ccTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      AtomSep.Entails ctx (AtomSep.ABI.V2.FnSpecAt onExit
        (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hSyms : ∀ desc ∈ bridgeDemoSharded_hints.syms,
      envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend)
    : Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr (bridgeDemoAtom).id) ctx envCtx
        bridgeDemoSharded_cc (bridgeDemoSharded_hints.frameSize + maxCalleeStack) .sysv
        (FrameChunksAbLayout bridgeDemoSharded_hints.frameSize bridgeDemoSharded_hints.chunks) bridgeDemoSharded_l2 :=
  Arm64AbiLowerSoundTermNoTpidrWith.of_refines (fnHi := bridgeDemoSharded_l2) (fnLo := bridgeDemoSharded_l1) (hPers := hPers) rfl (AtomSep.Entails.refl ctx)
    (ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased ctx hPers bridgeDemoSharded_l1
      ProofLib.V4.L2.L2Hints.default
      (ProofLib.V4.L2.rodataCtxOk_nil arm64V4Arch ctx)
      (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch))
    (arm64AtomBridge_abiLowerSoundTermNoTpidrWith onExit (bridgeDemoAtom) pl ctx
    bridgeDemoSharded_ccTable bridgeDemoSharded_cc bridgeDemoSharded_hints bridgeDemoSharded_l1 envCtx maxCalleeStack calleeStack
    rfl (fun _ h => h) hCode hVen bridgeDemoSharded_atom_ok bridgeDemoSharded_no_tpidr hStackLe hCalls (hSyms := hSyms))

end ProofLib.Arm64.Testing.V4.AtomBridgeDirectEmit.BridgeDemoSharded
