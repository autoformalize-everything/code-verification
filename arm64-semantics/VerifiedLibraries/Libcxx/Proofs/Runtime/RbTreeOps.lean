/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Logic
public import ProofLib.ABI.V2
public import ProofLib.Core.ObjUnit
public import VerifiedLibraries.Libcxx.Proofs.Containers.RbPtrTreeAt
public import VerifiedLibraries.Libcxx.Proofs.V4.RbTreeAtoms

import ProofLib.Arm64.V4.Upper
import ProofLib.Sep.Tactics
import VerifiedLibraries.Libcxx.Proofs.ShallowHelpers
import VerifiedLibraries.Libcxx.Generated.TreeBalanceAfterInsertDecomp
import VerifiedLibraries.Libcxx.Generated.TreeRemoveDecomp
import VerifiedLibraries.Libcxx.Proofs.V4.RbTreeBalanceWp
import VerifiedLibraries.Libcxx.Proofs.V4.RbTreeRemoveWp

/-!
# LLVM `libc++` `std::__tree` Red-Black Tree Runtime Operations (`VerifiedLibraries.Libcxx.Proofs.Runtime.RbTreeOps`)

ProofLib V4 machine-code `AbiCallOk` and `FnSpecAt` templates for the canonical zero-relocation
LLVM `libc++` `<__tree>` rebalancing and removal routines (byte-identical across `-fexceptions`
and `-fno-exceptions` LLVM 22 `libc++` builds), parameterized over arbitrary payload predicates
`pay : BitVec 64 → α → SepProp`, arbitrary `pl : LinkPlacement`, and any carved `CodeAtom`
matching via `by decide` (`isTreeBalanceAfterInsertAtom` / `isTreeRemoveAtom`):

1. **`std::__1::__tree_balance_after_insert<__tree_node_base<void*>*>`** (`460` B, `115` insns,
   `0` relocs, `stackNeed = 0`):
   - `rbTreeBalanceCallSpec`
   - `libcxx_tree_balance_after_insert_abi_ok`
   - `libcxx_tree_balance_after_insert_fnSpecAt`
2. **`std::__1::__tree_remove<__tree_node_base<void*>*>`** (`968` B, `242` insns, `0` relocs,
   `stackNeed = 0`):
   - General arbitrary-node removal: `rbTreeRemoveCallSpec`, `libcxx_tree_remove_abi_ok`,
     `libcxx_tree_remove_fnSpecAt`.
   - Leftmost-node removal specialization (`map::erase(map.begin())`):
     `rbTreeRemoveLeftmostCallSpec`, `libcxx_tree_remove_leftmost_abi_ok`,
     `libcxx_tree_remove_leftmost_fnSpecAt`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4
open VerifiedLibraries.Libcxx.Generated.TreeBalanceAfterInsertDecomp
open VerifiedLibraries.Libcxx.Generated.TreeRemoveDecomp
open VerifiedLibraries.Libcxx.Pure

private def rbTreeEmptyEnvCtx : Arm64EnvCtx where
  symAddr := fun _ => 0#64
  calls := fun _ _ _ => False
  callsInd := fun _ _ _ => False

private theorem readCallConvArgs_treeBalanceAfterInsert_cc (rb : MachineRegs) :
    readCallConvArgs treeBalanceAfterInsert_cc rb = [.int .w64 rb.x0, .int .w64 rb.x1] := rfl

private theorem readCallConvArgs_treeRemove_cc (rb : MachineRegs) :
    readCallConvArgs treeRemove_cc rb = [.int .w64 rb.x0, .int .w64 rb.x1] := rfl

private theorem fn2_readArg0 (rb : MachineRegs) :
    CallSpec.a64 ((CallSig.c 2 0 0 .sysv).readArgs rb) 0 = rb.x0 := rfl

private theorem fn2_readArg1 (rb : MachineRegs) :
    CallSpec.a64 ((CallSig.c 2 0 0 .sysv).readArgs rb) 1 = rb.x1 := rfl

private theorem treeBalanceAfterInsert_lower_l2 {onExit : ProcessOutcome → Prop}
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (envCtx : Arm64EnvCtx)
    (hMatch : isTreeBalanceAfterInsertAtom atom = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr atom.id) ctx envCtx
      treeBalanceAfterInsert_cc 0 .sysv treeBalanceAfterInsert_l2 := by
  unfold isTreeBalanceAfterInsertAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hMatch
  obtain ⟨⟨hBytes, hRel⟩, hAlign⟩ := hMatch
  let pl' := remapAtomPl pl atom.id treeBalanceAfterInsertCanonAtom.id
  have hCode' : ctx ⊢ CodeAtomLoaded treeBalanceAfterInsertCanonAtom pl' :=
    Entails.trans hCode (codeAtomLoaded_of_zeroReloc_match atom treeBalanceAfterInsertCanonAtom pl
      hBytes hRel rfl rfl hAlign)
  have hVen : ctx ⊢ AtomVeneersLoaded treeBalanceAfterInsertCanonAtom pl' :=
    Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_relocs fun _ hr _ => by cases hr)
  have hLower := treeBalanceAfterInsert_lowerSound onExit pl' ctx envCtx hCode' hVen
  rwa [remapAtomPl_atomAddr_self] at hLower

private theorem treeRemove_lower_l2 {onExit : ProcessOutcome → Prop}
    (atom : CodeAtom) (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (envCtx : Arm64EnvCtx)
    (hMatch : isTreeRemoveAtom atom = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr atom.id) ctx envCtx
      treeRemove_cc 0 .sysv treeRemove_l2 := by
  unfold isTreeRemoveAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hMatch
  obtain ⟨⟨hBytes, hRel⟩, hAlign⟩ := hMatch
  let pl' := remapAtomPl pl atom.id treeRemoveCanonAtom.id
  have hCode' : ctx ⊢ CodeAtomLoaded treeRemoveCanonAtom pl' :=
    Entails.trans hCode (codeAtomLoaded_of_zeroReloc_match atom treeRemoveCanonAtom pl
      hBytes hRel rfl rfl hAlign)
  have hVen : ctx ⊢ AtomVeneersLoaded treeRemoveCanonAtom pl' :=
    Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_relocs fun _ hr _ => by cases hr)
  have hLower := treeRemove_lowerSound onExit pl' ctx envCtx hCode' hVen
  rwa [remapAtomPl_atomAddr_self] at hLower

public section

/-! ## 1. `std::__1::__tree_balance_after_insert<__tree_node_base<void*>*>` -/

/-- Calling-convention-abstract contract for
    `std::__1::__tree_balance_after_insert(_NodePtr __root, _NodePtr __x)` (`stackNeed = 0`),
    accepting an uninitialized color byte `[xPtr + 24]` as produced by `__emplace_unique`. -/
@[expose] def rbTreeBalanceCallSpec {α : Type} (pay : BitVec 64 → α → SepProp)
    (endNode xPtr : BitVec 64) (xData : α) (xl xr : RbPtrTree α)
    (zctx : List (RbPtrStep α)) (bh : Nat) : CallSpec :=
  let curSub := RbPtrTree.node xPtr false xData xl xr
  let refTree := rbPlugZipper zctx curSub
  .fn2_void (stackNeed := 0)
    (pre := fun rootArg xArg =>
      ⌜rootArg = refTree.rootPtr ∧
        xArg = xPtr ∧
        RbEndNodeWf endNode ∧
        xl.isBlackRoot = true ∧
        xr.isBlackRoot = true ∧
        xl.ColorWf ∧
        xr.ColorWf ∧
        xl.blackHeight? = some bh ∧
        xr.blackHeight? = some bh ∧
        RbZipperColorWf zctx ∧
        RbZipperBh zctx bh ∧
        refTree.AllPtrsNe endNode⌝ ∗
      ptsTo endNode .full (leBytes64 refTree.rootPtr) ∗
      RbPtrZipperOwn pay endNode xPtr zctx ∗
      ptsTo xPtr .full (leBytes64 xl.rootPtr) ∗
      ptsTo (xPtr + 8#64) .full (leBytes64 xr.rootPtr) ∗
      ptsTo (xPtr + 16#64) .full (leBytes64 (rbZipperPar endNode zctx)) ∗
      ptsToUninit (xPtr + 24#64) 1 ∗
      RbNodePay pay xPtr xData ∗
      RbPtrTreeOwn pay xPtr xl ∗
      RbPtrTreeOwn pay xPtr xr)
    (post := fun _ _ => RbBalPost pay endNode refTree)

/-- ProofLib V4 machine-code verification (`AbiCallOk`) of any byte-matched `CodeAtom` realizing
    `std::__1::__tree_balance_after_insert<__tree_node_base<void*>*>` (`460` B, `115` insns,
    `0` relocs, `stackNeed = 0`), parametric over `pl : LinkPlacement` and payload `pay`. -/
theorem libcxx_tree_balance_after_insert_abi_ok {α : Type} {onExit : ProcessOutcome → Prop}
    {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (pay : BitVec 64 → α → SepProp)
    (endNode xPtr : BitVec 64) (xData : α) (xl xr : RbPtrTree α)
    (zctx : List (RbPtrStep α)) (bh : Nat)
    (hMatch : isTreeBalanceAfterInsertAtom atom = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (rbTreeBalanceCallSpec pay endNode xPtr xData xl xr zctx bh).toAbiSpec := by
  let curSub := RbPtrTree.node xPtr false xData xl xr
  let refTree := rbPlugZipper zctx curSub
  let v4Spec : V4CallSpec SepProp := {
    cc := 3
    pre := fun args =>
      ⌜args = [.int .w64 refTree.rootPtr, .int .w64 xPtr] ∧
        RbEndNodeWf endNode ∧
        xl.isBlackRoot = true ∧ xr.isBlackRoot = true ∧
        xl.ColorWf ∧ xr.ColorWf ∧
        xl.blackHeight? = some bh ∧ xr.blackHeight? = some bh ∧
        RbZipperColorWf zctx ∧ RbZipperBh zctx bh ∧
        refTree.AllPtrsNe endNode⌝ ∗
      ptsTo endNode .full (leBytes64 refTree.rootPtr) ∗
      RbPtrZipperOwn pay endNode xPtr zctx ∗
      ptsTo xPtr .full (leBytes64 xl.rootPtr) ∗
      ptsTo (xPtr + 8#64) .full (leBytes64 xr.rootPtr) ∗
      ptsTo (xPtr + 16#64) .full (leBytes64 (rbZipperPar endNode zctx)) ∗
      ptsToUninit (xPtr + 24#64) 1 ∗
      RbNodePay pay xPtr xData ∗
      RbPtrTreeOwn pay xPtr xl ∗
      RbPtrTreeOwn pay xPtr xr
    post := fun _ _ => RbBalPost pay endNode refTree
  }
  have hLower := treeBalanceAfterInsert_lower_l2 (onExit := onExit)
    atom pl ctx rbTreeEmptyEnvCtx hMatch hCode
  refine abiCallOk_of_v4_noTpidr (cc := treeBalanceAfterInsert_cc) (stackNeed := 0)
    (v4Spec := v4Spec) (Nat.le_refl 0) ?_ ?_ hLower ?_
  · intro rb
    dsimp only [rbTreeBalanceCallSpec, CallSpec.toAbiSpec, CallSpec.fn2_void, v4Spec]
    rw [readCallConvArgs_treeBalanceAfterInsert_cc, fn2_readArg0, fn2_readArg1]
    refine pure_sepConj_elim_left fun ⟨hx0, hx1, hrest⟩ => ?_
    exact pure_sepConj_intro_left ⟨by rw [hx0, hx1], hrest⟩ (Entails.refl _)
  · intro _ _
    exact Entails.refl _
  · intro args ab
    have hAlloc : allocaRes treeBalanceAfterInsert_l2.allocas ab = emp := rfl
    simp only [hAlloc, sepConj_emp, emp_sepConj]
    dsimp only [v4Spec]
    refine pure_sepConj_elim_left fun ⟨hArgs, hend, hxl_b, hxr_b, hxl_cwf, hxr_cwf,
      hxl_bh, hxr_bh, hz_cwf, hz_bh, hallNe⟩ => ?_
    rw [hArgs]
    exact treeBalanceAfterInsert_wpFnTerm pay endNode xPtr xData xl xr zctx bh
      hend hxl_b hxr_b hxl_cwf hxr_cwf hxl_bh hxr_bh hz_cwf hz_bh hallNe

/-- ProofLib V2/V4 `FnSpecAt` lift of `libcxx_tree_balance_after_insert_abi_ok`. -/
theorem libcxx_tree_balance_after_insert_fnSpecAt {α : Type} {onExit : ProcessOutcome → Prop}
    {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (pay : BitVec 64 → α → SepProp)
    (endNode xPtr : BitVec 64) (xData : α) (xl xr : RbPtrTree α)
    (zctx : List (RbPtrStep α)) (bh : Nat)
    (hMatch : isTreeBalanceAfterInsertAtom atom = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (rbTreeBalanceCallSpec pay endNode xPtr xData xl xr zctx bh) :=
  fnSpecAt_of_abiCallOk
    (libcxx_tree_balance_after_insert_abi_ok pay endNode xPtr xData xl xr zctx bh hMatch hCode)

/-! ## 2. `std::__1::__tree_remove<__tree_node_base<void*>*>` (General & Leftmost) -/

/-- Calling-convention-abstract contract for general
    `std::__1::__tree_remove(_NodePtr __root, _NodePtr __z)` (`stackNeed = 0`):
    removes any node `z` focused by zipper `zctx` from a valid red-black tree, returning `z`
    separately (`RbUnlinkedNodeOwn pay z zData`) and restoring `RbInv`, `[endNode] = newTree.rootPtr`,
    `AllPtrsNe endNode`, and exact remaining entries `rbPlugEntries zctx (zl.toEntries ++ zr.toEntries)`. -/
@[expose] def rbTreeRemoveCallSpec {α : Type} (pay : BitVec 64 → α → SepProp)
    (endNode z : BitVec 64) (zB : Bool) (zData : α)
    (zl zr : RbPtrTree α) (zctx : List (RbPtrStep α)) (bhZ : Nat) : CallSpec :=
  let zNode := RbPtrTree.node z zB zData zl zr
  let refTree := rbPlugZipper zctx zNode
  let remEntries := rbPlugEntries zctx (zl.toEntries ++ zr.toEntries)
  .fn2_void (stackNeed := 0)
    (pre := fun rootArg zArg =>
      ⌜rootArg = refTree.rootPtr ∧
        zArg = z ∧
        RbEndNodeWf endNode ∧
        zNode.ColorWf ∧
        zNode.blackHeight? = some bhZ ∧
        RbZipperColorWf zctx ∧
        RbZipperBh zctx bhZ ∧
        RbZipperCompat zctx zB ∧
        refTree.AllPtrsNe endNode⌝ ∗
      ptsTo endNode .full (leBytes64 refTree.rootPtr) ∗
      RbPtrZipperOwn pay endNode z zctx ∗
      RbPtrTreeOwn pay (rbZipperPar endNode zctx) zNode)
    (post := fun _ _ => RbRemPost pay endNode z zData remEntries)

/-- ProofLib V4 machine-code verification (`AbiCallOk`) of any byte-matched `CodeAtom` realizing
    `std::__1::__tree_remove<__tree_node_base<void*>*>` (`968` B, `242` insns, `0` relocs,
    `stackNeed = 0`), parametric over `pl : LinkPlacement`, payload `pay`, and any focused node `z`. -/
theorem libcxx_tree_remove_abi_ok {α : Type} {onExit : ProcessOutcome → Prop}
    {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (pay : BitVec 64 → α → SepProp)
    (endNode z : BitVec 64) (zB : Bool) (zData : α)
    (zl zr : RbPtrTree α) (zctx : List (RbPtrStep α)) (bhZ : Nat)
    (hMatch : isTreeRemoveAtom atom = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (rbTreeRemoveCallSpec pay endNode z zB zData zl zr zctx bhZ).toAbiSpec := by
  let zNode := RbPtrTree.node z zB zData zl zr
  let refTree := rbPlugZipper zctx zNode
  let remEntries := rbPlugEntries zctx (zl.toEntries ++ zr.toEntries)
  let v4Spec : V4CallSpec SepProp := {
    cc := 3
    pre := fun args =>
      ⌜args = [.int .w64 refTree.rootPtr, .int .w64 z] ∧
        RbEndNodeWf endNode ∧
        zNode.ColorWf ∧
        zNode.blackHeight? = some bhZ ∧
        RbZipperColorWf zctx ∧
        RbZipperBh zctx bhZ ∧
        RbZipperCompat zctx zB ∧
        refTree.AllPtrsNe endNode⌝ ∗
      ptsTo endNode .full (leBytes64 refTree.rootPtr) ∗
      RbPtrZipperOwn pay endNode z zctx ∗
      RbPtrTreeOwn pay (rbZipperPar endNode zctx) zNode
    post := fun _ _ => RbRemPost pay endNode z zData remEntries
  }
  have hLower := treeRemove_lower_l2 (onExit := onExit)
    atom pl ctx rbTreeEmptyEnvCtx hMatch hCode
  refine abiCallOk_of_v4_noTpidr (cc := treeRemove_cc) (stackNeed := 0)
    (v4Spec := v4Spec) (Nat.le_refl 0) ?_ ?_ hLower ?_
  · intro rb
    dsimp only [rbTreeRemoveCallSpec, CallSpec.toAbiSpec, CallSpec.fn2_void, v4Spec]
    rw [readCallConvArgs_treeRemove_cc, fn2_readArg0, fn2_readArg1]
    refine pure_sepConj_elim_left fun ⟨hx0, hx1, hrest⟩ => ?_
    exact pure_sepConj_intro_left ⟨by rw [hx0, hx1], hrest⟩ (Entails.refl _)
  · intro _ _
    exact Entails.refl _
  · intro args ab
    have hAlloc : allocaRes treeRemove_l2.allocas ab = emp := rfl
    simp only [hAlloc, sepConj_emp, emp_sepConj]
    dsimp only [v4Spec]
    refine pure_sepConj_elim_left fun ⟨hArgs, hend, hz_cwf, hz_bh, hzctx_cwf, hzctx_bh,
      hz_compat, hallNe⟩ => ?_
    rw [hArgs]
    exact treeRemove_wpFnTerm pay endNode z zB zData zl zr zctx bhZ
      hend hz_cwf hz_bh hzctx_cwf hzctx_bh hz_compat hallNe

/-- ProofLib V2/V4 `FnSpecAt` lift of `libcxx_tree_remove_abi_ok`. -/
theorem libcxx_tree_remove_fnSpecAt {α : Type} {onExit : ProcessOutcome → Prop}
    {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (pay : BitVec 64 → α → SepProp)
    (endNode z : BitVec 64) (zB : Bool) (zData : α)
    (zl zr : RbPtrTree α) (zctx : List (RbPtrStep α)) (bhZ : Nat)
    (hMatch : isTreeRemoveAtom atom = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (rbTreeRemoveCallSpec pay endNode z zB zData zl zr zctx bhZ) :=
  fnSpecAt_of_abiCallOk
    (libcxx_tree_remove_abi_ok pay endNode z zB zData zl zr zctx bhZ hMatch hCode)

/-- Specialized contract for leftmost-node removal (`map::erase(map.begin())`, where `zl = .empty`
    and `RbZipperAllLeft zctx`): drops the head `(z, zData)` from `refTree.toEntries` so
    `newTree.toEntries = refTree.toEntries.tail` and `newTree.leftmostPtr endNode` equals the
    pre-removal successor of `z`. -/
@[expose] def rbTreeRemoveLeftmostCallSpec {α : Type} (pay : BitVec 64 → α → SepProp)
    (endNode z : BitVec 64) (zB : Bool) (zData : α)
    (zr : RbPtrTree α) (zctx : List (RbPtrStep α)) (bhZ : Nat) : CallSpec :=
  let zNode := RbPtrTree.node z zB zData .empty zr
  let refTree := rbPlugZipper zctx zNode
  .fn2_void (stackNeed := 0)
    (pre := fun rootArg zArg =>
      ⌜rootArg = refTree.rootPtr ∧
        zArg = z ∧
        RbEndNodeWf endNode ∧
        RbZipperAllLeft zctx ∧
        zNode.ColorWf ∧
        zNode.blackHeight? = some bhZ ∧
        RbZipperColorWf zctx ∧
        RbZipperBh zctx bhZ ∧
        RbZipperCompat zctx zB ∧
        refTree.AllPtrsNe endNode⌝ ∗
      ptsTo endNode .full (leBytes64 refTree.rootPtr) ∗
      RbPtrZipperOwn pay endNode z zctx ∗
      RbPtrTreeOwn pay (rbZipperPar endNode zctx) zNode)
    (post := fun _ _ => RbRemPost pay endNode z zData refTree.toEntries.tail)

/-- `AbiCallOk` corollary for leftmost-node removal (`map::erase(map.begin())`),
    derived directly from `libcxx_tree_remove_abi_ok`. -/
theorem libcxx_tree_remove_leftmost_abi_ok {α : Type} {onExit : ProcessOutcome → Prop}
    {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (pay : BitVec 64 → α → SepProp)
    (endNode z : BitVec 64) (zB : Bool) (zData : α)
    (zr : RbPtrTree α) (zctx : List (RbPtrStep α)) (bhZ : Nat)
    (hMatch : isTreeRemoveAtom atom = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (rbTreeRemoveLeftmostCallSpec pay endNode z zB zData zr zctx bhZ).toAbiSpec := by
  by_cases hallLeft : RbZipperAllLeft zctx
  · have hrem : rbPlugEntries zctx ((RbPtrTree.empty : RbPtrTree α).toEntries ++ zr.toEntries) =
        (rbPlugZipper zctx (.node z zB zData .empty zr)).toEntries.tail := by
      rw [rbPlugZipper_toEntries_eq]
      simp only [RbPtrTree.toEntries_node, RbPtrTree.toEntries_empty, List.nil_append,
        List.singleton_append]
      rw [rbPlugEntries_allLeft_cons zctx hallLeft (z, zData) zr.toEntries]; rfl
    have hBase := libcxx_tree_remove_abi_ok (onExit := onExit)
      pay endNode z zB zData .empty zr zctx bhZ hMatch hCode
    refine AbiCallOk.conseq (Nat.le_refl 0) ?_ ?_ hBase
    · intro rb
      dsimp only [rbTreeRemoveLeftmostCallSpec, rbTreeRemoveCallSpec, CallSpec.toAbiSpec,
        CallSpec.fn2_void]
      refine pure_sepConj_elim_left fun ⟨h1, h2, h3, _, h5, h6, h7, h8, h9, h10⟩ => ?_
      exact pure_sepConj_intro_left ⟨h1, h2, h3, h5, h6, h7, h8, h9, h10⟩ (Entails.refl _)
    · intro _ _
      dsimp only [rbTreeRemoveLeftmostCallSpec, rbTreeRemoveCallSpec, CallSpec.toAbiSpec,
        CallSpec.fn2_void]
      rw [hrem]
      exact Entails.refl _
  · apply AbiCallOk.of_exact_stack; intro rb0 _
    dsimp only [rbTreeRemoveLeftmostCallSpec, CallSpec.toAbiSpec, CallSpec.fn2_void]
    refine Reaches.mono_pre ?_ (Reaches.false_left onExit _ _)
    refine Entails.trans (sepConj_elim_right _ _) (Entails.trans (sepConj_elim_right _ _)
      (Entails.trans (sepConj_elim_right _ _) ?_))
    refine pure_sepConj_elim_left fun ⟨_, _, _, h, _⟩ => False.elim (hallLeft h)

/-- ProofLib V2/V4 `FnSpecAt` corollary for leftmost-node removal (`map::erase(map.begin())`),
    derived directly from `libcxx_tree_remove_leftmost_abi_ok`. -/
theorem libcxx_tree_remove_leftmost_fnSpecAt {α : Type} {onExit : ProcessOutcome → Prop}
    {atom : CodeAtom} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (pay : BitVec 64 → α → SepProp)
    (endNode z : BitVec 64) (zB : Bool) (zData : α)
    (zr : RbPtrTree α) (zctx : List (RbPtrStep α)) (bhZ : Nat)
    (hMatch : isTreeRemoveAtom atom = true)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (rbTreeRemoveLeftmostCallSpec pay endNode z zB zData zr zctx bhZ) :=
  fnSpecAt_of_abiCallOk
    (libcxx_tree_remove_leftmost_abi_ok pay endNode z zB zData zr zctx bhZ hMatch hCode)

end

end VerifiedLibraries.Libcxx
