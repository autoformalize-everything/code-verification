/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.NontrivialFreeSlotSep
public import VerifiedLibraries.Mallocng.Proofs.NontrivialFreePure
public import VerifiedLibraries.Mallocng.Proofs.NontrivialFreeSlotPure
public import VerifiedLibraries.Mallocng.Proofs.NontrivialFreeEnqueuePure
public import VerifiedLibraries.Mallocng.Proofs.NontrivialFreeUnlinkPure
public import VerifiedLibraries.Mallocng.Proofs.AllocSlotActivateBase
public import VerifiedLibraries.Mallocng.Proofs.AllocSlotDequeue
public import VerifiedLibraries.Mallocng.Proofs.Pure.TablePoolInv
public import VerifiedLibraries.Mallocng.Proofs.V4.NontrivialFreeV4
import VerifiedLibraries.Mallocng.Proofs.ShallowHelpers
import ProofLib.Arm64.V4.Upper
import ProofLib.Arm64.V4.Arm64ErasedSteps
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics

/-! # Enqueue & Atomic `freedMask` Epilogue in `nontrivial_free` (`NontrivialFreeQueue`) -/

public section

set_option autoImplicit false

namespace VerifiedLibraries.Mallocng

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink ProofLib.V4 ProofLib.Arm64.V4

theorem markVacatedSlotFreedState_last0_sc {st : Pure.MallocngState} {gPos idx : Nat}
    (hlast0_sc : ∀ g ∈ st.groups, g.sc < 48 → g.lastIdx = 0 → 0 < g.mapPages → (28 ≤ g.sc ∨ (g.sc = 27 ∧ g.mapPages = 1))) :
    ∀ g ∈ (Pure.markVacatedSlotFreedState st gPos idx).groups, g.sc < 48 → g.lastIdx = 0 → 0 < g.mapPages → (28 ≤ g.sc ∨ (g.sc = 27 ∧ g.mapPages = 1)) := by
  unfold Pure.markVacatedSlotFreedState; cases hget : st.groups[gPos]? with | none => exact hlast0_sc | some g0 =>
    dsimp only; intro gx hgx hsc48 hlast0 hmp; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hgx
    have hi_old : i < st.groups.length := by simpa using hi
    by_cases hij : i = gPos
    · subst hij; cases (List.getElem?_eq_getElem hi_old).symm.trans hget
      simp only [List.getElem_set_self] at hsc48 hlast0 hmp ⊢; exact hlast0_sc _ (List.getElem_mem hi_old) hsc48 hlast0 hmp
    · simp only [List.getElem_set_ne (Ne.symm hij)] at hsc48 hlast0 hmp ⊢; exact hlast0_sc _ (List.getElem_mem hi_old) hsc48 hlast0 hmp

theorem enqueueVacatedGroupState_last0_sc {st : Pure.MallocngState} {gPos idx : Nat}
    (hlast0_sc : ∀ g ∈ st.groups, g.sc < 48 → g.lastIdx = 0 → 0 < g.mapPages → (28 ≤ g.sc ∨ (g.sc = 27 ∧ g.mapPages = 1))) :
    ∀ g ∈ (Pure.enqueueVacatedGroupState st gPos idx).groups, g.sc < 48 → g.lastIdx = 0 → 0 < g.mapPages → (28 ≤ g.sc ∨ (g.sc = 27 ∧ g.mapPages = 1)) := by
  unfold Pure.enqueueVacatedGroupState; cases hget : st.groups[gPos]? with | none => exact hlast0_sc | some g0 =>
    dsimp only; intro gx hgx hsc48 hlast0 hmp; obtain ⟨gy, hgy_mem, rfl⟩ := List.mem_map.mp hgx
    unfold Pure.enqueueGroupMap at hsc48 hlast0 hmp ⊢; by_cases heq1 : gy.groupId == g0.groupId
    · simp only [heq1, ↓reduceIte] at hsc48 hlast0 hmp ⊢; exact hlast0_sc gy hgy_mem hsc48 hlast0 hmp
    · simp only [heq1, Bool.false_eq_true, ↓reduceIte] at hsc48 hlast0 hmp ⊢; revert hsc48 hlast0 hmp
      cases (List.idxOf? gy.groupId (st.activeRings.getD g0.sc [] ++ [g0.groupId])) <;> exact hlast0_sc gy hgy_mem

/-- Spatial return payload of `nontrivial_free` (`struct unmap_target { void *p; size_t len; }` in `(x0, x1)`). -/
@[expose] def nontrivialFreeUnmapPayloadAt (vg : VaGranularity) (unmapPages : Nat) (x0 x1 : BitVec 64) : SepProp :=
  if unmapPages == 0 then ⌜x0 = 0#64 ∧ x1 = 0#64⌝
  else ⌜x1 = BitVec.ofNat 64 (unmapPages * 4096) ∧ x0 ≠ 0#64 ∧ x0.toNat % 4096 = 0 ∧
      x0.toNat + unmapPages * 4096 ≤ USER_VA_LIMIT ∧ unmapPages * 4096 ≤ USER_VA_LIMIT⌝ ∗
    ptsToUninit x0 (unmapPages * 4096) ∗ anonRange x0 (unmapPages * 4096) ∗
    vmaTokenAt vg x0 (unmapPages * 4096)

abbrev nontrivialFreeUnmapPayload (unmapPages : Nat) (x0 x1 : BitVec 64) : SepProp :=
  nontrivialFreeUnmapPayloadAt .gib64 unmapPages x0 x1

@[simp] theorem nontrivialFreeUnmapPayloadAt_gib64 :
    nontrivialFreeUnmapPayloadAt .gib64 = nontrivialFreeUnmapPayload := rfl

/-- Callee-saved registers untouched by `nontrivial_free` (`sp = rb0.sp - 32`, `x21..x28`, `simd`). -/
structure NontrivialFreeCalleeSaved (rb0 rb : MachineRegs) : Prop where
  sp_eq : rb.sp = rb0.sp - 0x20#64
  x21_eq : rb.x21 = rb0.x21
  x22_eq : rb.x22 = rb0.x22
  x23_eq : rb.x23 = rb0.x23
  x24_eq : rb.x24 = rb0.x24
  x25_eq : rb.x25 = rb0.x25
  x26_eq : rb.x26 = rb0.x26
  x27_eq : rb.x27 = rb0.x27
  x28_eq : rb.x28 = rb0.x28
  simd_eq : rb.simd = rb0.simd

theorem NontrivialFreeCalleeSaved.of_eq {rb0 rb rb' : MachineRegs} (hcs : NontrivialFreeCalleeSaved rb0 rb)
    (hsp : rb'.sp = rb.sp) (hx21 : rb'.x21 = rb.x21) (hx22 : rb'.x22 = rb.x22) (hx23 : rb'.x23 = rb.x23)
    (hx24 : rb'.x24 = rb.x24) (hx25 : rb'.x25 = rb.x25) (hx26 : rb'.x26 = rb.x26) (hx27 : rb'.x27 = rb.x27)
    (hx28 : rb'.x28 = rb.x28) (hsimd : rb'.simd = rb.simd) : NontrivialFreeCalleeSaved rb0 rb' :=
  ⟨hsp.trans hcs.sp_eq, hx21.trans hcs.x21_eq, hx22.trans hcs.x22_eq, hx23.trans hcs.x23_eq, hx24.trans hcs.x24_eq,
    hx25.trans hcs.x25_eq, hx26.trans hcs.x26_eq, hx27.trans hcs.x27_eq, hx28.trans hcs.x28_eq, hsimd.trans hcs.simd_eq⟩

@[expose] def nontrivialFreeStackSep (rb0 : MachineRegs) (stackRem : Nat) : SepProp :=
  let sp' := rb0.sp - 0x20#64
  ptsToU64 sp' .full rb0.x29 ∗ ptsToU64 (sp' + 8#64) .full rb0.x30 ∗
  ptsToU64 (sp' + 16#64) .full rb0.x19 ∗ ptsToU64 (sp' + 24#64) .full rb0.x20 ∗
  ptsToUninit (rb0.sp - BitVec.ofNat 64 (stackRem + 32)) stackRem

@[expose] def groupUserAllocReqs (g : Pure.GroupDesc) : List Nat :=
  g.slots.filterMap fun sl => match sl with | .userAlloc _ r _ => some r | _ => none

@[expose] def GroupPreservedFrom (g' g : Pure.GroupDesc) : Prop :=
  g'.groupId = g.groupId ∧ g'.sc = g.sc ∧ g'.lastIdx = g.lastIdx ∧
    g'.mapPages = g.mapPages ∧ g'.stride = g.stride ∧
    groupUserAllocReqs g' = groupUserAllocReqs g ∧ g'.parentSlot = g.parentSlot ∧
    Pure.userAllocIds g' = Pure.userAllocIds g

@[expose] def GroupsSubPreserved (gs' gs : List Pure.GroupDesc) : Prop :=
  ∀ g' ∈ gs', ∃ g ∈ gs, GroupPreservedFrom g' g

/-- Unified return postcondition of `nontrivial_free` across all recursion levels. -/
@[expose] def nontrivialFreeRetPostAt (vg : VaGranularity) (pl : LinkPlacement) (rb0 : MachineRegs)
    (st0 : Pure.MallocngState) (g0 : Pure.GroupDesc) (physBudget slotsBudget stackRem : Nat) : BitVec 64 → SepProp :=
  fun pc => ⌜pc = rb0.x30⌝ ∗ ∃ₛ (rb' : MachineRegs) (st' : Pure.MallocngState) (unmapPages : Nat),
    ⌜CalleeSavedPreserved rb0 rb' ∧
      Pure.MallocngStateInv st' ∧ (Pure.PoolStructInv st0 → Pure.PoolStructInv st') ∧
      st'.allocTable = st0.allocTable ∧ st'.metaAreas.length = st0.metaAreas.length ∧
      Pure.slottedUserAllocCount st' = Pure.slottedUserAllocCount st0 ∧
      Pure.mmap63UserAllocCount st' = Pure.mmap63UserAllocCount st0 ∧
      (∀ gidLo, Pure.slottedUserAllocCountAfter st' gidLo = Pure.slottedUserAllocCountAfter st0 gidLo) ∧
      st'.nextGroupId = st0.nextGroupId ∧ st'.availMetaCount = st0.availMetaCount ∧
      st'.groups.length + st'.freeMetaRing.length = st0.groups.length + st0.freeMetaRing.length ∧
      (∀ gx ∈ st'.groups, gx.sc < 48 → gx.lastIdx = 0 → 0 < gx.mapPages → (28 ≤ gx.sc ∨ (gx.sc = 27 ∧ gx.mapPages = 1))) ∧
      (∀ g' ∈ st'.groups, ∃ g ∈ st0.groups,
        g'.groupId = g.groupId ∧ g'.sc = g.sc ∧ g'.lastIdx = g.lastIdx ∧
          g'.mapPages = g.mapPages ∧ g'.stride = g.stride ∧
          groupUserAllocReqs g' = groupUserAllocReqs g ∧ g'.parentSlot = g.parentSlot ∧
          Pure.userAllocIds g' = Pure.userAllocIds g) ∧
      (st'.groups.map Pure.GroupDesc.physBytes).sum + unmapPages * 4096 = (st0.groups.map Pure.GroupDesc.physBytes).sum ∧
      (g0.sc = Pure.MMAP_SC → unmapPages = g0.mapPages ∧ ∀ g' ∈ st'.groups, g'.groupId ≠ g0.groupId) ∧
      (g0.sc < 48 ∧ g0.lastIdx = 0 ∧ 0 < g0.mapPages ∧ g0.stride < Pure.sizeClassStride g0.sc → unmapPages = g0.mapPages) ∧
      (Pure.PoolStructInv st0 → 39 ≤ g0.sc ∧ g0.sc < 48 ∧ 0 < g0.mapPages ∧ g0.userAllocCount = 0 → unmapPages = g0.mapPages) ∧
      (0 < unmapPages → ∃ g ∈ st0.groups, 0 < g.mapPages ∧ unmapPages = g.mapPages ∧ ∀ g' ∈ st'.groups, g'.groupId ≠ g.groupId)⌝ ∗
    regsOwn rb' ∗ ptsToUninit (rb0.sp - BitVec.ofNat 64 (stackRem + 32)) (stackRem + 32) ∗
    nontrivialFreeUnmapPayloadAt vg unmapPages rb'.x0 rb'.x1 ∗ allocMetaStateSepAt vg pl st' physBudget slotsBudget ∗ sepList (groupSepAt vg) st'.groups

abbrev nontrivialFreeRetPost (pl : LinkPlacement) (rb0 : MachineRegs)
    (st0 : Pure.MallocngState) (g0 : Pure.GroupDesc) (physBudget slotsBudget stackRem : Nat) : BitVec 64 → SepProp :=
  nontrivialFreeRetPostAt .gib64 pl rb0 st0 g0 physBudget slotsBudget stackRem

@[simp] theorem nontrivialFreeRetPostAt_gib64 :
    nontrivialFreeRetPostAt .gib64 = nontrivialFreeRetPost := rfl

/-! ## V4 Block-WP Helpers & LL/SC Epilogue (`blk 75 .. blk 78`) -/

/-- Shorthand for `wpBlockTerm` on `V4.nontrivialFreeFn` in `.erased` mode. -/
abbrev nfBlk (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (post : List Val → SepProp) (blkId : BlockId) (args : List Val) : SepProp :=
  wpBlockTerm arm64V4Arch .erased envCtx cfg V4.nontrivialFreeFn ab post post onExit blkId args

/-- Environment-symbol invariants shared by all `nontrivial_free` V4 block proofs. -/
structure NfEnvOk (pl : LinkPlacement) (envCtx : Arm64EnvCtx) : Prop where
  ctx_addr : envCtx.symAddr V4.nfCtxSym = pl.atomAddr malloc_contextAtom.id
  sc_addr : envCtx.symAddr V4.nfScSym = pl.atomAddr malloc_size_classesAtom.id

/-- Evaluate all leading non-`select` `.pure` ops in one reduction step. -/
@[expose] def nfSkipPure (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) : List Op → List Val → List Op × List Val
  | .pure (.select ty) args :: rest, env => (.pure (.select ty) args :: rest, env)
  | .pure op args :: rest, env =>
      nfSkipPure symAddr ab tls rest (evalCorePureOp symAddr ab tls op (envGetList env args) :: env)
  | ops, env => (ops, env)

theorem wpOps_nfSkipPure {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {P : SepProp} {k : List Val → SepProp} (ops : List Op) (env : List Val)
    (h : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit
      (nfSkipPure envCtx.symAddr ab cfg.tlsBase ops env).1
      (nfSkipPure envCtx.symAddr ab cfg.tlsBase ops env).2 k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit ops env k := by
  induction ops generalizing env with
  | nil => exact h
  | cons op rest ih =>
    cases op with
    | pure pop pargs =>
      cases pop with
      | select _ => exact h
      | _ => exact ProofLib.Arm64.V4.ErasedSteps.wpOps_cons_pure_erased _ _ _ _ _ _ _ _ _ _ (ih _ h)
    | _ => exact h

theorem wpOps_pure_select_true {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {P : SepProp} {k : List Val → SepProp} {ty : Ty} {cVar aVar bVar : VarId}
    {rest : List Op} {env : List Val} {a : Val}
    (hc : envGet env cVar = .bool true) (ha : envGet env aVar = a) (hty : a.ty = ty)
    (h : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (a :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.pure (.select ty) [cVar, aVar, bVar] :: rest) env k := by
  refine ProofLib.Arm64.V4.ErasedSteps.wpOps_cons_pure_erased _ _ _ _ _ _ _ _ _ _ ?_
  have hev : evalCorePureOp envCtx.symAddr ab cfg.tlsBase (.select ty) (envGetList env [cVar, aVar, bVar]) = a := by
    simp only [envGetList, List.map, hc, ha]
    exact evalCorePureOp_select_true _ _ _ _ hty
  rw [hev]; exact h

theorem wpOps_pure_select_false {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {P : SepProp} {k : List Val → SepProp} {ty : Ty} {cVar aVar bVar : VarId}
    {rest : List Op} {env : List Val} {b : Val}
    (hc : envGet env cVar = .bool false) (hb : envGet env bVar = b) (hty : b.ty = ty)
    (h : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (b :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.pure (.select ty) [cVar, aVar, bVar] :: rest) env k := by
  refine ProofLib.Arm64.V4.ErasedSteps.wpOps_cons_pure_erased _ _ _ _ _ _ _ _ _ _ ?_
  have hev : evalCorePureOp envCtx.symAddr ab cfg.tlsBase (.select ty) (envGetList env [cVar, aVar, bVar]) = b := by
    simp only [envGetList, List.map, hc, hb]
    exact evalCorePureOp_select_false _ _ _ _ hty
  rw [hev]; exact h

/-- Reduce one contiguous chunk of non-`select` pure V4 ops cleanly into a concrete `env`. -/
macro "nf_pure" : tactic =>
  `(tactic| (
    refine wpOps_nfSkipPure _ _ ?_
    simp only [V4.nfFnBlocks0, V4.nfFnBlocks1, V4.nfFnBlocks2, V4.nfFnBlocks3,
      V4.nontrivialFreeFn, List.getElem_take, List.getElem_drop, Nat.reduceAdd,
      List.getElem_cons_zero, List.getElem_cons_succ, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append,
      nfSkipPure, evalCorePureOp, envGetList, envGet, argAt, evalBinOp, evalUnOp,
      evalCmpPred, evalOvfPred, Val.asInt_int, Val.as64, Val.asBool, W.bits,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.map, Option.getD]))

theorem bv64_and3_eq_zero_of_mod4 {a : BitVec 64} (h : a.toNat % 4 = 0) :
    a &&& 3#64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (3#64).toNat = 2 ^ 2 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod, show 2 ^ 2 = 4 by decide]
  exact h

theorem wpTerm_condBr_true {envCtx : Arm64EnvCtx} {bid : BlockId}
    {jump : BlockId → List Val → SepProp} {post tailPost : List Val → SepProp}
    {cVar : VarId} {tId : BlockId} {tArgs : List VarId} {fId : BlockId} {fArgs : List VarId}
    {env : List Val} {P : SepProp}
    (hc : (envGet env cVar).asBool = true)
    (h : P ⊢ jump tId (envGetList env tArgs)) :
    P ⊢ wpTerm arm64V4Arch .erased envCtx bid jump post tailPost (.condBr cVar tId tArgs fId fArgs) env :=
  ProofLib.Arm64.V4.ErasedSteps.wpTerm_condBr_erased _ _ _ _ _ _ _ _ _ _ _ _ (by rw [hc]; exact h)

theorem wpTerm_condBr_false {envCtx : Arm64EnvCtx} {bid : BlockId}
    {jump : BlockId → List Val → SepProp} {post tailPost : List Val → SepProp}
    {cVar : VarId} {tId : BlockId} {tArgs : List VarId} {fId : BlockId} {fArgs : List VarId}
    {env : List Val} {P : SepProp}
    (hc : (envGet env cVar).asBool = false)
    (h : P ⊢ jump fId (envGetList env fArgs)) :
    P ⊢ wpTerm arm64V4Arch .erased envCtx bid jump post tailPost (.condBr cVar tId tArgs fId fArgs) env :=
  ProofLib.Arm64.V4.ErasedSteps.wpTerm_condBr_erased _ _ _ _ _ _ _ _ _ _ _ _ (by rw [hc]; exact h)

theorem wpTerm_br_eq {envCtx : Arm64EnvCtx} {bid : BlockId}
    {jump : BlockId → List Val → SepProp} {post tailPost : List Val → SepProp}
    {tgt : BlockId} {argVars : List VarId} {env : List Val} {args' : List Val} {P : SepProp}
    (hArgs : envGetList env argVars = args')
    (h : P ⊢ jump tgt args') :
    P ⊢ wpTerm arm64V4Arch .erased envCtx bid jump post tailPost (.br tgt argVars) env :=
  ProofLib.Arm64.V4.ErasedSteps.wpTerm_br_erased _ _ _ _ _ _ _ _ _ (by rw [hArgs]; exact h)

theorem wpTerm_condBr_true_eq {envCtx : Arm64EnvCtx} {bid : BlockId}
    {jump : BlockId → List Val → SepProp} {post tailPost : List Val → SepProp}
    {cVar : VarId} {tId : BlockId} {tArgs : List VarId} {fId : BlockId} {fArgs : List VarId}
    {env : List Val} {args' : List Val} {P : SepProp}
    (hc : (envGet env cVar).asBool = true)
    (hArgs : envGetList env tArgs = args')
    (h : P ⊢ jump tId args') :
    P ⊢ wpTerm arm64V4Arch .erased envCtx bid jump post tailPost (.condBr cVar tId tArgs fId fArgs) env :=
  ProofLib.Arm64.V4.ErasedSteps.wpTerm_condBr_erased _ _ _ _ _ _ _ _ _ _ _ _ (by rw [hc, hArgs]; exact h)

theorem wpTerm_condBr_false_eq {envCtx : Arm64EnvCtx} {bid : BlockId}
    {jump : BlockId → List Val → SepProp} {post tailPost : List Val → SepProp}
    {cVar : VarId} {tId : BlockId} {tArgs : List VarId} {fId : BlockId} {fArgs : List VarId}
    {env : List Val} {args' : List Val} {P : SepProp}
    (hc : (envGet env cVar).asBool = false)
    (hArgs : envGetList env fArgs = args')
    (h : P ⊢ jump fId args') :
    P ⊢ wpTerm arm64V4Arch .erased envCtx bid jump post tailPost (.condBr cVar tId tArgs fId fArgs) env :=
  ProofLib.Arm64.V4.ErasedSteps.wpTerm_condBr_erased _ _ _ _ _ _ _ _ _ _ _ _ (by rw [hc, hArgs]; exact h)

theorem nfBlk_unreachable {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {post : List Val → SepProp} {P : SepProp} {blkId : BlockId}
    (hBlk : V4.nontrivialFreeFn.blocks[blkId]? = some { params := [], ops := [], term := .unreachable })
    (hFalse : P ⊢ ⌜False⌝) :
    P ⊢ nfBlk envCtx cfg ab onExit post blkId [] :=
  ProofLib.Arm64.V4.ErasedSteps.wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ _ hBlk _
    (ProofLib.Arm64.V4.ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _
      (ProofLib.Arm64.V4.ErasedSteps.wpTerm_unreachable_erased _ _ _ _ _ _ _ hFalse))

/-- `blk 78` (`+0x490`): returns `(x0, x1)` directly. -/
theorem nf_v4_blk78 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {post : List Val → SepProp} {P : SepProp} {x0 x1 : BitVec 64}
    (h : P ⊢ post [.int .w64 x0, .int .w64 x1]) :
    P ⊢ nfBlk envCtx cfg ab onExit post 78 [.int .w64 x0, .int .w64 x1] := by
  wp_erased_enter
  wp_erased_term
  exact h

/-- `blk 77` (`+0x488`): materializes `(0#64, 0#64)` and jumps to `blk 78`. -/
theorem nf_v4_blk77 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {post : List Val → SepProp} {P : SepProp}
    (h : P ⊢ post [.int .w64 0#64, .int .w64 0#64]) :
    P ⊢ nfBlk envCtx cfg ab onExit post 77 [] := by
  wp_erased_enter
  wp_erased_pure
  wp_erased_term
  exact nf_v4_blk78 h

/-- `blk 76` (`+0x478`): `LDAXR`/`ORR`/`STLXR` retry loop on `[mAddr + 28#64]` with `exclFuel`. -/
theorem nf_v4_blk76 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {post : List Val → SepProp} {F : SepProp} {mAddr : BitVec 64} {fm bit : BitVec 32}
    (hm28_al : (mAddr + 28#64).toNat % 4 = 0)
    (hCont : (ptsToU32 (mAddr + 28#64) .full (bit ||| fm) ∗ F) ⊢ post [.int .w64 0#64, .int .w64 0#64]) :
    ∀ (fuel : Nat),
      (exclFuel fuel ∗ ptsToU32 (mAddr + 28#64) .full fm ∗ F) ⊢
        nfBlk envCtx cfg ab onExit post 76 [.int .w64 (bit.zeroExtend 64), .int .w64 (mAddr + 28#64)] := by
  have hal_mask : (mAddr + 28#64) &&& 3#64 = 0#64 := bv64_and3_eq_zero_of_mod4 hm28_al
  have htrunc_bit : BitVec.truncate 32 (BitVec.zeroExtend 64 bit) = bit := by bv_omega
  have htrunc_fm : BitVec.truncate 32 (BitVec.zeroExtend 64 fm) = fm := by bv_omega
  intro fuel
  induction fuel with
  | zero =>
    wp_erased_enter
    wp_erased_pure
    refine ProofLib.Arm64.V4.ErasedSteps.wpOps_cons_assert_erased _ _ _ _ _ _ _ _ _
      (by simp [envGet, Val.asBool, hal_mask]) ?_
    refine Entails.trans (by sep_perm : (exclFuel 0 ∗ ptsToU32 (mAddr + 28#64) .full fm ∗ F) ⊢
        (ptsToU32 (mAddr + 28#64) .full fm ∗ (exclFuel 0 ∗ F))) ?_
    refine ShallowHelpers.wpOps_cons_loadAtm_w32_erased (addr := mAddr + 28#64) rfl ?_
    wp_erased_pure
    refine ProofLib.Arm64.V4.ErasedSteps.wpOps_cons_assert_erased _ _ _ _ _ _ _ _ _
      (by simp [envGet, Val.asBool, hal_mask]) ?_
    wp_erased_pure
    refine Entails.trans (by sep_perm : (ptsToU32 (mAddr + 28#64) .full fm ∗ (exclFuel 0 ∗ F)) ⊢
        (exclFuel 0 ∗ ptsToU32 (mAddr + 28#64) .full fm ∗ F)) ?_
    refine ShallowHelpers.wpOps_cons_storeExcl_w32_erased (addr := mAddr + 28#64) (newV := bit ||| fm) rfl
      (by simp [envGet, htrunc_bit, htrunc_fm, Val.encodeLE]) ?_ (fun h0 => absurd h0 (by omega))
    wp_erased_pure
    wp_erased_term
    exact nf_v4_blk77 hCont
  | succ k ih =>
    wp_erased_enter
    wp_erased_pure
    refine ProofLib.Arm64.V4.ErasedSteps.wpOps_cons_assert_erased _ _ _ _ _ _ _ _ _
      (by simp [envGet, Val.asBool, hal_mask]) ?_
    refine Entails.trans (by sep_perm : (exclFuel (k + 1) ∗ ptsToU32 (mAddr + 28#64) .full fm ∗ F) ⊢
        (ptsToU32 (mAddr + 28#64) .full fm ∗ (exclFuel (k + 1) ∗ F))) ?_
    refine ShallowHelpers.wpOps_cons_loadAtm_w32_erased (addr := mAddr + 28#64) rfl ?_
    wp_erased_pure
    refine ProofLib.Arm64.V4.ErasedSteps.wpOps_cons_assert_erased _ _ _ _ _ _ _ _ _
      (by simp [envGet, Val.asBool, hal_mask]) ?_
    wp_erased_pure
    refine Entails.trans (by sep_perm : (ptsToU32 (mAddr + 28#64) .full fm ∗ (exclFuel (k + 1) ∗ F)) ⊢
        (exclFuel (k + 1) ∗ ptsToU32 (mAddr + 28#64) .full fm ∗ F)) ?_
    refine ShallowHelpers.wpOps_cons_storeExcl_w32_erased (addr := mAddr + 28#64) (newV := bit ||| fm) rfl
      (by simp [envGet, htrunc_bit, htrunc_fm, Val.encodeLE]) ?_ ?_
    · wp_erased_pure
      wp_erased_term
      exact nf_v4_blk77 hCont
    · intro _
      wp_erased_pure
      wp_erased_term
      rw [Nat.add_sub_cancel]; exact ih

/-- `blk 75` (`+0x474`): computes `mAddr + 28#64` and enters `blk 76`. -/
theorem nf_v4_blk75 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {post : List Val → SepProp} {F : SepProp} {mAddr : BitVec 64} {fm bit : BitVec 32}
    {fuel : Nat} (hm28_al : (mAddr + 28#64).toNat % 4 = 0)
    (hCont : (ptsToU32 (mAddr + 28#64) .full (bit ||| fm) ∗ F) ⊢ post [.int .w64 0#64, .int .w64 0#64]) :
    (exclFuel fuel ∗ ptsToU32 (mAddr + 28#64) .full fm ∗ F) ⊢
      nfBlk envCtx cfg ab onExit post 75 [.int .w64 (bit.zeroExtend 64), .int .w64 mAddr] := by
  wp_erased_enter
  wp_erased_pure
  wp_erased_term
  exact nf_v4_blk76 hm28_al hCont fuel

theorem vacated_metaAddr_props {st : Pure.MallocngState} {gPos idx : Nat} (hvac : Pure.VacatedSlotState st gPos idx) :
    let g := st.groups[gPos]'hvac.1
    g.metaAddr ≠ 0#64 ∧ g.metaAddr.toNat % 8 = 0 ∧ g.metaAddr.toNat + 40 ≤ USER_VA_LIMIT := by
  obtain ⟨hgPos, _, _, req, off, _, hinv_w⟩ := hvac
  let gw : Pure.GroupDesc := { (st.groups[gPos]'hgPos) with slots := (st.groups[gPos]'hgPos).slots.set idx (.userAlloc st.nextAllocId req off) }
  rw [show Pure.withDummyUserAlloc st gPos idx req off = { st with groups := st.groups.set gPos gw, nextAllocId := st.nextAllocId + 1 } by simp [Pure.withDummyUserAlloc, hgPos, gw]] at hinv_w
  simpa [gw] using metaAddr_props_of_inv hinv_w (List.mem_of_getElem (i := gPos) (a := gw) (h := by simp [hgPos]) (by simp))

theorem markVacatedSlotFreedState_eq_freeSlotInGroupState :
    Pure.markVacatedSlotFreedState = Pure.freeSlotInGroupState := rfl
theorem enqueueVacatedGroupState_eq_enqueueFreedGroupState :
    Pure.enqueueVacatedGroupState = Pure.enqueueFreedGroupState := rfl
theorem unlinkAndEraseMmapGroupState_eq_eraseMmapGroupState :
    Pure.unlinkAndEraseMmapGroupState = Pure.eraseMmapGroupState := rfl
theorem pushFreeMetaState_eq_returnFreeMetaState :
    Pure.pushFreeMetaState = Pure.returnFreeMetaState := rfl

theorem GroupPreservedFrom.refl (g : Pure.GroupDesc) : GroupPreservedFrom g g :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem GroupPreservedFrom.trans {g2 g1 g0 : Pure.GroupDesc}
    (h1 : GroupPreservedFrom g2 g1) (h2 : GroupPreservedFrom g1 g0) :
    GroupPreservedFrom g2 g0 :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1,
    h1.2.2.2.1.trans h2.2.2.2.1, h1.2.2.2.2.1.trans h2.2.2.2.2.1,
    h1.2.2.2.2.2.1.trans h2.2.2.2.2.2.1, h1.2.2.2.2.2.2.1.trans h2.2.2.2.2.2.2.1,
    h1.2.2.2.2.2.2.2.trans h2.2.2.2.2.2.2.2⟩

theorem GroupPreservedFrom_of_fields {g' g : Pure.GroupDesc}
    (hgid : g'.groupId = g.groupId) (hsc : g'.sc = g.sc) (hli : g'.lastIdx = g.lastIdx)
    (hmp : g'.mapPages = g.mapPages) (hreqs : groupUserAllocReqs g' = groupUserAllocReqs g)
    (hps : g'.parentSlot = g.parentSlot := by rfl)
    (hids : Pure.userAllocIds g' = Pure.userAllocIds g := by rfl) :
    GroupPreservedFrom g' g :=
  ⟨hgid, hsc, hli, hmp, by unfold Pure.GroupDesc.stride; rw [hsc, hli, hmp], hreqs, hps, hids⟩

theorem GroupsSubPreserved.refl (gs : List Pure.GroupDesc) : GroupsSubPreserved gs gs :=
  fun g hg => ⟨g, hg, GroupPreservedFrom.refl g⟩

theorem GroupsSubPreserved.trans {gs2 gs1 gs0 : List Pure.GroupDesc}
    (h1 : GroupsSubPreserved gs2 gs1) (h2 : GroupsSubPreserved gs1 gs0) :
    GroupsSubPreserved gs2 gs0 := fun g2 hg2 => by
  obtain ⟨g1, hg1, hp1⟩ := h1 g2 hg2
  obtain ⟨g0, hg0, hp2⟩ := h2 g1 hg1
  exact ⟨g0, hg0, GroupPreservedFrom.trans hp1 hp2⟩

theorem GroupsSubPreserved_set {gs : List Pure.GroupDesc} {pos : Nat} (hpos : pos < gs.length)
    {g' : Pure.GroupDesc} (hp : GroupPreservedFrom g' (gs[pos]'hpos)) :
    GroupsSubPreserved (gs.set pos g') gs := fun x hx => by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  have hi0 : i < gs.length := by simpa using hi
  by_cases hij : i = pos
  · subst hij; rw [List.getElem_set_self]; exact ⟨gs[i]'hi0, List.getElem_mem hi0, hp⟩
  · rw [List.getElem_set_ne (Ne.symm hij)]; exact ⟨gs[i]'hi0, List.getElem_mem hi0, GroupPreservedFrom.refl _⟩

theorem GroupsSubPreserved_map {gs : List Pure.GroupDesc} {f : Pure.GroupDesc → Pure.GroupDesc}
    (hf : ∀ g ∈ gs, GroupPreservedFrom (f g) g) :
    GroupsSubPreserved (gs.map f) gs := fun x hx => by
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
  exact ⟨g, hg, hf g hg⟩

theorem GroupsSubPreserved_eraseAt (gs : List Pure.GroupDesc) (pos : Nat) :
    GroupsSubPreserved (Pure.eraseAt gs pos) gs := fun x hx =>
  ⟨x, (Pure.eraseAt_sublist gs pos).subset hx, GroupPreservedFrom.refl x⟩

theorem filterMap_set_eq_of_none {α β : Type} (xs : List α) (f : α → Option β)
    {idx : Nat} (hidx : idx < xs.length) {v : α}
    (hold : f (xs[idx]'hidx) = none) (hnew : f v = none) :
    (xs.set idx v).filterMap f = xs.filterMap f := by
  induction xs generalizing idx with
  | nil => nomatch hidx
  | cons x xs ih =>
    cases idx with
    | zero => dsimp only [List.set, List.getElem_cons_zero] at hold ⊢; simp [hold, hnew]
    | succ i =>
      dsimp only [List.set, List.getElem_cons_succ] at hold ⊢
      simp only [List.filterMap_cons]
      rw [ih (Nat.lt_of_succ_lt_succ hidx) hold]

theorem GroupsSubPreserved_markVacatedSlotFreed (st : Pure.MallocngState) (gPos idx : Nat) :
    GroupsSubPreserved (Pure.markVacatedSlotFreedState st gPos idx).groups st.groups := by
  unfold Pure.markVacatedSlotFreedState
  by_cases hlt : gPos < st.groups.length
  · rw [List.getElem?_eq_getElem hlt]; dsimp only
    exact GroupsSubPreserved_set hlt (GroupPreservedFrom_of_fields rfl rfl rfl rfl rfl)
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt)]; exact GroupsSubPreserved.refl _

theorem GroupsSubPreserved_enqueueVacatedGroup (st : Pure.MallocngState) (gPos idx : Nat) :
    GroupsSubPreserved (Pure.enqueueVacatedGroupState st gPos idx).groups st.groups := by
  unfold Pure.enqueueVacatedGroupState
  cases st.groups[gPos]? with
  | none => exact GroupsSubPreserved.refl _
  | some g =>
    dsimp only; refine GroupsSubPreserved_map fun x _ => ?_
    unfold Pure.enqueueGroupMap
    split
    · exact GroupPreservedFrom_of_fields rfl rfl rfl rfl rfl
    · cases List.idxOf? x.groupId _ <;> exact GroupPreservedFrom_of_fields rfl rfl rfl rfl rfl

theorem GroupsSubPreserved_activateHeadGroup (st : Pure.MallocngState) (gPos newAct : Nat) :
    GroupsSubPreserved (Pure.activateHeadGroupState st gPos newAct).groups st.groups := by
  unfold Pure.activateHeadGroupState
  by_cases hlt : gPos < st.groups.length
  · rw [List.getElem?_eq_getElem hlt]; dsimp only
    exact GroupsSubPreserved_set hlt (GroupPreservedFrom_of_fields rfl rfl rfl rfl rfl)
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt)]; exact GroupsSubPreserved.refl _

theorem GroupsSubPreserved_unlinkAndEraseMmapGroup (st : Pure.MallocngState) (gPos : Nat)
    (optRIdx : Option Nat) (usage' : List (BitVec 64)) :
    GroupsSubPreserved (Pure.unlinkAndEraseMmapGroupState st gPos optRIdx usage').groups st.groups := by
  unfold Pure.unlinkAndEraseMmapGroupState
  cases st.groups[gPos]? with
  | none => exact GroupsSubPreserved.refl _
  | some g =>
    cases optRIdx with
    | none => exact GroupsSubPreserved_eraseAt st.groups gPos
    | some rIdx =>
      dsimp only; refine GroupsSubPreserved.trans (GroupsSubPreserved_map fun x _ => ?_)
        (GroupsSubPreserved_eraseAt st.groups gPos)
      unfold Pure.dequeueGroupMap; split
      · exact GroupPreservedFrom_of_fields rfl rfl rfl rfl rfl
      · cases List.idxOf? x.groupId _ <;> exact GroupPreservedFrom_of_fields rfl rfl rfl rfl rfl

theorem GroupsSubPreserved_eraseNestedGroup {st : Pure.MallocngState}
    {gPos pPos pidx cgid preq poff : Nat} (phdr3 : BitVec 8 × BitVec 16)
    (optRIdx : Option Nat) (usage' : List (BitVec 64))
    (hpPos : pPos < st.groups.length) (hpidx : pidx < (st.groups[pPos]'hpPos).slots.length)
    (hsl : (st.groups[pPos]'hpPos).slots[pidx]'hpidx = .nestedGroup cgid preq poff) :
    GroupsSubPreserved (Pure.eraseNestedGroupState st gPos pPos pidx phdr3 optRIdx usage').groups st.groups := by
  unfold Pure.eraseNestedGroupState
  cases hg : st.groups[gPos]? with
  | none => exact GroupsSubPreserved.refl _
  | some g =>
    rw [List.getElem?_eq_getElem hpPos]; dsimp only
    let pg := st.groups[pPos]'hpPos
    let pg' : Pure.GroupDesc := { pg with slots := pg.slots.set pidx (.free (some phdr3)) }
    have hpg_pres : GroupPreservedFrom pg' pg := by
      refine GroupPreservedFrom_of_fields rfl rfl rfl rfl ?_ rfl ?_
      · unfold groupUserAllocReqs; dsimp only [pg']
        exact filterMap_set_eq_of_none pg.slots _ hpidx (by rw [hsl]) rfl
      · unfold Pure.userAllocIds; dsimp only [pg']
        exact filterMap_set_eq_of_none pg.slots _ hpidx (by rw [hsl]) rfl
    have h1 : GroupsSubPreserved (st.groups.set pPos pg') st.groups :=
      GroupsSubPreserved_set hpPos hpg_pres
    cases optRIdx with
    | none => exact GroupsSubPreserved.trans (GroupsSubPreserved_eraseAt _ gPos) h1
    | some rIdx =>
      dsimp only
      refine GroupsSubPreserved.trans ?_ (GroupsSubPreserved.trans (GroupsSubPreserved_eraseAt _ gPos) h1)
      refine GroupsSubPreserved_map fun x _ => ?_
      unfold Pure.dequeueGroupMap; split
      · exact GroupPreservedFrom_of_fields rfl rfl rfl rfl rfl
      · cases List.idxOf? x.groupId _ <;> exact GroupPreservedFrom_of_fields rfl rfl rfl rfl rfl

theorem eraseAt_not_mem_groupId {gs : List Pure.GroupDesc} {pos : Nat}
    (hnd : (gs.map Pure.GroupDesc.groupId).Nodup) (hpos : pos < gs.length) :
    ∀ g' ∈ Pure.eraseAt gs pos, g'.groupId ≠ (gs[pos]'hpos).groupId := by
  intro g' hg' heq
  unfold Pure.eraseAt at hg'
  rcases List.mem_append.mp hg' with htake | hdrop
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp htake
    have hi_lt : i < pos := by rw [List.length_take] at hi; omega
    have hi_gs : i < gs.length := by omega
    rw [List.getElem_take] at heq
    exact absurd (Pure.nodup_map_getElem_eq hnd hi_gs hpos heq) (by omega)
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hdrop
    rw [List.length_drop] at hi
    have hj_gs : pos + 1 + i < gs.length := by omega
    rw [List.getElem_drop] at heq
    exact absurd (Pure.nodup_map_getElem_eq hnd hj_gs hpos heq) (by omega)

theorem unlinkAndEraseMmapGroup_not_mem_groupId {st : Pure.MallocngState} {gPos : Nat}
    (hnd : (st.groups.map Pure.GroupDesc.groupId).Nodup) (hgPos : gPos < st.groups.length)
    (optRIdx : Option Nat) (usage' : List (BitVec 64)) :
    ∀ g' ∈ (Pure.unlinkAndEraseMmapGroupState st gPos optRIdx usage').groups,
      g'.groupId ≠ (st.groups[gPos]'hgPos).groupId := by
  intro g' hg'
  unfold Pure.unlinkAndEraseMmapGroupState at hg'
  rw [List.getElem?_eq_getElem hgPos] at hg'
  cases optRIdx with
  | none => exact eraseAt_not_mem_groupId hnd hgPos g' hg'
  | some rIdx =>
    dsimp only at hg'
    obtain ⟨gx, hgx, rfl⟩ := List.mem_map.mp hg'
    have hgid : ∀ rAddrs rIds,
        (Pure.dequeueGroupMap (st.groups[gPos]'hgPos).groupId rAddrs rIds gx).groupId = gx.groupId := by
      intro rAddrs rIds; unfold Pure.dequeueGroupMap; split
      · rfl
      · cases List.idxOf? gx.groupId _ <;> rfl
    rw [hgid]
    exact eraseAt_not_mem_groupId hnd hgPos gx hgx

theorem PoolStructInvWithInFlight_withDummyUserAlloc_iff {st : Pure.MallocngState}
    {gPos idx req off k : Nat} (hgPos : gPos < st.groups.length) :
    Pure.PoolStructInvWithInFlight (Pure.withDummyUserAlloc st gPos idx req off) k ↔
      Pure.PoolStructInvWithInFlight st k := by
  let g := st.groups[gPos]'hgPos
  let gw : Pure.GroupDesc := { g with slots := g.slots.set idx (.userAlloc st.nextAllocId req off) }
  have hwd : Pure.withDummyUserAlloc st gPos idx req off =
      { st with nextAllocId := st.nextAllocId + 1, groups := st.groups.set gPos gw } := by
    unfold Pure.withDummyUserAlloc; simp [List.getElem?_eq_getElem hgPos, gw, g]
  rw [hwd]
  have hsum_eq : ∀ sc,
      (((st.groups.set gPos gw).filter (fun x => x.sc == sc)).map (fun x => x.lastIdx + 1)).sum =
      ((st.groups.filter (fun x => x.sc == sc)).map (fun x => x.lastIdx + 1)).sum := by
    intro sc
    have hmap : (st.groups.set gPos gw).map (fun x => if x.sc == sc then x.lastIdx + 1 else 0) =
        st.groups.map (fun x => if x.sc == sc then x.lastIdx + 1 else 0) := by
      apply List.ext_getElem (by simp)
      intro i hi1 hi2
      by_cases hij : i = gPos
      · subst hij; simp [gw, g]
      · simp [List.getElem_set_ne (Ne.symm hij)]
    have hs : ∀ (gs : List Pure.GroupDesc),
        ((gs.filter (fun x => x.sc == sc)).map (fun x => x.lastIdx + 1)).sum =
        (gs.map (fun x => if x.sc == sc then x.lastIdx + 1 else 0)).sum := by
      intro gs; induction gs with
      | nil => rfl
      | cons x xs ih => simp only [List.filter_cons, List.map_cons, List.sum_cons]; cases x.sc == sc <;> simp [ih]
    rw [hs, hs, hmap]
  constructor
  · rintro ⟨hu, haf, hnsc, hms, hng⟩
    refine ⟨fun sc hsc => by rw [hu sc hsc, ← hsum_eq sc], ?_, ?_, ?_, ?_⟩
    · intro x hx hfx
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      have hi_s : i < (st.groups.set gPos gw).length := by simp [hi]
      let xw := (st.groups.set gPos gw)[i]'hi_s
      have hxw_fields : xw.groupId = (st.groups[i]'hi).groupId ∧ xw.sc = (st.groups[i]'hi).sc ∧
          xw.lastIdx = (st.groups[i]'hi).lastIdx ∧ xw.mapPages = (st.groups[i]'hi).mapPages ∧
          xw.stride = (st.groups[i]'hi).stride ∧ xw.isAllFree = (st.groups[i]'hi).isAllFree := by
        by_cases hij : i = gPos
        · subst hij; simp [xw, gw, g, Pure.GroupDesc.stride, Pure.GroupDesc.isAllFree]
        · simp [xw, List.getElem_set_ne (Ne.symm hij)]
      obtain ⟨m1, m2, m3, m4, m5, m6⟩ := haf xw (List.getElem_mem hi_s) (hxw_fields.2.2.2.2.2.trans hfx)
      refine ⟨hxw_fields.2.2.2.1 ▸ m1, hxw_fields.2.1 ▸ hxw_fields.2.2.2.2.1 ▸ m2,
        hxw_fields.2.1 ▸ m3, hxw_fields.2.1 ▸ m4, hxw_fields.1 ▸ hxw_fields.2.1 ▸ m5, fun g2 hg2 hf2 hsc2 => ?_⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hg2
      have hj_s : j < (st.groups.set gPos gw).length := by simp [hj]
      let g2w := (st.groups.set gPos gw)[j]'hj_s
      have hg2w_f : g2w.groupId = (st.groups[j]'hj).groupId ∧ g2w.sc = (st.groups[j]'hj).sc ∧
          g2w.isAllFree = (st.groups[j]'hj).isAllFree := by
        by_cases hjk : j = gPos
        · subst hjk; simp [g2w, gw, g, Pure.GroupDesc.isAllFree]
        · simp [g2w, List.getElem_set_ne (Ne.symm hjk)]
      rw [← hg2w_f.1, ← hxw_fields.1]
      exact m6 g2w (List.getElem_mem hj_s) (hg2w_f.2.2.trans hf2) (hg2w_f.2.1.trans (hsc2.trans hxw_fields.2.1.symm))
    · intro x hx hmp0; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      by_cases hij : i = gPos
      · subst hij; exact hnsc gw (List.mem_of_getElem (i := i) (h := by simp [hi]) (by simp)) hmp0
      · exact hnsc _ (List.mem_of_getElem (i := i) (h := by simp [hi]) (by simp [List.getElem_set_ne (Ne.symm hij)])) hmp0
    · dsimp only at hms; rwa [List.length_set] at hms
    · intro x hx px hpx j hpar
      obtain ⟨ix, hix, rfl⟩ := List.mem_iff_getElem.mp hx
      obtain ⟨ip, hip, rfl⟩ := List.mem_iff_getElem.mp hpx
      let xw := (st.groups.set gPos gw)[ix]'(by simp [hix])
      let pw := (st.groups.set gPos gw)[ip]'(by simp [hip])
      have hxf : xw.groupId = (st.groups[ix]'hix).groupId ∧ xw.parentSlot = (st.groups[ix]'hix).parentSlot := by
        by_cases h1 : ix = gPos
        · subst h1; simp [xw, gw, g]
        · simp [xw, List.getElem_set_ne (Ne.symm h1)]
      have hpf : pw.groupId = (st.groups[ip]'hip).groupId ∧ pw.sc = (st.groups[ip]'hip).sc := by
        by_cases h2 : ip = gPos
        · subst h2; simp [pw, gw, g]
        · simp [pw, List.getElem_set_ne (Ne.symm h2)]
      rw [← hpf.1, ← hxf.1, ← hpf.2]
      exact hng xw (List.getElem_mem _) pw (List.getElem_mem _) j (hpf.1 ▸ hxf.2.trans hpar)
  · rintro ⟨hu, haf, hnsc, hms, hng⟩
    refine ⟨fun sc hsc => by rw [hu sc hsc]; dsimp only; rw [hsum_eq sc], ?_, ?_, ?_, ?_⟩
    · intro x hx hfx; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      have hi0 : i < st.groups.length := by simpa using hi
      let x0 := st.groups[i]'hi0
      have hxf : (st.groups.set gPos gw)[i].groupId = x0.groupId ∧ (st.groups.set gPos gw)[i].sc = x0.sc ∧
          (st.groups.set gPos gw)[i].lastIdx = x0.lastIdx ∧ (st.groups.set gPos gw)[i].mapPages = x0.mapPages ∧
          (st.groups.set gPos gw)[i].stride = x0.stride ∧ (st.groups.set gPos gw)[i].isAllFree = x0.isAllFree := by
        by_cases hij : i = gPos
        · subst hij; simp [x0, gw, g, Pure.GroupDesc.stride, Pure.GroupDesc.isAllFree]
        · simp [x0, List.getElem_set_ne (Ne.symm hij)]
      obtain ⟨m1, m2, m3, m4, m5, m6⟩ := haf x0 (List.getElem_mem hi0) (hxf.2.2.2.2.2.symm.trans hfx)
      refine ⟨hxf.2.2.2.1.symm ▸ m1, hxf.2.1.symm ▸ hxf.2.2.2.2.1.symm ▸ m2,
        hxf.2.1.symm ▸ m3, hxf.2.1.symm ▸ m4, hxf.1.symm ▸ hxf.2.1.symm ▸ m5, fun g2 hg2 hf2 hsc2 => ?_⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hg2
      have hj0 : j < st.groups.length := by simpa using hj
      let g20 := st.groups[j]'hj0
      have hg2f : (st.groups.set gPos gw)[j].groupId = g20.groupId ∧ (st.groups.set gPos gw)[j].sc = g20.sc ∧
          (st.groups.set gPos gw)[j].isAllFree = g20.isAllFree := by
        by_cases hjk : j = gPos
        · subst hjk; simp [g20, gw, g, Pure.GroupDesc.isAllFree]
        · simp [g20, List.getElem_set_ne (Ne.symm hjk)]
      rw [hg2f.1, hxf.1]
      exact m6 g20 (List.getElem_mem hj0) (hg2f.2.2.symm.trans hf2) (hg2f.2.1.symm.trans (hsc2.trans hxf.2.1))
    · intro x hx hmp0; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      have hi0 : i < st.groups.length := by simpa using hi
      by_cases hij : i = gPos
      · subst hij; simp only [List.getElem_set_self] at hmp0 ⊢; exact hnsc g (List.getElem_mem hi0) hmp0
      · simp only [List.getElem_set_ne (Ne.symm hij)] at hmp0 ⊢; exact hnsc _ (List.getElem_mem hi0) hmp0
    · dsimp only; rw [List.length_set]; exact hms
    · intro x hx px hpx j hpar
      obtain ⟨ix, hix, rfl⟩ := List.mem_iff_getElem.mp hx
      obtain ⟨ip, hip, rfl⟩ := List.mem_iff_getElem.mp hpx
      have hix0 : ix < st.groups.length := by simpa using hix
      have hip0 : ip < st.groups.length := by simpa using hip
      have hxf : (st.groups.set gPos gw)[ix].groupId = (st.groups[ix]'hix0).groupId ∧
          (st.groups.set gPos gw)[ix].parentSlot = (st.groups[ix]'hix0).parentSlot := by
        by_cases h1 : ix = gPos
        · subst h1; simp [gw, g]
        · simp [List.getElem_set_ne (Ne.symm h1)]
      have hpf : (st.groups.set gPos gw)[ip].groupId = (st.groups[ip]'hip0).groupId ∧
          (st.groups.set gPos gw)[ip].sc = (st.groups[ip]'hip0).sc := by
        by_cases h2 : ip = gPos
        · subst h2; simp [gw, g]
        · simp [List.getElem_set_ne (Ne.symm h2)]
      rw [hpf.1, hxf.1, hpf.2]
      exact hng _ (List.getElem_mem hix0) _ (List.getElem_mem hip0) j (hpf.1.symm ▸ hxf.2.symm.trans hpar)

private theorem activateHeadGroupState_self_of_and_zero {st : Pure.MallocngState} {gPos : Nat}
    (hgPos : gPos < st.groups.length)
    (hact32 : (st.groups[gPos]'hgPos).activeIdx < 32)
    (hav0 : (st.groups[gPos]'hgPos).availMask = 0#32)
    (hz : (Pure.fullSlotMask32 (st.groups[gPos]'hgPos).activeIdx &&&
      (st.groups[gPos]'hgPos).freedMask) = 0#32) :
    Pure.activateHeadGroupState st gPos (st.groups[gPos]'hgPos).activeIdx = st := by
  obtain ⟨g, hg_def⟩ : ∃ g, st.groups[gPos]'hgPos = g := ⟨_, rfl⟩
  rw [hg_def] at hact32 hav0 hz ⊢
  have hfm_eq : g.freedMask &&& (0#32 - (2#32 <<< BitVec.ofNat 32 g.activeIdx)) = g.freedMask := by
    rw [Pure.neg_two_shift_eq_not_fullSlotMask32 hact32]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hzi := congrArg (fun v => BitVec.getLsbD v i) hz
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero] at hzi ⊢
    cases hy : (Pure.fullSlotMask32 g.activeIdx).getLsbD i <;> cases hx : g.freedMask.getLsbD i <;> simp_all
  have hg'_eq : ({ g with
      activeIdx := g.activeIdx
      availMask := Pure.fullSlotMask32 g.activeIdx &&& g.freedMask
      freedMask := g.freedMask &&& (0#32 - (2#32 <<< BitVec.ofNat 32 g.activeIdx)) } : Pure.GroupDesc) = g := by
    rw [hz, hfm_eq, ← hav0]
  unfold Pure.activateHeadGroupState; rw [List.getElem?_eq_getElem hgPos, hg_def]; dsimp only
  rw [hg'_eq, ← hg_def, List.set_getElem_self hgPos]

theorem PoolStructInvWithInFlight_activateNewHead_inv {st : Pure.MallocngState} {k gPos : Nat}
    (hinv : Pure.MallocngStateInv st) (hp : Pure.PoolStructInvWithInFlight st k)
    (hgPos : gPos < st.groups.length) (hav0 : (st.groups[gPos]'hgPos).availMask = 0#32) :
    let st' := Pure.activateHeadGroupState st gPos (st.groups[gPos]'hgPos).activeIdx
    Pure.PoolStructInvWithInFlight st' k ∧
    Pure.slottedUserAllocCount st' = Pure.slottedUserAllocCount st ∧
    Pure.mmap63UserAllocCount st' = Pure.mmap63UserAllocCount st ∧
    (∀ gidLo, Pure.slottedUserAllocCountAfter st' gidLo = Pure.slottedUserAllocCountAfter st gidLo) := by
  have hgw := inv_groups_wf hinv _ (List.getElem_mem hgPos)
  have hlast32 : (st.groups[gPos]'hgPos).lastIdx < 32 := hgw.2.2.2.2.2.1
  have hact_le : (st.groups[gPos]'hgPos).activeIdx ≤ (st.groups[gPos]'hgPos).lastIdx := hgw.2.2.2.2.2.2.1
  by_cases hne : (Pure.fullSlotMask32 (st.groups[gPos]'hgPos).activeIdx &&& (st.groups[gPos]'hgPos).freedMask) = 0#32
  · dsimp only; rw [activateHeadGroupState_self_of_and_zero hgPos (by omega) hav0 hne]
    exact ⟨hp, rfl, rfl, fun _ => rfl⟩
  · have h := Pure.PoolStructInvWithInFlight_activateHeadGroup hinv hp hgPos hav0 hact_le hne
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

theorem PoolStructInvWithInFlight_activateNewHead_vacated {st : Pure.MallocngState} {k pPos pidx hPos : Nat}
    (hvac : Pure.VacatedSlotState st pPos pidx) (hp : Pure.PoolStructInvWithInFlight st k)
    (hhPos : hPos < st.groups.length) (hne_pos : hPos ≠ pPos)
    (hav0 : (st.groups[hPos]'hhPos).availMask = 0#32) :
    let st' := Pure.activateHeadGroupState st hPos (st.groups[hPos]'hhPos).activeIdx
    Pure.PoolStructInvWithInFlight st' k ∧
    Pure.slottedUserAllocCount st' = Pure.slottedUserAllocCount st ∧
    Pure.mmap63UserAllocCount st' = Pure.mmap63UserAllocCount st ∧
    (∀ gidLo, Pure.slottedUserAllocCountAfter st' gidLo = Pure.slottedUserAllocCountAfter st gidLo) := by
  obtain ⟨hpPos, _, _, req, off, _, hinv_w⟩ := hvac
  let stw := Pure.withDummyUserAlloc st pPos pidx req off
  have hhPos_w : hPos < stw.groups.length := by
    unfold stw Pure.withDummyUserAlloc; simp [List.getElem?_eq_getElem hpPos, hhPos]
  have hg_w_eq : stw.groups[hPos]'hhPos_w = st.groups[hPos]'hhPos := by
    unfold stw Pure.withDummyUserAlloc
    simp [List.getElem?_eq_getElem hpPos, List.getElem_set_ne (Ne.symm hne_pos)]
  have hgw := inv_groups_wf hinv_w _ (List.getElem_mem hhPos_w)
  rw [hg_w_eq] at hgw
  have hlast32 : (st.groups[hPos]'hhPos).lastIdx < 32 := hgw.2.2.2.2.2.1
  have hact_le : (st.groups[hPos]'hhPos).activeIdx ≤ (st.groups[hPos]'hhPos).lastIdx := hgw.2.2.2.2.2.2.1
  by_cases hne : (Pure.fullSlotMask32 (st.groups[hPos]'hhPos).activeIdx &&& (st.groups[hPos]'hhPos).freedMask) = 0#32
  · dsimp only; rw [activateHeadGroupState_self_of_and_zero hhPos (by omega) hav0 hne]
    exact ⟨hp, rfl, rfl, fun _ => rfl⟩
  · let st' := Pure.activateHeadGroupState st hPos (st.groups[hPos]'hhPos).activeIdx
    have hp_w : Pure.PoolStructInvWithInFlight stw k :=
      (PoolStructInvWithInFlight_withDummyUserAlloc_iff hpPos).mpr hp
    have hact_w := Pure.PoolStructInvWithInFlight_activateHeadGroup hinv_w hp_w hhPos_w
      (by rw [hg_w_eq]; exact hav0) (by rw [hg_w_eq]; exact hact_le) (by rw [hg_w_eq]; exact hne)
    have hcomm : Pure.activateHeadGroupState stw hPos (st.groups[hPos]'hhPos).activeIdx =
        Pure.withDummyUserAlloc st' pPos pidx req off := by
      unfold stw st' Pure.withDummyUserAlloc Pure.activateHeadGroupState
      rw [List.getElem?_eq_getElem hpPos, List.getElem?_eq_getElem hhPos]; dsimp only
      rw [List.getElem?_set_ne (Ne.symm hne_pos), List.getElem?_set_ne hne_pos,
        List.getElem?_eq_getElem hhPos, List.getElem?_eq_getElem hpPos]; dsimp only
      congr 1
      apply List.ext_getElem (by simp)
      intro i hi1 hi2
      by_cases hi_h : i = hPos
      · subst hi_h; simp [List.getElem_set_ne (Ne.symm hne_pos)]
      · by_cases hi_p : i = pPos
        · subst hi_p; simp [List.getElem_set_ne hne_pos]
        · simp [List.getElem_set_ne (Ne.symm hi_h), List.getElem_set_ne (Ne.symm hi_p)]
    have hp' : Pure.PoolStructInvWithInFlight st' k := by
      have hp'_pos : pPos < st'.groups.length := by
        unfold st' Pure.activateHeadGroupState; simp [List.getElem?_eq_getElem hhPos, hpPos]
      have h1 : Pure.PoolStructInvWithInFlight
          (Pure.activateHeadGroupState stw hPos (st.groups[hPos]'hhPos).activeIdx) k := hact_w.1
      rw [hcomm] at h1
      exact (PoolStructInvWithInFlight_withDummyUserAlloc_iff hp'_pos).mp h1
    have hcnt : ∀ p : Pure.GroupDesc → Bool,
        (∀ x : Pure.GroupDesc, x.sc = (st.groups[hPos]'hhPos).sc → x.groupId = (st.groups[hPos]'hhPos).groupId →
          p x = p (st.groups[hPos]'hhPos)) →
        ((st'.groups.filter p).map Pure.GroupDesc.userAllocCount).sum =
        ((st.groups.filter p).map Pure.GroupDesc.userAllocCount).sum := by
      intro p hp_eq
      unfold st' Pure.activateHeadGroupState; rw [List.getElem?_eq_getElem hhPos]; dsimp only
      have hs : ∀ (gs : List Pure.GroupDesc),
          ((gs.filter p).map Pure.GroupDesc.userAllocCount).sum =
          (gs.map (fun x => if p x then x.userAllocCount else 0)).sum := by
        intro gs; induction gs with
        | nil => rfl
        | cons x xs ih => simp only [List.filter_cons, List.map_cons, List.sum_cons]; cases p x <;> simp [ih]
      rw [hs, hs]
      congr 1
      apply List.ext_getElem (by simp)
      intro i hi1 hi2
      by_cases hij : i = hPos
      · subst hij
        simp only [List.getElem_map, List.getElem_set_self]
        let gh := st.groups[i]'hhPos
        let gh' : Pure.GroupDesc := { gh with
          activeIdx := gh.activeIdx
          availMask := Pure.fullSlotMask32 gh.activeIdx &&& gh.freedMask
          freedMask := gh.freedMask &&& (0#32 - (2#32 <<< BitVec.ofNat 32 gh.activeIdx)) }
        rw [hp_eq gh' rfl rfl]; rfl
      · simp [List.getElem_set_ne (Ne.symm hij)]
    exact ⟨hp', hcnt _ (fun _ hsc _ => by simp [hsc]), hcnt _ (fun _ hsc _ => by simp [hsc]),
      fun gidLo => hcnt _ (fun _ hsc hgid => by simp [hsc, hgid])⟩

theorem vacated_not_allfree_props {st : Pure.MallocngState} {gPos idx : Nat}
    (hvac : Pure.VacatedSlotState st gPos idx)
    (hnall : (1#32 <<< idx) + ((st.groups[gPos]'hvac.1).freedMask ||| (st.groups[gPos]'hvac.1).availMask) ≠
      Pure.fullSlotMask32 (st.groups[gPos]'hvac.1).lastIdx) :
    let g := st.groups[gPos]'hvac.1
    ({ g with freedMask := g.freedMask ||| (1#32 <<< idx) } : Pure.GroupDesc).isAllFree = false ∧
    (g.availMask = 0#32 → (((1#32 <<< idx) ||| g.availMask) == Pure.fullSlotMask32 g.lastIdx) = false) ∧
    g.sc ≠ Pure.MMAP_SC ∧
    g.lastIdx ≠ 0 ∧
    Pure.sizeClassStride g.sc ≤ g.stride ∧
    (∀ k, Pure.PoolStructInvWithInFlight st k →
      ¬(39 ≤ g.sc ∧ g.sc < 48 ∧ 0 < g.mapPages ∧ g.userAllocCount = 0)) := by
  obtain ⟨hgPos, hidx, hdr3, req, off, hsl_i, hinv_w⟩ := hvac
  obtain ⟨_, _, _, _, _, hidx_le_act, hact_le_last, hlast32, hsl_len, hav_i, hfm_i, _⟩ :=
    Pure.VacatedSlotState.groupWf_wit ⟨hgPos, hidx, hdr3, req, off, hsl_i, hinv_w⟩
  dsimp only
  obtain ⟨g, hg_def⟩ : ∃ g, st.groups[gPos]'hgPos = g := ⟨_, rfl⟩
  rw [hg_def] at hnall hidx hidx_le_act hact_le_last hlast32 hsl_len hav_i hfm_i ⊢
  let gw : Pure.GroupDesc := { g with slots := g.slots.set idx (.userAlloc st.nextAllocId req off) }
  let stw : Pure.MallocngState := { st with groups := st.groups.set gPos gw, nextAllocId := st.nextAllocId + 1 }
  have hinv_stw : Pure.MallocngStateInv stw := by
    rwa [← show Pure.withDummyUserAlloc st gPos idx req off = stw by
      simp [Pure.withDummyUserAlloc, hgPos, hg_def, gw, stw]]
  have hgw_mem : gw ∈ stw.groups :=
    List.mem_of_getElem (i := gPos) (h := by simp [stw, hgPos]) (by simp [stw])
  have hgw : Pure.GroupWf stw gw := inv_groups_wf hinv_stw gw hgw_mem
  have hidx32 : idx < 32 := by omega
  have hor_false : (g.freedMask ||| g.availMask).getLsbD idx = false := by
    rw [BitVec.getLsbD_or, hfm_i, hav_i]; rfl
  have hadd_eq : (1#32 <<< idx) + (g.freedMask ||| g.availMask) =
      ((g.freedMask ||| (1#32 <<< idx)) ||| g.availMask) := by
    rw [Pure.add_eq_or_one_shift32 hidx32 hor_false]; ac_rfl
  have his_af : ({ g with freedMask := g.freedMask ||| (1#32 <<< idx) } : Pure.GroupDesc).isAllFree = false := by
    unfold Pure.GroupDesc.isAllFree; dsimp only
    exact beq_eq_false_iff_ne.mpr (hadd_eq ▸ hnall)
  have hav0_af : g.availMask = 0#32 → (((1#32 <<< idx) ||| g.availMask) == Pure.fullSlotMask32 g.lastIdx) = false := by
    intro hav0; apply beq_eq_false_iff_ne.mpr; intro heq; apply hnall
    rw [hav0, BitVec.or_zero] at heq
    rw [hadd_eq, hav0, BitVec.or_zero]
    have hfm0 : g.freedMask = 0#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi; rw [BitVec.getLsbD_zero]
      by_cases hij : i = idx
      · subst hij; exact hfm_i
      · by_cases hle : i ≤ g.lastIdx
        · have hb : (Pure.fullSlotMask32 g.lastIdx).getLsbD i = true := by
            rw [Pure.fullSlotMask32_getLsbD hlast32 i, decide_eq_true_eq]; exact hle
          rw [← heq, Pure.getLsbD_one_shift32 hidx32 i] at hb
          simp [hij] at hb
        · change g.freedMask.toNat.testBit i = false
          exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hgw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            (Nat.pow_le_pow_right (by decide) (by dsimp only [gw] at *; omega)))
    rwa [hfm0, BitVec.zero_or]
  have hlast_ne0 : g.lastIdx ≠ 0 := fun hl0 => by
    have hidx0 : idx = 0 := by omega
    have hav_lt2 : g.availMask.toNat < 2 := by
      have h := hgw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; dsimp only [gw] at h; rwa [hl0] at h
    have hfm_lt2 : g.freedMask.toNat < 2 := by
      have h := hgw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; dsimp only [gw] at h; rwa [hl0] at h
    have hav0 : g.availMask = 0#32 := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat, Nat.zero_mod]
      by_cases h1 : g.availMask.toNat = 0
      · exact h1
      · have he1 : g.availMask.toNat = 1 := by omega
        have ht : g.availMask.getLsbD 0 = true := by change g.availMask.toNat.testBit 0 = true; rw [he1]; rfl
        rw [hidx0, ht] at hav_i; nomatch hav_i
    have hfm0 : g.freedMask = 0#32 := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat, Nat.zero_mod]
      by_cases h1 : g.freedMask.toNat = 0
      · exact h1
      · have he1 : g.freedMask.toNat = 1 := by omega
        have ht : g.freedMask.getLsbD 0 = true := by change g.freedMask.toNat.testBit 0 = true; rw [he1]; rfl
        rw [hidx0, ht] at hfm_i; nomatch hfm_i
    apply hnall; rw [hidx0, hl0, hav0, hfm0]; rfl
  have hmmap_imp : g.sc = Pure.MMAP_SC → g.lastIdx = 0 := fun hm => (hgw.2.2.2.2.2.2.2.2.2.1 hm).1
  have hnot_mmap : g.sc ≠ Pure.MMAP_SC := fun hm => hlast_ne0 (hmmap_imp hm)
  have hsc48 : g.sc < 48 := (hgw.2.2.2.2.2.2.2.2.1).resolve_right hnot_mmap
  have hstride : Pure.sizeClassStride g.sc ≤ g.stride := by
    unfold Pure.GroupDesc.stride; rw [Pure.groupStride_multi_slot hsc48 (Or.inl hlast_ne0)]
    exact Nat.le_refl _
  refine ⟨his_af, hav0_af, hnot_mmap, hlast_ne0, hstride, fun k hp ⟨hsc39, _, hmp_pos, hua0⟩ => ?_⟩
  apply hnall
  rw [Pure.add_eq_or_one_shift32 hidx32 hor_false]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_or, BitVec.getLsbD_or, Pure.getLsbD_one_shift32 hidx32 i, Pure.fullSlotMask32_getLsbD hlast32 i]
  by_cases hle : i ≤ g.lastIdx
  · simp only [decide_eq_true hle]
    by_cases hij : i = idx
    · simp [hij]
    · simp only [hij, decide_false, Bool.false_or]
      have hi_sl : i < gw.slots.length := by simp only [gw, List.length_set]; omega
      have hsl_spec := hgw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 i hi_sl
      have hgw_i : gw.slots[i]'hi_sl = g.slots[i]'(by simpa [gw] using hi_sl) := by
        simp [gw, List.getElem_set_ne (Ne.symm hij)]
      rw [hgw_i] at hsl_spec; dsimp only [gw] at hsl_spec
      cases hsi : g.slots[i]'(by simpa [gw] using hi_sl) with
      | free _ =>
        rw [hsi] at hsl_spec
        by_cases hgt : g.activeIdx < i
        · have hf := hgw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i hgt hle
          dsimp only [gw] at hf; simp [hf]
        · simp only [hgt, decide_false, Bool.or_false, BitVec.getLsbD_or] at hsl_spec
          rw [Bool.or_comm]; exact hsl_spec
      | userAlloc aid r o =>
        have hmem_one : (1 : Nat) ∈ g.slots.map Pure.slotUserAllocCount := by
          have hget := List.getElem_map Pure.slotUserAllocCount (l := g.slots) (i := i) (h := by simpa [gw] using hi_sl)
          rw [hsi] at hget; dsimp only [Pure.slotUserAllocCount] at hget
          exact hget ▸ List.getElem_mem _
        have hle_sum : ∀ {xs : List Nat}, 1 ∈ xs → 1 ≤ xs.sum := by
          intro xs h; induction xs with
          | nil => nomatch h
          | cons y ys ih =>
            rcases List.mem_cons.mp h with rfl | hm
            · simp
            · exact Nat.le_trans (ih hm) (by simp)
        have h1le : 1 ≤ g.userAllocCount := hle_sum hmem_one
        omega
      | nestedGroup cgid preq poff =>
        rw [hsi] at hsl_spec
        obtain ⟨_, _, _, _, cg, hcg_w, _, _, hcg_mp0, hcg_par, _⟩ := hsl_spec
        have hcg_mem : cg ∈ st.groups := by
          obtain ⟨ci, hci, rfl⟩ := List.mem_iff_getElem.mp hcg_w
          have hci_ne : ci ≠ gPos := fun he => by subst he; simp [stw, gw] at hcg_mp0; omega
          dsimp only [stw] at hci ⊢
          rw [List.getElem_set_ne (Ne.symm hci_ne)]
          exact List.getElem_mem (by simpa using hci)
        have h_g_mem : g ∈ st.groups := hg_def ▸ List.getElem_mem hgPos
        have hsc23 := (hp.nested_gid_lt cg hcg_mem g h_g_mem i hcg_par).2
        omega
  · simp only [decide_eq_false hle]
    have hni : i ≠ idx := by omega
    have hav_f : g.availMask.getLsbD i = false := by
      change g.availMask.toNat.testBit i = false
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hgw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (Nat.pow_le_pow_right (by decide) (by dsimp only [gw] at *; omega)))
    have hfm_f : g.freedMask.getLsbD i = false := by
      change g.freedMask.toNat.testBit i = false
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hgw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (Nat.pow_le_pow_right (by decide) (by dsimp only [gw] at *; omega)))
    simp [hni, hav_f, hfm_f]

end VerifiedLibraries.Mallocng
end
