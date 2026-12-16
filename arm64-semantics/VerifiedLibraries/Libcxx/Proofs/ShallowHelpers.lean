/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Logic
public import ProofLib.ABI.V2
public import ProofLib.Arm64.V4.Upper
public import VerifiedLibraries.Libcxx.Proofs.CcTable

import ProofLib.Core.V4.Tactics
import ProofLib.Pure.Bytes
import ProofLib.Sep.Focus
import ProofLib.Sep.Tactics

/-!
# Shared ProofLib V4 `Shallow` Helpers (`VerifiedLibraries.Libcxx`)

Replaces legacy `V4Common.lean` and `V4Steps.lean` with a single `ProofLib.V4.Shallow`
infrastructure module built strictly on `ProofLib.Arm64.V4.Upper` and `ProofLib.Core.V4.Tactics`
(`Role::Proof`, `0 TCB`, zero `Core.V4.WP.Algebra` or `tpidr` dependencies):
1. `Shallow` memory-state builders (`shallowStateOfSep`, `memState{Empty,SingleMut,SingleImmut,2,3,4}`).
2. `NoTpidr[With]` `RegionLiftTerm` and `wpFnTerm` ↔ `AbiCallOk` / `FnSpecAt` entry bridges.
3. Offset-based `Shallow` / `WorldState` load, store, call, indirect-call, tail-call, and loop
   steppers, plus concise `Upper`-backed `.erased` cell/slice/call/terminator helpers.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Libcxx

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L1 ProofLib.V4.Shallow ProofLib.V4.Tactics
open ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges

/-! ## 1. `Shallow` State Builders -/

/-- Trivial `ShallowState` whose user state is an arbitrary `SepProp` framed alongside `MemState`. -/
@[expose] def shallowStateOfSep : ShallowState SepProp SepProp where
  interpState := id

@[simp] theorem shallow_interpWorld_sep (w : WorldState SepProp) :
    Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep w =
      (Shallow.interp (L := arm64V4Arch.logic) w.mem ∗ w.user) := rfl

@[expose] def memStateEmpty : MemState where
  origins := []
  bytes := fun _ => []

@[expose] def memStateSingleMut (p : BitVec 64) (bs : Bytes) : MemState where
  origins := [some ⟨.mut, ⟨p, bs.length⟩⟩]
  bytes := fun i => if i = 0 then bs else []

@[expose] def memStateSingleImmut (dq : Dfrac) (p : BitVec 64) (bs : Bytes) : MemState where
  origins := [some ⟨.immut dq, ⟨p, bs.length⟩⟩]
  bytes := fun i => if i = 0 then bs else []

@[expose] def memState2 (o0 : Origin) (b0 : Bytes) (o1 : Origin) (b1 : Bytes) : MemState where
  origins := [some o0, some o1]
  bytes := fun i => match i with | 0 => b0 | 1 => b1 | _ => []

@[expose] def memState3 (o0 : Origin) (b0 : Bytes) (o1 : Origin) (b1 : Bytes)
    (o2 : Origin) (b2 : Bytes) : MemState where
  origins := [some o0, some o1, some o2]
  bytes := fun i => match i with | 0 => b0 | 1 => b1 | 2 => b2 | _ => []

@[expose] def memState4 (o0 : Origin) (b0 : Bytes) (o1 : Origin) (b1 : Bytes)
    (o2 : Origin) (b2 : Bytes) (o3 : Origin) (b3 : Bytes) : MemState where
  origins := [some o0, some o1, some o2, some o3]
  bytes := fun i => match i with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | _ => []

@[simp] theorem memStateEmpty_interp :
    Shallow.interp (L := arm64V4Arch.logic) memStateEmpty = emp := by
  simp [Shallow.interp, Shallow.interpFrom, memStateEmpty]

@[simp] theorem memStateEmpty_wellSized : memStateEmpty.WellSized := by
  intro i o h; cases h

theorem memStateSingleMut_interp_eq (p : BitVec 64) (bs : Bytes) :
    Shallow.interp (L := arm64V4Arch.logic) (memStateSingleMut p bs) = ptsTo p .full bs := by
  simp [Shallow.interp, Shallow.interpFrom, memStateSingleMut, Kind.dq,
    arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsTo, arm64V4Arch_logic_emp, sepConj_emp]

theorem memStateSingleMut_wellSized (p : BitVec 64) (bs : Bytes) :
    (memStateSingleMut p bs).WellSized := by
  intro i o h
  cases i with
  | zero => cases h; rfl
  | succ _ => cases h

theorem memStateSingleImmut_interp_eq (dq : Dfrac) (p : BitVec 64) (bs : Bytes) :
    Shallow.interp (L := arm64V4Arch.logic) (memStateSingleImmut dq p bs) = ptsTo p dq bs := by
  simp [Shallow.interp, Shallow.interpFrom, memStateSingleImmut, Kind.dq,
    arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsTo, arm64V4Arch_logic_emp, sepConj_emp]

theorem memStateSingleImmut_wellSized (dq : Dfrac) (p : BitVec 64) (bs : Bytes) :
    (memStateSingleImmut dq p bs).WellSized := by
  intro i o h
  cases i with
  | zero => cases h; rfl
  | succ _ => cases h

/-! ## 2. `NoTpidr[With]` `RegionLiftTerm` & `wpFnTerm` ↔ `AbiCallOk` Bridges -/

/-- Lift a `RegionLiftTerm` proof + `Arm64AbiLowerSoundTermNoTpidr` into any `AbiSpec`
    with zero `SepNoTpidr` or `tpidrOwn` obligations. -/
theorem abiCallOk_of_regionLiftTerm_abiSpec_noTpidr {U : Type} {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {fn : V4Fn}
    {stSpec : ShallowState U SepProp} {rv : RegionView}
    {pre : (AllocaId → BitVec 64) → List Val → WorldState U → Prop}
    {exitPost : RegionPost U} {abiSpec : AbiSpec} {v4Spec : V4CallSpec SepProp}
    (hStack : stackNeed ≤ abiSpec.stackNeed)
    (hAbiPre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ v4Spec.pre (readCallConvArgs cc rb))
    (hAbiPost : ∀ rb rb' : MachineRegs,
      v4Spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb') ⊢ abiSpec.post rb rb')
    (hLower : Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx cc stackNeed .sysv fn)
    (hPre : ∀ args ab,
      (v4Spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        ∃ₛ w : WorldState U, ⌜pre ab args w⌝ ∗ Shallow.interpWorld stSpec w)
    (hLift : ∀ (args : List Val) (ab : AllocaId → BitVec 64) (w0 : WorldState U),
      pre ab args w0 →
      RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
        (fun rets => |==> (allocaRes fn.allocas ab ∗ v4Spec.post args rets))
        (fun rets => |==> (allocaRes fn.allocas ab ∗ v4Spec.post args rets))
        (fun out _ => onExit out) stSpec rv (pre ab) exitPost)
    (hEntry : rv.entry = fn.entry := by rfl)
    (hExits : rv.exits = [] := by rfl) :
    AbiCallOk onExit entry ctx abiSpec := by
  have hOk : AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed v4Spec) .sysv :=
    abiCallOk_of_regionLiftTerm_abiNoTpidr hLower hPre hLift hEntry hExits
  exact AbiCallOk.conseq hStack hAbiPre hAbiPost hOk

/-- Zero-alloca specialization of `abiCallOk_of_regionLiftTerm_abiSpec_noTpidr`. -/
theorem abiCallOk_of_regionLiftTerm_abiSpec_noTpidr_noAllocas {U : Type}
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {fn : V4Fn}
    {stSpec : ShallowState U SepProp} {rv : RegionView}
    {pre : List Val → WorldState U → Prop}
    {exitPost : RegionPost U} {abiSpec : AbiSpec} {v4Spec : V4CallSpec SepProp}
    (hStack : stackNeed ≤ abiSpec.stackNeed)
    (hAbiPre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ v4Spec.pre (readCallConvArgs cc rb))
    (hAbiPost : ∀ rb rb' : MachineRegs,
      v4Spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb') ⊢ abiSpec.post rb rb')
    (hLower : Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx cc stackNeed .sysv fn)
    (hPre : ∀ args, v4Spec.pre args ⊢ ∃ₛ w : WorldState U, ⌜pre args w⌝ ∗ Shallow.interpWorld stSpec w)
    (hLift : ∀ (args : List Val) (ab : AllocaId → BitVec 64) (w0 : WorldState U),
      pre args w0 →
      RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
        (v4Spec.post args) (v4Spec.post args)
        (fun out _ => onExit out) stSpec rv pre exitPost)
    (hAllocas : fn.allocas = [] := by rfl)
    (hEntry : rv.entry = fn.entry := by rfl)
    (hExits : rv.exits = [] := by rfl) :
    AbiCallOk onExit entry ctx abiSpec := by
  have hOk : AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed v4Spec) .sysv :=
    abiCallOk_of_regionLiftTerm_abiNoTpidr_noAllocas hLower hPre hLift hAllocas hEntry hExits
  exact AbiCallOk.conseq hStack hAbiPre hAbiPost hOk

/-- Lift a `wpFnTerm` proof + `Arm64AbiLowerSoundTermNoTpidr` directly into any `AbiSpec` with
    zero `SepNoTpidr` or `tpidrOwn` obligations. -/
theorem abiCallOk_of_v4_noTpidr {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {fn : V4Fn}
    {abiSpec : AbiSpec} {v4Spec : V4CallSpec SepProp}
    (hStack : stackNeed ≤ abiSpec.stackNeed)
    (hPre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ v4Spec.pre (readCallConvArgs cc rb))
    (hPost : ∀ rb rb' : MachineRegs,
      v4Spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb') ⊢ abiSpec.post rb rb')
    (hLower : Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx cc stackNeed .sysv fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      (v4Spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ v4Spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ v4Spec.post args rets))
          (fun out _ => onExit out) args) :
    AbiCallOk onExit entry ctx abiSpec :=
  AbiCallOk.conseq hStack hPre hPost (abiCallOk_of_abiLowerSoundTermNoTpidr hLower hWp)

/-- Turn an `AbiCallOk` proof into the `FnSpecAt` obligation expected by `Arm64AtomBridge`. -/
theorem fnSpecAt_of_abiCallOk_v4_sysv {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx]
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {sig : CallSig}
    {abiSpec : AbiSpec} {v4Spec : V4CallSpec SepProp}
    (hSig : callConvToCallSig? cc stackNeed .sysv = some sig)
    (hStack : abiSpec.stackNeed ≤ stackNeed)
    (hPre : ∀ rb : MachineRegs, v4Spec.pre (readCallConvArgs cc rb) ⊢ abiSpec.pre rb)
    (hPost : ∀ rb rb' : MachineRegs,
      abiSpec.post rb rb' ⊢ v4Spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb'))
    (hOk : AbiCallOk onExit entry ctx abiSpec) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig v4Spec) :=
  ProofLib.Arm64.V4.Bridges.fnSpecAt_of_abiCallOk_v4 hSig hStack hPre hPost hOk

/-! ## 3. Offset-Based `Shallow` / `WorldState` Steppers -/

section ShallowSteppers

variable {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
  {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}

theorem wpOps_cons_load_shallow_off_erased {w : MemW} {addrVar : VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp} {st : MemState} {F : SepProp}
    {oid : OriginId} {off : Nat} {o : Origin}
    (hOrigin : st.origins[oid]? = some (some o))
    (hNw : o.ext.NoWrap)
    (hAddr : (envGet env addrVar).as64 = o.ext.base + BitVec.ofNat 64 off)
    (hBnd : off + w.bytes ≤ o.ext.len)
    (hWs : st.WellSized)
    (hCont : (Shallow.interp (L := arm64V4Arch.logic) st ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
        (st.loadVal w ⟨oid, off, w.bytes⟩ :: env) k) :
    (Shallow.interp (L := arm64V4Arch.logic) st ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load w addrVar :: rest) env k :=
  wpOps_cons_load_shallow_erased hAddr ⟨rfl, o, hOrigin, hNw, hBnd, rfl⟩ hWs hCont

theorem wpOps_cons_store_shallow_off_erased {w : MemW} {addrVar valVar : VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp} {st : MemState} {F : SepProp}
    {oid : OriginId} {off : Nat} {ext : Extent}
    (hOrigin : st.origins[oid]? = some (some ⟨.mut, ext⟩))
    (hNw : ext.NoWrap)
    (hAddr : (envGet env addrVar).as64 = ext.base + BitVec.ofNat 64 off)
    (hBnd : off + w.bytes ≤ ext.len)
    (hWs : st.WellSized)
    (hCont : (Shallow.interp (L := arm64V4Arch.logic)
        (st.storeVal w ⟨oid, off, w.bytes⟩ (envGet env valVar)) ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (Shallow.interp (L := arm64V4Arch.logic) st ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k :=
  wpOps_cons_store_shallow_erased hAddr ⟨⟨.mut, ext⟩, hOrigin, rfl, hNw, hBnd⟩
    ⟨rfl, ⟨.mut, ext⟩, hOrigin, hNw, hBnd, rfl⟩ hWs hCont

theorem wpOps_cons_load_world_off_erased {U : Type} {w : MemW} {addrVar : VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp} {stSpec : ShallowState U SepProp} {ws : WorldState U}
    {F : SepProp} {oid : OriginId} {off : Nat} {o : Origin}
    (hOrigin : ws.mem.origins[oid]? = some (some o))
    (hNw : o.ext.NoWrap)
    (hAddr : (envGet env addrVar).as64 = o.ext.base + BitVec.ofNat 64 off)
    (hBnd : off + w.bytes ≤ o.ext.len)
    (hWs : ws.mem.WellSized)
    (hCont : (Shallow.interpWorld (L := arm64V4Arch.logic) stSpec ws ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
        (ws.mem.loadVal w ⟨oid, off, w.bytes⟩ :: env) k) :
    (Shallow.interpWorld (L := arm64V4Arch.logic) stSpec ws ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load w addrVar :: rest) env k :=
  wpOps_cons_load_world_erased hAddr ⟨rfl, o, hOrigin, hNw, hBnd, rfl⟩ hWs hCont

theorem wpOps_cons_store_world_off_erased {U : Type} {w : MemW} {addrVar valVar : VarId}
    {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {stSpec : ShallowState U SepProp} {ws : WorldState U} {F : SepProp}
    {oid : OriginId} {off : Nat} {ext : Extent}
    (hOrigin : ws.mem.origins[oid]? = some (some ⟨.mut, ext⟩))
    (hNw : ext.NoWrap)
    (hAddr : (envGet env addrVar).as64 = ext.base + BitVec.ofNat 64 off)
    (hBnd : off + w.bytes ≤ ext.len)
    (hWs : ws.mem.WellSized)
    (hCont : (Shallow.interpWorld (L := arm64V4Arch.logic) stSpec
        (ws.withMem (ws.mem.storeVal w ⟨oid, off, w.bytes⟩ (envGet env valVar))) ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (Shallow.interpWorld (L := arm64V4Arch.logic) stSpec ws ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k :=
  wpOps_cons_store_world_erased hAddr ⟨⟨.mut, ext⟩, hOrigin, rfl, hNw, hBnd⟩
    ⟨rfl, ⟨.mut, ext⟩, hOrigin, hNw, hBnd, rfl⟩ hWs hCont

/-! ## 4. Concise `Shallow`- & `Upper`-Backed `.erased` Block, Slice, Cell, Call, & Terminator Steppers -/

theorem wpBlockTerm_enter {fn : V4Fn} {post tailPost : List Val → SepProp}
    {blkId : BlockId} {blk : V4Block} {args : List Val} {P : SepProp}
    (hBlk : fn.blocks[blkId]? = some blk)
    (hBody : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit blk.ops args.reverse
      (fun env' => wpTerm arm64V4Arch .erased envCtx blkId
        (wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit)
        post tailPost blk.term env')) :
    P ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit blkId args := by
  refine Entails.trans ?_
    (wpBlockTerm_unfold arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit blkId args)
  unfold wpBlockStep
  rw [hBlk, arm64V4Arch_emitLeak_erased]
  change P ⊢ (emp ∗ _)
  exact Entails.trans (by sep_perm) (sepConj_mono (Entails.refl emp) hBody)

theorem wpOps_load_u8_slice {addrVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {idx : Nat} {b : BitVec 8} {R : SepProp}
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 idx)
    (hBnd : idx + 1 ≤ bs.length) (hSlice : AtomSep.Pure.readSlice bs idx 1 = [b])
    (hCont : (ptsTo base dq bs ∗ R) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w8 b :: env) k) :
    (ptsTo base dq bs ∗ R) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load .w8 addrVar :: rest) env k := by
  refine Entails.trans (sepConj_mono_left R (shallow_ptsTo_noWrap base dq bs)) ?_
  refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun hNw => ?_)
  rw [← memStateSingleImmut_interp_eq dq base bs]
  refine wpOps_cons_load_shallow_off_erased (w := .w8) (st := memStateSingleImmut dq base bs)
    (oid := 0) (off := idx) (o := ⟨.immut dq, ⟨base, bs.length⟩⟩) (F := R)
    rfl hNw hAddr hBnd (memStateSingleImmut_wellSized dq base bs) ?_
  rw [memStateSingleImmut_interp_eq]
  have hVal : (memStateSingleImmut dq base bs).loadVal .w8 ⟨0, idx, 1⟩ = .int .w8 b := by
    change Val.decodeLE .w8 (AtomSep.Pure.readSlice bs idx 1) = .int .w8 b
    rw [hSlice]; rfl
  rw [hVal]
  exact hCont

theorem wpOps_load_u64_slice {addrVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {idx : Nat} {v : BitVec 64} {R : SepProp}
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 idx)
    (hBnd : idx + 8 ≤ bs.length) (hSlice : AtomSep.Pure.readSlice bs idx 8 = Arm64.leBytes64 v)
    (hCont : (ptsTo base dq bs ∗ R) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w64 v :: env) k) :
    (ptsTo base dq bs ∗ R) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load .w64 addrVar :: rest) env k := by
  refine Entails.trans (sepConj_mono_left R (shallow_ptsTo_noWrap base dq bs)) ?_
  refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun hNw => ?_)
  rw [← memStateSingleImmut_interp_eq dq base bs]
  refine wpOps_cons_load_shallow_off_erased (w := .w64) (st := memStateSingleImmut dq base bs)
    (oid := 0) (off := idx) (o := ⟨.immut dq, ⟨base, bs.length⟩⟩) (F := R)
    rfl hNw hAddr hBnd (memStateSingleImmut_wellSized dq base bs) ?_
  rw [memStateSingleImmut_interp_eq]
  have hVal : (memStateSingleImmut dq base bs).loadVal .w64 ⟨0, idx, 8⟩ = .int .w64 v := by
    change Val.decodeLE .w64 (AtomSep.Pure.readSlice bs idx 8) = .int .w64 v
    rw [hSlice]; simp only [Val.decodeLE, AtomSep.Pure.word64OfBytesLE_leBytes64]
  rw [hVal]
  exact hCont

theorem wpOps_load_v128_slice {addrVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {idx : Nat} {v : BitVec 128} {R : SepProp}
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 idx)
    (hBnd : idx + 16 ≤ bs.length) (hSlice : AtomSep.Pure.readSlice bs idx 16 = AsmCore.leBytes128 v)
    (hCont : (ptsTo base dq bs ∗ R) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.v128 v :: env) k) :
    (ptsTo base dq bs ∗ R) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load .w128 addrVar :: rest) env k := by
  refine Entails.trans (sepConj_mono_left R (shallow_ptsTo_noWrap base dq bs)) ?_
  refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun hNw => ?_)
  rw [← memStateSingleImmut_interp_eq dq base bs]
  refine wpOps_cons_load_shallow_off_erased (w := .w128) (st := memStateSingleImmut dq base bs)
    (oid := 0) (off := idx) (o := ⟨.immut dq, ⟨base, bs.length⟩⟩) (F := R)
    rfl hNw hAddr hBnd (memStateSingleImmut_wellSized dq base bs) ?_
  rw [memStateSingleImmut_interp_eq]
  have hVal : (memStateSingleImmut dq base bs).loadVal .w128 ⟨0, idx, 16⟩ = .v128 v := by
    change Val.decodeLE .w128 (AtomSep.Pure.readSlice bs idx 16) = .v128 v
    rw [hSlice]; simp only [Val.decodeLE, AtomSep.Pure.word128OfBytesLE_leBytes128]
  rw [hVal]
  exact hCont

theorem wpOps_load_u64_cell {addrVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {addr : BitVec 64} {dq : Dfrac} {v : BitVec 64} {R : SepProp}
    (hAddr : (envGet env addrVar).as64 = addr)
    (hCont : (ptsToU64 addr dq v ∗ R) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w64 v :: env) k) :
    (ptsToU64 addr dq v ∗ R) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load .w64 addrVar :: rest) env k := by
  refine wpOps_load_u64_slice (idx := 0)
    (by simpa [BitVec.add_zero] using hAddr)
    (by simp [AtomSep.Pure.leBytes64_length])
    (by simp only [AtomSep.Pure.readSlice, List.drop_zero]
        exact List.take_of_length_le (by simp [AtomSep.Pure.leBytes64_length]))
    hCont

theorem wpOps_store_u8_full {addrVar valVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {addr : BitVec 64} {oldBs : List (BitVec 8)} {v : BitVec 8}
    {R : SepProp}
    (hLen : oldBs.length = 1)
    (hAddr : (envGet env addrVar).as64 = addr) (hVal : envGet env valVar = .int .w8 v)
    (hCont : (ptsTo addr .full [v] ∗ R) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (ptsTo addr .full oldBs ∗ R) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store .w8 addrVar valVar :: rest) env k := by
  refine Entails.trans (sepConj_mono_left R (shallow_ptsTo_noWrap addr .full oldBs)) ?_
  refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun hNw => ?_)
  rw [← memStateSingleMut_interp_eq addr oldBs]
  refine wpOps_cons_store_shallow_off_erased (w := .w8) (st := memStateSingleMut addr oldBs)
    (oid := 0) (off := 0) (ext := ⟨addr, oldBs.length⟩) (F := R)
    rfl hNw (by simpa [BitVec.add_zero] using hAddr) (by simp [MemW.bytes, hLen])
    (memStateSingleMut_wellSized addr oldBs) ?_
  have hInterp : Shallow.interp (L := arm64V4Arch.logic)
      ((memStateSingleMut addr oldBs).storeVal .w8 ⟨0, 0, 1⟩ (envGet env valVar)) =
      ptsTo addr .full [v] := by
    rw [hVal]
    simp only [MemState.storeVal, MemState.writeSlice, MemState.writeOrigin, spliceBytes,
      Shallow.interp, Shallow.interpFrom, memStateSingleMut, Kind.dq,
      Val.encodeLE, Val.asInt, ↓reduceIte, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsTo,
      arm64V4Arch_logic_emp, sepConj_emp, List.take_zero, List.nil_append]
    rw [List.drop_eq_nil_of_le (by omega), List.append_nil]
    rfl
  rw [hInterp]
  exact hCont

theorem wpOps_store_u64_full {addrVar valVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {addr : BitVec 64} {oldBs : List (BitVec 8)} {v : BitVec 64}
    {R : SepProp}
    (hLen : oldBs.length = 8)
    (hAddr : (envGet env addrVar).as64 = addr) (hVal : envGet env valVar = .int .w64 v)
    (hCont : (ptsTo addr .full (Arm64.leBytes64 v) ∗ R) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (ptsTo addr .full oldBs ∗ R) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store .w64 addrVar valVar :: rest) env k := by
  refine Entails.trans (sepConj_mono_left R (shallow_ptsTo_noWrap addr .full oldBs)) ?_
  refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun hNw => ?_)
  rw [← memStateSingleMut_interp_eq addr oldBs]
  refine wpOps_cons_store_shallow_off_erased (w := .w64) (st := memStateSingleMut addr oldBs)
    (oid := 0) (off := 0) (ext := ⟨addr, oldBs.length⟩) (F := R)
    rfl hNw (by simpa [BitVec.add_zero] using hAddr) (by simp [MemW.bytes, hLen])
    (memStateSingleMut_wellSized addr oldBs) ?_
  have hInterp : Shallow.interp (L := arm64V4Arch.logic)
      ((memStateSingleMut addr oldBs).storeVal .w64 ⟨0, 0, 8⟩ (envGet env valVar)) =
      ptsTo addr .full (Arm64.leBytes64 v) := by
    rw [hVal]
    simp only [MemState.storeVal, MemState.writeSlice, MemState.writeOrigin, spliceBytes,
      Shallow.interp, Shallow.interpFrom, memStateSingleMut, Kind.dq,
      Val.encodeLE, Val.as64, ↓reduceIte, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsTo,
      arm64V4Arch_logic_emp, sepConj_emp, List.take_zero, List.nil_append]
    rw [List.drop_eq_nil_of_le (by omega), List.append_nil]
    rfl
  rw [hInterp]
  exact hCont

theorem wpOps_store_v128_full {addrVar valVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {addr : BitVec 64} {oldBs : List (BitVec 8)} {v : BitVec 128}
    {R : SepProp}
    (hLen : oldBs.length = 16)
    (hAddr : (envGet env addrVar).as64 = addr) (hVal : envGet env valVar = .v128 v)
    (hCont : (ptsTo addr .full (AsmCore.leBytes128 v) ∗ R) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (ptsTo addr .full oldBs ∗ R) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store .w128 addrVar valVar :: rest) env k := by
  refine Entails.trans (sepConj_mono_left R (shallow_ptsTo_noWrap addr .full oldBs)) ?_
  refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun hNw => ?_)
  rw [← memStateSingleMut_interp_eq addr oldBs]
  refine wpOps_cons_store_shallow_off_erased (w := .w128) (st := memStateSingleMut addr oldBs)
    (oid := 0) (off := 0) (ext := ⟨addr, oldBs.length⟩) (F := R)
    rfl hNw (by simpa [BitVec.add_zero] using hAddr) (by simp [MemW.bytes, hLen])
    (memStateSingleMut_wellSized addr oldBs) ?_
  have hInterp : Shallow.interp (L := arm64V4Arch.logic)
      ((memStateSingleMut addr oldBs).storeVal .w128 ⟨0, 0, 16⟩ (envGet env valVar)) =
      ptsTo addr .full (AsmCore.leBytes128 v) := by
    rw [hVal]
    simp only [MemState.storeVal, MemState.writeSlice, MemState.writeOrigin, spliceBytes,
      Shallow.interp, Shallow.interpFrom, memStateSingleMut, Kind.dq,
      Val.encodeLE, Val.as128, ↓reduceIte, arm64V4Arch_logic_sepConj, arm64V4Arch_logic_ptsTo,
      arm64V4Arch_logic_emp, sepConj_emp, List.take_zero, List.nil_append]
    rw [List.drop_eq_nil_of_le (by omega), List.append_nil]
    rfl
  rw [hInterp]
  exact hCont

theorem wpOps_store_u64_cell {addrVar valVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {addr oldV newV : BitVec 64} {R : SepProp}
    (hAddr : (envGet env addrVar).as64 = addr) (hVal : envGet env valVar = .int .w64 newV)
    (hCont : (ptsToU64 addr .full newV ∗ R) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (ptsToU64 addr .full oldV ∗ R) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store .w64 addrVar valVar :: rest) env k :=
  wpOps_store_u64_full (AtomSep.Pure.leBytes64_length oldV) hAddr hVal hCont

theorem wpOps_store_u8_uninit {addrVar valVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {addr : BitVec 64} {v : BitVec 8} {R : SepProp}
    (hAddr : (envGet env addrVar).as64 = addr) (hVal : envGet env valVar = .int .w8 v)
    (hCont : (ptsTo addr .full [v] ∗ R) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (ptsToUninit addr 1 ∗ R) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store .w8 addrVar valVar :: rest) env k := by
  simp only [wpOps, wpOp, hAddr, hVal, arm64V4Arch_emitLeak_erased, arm64V4Arch_logic_sepConj,
    arm64V4Arch_logic_ptsTo, arm64V4Arch_logic_sepImp,
    arm64V4Arch_logic_bupd, emp_sepConj, Val.encodeLE, MemW.bytes]
  refine Entails.trans ?_ (bupd_intro _)
  exact sepConj_mono (sepOr_intro_left _ _) (sepImp_intro (Entails.trans (by sep_perm) hCont))

theorem wpOps_store_u64_uninit {addrVar valVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {addr : BitVec 64} {v : BitVec 64} {R : SepProp}
    (hAddr : (envGet env addrVar).as64 = addr) (hVal : envGet env valVar = .int .w64 v)
    (hCont : (ptsTo addr .full (Arm64.leBytes64 v) ∗ R) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (ptsToUninit addr 8 ∗ R) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store .w64 addrVar valVar :: rest) env k := by
  simp only [wpOps, wpOp, hAddr, hVal, arm64V4Arch_emitLeak_erased, arm64V4Arch_logic_sepConj,
    arm64V4Arch_logic_ptsTo, arm64V4Arch_logic_sepImp,
    arm64V4Arch_logic_bupd, emp_sepConj, Val.encodeLE, Val.as64, MemW.bytes]
  refine Entails.trans ?_ (bupd_intro _)
  exact sepConj_mono (sepOr_intro_left _ _) (sepImp_intro (Entails.trans (by sep_perm) hCont))

theorem wpOps_store_v128_uninit {addrVar valVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {addr : BitVec 64} {v : BitVec 128} {R : SepProp}
    (hAddr : (envGet env addrVar).as64 = addr) (hVal : envGet env valVar = .v128 v)
    (hCont : (ptsTo addr .full (AsmCore.leBytes128 v) ∗ R) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (ptsToUninit addr 16 ∗ R) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store .w128 addrVar valVar :: rest) env k := by
  simp only [wpOps, wpOp, hAddr, hVal, arm64V4Arch_emitLeak_erased, arm64V4Arch_logic_sepConj,
    arm64V4Arch_logic_ptsTo, arm64V4Arch_logic_sepImp,
    arm64V4Arch_logic_bupd, emp_sepConj, Val.encodeLE, MemW.bytes]
  refine Entails.trans ?_ (bupd_intro _)
  exact sepConj_mono (sepOr_intro_left _ _) (sepImp_intro (Entails.trans (by sep_perm) hCont))

theorem wpOps_call_void {sym : SymId} {cc : CallConvId} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp} {P F postBody : SepProp} {spec : V4CallSpec SepProp}
    (hCall : arm64V4Arch.hasCall envCtx sym cc spec)
    (hPre : P ⊢ spec.pre (envGetList env argVars) ∗ F)
    (hPost : spec.post (envGetList env argVars) [] ⊢ postBody)
    (hPostNonNil : ∀ r rs, spec.post (envGetList env argVars) (r :: rs) ⊢ ⌜False⌝)
    (hCont : (postBody ∗ F) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.call sym cc argVars :: rest) env k := by
  refine wpOps_call_erased_rule arm64V4Arch envCtx cfg ab onExit hCall hPre fun rets => ?_
  cases rets with
  | nil =>
      simp only [List.reverse_nil, List.nil_append]
      exact Entails.trans (sepConj_mono_left F hPost) hCont
  | cons r rs =>
      exact Entails.trans (sepConj_mono_left F (hPostNonNil r rs)) (pure_sepConj_elim_left False.elim)

theorem wpOps_call_ret64 {sym : SymId} {cc : CallConvId} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp} {P F : SepProp} {spec : V4CallSpec SepProp}
    {postBody : BitVec 64 → SepProp}
    (hCall : arm64V4Arch.hasCall envCtx sym cc spec)
    (hPre : P ⊢ spec.pre (envGetList env argVars) ∗ F)
    (hPost : ∀ rv : BitVec 64,
      spec.post (envGetList env argVars) [.int .w64 rv] ⊢ postBody rv)
    (hPostOther : ∀ rets : List Val, (∀ rv : BitVec 64, rets ≠ [.int .w64 rv]) →
      spec.post (envGetList env argVars) rets ⊢ ⌜False⌝)
    (hCont : ∀ rv : BitVec 64, (postBody rv ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w64 rv :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.call sym cc argVars :: rest) env k := by
  refine wpOps_call_erased_rule arm64V4Arch envCtx cfg ab onExit hCall hPre fun rets => ?_
  cases rets with
  | cons v restR =>
      cases restR with
      | nil =>
          cases v with
          | int w rv =>
              cases w with
              | w64 =>
                  simp only [List.reverse_singleton, List.singleton_append]
                  exact Entails.trans (sepConj_mono_left F (hPost rv)) (hCont rv)
              | _ =>
                  exact Entails.trans (sepConj_mono_left F (hPostOther _ (by intro _ h; cases h)))
                    (pure_sepConj_elim_left False.elim)
          | _ =>
              exact Entails.trans (sepConj_mono_left F (hPostOther _ (by intro _ h; cases h)))
                (pure_sepConj_elim_left False.elim)
      | cons _ _ =>
          exact Entails.trans (sepConj_mono_left F (hPostOther _ (by intro _ h; cases h)))
            (pure_sepConj_elim_left False.elim)
  | nil =>
      exact Entails.trans (sepConj_mono_left F (hPostOther _ (by intro _ h; cases h)))
        (pure_sepConj_elim_left False.elim)

theorem wpOps_br {blkId : BlockId} {jump : BlockId → List Val → SepProp}
    {post tailPost : List Val → SepProp} {tgt : BlockId} {tArgs : List VarId}
    {env : List Val} {P : SepProp}
    (hCont : P ⊢ jump tgt (envGetList env tArgs)) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit [] env
      (fun env' => wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost (.br tgt tArgs) env') :=
  hCont

theorem wpOps_ret {blkId : BlockId} {jump : BlockId → List Val → SepProp}
    {post tailPost : List Val → SepProp} {rArgs : List VarId}
    {env : List Val} {P : SepProp}
    (hCont : P ⊢ post (envGetList env rArgs)) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit [] env
      (fun env' => wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost (.ret rArgs) env') :=
  hCont

theorem wpOps_condBr_split {blkId : BlockId} {jump : BlockId → List Val → SepProp}
    {post tailPost : List Val → SepProp} {c : VarId} {b : Bool}
    {tBlk : BlockId} {tArgs : List VarId} {eBlk : BlockId} {eArgs : List VarId}
    {env : List Val} {P : SepProp}
    (hc : envGet env c = .bool b)
    (hTrue : b = true → P ⊢ jump tBlk (envGetList env tArgs))
    (hFalse : b = false → P ⊢ jump eBlk (envGetList env eArgs)) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit [] env
      (fun env' => wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost
        (.condBr c tBlk tArgs eBlk eArgs) env') := by
  simp only [wpOps, wpTerm, hc, Val.asBool, arm64V4Arch_emitLeak_erased, arm64V4Arch_logic_sepConj,
    emp_sepConj]
  cases b with
  | true => exact hTrue rfl
  | false => exact hFalse rfl

theorem wpOps_tailCall {blkId : BlockId} {jump : BlockId → List Val → SepProp}
    {post tailPost : List Val → SepProp} {sym : SymId} {cc : CallConvId} {argVars : List VarId}
    {env : List Val} {spec : V4CallSpec SepProp} {P F : SepProp}
    (hCall : arm64V4Arch.hasCall envCtx sym cc spec)
    (hPre : P ⊢ spec.pre (envGetList env argVars) ∗ F)
    (hPost : ∀ rets : List Val, (spec.post (envGetList env argVars) rets ∗ F) ⊢ tailPost rets) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit [] env
      (fun env' => wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost
        (.tailCall sym cc argVars) env') := by
  change P ⊢ wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost
    (.tailCall sym cc argVars) env
  dsimp only [wpTerm, arm64V4Arch_emitLeak_erased, arm64V4Arch_logic_sepExistsT,
    arm64V4Arch_logic_sepConj, arm64V4Arch_logic_pure, arm64V4Arch_logic_sepForallT,
    arm64V4Arch_logic_sepImp]
  refine Entails.trans ?_ (sepExists_intro _ spec)
  refine pure_sepConj_intro_left hCall ?_
  refine Entails.trans hPre ?_
  refine sepConj_mono_right _ ?_
  refine sepForall_intro fun rets => sepImp_intro ?_
  exact Entails.trans (by sep_perm) (hPost rets)

theorem wpOps_callInd_void {target : VarId} {cc : CallConvId} {argVars : List VarId}
    {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {P F postBody : SepProp} {spec : V4CallSpec SepProp}
    (hCall : arm64V4Arch.hasCallInd envCtx ((envGet env target).as64) cc spec)
    (hPre : P ⊢ spec.pre (envGetList env argVars) ∗ F)
    (hPost : spec.post (envGetList env argVars) [] ⊢ postBody)
    (hPostNonNil : ∀ r rs, spec.post (envGetList env argVars) (r :: rs) ⊢ ⌜False⌝)
    (hCont : (postBody ∗ F) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.callInd target cc argVars :: rest) env k := by
  refine wpOps_callInd_rule arm64V4Arch .erased envCtx cfg ab onExit hCall (F := F)
    (by
      change P ⊢ (arm64V4Arch.emitLeak .erased (.indTarget _) ∗ (spec.pre (envGetList env argVars) ∗ F))
      rw [arm64V4Arch_emitLeak_erased]
      exact Entails.trans hPre (by sep_perm)) fun rets => ?_
  cases rets with
  | nil =>
      simp only [List.reverse_nil, List.nil_append]
      exact Entails.trans (sepConj_mono_left F hPost) hCont
  | cons r rs =>
      exact Entails.trans (sepConj_mono_left F (hPostNonNil r rs)) (pure_sepConj_elim_left False.elim)

theorem wpOps_tailCallInd {blkId : BlockId} {jump : BlockId → List Val → SepProp}
    {post tailPost : List Val → SepProp} {target : VarId} {cc : CallConvId}
    {argVars : List VarId} {env : List Val} {spec : V4CallSpec SepProp} {P F : SepProp}
    (hCall : arm64V4Arch.hasCallInd envCtx ((envGet env target).as64) cc spec)
    (hPre : P ⊢ spec.pre (envGetList env argVars) ∗ F)
    (hPost : ∀ rets : List Val, (spec.post (envGetList env argVars) rets ∗ F) ⊢ tailPost rets) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit [] env
      (fun env' => wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost
        (.tailCallInd target cc argVars) env') := by
  change P ⊢ wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost
    (.tailCallInd target cc argVars) env
  dsimp only [wpTerm, arm64V4Arch_emitLeak_erased, arm64V4Arch_logic_sepExistsT,
    arm64V4Arch_logic_sepConj, arm64V4Arch_logic_pure, arm64V4Arch_logic_sepForallT,
    arm64V4Arch_logic_sepImp, arm64V4Arch_logic_emp]
  refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ spec))
  refine Entails.trans ?_ (by sep_perm :
    (⌜arm64V4Arch.hasCallInd envCtx ((envGet env target).as64) cc spec⌝ ∗
      (spec.pre (envGetList env argVars) ∗
        ∀ₛ rets : List Val, spec.post (envGetList env argVars) rets -∗ tailPost rets)) ⊢
    emp ∗ (⌜arm64V4Arch.hasCallInd envCtx ((envGet env target).as64) cc spec⌝ ∗
      (spec.pre (envGetList env argVars) ∗
        ∀ₛ rets : List Val, spec.post (envGetList env argVars) rets -∗ tailPost rets)))
  refine pure_sepConj_intro_left hCall ?_
  refine Entails.trans hPre ?_
  refine sepConj_mono_right _ ?_
  refine sepForall_intro fun rets => sepImp_intro ?_
  exact Entails.trans (by sep_perm) (hPost rets)

end ShallowSteppers

end VerifiedLibraries.Libcxx

end
