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
public import VerifiedLibraries.CxxAbi.Proofs.CcTable

import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics

/-!
# Shared ProofLib V4 `Shallow` Helpers for `VerifiedLibraries.CxxAbi`

Private helper module (imported privately by `VerifiedLibraries/CxxAbi/Proofs/*.lean` so V4
internals never leak into downstream `.olean` cones):
1. `Shallow` memory-state builders (`shallowStateOfSep`, `memState{Empty,SingleMut,SingleImmut,2}`)
   and `RegionLiftTerm` / `wpFnTerm` ↔ `AbiCallOk` / `FnSpecAt` entry bridges (`NoTpidr[With]`,
   zero `SepNoTpidr` or `tpidrOwn` obligations).
2. Offset-based `Shallow` / `WorldState` load, store, call, tail-call, and return steppers built
   directly on `ProofLib.Arm64.V4.Upper` and `ProofLib.Core.V4.Tactics`.
3. Dead-call veneer masking (`maskDeadSymVeneer`) and relocation-veneer discharge helpers for
   unreachable `bl abort` sites.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.CxxAbi.V4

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

/-- Convert a callee `AbiCallOk` proof into the `FnSpecAt` obligation expected by
    `Arm64AtomBridge` (`NoTpidr[With]`). -/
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

/-! ## 3. `Shallow` / `WorldState` Load, Store, Call, Tail-Call, & Return Steppers -/

theorem wpOps_cons_load_shallow_off_erased {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {w : MemW} {addrVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {st : MemState} {F : SepProp}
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

theorem wpOps_cons_store_shallow_off_erased {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {w : MemW} {addrVar valVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {st : MemState} {F : SepProp}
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

theorem wpOps_cons_load_world_off_erased {U : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {w : MemW} {addrVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {stSpec : ShallowState U SepProp} {ws : WorldState U} {F : SepProp}
    {oid : OriginId} {off : Nat} {o : Origin}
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

theorem wpOps_cons_store_world_off_erased {U : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {w : MemW} {addrVar valVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {stSpec : ShallowState U SepProp} {ws : WorldState U} {F : SepProp}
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

theorem wpTerm_tailCall_step {envCtx : Arm64EnvCtx} {blkId : BlockId}
    {jump : BlockId → List Val → SepProp} {post tailPost : List Val → SepProp}
    {sym : SymId} {ccId : CallConvId} {argVars : List VarId} {env : List Val}
    {spec : V4CallSpec SepProp} {P F : SepProp}
    (hHas : envCtx.calls sym ccId spec)
    (hPre : P ⊢ spec.pre (envGetList env argVars))
    (hCont : ∀ retVals : List Val, (spec.post (envGetList env argVars) retVals ∗ F) ⊢ tailPost retVals) :
    (P ∗ F) ⊢
      wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost (.tailCall sym ccId argVars) env := by
  simp only [wpTerm, arm64V4Arch_logic_sepExistsT, arm64V4Arch_logic_sepConj,
    arm64V4Arch_logic_pure, arm64V4Arch_logic_sepForallT, arm64V4Arch_logic_sepImp]
  refine Entails.trans ?_ (sepExists_intro _ spec)
  refine pure_sepConj_intro_left hHas ?_
  refine sepConj_mono hPre (sepForall_intro fun retVals => sepImp_intro ?_)
  exact Entails.trans (by sep_perm) (hCont retVals)

theorem wpTerm_ret_bupd {envCtx : Arm64EnvCtx} {blkId : BlockId}
    {jump : BlockId → List Val → SepProp} {post tailPost : List Val → SepProp}
    {retVars : List VarId} {env : List Val} {P : SepProp}
    (hPost : P ⊢ post (envGetList env retVars)) :
    P ⊢ wpTerm arm64V4Arch .erased envCtx blkId jump (fun rets => |==> post rets) tailPost (.ret retVars) env := by
  simp only [wpTerm]
  exact Entails.trans hPost (bupd_intro _)

/-! ## 4. Dead-Veneer Masking & Veneer Discharge Helpers -/

/-- Absorb a dead `.call26` veneer at `(atomId, deadOff)` for `deadSym` into `symAddr` on a local
    `LinkPlacement` so `CodeAtomLoaded` is preserved, `AtomVeneersLoaded` holds from only the live
    relocation's `veneerAt = none` hypothesis, and all other symbols/addresses are unchanged. -/
@[expose] def maskDeadSymVeneer (pl : LinkPlacement) (atomId : AtomId) (deadOff : Nat)
    (deadSym : String) : LinkPlacement :=
  { pl with
    symAddr := fun name =>
      if name == deadSym then (pl.veneerAt atomId deadOff).getD (pl.symAddr deadSym)
      else pl.symAddr name
    veneerAt := fun id off =>
      if id == atomId && off == deadOff then none
      else pl.veneerAt id off }

private theorem singleReloc_maskDeadSymVeneer (atom : CodeAtom) (pl : LinkPlacement)
    (liveOff deadOff : Nat) (liveSym deadSym : String)
    (hNeOff : liveOff ≠ deadOff) (hNeSym : liveSym ≠ deadSym)
    (hRelocs : atom.relocs =
      [ { offset := liveOff, kind := .call26, target := .sym liveSym false, addend := 0 }
      , { offset := deadOff, kind := .call26, target := .sym deadSym false, addend := 0 } ])
    (pc : BitVec 64) (off : Nat) (w0 wElf0 : BitVec 32) :
    (match relocSiteAt atom.relocs off with
     | none => wElf0 == w0
     | some r => singleRelocRealizesWord atom.id (maskDeadSymVeneer pl atom.id deadOff deadSym) pc off w0 wElf0 r) =
    (match relocSiteAt atom.relocs off with
     | none => wElf0 == w0
     | some r => singleRelocRealizesWord atom.id pl pc off w0 wElf0 r) := by
  unfold relocSiteAt
  rw [hRelocs]
  by_cases hLive : liveOff == off
  · have hEq : liveOff = off := beq_iff_eq.mp hLive
    subst hEq
    have hDeadNe : (deadOff == liveOff) = false := beq_false_of_ne hNeOff.symm
    have hOffNe : (liveOff == deadOff) = false := beq_false_of_ne hNeOff
    have hSymNe : (liveSym == deadSym) = false := beq_false_of_ne hNeSym
    simp only [List.find?, beq_self_eq_true, singleRelocRealizesWord,
      maskDeadSymVeneer, LinkPlacement.resolveTarget, LinkPlacement.targetBase,
      LinkPlacement.isUndefWeakTarget, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero,
      hOffNe, hSymNe, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  · by_cases hDead : deadOff == off
    · have hEq : deadOff = off := beq_iff_eq.mp hDead
      subst hEq
      have hLiveF : (liveOff == deadOff) = false := beq_false_of_ne hNeOff
      simp only [List.find?, hLiveF, beq_self_eq_true, singleRelocRealizesWord,
        maskDeadSymVeneer, LinkPlacement.resolveTarget, LinkPlacement.targetBase,
        LinkPlacement.isUndefWeakTarget, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero,
        Bool.and_self, ↓reduceIte, Option.getD_none]
    · have hLiveF : (liveOff == off) = false := by cases h : (liveOff == off) <;> simp_all
      have hDeadF : (deadOff == off) = false := by cases h : (deadOff == off) <;> simp_all
      simp only [List.find?, hLiveF, hDeadF]

private theorem codeAtomRealizesWords_maskDeadSymVeneer (atom : CodeAtom) (pl : LinkPlacement)
    (liveOff deadOff : Nat) (liveSym deadSym : String)
    (hNeOff : liveOff ≠ deadOff) (hNeSym : liveSym ≠ deadSym)
    (hRelocs : atom.relocs =
      [ { offset := liveOff, kind := .call26, target := .sym liveSym false, addend := 0 }
      , { offset := deadOff, kind := .call26, target := .sym deadSym false, addend := 0 } ]) :
    ∀ (base : BitVec 64) (n off : Nat) (aRest sRest : List (BitVec 8)),
      codeAtomRealizesWords atom (maskDeadSymVeneer pl atom.id deadOff deadSym) base n off aRest sRest =
      codeAtomRealizesWords atom pl base n off aRest sRest := by
  intro base n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro off aRest sRest
    match n with
    | 0 => rfl
    | 1 =>
      simp only [codeAtomRealizesWords]
      exact singleReloc_maskDeadSymVeneer atom pl liveOff deadOff liveSym deadSym hNeOff hNeSym hRelocs _ _ _ _
    | k' + 2 =>
      have hNoAdrp : relaxableAdrpAddAt atom off = none := by
        unfold relaxableAdrpAddAt relocSiteAt
        rw [hRelocs]; simp only [List.find?]
        cases liveOff == off <;> cases deadOff == off <;> simp
      have hNoGot : relaxableGotPairAt atom off = none := by
        unfold relaxableGotPairAt relocSiteAt
        rw [hRelocs]; simp only [List.find?]
        cases liveOff == off <;> cases deadOff == off <;> simp
      have hNoTls : relaxableTlsIePairAt atom off = none := by
        unfold relaxableTlsIePairAt relocSiteAt
        rw [hRelocs]; simp only [List.find?]
        cases liveOff == off <;> cases deadOff == off <;> simp
      simp only [codeAtomRealizesWords, hNoAdrp, hNoGot, hNoTls]
      congr 1
      · exact singleReloc_maskDeadSymVeneer atom pl liveOff deadOff liveSym deadSym hNeOff hNeSym hRelocs _ _ _ _
      · exact ih (k' + 1) (by omega) (off + 4) (aRest.drop 4) (sRest.drop 4)

theorem codeAtomLoaded_maskDeadSymVeneer {ctx : SepProp}
    (atom : CodeAtom) (pl : LinkPlacement)
    (liveOff deadOff : Nat) (liveSym deadSym : String)
    (hNeOff : liveOff ≠ deadOff) (hNeSym : liveSym ≠ deadSym)
    (hRelocs : atom.relocs =
      [ { offset := liveOff, kind := .call26, target := .sym liveSym false, addend := 0 }
      , { offset := deadOff, kind := .call26, target := .sym deadSym false, addend := 0 } ])
    (hCode : ctx ⊢ CodeAtomLoaded atom pl) :
    ctx ⊢ CodeAtomLoaded atom (maskDeadSymVeneer pl atom.id deadOff deadSym) := by
  refine Entails.trans hCode (sepExists_elim fun slice => ?_)
  refine Entails.trans ?_ (sepExists_intro _ slice)
  have hEq : codeAtomRealizesSlice atom (maskDeadSymVeneer pl atom.id deadOff deadSym) slice =
      codeAtomRealizesSlice atom pl slice := by
    unfold codeAtomRealizesSlice
    dsimp only [maskDeadSymVeneer]
    congr 1
    exact codeAtomRealizesWords_maskDeadSymVeneer atom pl liveOff deadOff liveSym deadSym
      hNeOff hNeSym hRelocs (pl.atomAddr atom.id) (atom.bytes.length / 4) 0 atom.bytes slice
  rw [hEq]
  exact Entails.refl _

theorem atomVeneersLoaded_maskDeadSymVeneer {ctx : SepProp}
    (atom : CodeAtom) (pl : LinkPlacement)
    (liveOff deadOff : Nat) (liveSym deadSym : String)
    (hVenLive : pl.veneerAt atom.id liveOff = none)
    (hRelocs : atom.relocs =
      [ { offset := liveOff, kind := .call26, target := .sym liveSym false, addend := 0 }
      , { offset := deadOff, kind := .call26, target := .sym deadSym false, addend := 0 } ]) :
    ctx ⊢ AtomVeneersLoaded atom (maskDeadSymVeneer pl atom.id deadOff deadSym) := by
  have hEmp : emp ⊢ AtomVeneersLoaded atom (maskDeadSymVeneer pl atom.id deadOff deadSym) :=
    atomVeneersLoaded_of_relocs fun r hr _ => by
      rw [hRelocs] at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · simp [maskDeadSymVeneer, hVenLive]
      · simp [maskDeadSymVeneer]
  exact Entails.trans (by sep_perm : ctx ⊢ emp ∗ ctx)
    (Entails.trans (sepConj_mono_left ctx hEmp) (sepConj_elim_left _ _))

theorem atomVeneersLoaded_of_noRelocs {ctx : SepProp}
    (atom : CodeAtom) (pl : LinkPlacement) (hRel : atom.relocs = [] := by decide) :
    ctx ⊢ AtomVeneersLoaded atom pl := by
  have hEmp : emp ⊢ AtomVeneersLoaded atom pl :=
    atomVeneersLoaded_of_relocs fun r hr _ => by rw [hRel] at hr; cases hr
  exact Entails.trans (by sep_perm : ctx ⊢ emp ∗ ctx)
    (Entails.trans (sepConj_mono_left ctx hEmp) (sepConj_elim_left _ _))

theorem atomVeneersLoaded_of_single_none {ctx : SepProp}
    (atom : CodeAtom) (pl : LinkPlacement) (off : Nat)
    (hVen : pl.veneerAt atom.id off = none)
    (hAll : atom.relocs.all (fun r => decide ((r.kind = .call26 ∨ r.kind = .jump26) → r.offset = off)) = true := by decide) :
    ctx ⊢ AtomVeneersLoaded atom pl := by
  have hEmp : emp ⊢ AtomVeneersLoaded atom pl :=
    atomVeneersLoaded_of_relocs fun r hr hk => by
      have hmem := (List.all_eq_true.mp hAll) r hr
      simp only [decide_eq_true_eq] at hmem
      rw [hmem hk]; exact hVen
  exact Entails.trans (by sep_perm : ctx ⊢ emp ∗ ctx)
    (Entails.trans (sepConj_mono_left ctx hEmp) (sepConj_elim_left _ _))

end VerifiedLibraries.CxxAbi.V4

end
