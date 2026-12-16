/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.CcTable
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import ProofLib.ABI.V2
public import ProofLib.Arm64.V4.Upper
public import ProofLib.Arm64.V4.Arm64ErasedSteps
public import ProofLib.Core.V4.Tactics

import ProofLib.Core.V4.WP.Algebra
import ProofLib.Effects.Hoare
import ProofLib.Sep.Tactics
import ProofLib.Sep.Focus
import ProofLib.Pure.Bytes

/-!
# Shared `ProofLib.V4.Shallow` Helpers (`VerifiedLibraries.Mallocng.Proofs.ShallowHelpers`)

Reusable `ProofLib.V4.Shallow` glue bridging `ProofLib.Arm64.V4.Arm64ShallowBridges`,
`ProofLib.Arm64.V4.Arm64ErasedSteps`, and `ProofLib.Core.V4.Tactics` to
`VerifiedLibraries/Mallocng/Proofs/` (`Role::Proof`, `0 TCB`):
1. `ShallowState` (`shallowStateOfSep`) and N-origin `MemState` builders (`memStateOfEntries`,
   `memStateEmpty`, `memStateSingle{Mut,Immut}`, `memState2`, `memState3`, `memState4`).
2. `ErrnoOwn` / `effErased` helpers (`errnoOwn_dup_tpidr`, `reaches_intro_effErased`) and
   `AbiCallOk` ↔ `RegionLiftTerm` / `wpFnTerm` entry & callee bridges for `NoTpidr`,
   `NoTpidrWith`, `TpidrWith` (`v4_mode = "synth"`), `exclFuel` (LL/SC), and `effErased`
   (`SYS_BRK`).
3. Offset-based `Shallow` load/store steppers (`wpOps_cons_{load,store}_{shallow,world}_off_erased`)
   and typed `WorldState` / erased cell steppers (`load_u*`, `load_uninit_u*`, `store_u*`,
   `store_uninit_u*`, `loadAtm_w32`, `storeExcl_w32`).
4. Stateful call (0/1/2-ret `cc2_2`), tail-call, `RegionLiftTerm` loop, `SYS_BRK` syscall,
   `UMULH` `Op.isaRaw 10`, and dead-veneer placement-transport helpers.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Mallocng.ShallowHelpers

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2 AtomSep.Effects
open ProofLib.V4 ProofLib.V4.L1 ProofLib.V4.Shallow ProofLib.V4.Tactics
open ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Arm64.V4.ErasedSteps
open VerifiedLibraries.MuslRust VerifiedLibraries.Mallocng.CcTable

public section

/-! ## 1. `ShallowState` & N-Origin `MemState` Builders -/

/-- Lift an arbitrary `SepProp` (e.g. `MallocngHeapCorePAt`, `mmapOpenHeapSepAt`, `ErrnoOwn`,
    `brkOwn`, ghost tokens) directly into `WorldState.user`. -/
@[expose] def shallowStateOfSep : ShallowState SepProp SepProp where
  interpState P := P

@[simp] theorem shallow_interpWorld_sep (w : WorldState SepProp) :
    Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep w =
      (Shallow.interp (L := arm64V4Arch.logic) w.mem ∗ w.user) := rfl

/-- Build a `MemState` from an explicit list of optional `(Origin × Bytes)` entries. -/
@[expose] def memStateOfEntries (entries : List (Option (Origin × Bytes))) : MemState where
  origins := entries.map (Option.map Prod.fst)
  bytes i := match entries[i]? with
    | some (some (_, bs)) => bs
    | _ => []

@[expose] def memStateEmpty : MemState := memStateOfEntries []

@[expose] def memStateSingleMut (p : BitVec 64) (bs : Bytes) : MemState :=
  memStateOfEntries [some (⟨.mut, ⟨p, bs.length⟩⟩, bs)]

@[expose] def memStateSingleImmut (dq : Dfrac) (p : BitVec 64) (bs : Bytes) : MemState :=
  memStateOfEntries [some (⟨.immut dq, ⟨p, bs.length⟩⟩, bs)]

@[expose] def memState2 (o0 : Origin) (b0 : Bytes) (o1 : Origin) (b1 : Bytes) : MemState :=
  memStateOfEntries [some (o0, b0), some (o1, b1)]

@[expose] def memState3 (o0 : Origin) (b0 : Bytes) (o1 : Origin) (b1 : Bytes)
    (o2 : Origin) (b2 : Bytes) : MemState :=
  memStateOfEntries [some (o0, b0), some (o1, b1), some (o2, b2)]

@[expose] def memState4 (o0 : Origin) (b0 : Bytes) (o1 : Origin) (b1 : Bytes)
    (o2 : Origin) (b2 : Bytes) (o3 : Origin) (b3 : Bytes) : MemState :=
  memStateOfEntries [some (o0, b0), some (o1, b1), some (o2, b2), some (o3, b3)]

@[simp] theorem memStateEmpty_interp :
    Shallow.interp (L := arm64V4Arch.logic) memStateEmpty = emp := rfl

@[simp] theorem memStateEmpty_wellSized : memStateEmpty.WellSized := by
  intro i o h; simp [memStateEmpty, memStateOfEntries] at h

theorem memStateSingleMut_interp (p : BitVec 64) (bs : Bytes) :
    Shallow.interp (L := arm64V4Arch.logic) (memStateSingleMut p bs) =
      (ptsTo p .full bs ∗ emp) := rfl

theorem memStateSingleMut_interp_eq (p : BitVec 64) (bs : Bytes) :
    Shallow.interp (L := arm64V4Arch.logic) (memStateSingleMut p bs) = ptsTo p .full bs := by
  rw [memStateSingleMut_interp, sepConj_emp]

theorem memStateSingleMut_wellSized (p : BitVec 64) (bs : Bytes) :
    (memStateSingleMut p bs).WellSized := by
  intro i o h
  match i with
  | 0 => simp [memStateSingleMut, memStateOfEntries] at h; subst h; rfl
  | _ + 1 => simp [memStateSingleMut, memStateOfEntries] at h

theorem memStateSingleImmut_interp_eq (dq : Dfrac) (p : BitVec 64) (bs : Bytes) :
    Shallow.interp (L := arm64V4Arch.logic) (memStateSingleImmut dq p bs) = ptsTo p dq bs := by
  change (ptsTo p dq bs ∗ emp) = ptsTo p dq bs
  exact sepConj_emp _

theorem memStateSingleImmut_wellSized (dq : Dfrac) (p : BitVec 64) (bs : Bytes) :
    (memStateSingleImmut dq p bs).WellSized := by
  intro i o h
  match i with
  | 0 => simp [memStateSingleImmut, memStateOfEntries] at h; subst h; rfl
  | _ + 1 => simp [memStateSingleImmut, memStateOfEntries] at h

theorem memStateOfEntries_wellSized (entries : List (Option (Origin × Bytes)))
    (h : ∀ (i : Nat) (o : Origin) (bs : Bytes),
      entries[i]? = some (some (o, bs)) → bs.length = o.ext.len) :
    (memStateOfEntries entries).WellSized := by
  intro i o ho
  simp only [memStateOfEntries, List.getElem?_map] at ho ⊢
  cases hEntry : entries[i]? with
  | none => simp [hEntry] at ho
  | some opt =>
    cases opt with
    | none => simp [hEntry] at ho
    | some p =>
      simp [hEntry] at ho
      subst ho
      exact h i p.1 p.2 hEntry

/-! ## 2. `ErrnoOwn`, `effErased`, & `AbiCallOk` ↔ `RegionLiftTerm` / `wpFnTerm` Bridges -/

/-- Duplicate the persistent `tpidrOwn .discarded tp` token inside `ErrnoOwn` while keeping
    `ErrnoOwn` intact. -/
theorem errnoOwn_dup_tpidr :
    ErrnoOwn ⊢ ∃ₛ (tp : BitVec 64), tpidrOwn .discarded tp ∗ ErrnoOwn := by
  unfold ErrnoOwn
  apply sepExists_elim; intro tp
  apply sepExists_elim; intro errnoVal
  refine Entails.trans ?_ (sepExists_intro _ tp)
  have hDup : tpidrOwn .discarded tp ⊢ tpidrOwn .discarded tp ∗ tpidrOwn .discarded tp :=
    Entails.of_eq (pers_dup (tpidrOwn .discarded tp))
  refine Entails.trans (sepConj_mono_left _ hDup) ?_
  refine Entails.trans
    (Q := tpidrOwn .discarded tp ∗ (tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full errnoVal))
    (by sep_perm) ?_
  refine sepConj_mono_right _ (Entails.trans ?_ (sepExists_intro _ tp))
  refine Entails.trans ?_ (sepExists_intro _ errnoVal)
  exact Entails.refl _

/-- Introduce persistent `effErased` into any `Reaches` goal at zero precondition cost. -/
theorem reaches_intro_effErased {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (effErased ∗ P) post) :
    Reaches onExit pc P post := by
  rw [Reaches.iff_execAt] at h ⊢
  refine Entails.trans (Q := effErased -∗ ExecAt onExit pc) ?_ effErased_elim_execAt
  exact sepImp_intro (Entails.trans (by sep_perm) h)

/-- Lift a `RegionLiftTerm` proof directly into an arbitrary `AbiSpec` via
    `Arm64AbiLowerSoundTermNoTpidr` (zero `SepNoTpidr` or `tpidrOwn` obligations). -/
theorem abiCallOk_of_regionLiftTerm_abiSpec_noTpidr {U : Type}
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {fn : V4Fn} {stSpec : ShallowState U SepProp} {rv : RegionView}
    {pre : (AllocaId → BitVec 64) → List Val → WorldState U → Prop}
    {exitPost : RegionPost U} {abiSpec : AbiSpec} {v4Spec : V4CallSpec SepProp}
    (hStack : stackNeed ≤ abiSpec.stackNeed)
    (hAbiPre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ v4Spec.pre (readCallConvArgs cc rb))
    (hAbiPost : ∀ rb rb' : MachineRegs,
      v4Spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb') ⊢ abiSpec.post rb rb')
    (hLower : Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx cc stackNeed flavor fn)
    (hPre : ∀ args ab,
      (v4Spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        ∃ₛ w : WorldState U, ⌜pre ab args w⌝ ∗ Shallow.interpWorld (L := arm64V4Arch.logic) stSpec w)
    (hLift : ∀ (args : List Val) (ab : AllocaId → BitVec 64) (w0 : WorldState U),
      pre ab args w0 →
      RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
        (fun rets => |==> (allocaRes fn.allocas ab ∗ v4Spec.post args rets))
        (fun rets => |==> (allocaRes fn.allocas ab ∗ v4Spec.post args rets))
        (fun out _ => onExit out)
        stSpec rv (fun entryArgs w => entryArgs = args ∧ w = w0) exitPost)
    (hEntry : rv.entry = fn.entry)
    (hExitEmpty : ∀ b bArgs w, b ∈ rv.exits → ¬ exitPost b bArgs w) :
    AbiCallOk onExit entry ctx abiSpec flavor := by
  have hOk : AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed v4Spec) flavor :=
    abiCallOk_of_abiLowerSoundTermNoTpidr hLower fun args ab => by
      refine Entails.trans (hPre args ab) (sepExists_elim fun w0 => pure_sepConj_elim_left fun hPre0 => ?_)
      have hL := hLift args ab w0 hPre0
      change Shallow.interpWorld (L := arm64V4Arch.logic) stSpec w0 ⊢
        wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ v4Spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ v4Spec.post args rets))
          (fun out _ => onExit out) fn.entry args
      rw [← hEntry]
      have hGoal := hL args w0 emp ⟨rfl, rfl⟩
        (fun b bArgs w hMem hPost => False.elim (hExitEmpty b bArgs w hMem hPost))
      exact Entails.trans (Entails.of_eq (sepConj_emp _).symm) hGoal
  exact AbiCallOk.conseq hStack hAbiPre hAbiPost hOk

/-- `fn.allocas = []` specialization of `abiCallOk_of_regionLiftTerm_abiSpec_noTpidr`. -/
theorem abiCallOk_of_regionLiftTerm_abiSpec_noTpidr_noAllocas {U : Type}
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {fn : V4Fn} {stSpec : ShallowState U SepProp} {rv : RegionView}
    {pre : List Val → WorldState U → Prop}
    {exitPost : RegionPost U} {abiSpec : AbiSpec} {v4Spec : V4CallSpec SepProp}
    (hAllocas : fn.allocas = [])
    (hStack : stackNeed ≤ abiSpec.stackNeed)
    (hAbiPre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ v4Spec.pre (readCallConvArgs cc rb))
    (hAbiPost : ∀ rb rb' : MachineRegs,
      v4Spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb') ⊢ abiSpec.post rb rb')
    (hLower : Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx cc stackNeed flavor fn)
    (hPre : ∀ args,
      v4Spec.pre args ⊢
        ∃ₛ w : WorldState U, ⌜pre args w⌝ ∗ Shallow.interpWorld (L := arm64V4Arch.logic) stSpec w)
    (hLift : ∀ (args : List Val) (ab : AllocaId → BitVec 64) (w0 : WorldState U),
      pre args w0 →
      RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
        (v4Spec.post args) (v4Spec.post args)
        (fun out _ => onExit out)
        stSpec rv (fun entryArgs w => entryArgs = args ∧ w = w0) exitPost)
    (hEntry : rv.entry = fn.entry)
    (hExitEmpty : ∀ b bArgs w, b ∈ rv.exits → ¬ exitPost b bArgs w) :
    AbiCallOk onExit entry ctx abiSpec flavor := by
  have hOk : AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed v4Spec) flavor :=
    abiCallOk_of_abiLowerSoundTermNoTpidr hLower fun args ab => by
      have hAllocaEmp : allocaRes fn.allocas ab = emp := by rw [hAllocas]; rfl
      rw [hAllocaEmp, sepConj_emp]
      refine Entails.trans (hPre args) (sepExists_elim fun w0 => pure_sepConj_elim_left fun hPre0 => ?_)
      have hL := hLift args ab w0 hPre0
      change Shallow.interpWorld (L := arm64V4Arch.logic) stSpec w0 ⊢
        wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
          (fun rets => |==> (emp ∗ v4Spec.post args rets))
          (fun rets => |==> (emp ∗ v4Spec.post args rets))
          (fun out _ => onExit out) fn.entry args
      rw [← hEntry]
      have hGoal := hL args w0 emp ⟨rfl, rfl⟩
        (fun b bArgs w hMem hPost => False.elim (hExitEmpty b bArgs w hMem hPost))
      refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) (Entails.trans hGoal ?_)
      exact wpBlockTerm_mono arm64V4Arch .erased _ _ _ _
        (fun _ => Entails.trans (Entails.of_eq (emp_sepConj _).symm) (bupd_intro _))
        (fun _ => Entails.trans (Entails.of_eq (emp_sepConj _).symm) (bupd_intro _))
        (fun _ _ h => h) _ _
  exact AbiCallOk.conseq hStack hAbiPre hAbiPost hOk

/-- Lift a `RegionLiftTerm` proof directly into an arbitrary `AbiSpec` via
    `Arm64AbiLowerSoundTermNoTpidrWith` (exposing `abPred ab`). -/
theorem abiCallOk_of_regionLiftTerm_abiSpec_noTpidrWith {U : Type}
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop}
    {fn : V4Fn} {stSpec : ShallowState U SepProp} {rv : RegionView}
    {pre : (AllocaId → BitVec 64) → List Val → WorldState U → Prop}
    {exitPost : RegionPost U} {abiSpec : AbiSpec} {v4Spec : V4CallSpec SepProp}
    (hStack : stackNeed ≤ abiSpec.stackNeed)
    (hAbiPre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ v4Spec.pre (readCallConvArgs cc rb))
    (hAbiPost : ∀ rb rb' : MachineRegs,
      v4Spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb') ⊢ abiSpec.post rb rb')
    (hLower : Arm64AbiLowerSoundTermNoTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fn)
    (hPre : ∀ args ab, abPred ab →
      (v4Spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        ∃ₛ w : WorldState U, ⌜pre ab args w⌝ ∗ Shallow.interpWorld (L := arm64V4Arch.logic) stSpec w)
    (hLift : ∀ (args : List Val) (ab : AllocaId → BitVec 64) (w0 : WorldState U),
      abPred ab → pre ab args w0 →
      RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
        (fun rets => |==> (allocaRes fn.allocas ab ∗ v4Spec.post args rets))
        (fun rets => |==> (allocaRes fn.allocas ab ∗ v4Spec.post args rets))
        (fun out _ => onExit out)
        stSpec rv (fun entryArgs w => entryArgs = args ∧ w = w0) exitPost)
    (hEntry : rv.entry = fn.entry)
    (hExitEmpty : ∀ b bArgs w, b ∈ rv.exits → ¬ exitPost b bArgs w) :
    AbiCallOk onExit entry ctx abiSpec flavor := by
  have hOk : AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed v4Spec) flavor :=
    abiCallOk_of_abiLowerSoundTermNoTpidrWith hLower fun args ab hAb => by
      refine Entails.trans (hPre args ab hAb) (sepExists_elim fun w0 => pure_sepConj_elim_left fun hPre0 => ?_)
      have hL := hLift args ab w0 hAb hPre0
      change Shallow.interpWorld (L := arm64V4Arch.logic) stSpec w0 ⊢
        wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ v4Spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ v4Spec.post args rets))
          (fun out _ => onExit out) fn.entry args
      rw [← hEntry]
      have hGoal := hL args w0 emp ⟨rfl, rfl⟩
        (fun b bArgs w hMem hPost => False.elim (hExitEmpty b bArgs w hMem hPost))
      exact Entails.trans (Entails.of_eq (sepConj_emp _).symm) hGoal
  exact AbiCallOk.conseq hStack hAbiPre hAbiPost hOk

/-- `fn.allocas = []` specialization of `abiCallOk_of_regionLiftTerm_abiSpec_noTpidrWith`. -/
theorem abiCallOk_of_regionLiftTerm_abiSpec_noTpidrWith_noAllocas {U : Type}
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop}
    {fn : V4Fn} {stSpec : ShallowState U SepProp} {rv : RegionView}
    {pre : List Val → WorldState U → Prop}
    {exitPost : RegionPost U} {abiSpec : AbiSpec} {v4Spec : V4CallSpec SepProp}
    (hAllocas : fn.allocas = [])
    (hStack : stackNeed ≤ abiSpec.stackNeed)
    (hAbiPre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ v4Spec.pre (readCallConvArgs cc rb))
    (hAbiPost : ∀ rb rb' : MachineRegs,
      v4Spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb') ⊢ abiSpec.post rb rb')
    (hLower : Arm64AbiLowerSoundTermNoTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fn)
    (hPre : ∀ args,
      v4Spec.pre args ⊢
        ∃ₛ w : WorldState U, ⌜pre args w⌝ ∗ Shallow.interpWorld (L := arm64V4Arch.logic) stSpec w)
    (hLift : ∀ (args : List Val) (ab : AllocaId → BitVec 64) (w0 : WorldState U),
      abPred ab → pre args w0 →
      RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
        (v4Spec.post args) (v4Spec.post args)
        (fun out _ => onExit out)
        stSpec rv (fun entryArgs w => entryArgs = args ∧ w = w0) exitPost)
    (hEntry : rv.entry = fn.entry)
    (hExitEmpty : ∀ b bArgs w, b ∈ rv.exits → ¬ exitPost b bArgs w) :
    AbiCallOk onExit entry ctx abiSpec flavor := by
  have hOk : AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed v4Spec) flavor :=
    abiCallOk_of_abiLowerSoundTermNoTpidrWith hLower fun args ab hAb => by
      have hAllocaEmp : allocaRes fn.allocas ab = emp := by rw [hAllocas]; rfl
      rw [hAllocaEmp, sepConj_emp]
      refine Entails.trans (hPre args) (sepExists_elim fun w0 => pure_sepConj_elim_left fun hPre0 => ?_)
      have hL := hLift args ab w0 hAb hPre0
      change Shallow.interpWorld (L := arm64V4Arch.logic) stSpec w0 ⊢
        wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
          (fun rets => |==> (emp ∗ v4Spec.post args rets))
          (fun rets => |==> (emp ∗ v4Spec.post args rets))
          (fun out _ => onExit out) fn.entry args
      rw [← hEntry]
      have hGoal := hL args w0 emp ⟨rfl, rfl⟩
        (fun b bArgs w hMem hPost => False.elim (hExitEmpty b bArgs w hMem hPost))
      refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) (Entails.trans hGoal ?_)
      exact wpBlockTerm_mono arm64V4Arch .erased _ _ _ _
        (fun _ => Entails.trans (Entails.of_eq (emp_sepConj _).symm) (bupd_intro _))
        (fun _ => Entails.trans (Entails.of_eq (emp_sepConj _).symm) (bupd_intro _))
        (fun _ _ h => h) _ _
  exact AbiCallOk.conseq hStack hAbiPre hAbiPost hOk

/-- Direct `wpFnTerm` → `AbiCallOk` via `Arm64AbiLowerSoundTermNoTpidr` (zero `tpidrOwn`/`SepNoTpidr`). -/
theorem abiCallOk_of_v4_noTpidr {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor} {fn : V4Fn}
    {abiSpec : AbiSpec} {v4Spec : V4CallSpec SepProp}
    (hStack : stackNeed ≤ abiSpec.stackNeed)
    (hPre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ v4Spec.pre (readCallConvArgs cc rb))
    (hPost : ∀ rb rb' : MachineRegs,
      v4Spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb') ⊢ abiSpec.post rb rb')
    (hLower : Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx cc stackNeed flavor fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      (v4Spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ v4Spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ v4Spec.post args rets))
          (fun out _ => onExit out) args) :
    AbiCallOk onExit entry ctx abiSpec flavor :=
  AbiCallOk.conseq hStack hPre hPost (abiCallOk_of_abiLowerSoundTermNoTpidr hLower hWp)

/-- Direct `wpFnTerm` → `AbiCallOk` via `Arm64AbiLowerSoundTermNoTpidr` when `fn.allocas = []`. -/
theorem abiCallOk_of_v4_noTpidr_noAllocas {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor} {fn : V4Fn}
    {abiSpec : AbiSpec} {v4Spec : V4CallSpec SepProp}
    (hAllocas : fn.allocas = [])
    (hStack : stackNeed ≤ abiSpec.stackNeed)
    (hPre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ v4Spec.pre (readCallConvArgs cc rb))
    (hPost : ∀ rb rb' : MachineRegs,
      v4Spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb') ⊢ abiSpec.post rb rb')
    (hLower : Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx cc stackNeed flavor fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      v4Spec.pre args ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
          (v4Spec.post args) (v4Spec.post args) (fun out _ => onExit out) args) :
    AbiCallOk onExit entry ctx abiSpec flavor := by
  have hOk := abiCallOk_of_abiLowerSoundTermNoTpidr hLower fun args ab => by
    have hAllocaEmp : allocaRes fn.allocas ab = emp := by rw [hAllocas]; rfl
    rw [hAllocaEmp, sepConj_emp]
    refine Entails.trans (hWp args ab) ?_
    exact wpFnTerm_mono arm64V4Arch .erased _ _ _ _
      (fun _ => Entails.trans (Entails.of_eq (emp_sepConj _).symm) (bupd_intro _))
      (fun _ => Entails.trans (Entails.of_eq (emp_sepConj _).symm) (bupd_intro _))
      (fun _ _ h => h) _
  exact AbiCallOk.conseq hStack hPre hPost hOk

/-- Direct `wpFnTerm` → `AbiCallOk` via `Arm64AbiLowerSoundTermNoTpidrWith` (exposes `abPred ab`,
    zero `tpidrOwn`/`SepNoTpidr` obligations, direct `MachineRegs` pre/post form). -/
theorem abiCallOk_of_v4_noTpidrWith_rb {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    {abiSpec : AbiSpec} {post : MachineRegs → List Val → SepProp}
    (hStack : stackNeed ≤ abiSpec.stackNeed)
    (hPost : ∀ rb rb' : MachineRegs, CalleeSavedPreservedFor flavor rb rb' →
      post rb (readCallConvRets cc rb') ⊢ abiSpec.post rb rb')
    (hLower : Arm64AbiLowerSoundTermNoTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fn)
    (hWp : ∀ (rb : MachineRegs) (ab : AllocaId → BitVec 64), abPred ab →
      (abiSpec.pre rb ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ post rb rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ post rb rets))
          (fun out _ => onExit out) (readCallConvArgs cc rb)) :
    AbiCallOk onExit entry ctx abiSpec flavor := by
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  obtain ⟨ab, hAb, hReach⟩ := hLower 0#64 rb cap (post rb) (post rb) hsp (Nat.le_trans hStack hcap)
  refine Reaches.conseq ?_ (fun pc' => ?_) hReach
  · exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepImp_intro (hWp rb ab hAb))))
  · refine sepConj_mono_right _ (sepExists_elim fun rb' => ?_)
    refine Entails.trans ?_ (sepExists_intro _ rb')
    refine pure_sepConj_elim_left fun hCs => pure_sepConj_intro_left hCs ?_
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepOr_elim (hPost rb rb' hCs) (hPost rb rb' hCs)))

/-- `Arm64AbiLowerSoundTermNoTpidrWith` + `Reaches.intro_exclFuel` for LL/SC (`LDAXR`/`STLXR`) loops,
    with zero `tpidrOwn`/`SepNoTpidr` obligations. -/
theorem abiCallOk_of_v4_noTpidrWith_exclFuel {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    {abiSpec : AbiSpec} {post : MachineRegs → List Val → SepProp}
    (hStack : stackNeed ≤ abiSpec.stackNeed)
    (hPost : ∀ rb rb' : MachineRegs, CalleeSavedPreservedFor flavor rb rb' →
      post rb (readCallConvRets cc rb') ⊢ abiSpec.post rb rb')
    (hLower : Arm64AbiLowerSoundTermNoTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fn)
    (hWp : ∀ (fuel : Nat) (rb : MachineRegs) (ab : AllocaId → BitVec 64), abPred ab →
      (exclFuel fuel ∗ abiSpec.pre rb ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ post rb rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ post rb rets))
          (fun out _ => onExit out) (readCallConvArgs cc rb)) :
    AbiCallOk onExit entry ctx abiSpec flavor := by
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  refine Reaches.intro_exclFuel fun fuel => ?_
  obtain ⟨ab, hAb, hReach⟩ := hLower 0#64 rb cap (post rb) (post rb) hsp (Nat.le_trans hStack hcap)
  refine Reaches.conseq ?_ (fun pc' => ?_) hReach
  · refine Entails.trans
      (Q := ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ (exclFuel fuel ∗ abiSpec.pre rb))
      (by sep_perm) ?_
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepImp_intro (Entails.trans (by sep_perm) (hWp fuel rb ab hAb)))))
  · refine sepConj_mono_right _ (sepExists_elim fun rb' => ?_)
    refine Entails.trans ?_ (sepExists_intro _ rb')
    refine pure_sepConj_elim_left fun hCs => pure_sepConj_intro_left hCs ?_
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepOr_elim (hPost rb rb' hCs) (hPost rb rb' hCs)))

/-- Lift `wpFnTerm` + `Arm64AbiLowerSoundTermTpidrWith` into an `AbiSpec` whose precondition
    duplicates `tpidrOwn .discarded tp` (via `errnoOwn_dup_tpidr`), exposing `effErased` for
    non-exiting `SVC #0` syscalls (`SYS_BRK` in `__malloc_alloc_meta`). -/
theorem abiCallOk_of_v4_tpidrWith_eff {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    {abiSpec : AbiSpec} {post : MachineRegs → List Val → SepProp}
    (hStack : stackNeed ≤ abiSpec.stackNeed)
    (hPreSplit : ∀ rb : MachineRegs,
      abiSpec.pre rb ⊢ ∃ₛ (tp : BitVec 64), tpidrOwn .discarded tp ∗ abiSpec.pre rb)
    (hPost : ∀ rb rb' : MachineRegs, CalleeSavedPreservedFor flavor rb rb' →
      post rb (readCallConvRets cc rb') ⊢ abiSpec.post rb rb')
    (hLower : Arm64AbiLowerSoundTermTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fn)
    (hWp : ∀ (tp : BitVec 64) (rb : MachineRegs) (ab : AllocaId → BitVec 64), abPred ab →
      (effErased ∗ abiSpec.pre rb ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ post rb rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ post rb rets))
          (fun out _ => onExit out) (readCallConvArgs cc rb)) :
    AbiCallOk onExit entry ctx abiSpec flavor := by
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  refine reaches_intro_effErased ?_
  refine Reaches.mono_pre
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hPreSplit rb))))) ?_
  refine Reaches.mono_pre
    (P' := ∃ₛ tp : BitVec 64,
      ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ tpidrOwn .discarded tp ∗ (effErased ∗ abiSpec.pre rb))
    (by
      refine Entails.trans
        (Q := (∃ₛ tp : BitVec 64, tpidrOwn .discarded tp ∗ abiSpec.pre rb) ∗
          (effErased ∗ ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap)) (by sep_perm) ?_
      exact sepImp_elim (sepExists_elim fun tp => sepImp_intro (Entails.trans (by sep_perm) (sepExists_intro _ tp))))
    (Reaches.exists_left fun tp => ?_)
  obtain ⟨ab, hAb, hReach⟩ := hLower tp rb cap (post rb) (post rb) hsp (Nat.le_trans hStack hcap)
  refine Reaches.conseq ?_ (fun pc' => ?_) hReach
  · refine Entails.trans
      (Q := (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ (effErased ∗ abiSpec.pre rb)) ∗ tpidrOwn .discarded tp)
      (by sep_perm) ?_
    exact sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepImp_intro (Entails.trans (by sep_perm) (hWp tp rb ab hAb))))))
  · refine Entails.trans (sepConj_elim_left _ _) (sepConj_mono_right _ (sepExists_elim fun rb' => ?_))
    refine Entails.trans ?_ (sepExists_intro _ rb')
    refine pure_sepConj_elim_left fun hCs => pure_sepConj_intro_left hCs ?_
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepOr_elim (hPost rb rb' hCs) (hPost rb rb' hCs)))

/-- Syscall-free `Arm64AbiLowerSoundTermTpidrWith` adapter (for `v4_mode = "synth"` atoms). -/
theorem abiCallOk_of_v4_tpidrWith {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    {abiSpec : AbiSpec} {post : MachineRegs → List Val → SepProp}
    (hStack : stackNeed ≤ abiSpec.stackNeed)
    (hPreSplit : ∀ rb : MachineRegs,
      abiSpec.pre rb ⊢ ∃ₛ (tp : BitVec 64), tpidrOwn .discarded tp ∗ abiSpec.pre rb)
    (hPost : ∀ rb rb' : MachineRegs, CalleeSavedPreservedFor flavor rb rb' →
      post rb (readCallConvRets cc rb') ⊢ abiSpec.post rb rb')
    (hLower : Arm64AbiLowerSoundTermTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fn)
    (hWp : ∀ (tp : BitVec 64) (rb : MachineRegs) (ab : AllocaId → BitVec 64), abPred ab →
      (abiSpec.pre rb ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ post rb rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ post rb rets))
          (fun out _ => onExit out) (readCallConvArgs cc rb)) :
    AbiCallOk onExit entry ctx abiSpec flavor :=
  abiCallOk_of_v4_tpidrWith_eff hStack hPreSplit hPost hLower fun tp rb ab hAb =>
    Entails.trans (sepConj_elim_right effErased _) (hWp tp rb ab hAb)

/-- `Arm64AbiLowerSoundTermTpidrWith` + `Reaches.intro_exclFuel` adapter. -/
theorem abiCallOk_of_v4_tpidrWith_exclFuel {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    {abiSpec : AbiSpec} {post : MachineRegs → List Val → SepProp}
    (hStack : stackNeed ≤ abiSpec.stackNeed)
    (hPreSplit : ∀ rb : MachineRegs,
      abiSpec.pre rb ⊢ ∃ₛ (tp : BitVec 64), tpidrOwn .discarded tp ∗ abiSpec.pre rb)
    (hPost : ∀ rb rb' : MachineRegs, CalleeSavedPreservedFor flavor rb rb' →
      post rb (readCallConvRets cc rb') ⊢ abiSpec.post rb rb')
    (hLower : Arm64AbiLowerSoundTermTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fn)
    (hWp : ∀ (fuel : Nat) (tp : BitVec 64) (rb : MachineRegs) (ab : AllocaId → BitVec 64), abPred ab →
      (exclFuel fuel ∗ abiSpec.pre rb ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ post rb rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ post rb rets))
          (fun out _ => onExit out) (readCallConvArgs cc rb)) :
    AbiCallOk onExit entry ctx abiSpec flavor := by
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  refine Reaches.intro_exclFuel fun fuel => ?_
  refine Reaches.mono_pre
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hPreSplit rb))))) ?_
  refine Reaches.mono_pre
    (P' := ∃ₛ tp : BitVec 64,
      ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ tpidrOwn .discarded tp ∗ (exclFuel fuel ∗ abiSpec.pre rb))
    (by
      refine Entails.trans
        (Q := (∃ₛ tp : BitVec 64, tpidrOwn .discarded tp ∗ abiSpec.pre rb) ∗
          (exclFuel fuel ∗ ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap)) (by sep_perm) ?_
      exact sepImp_elim (sepExists_elim fun tp => sepImp_intro (Entails.trans (by sep_perm) (sepExists_intro _ tp))))
    (Reaches.exists_left fun tp => ?_)
  obtain ⟨ab, hAb, hReach⟩ := hLower tp rb cap (post rb) (post rb) hsp (Nat.le_trans hStack hcap)
  refine Reaches.conseq ?_ (fun pc' => ?_) hReach
  · refine Entails.trans
      (Q := (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ (exclFuel fuel ∗ abiSpec.pre rb)) ∗ tpidrOwn .discarded tp)
      (by sep_perm) ?_
    exact sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepImp_intro (Entails.trans (by sep_perm) (hWp fuel tp rb ab hAb))))))
  · refine Entails.trans (sepConj_elim_left _ _) (sepConj_mono_right _ (sepExists_elim fun rb' => ?_))
    refine Entails.trans ?_ (sepExists_intro _ rb')
    refine pure_sepConj_elim_left fun hCs => pure_sepConj_intro_left hCs ?_
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepOr_elim (hPost rb rb' hCs) (hPost rb rb' hCs)))

/-- `Arm64AbiLowerSoundTermNoTpidrWith` + `Reaches.intro_exclFuel` that also duplicates persistent
    `ctx` into the WP precondition (for `.rodata` / read-only global loads). -/
theorem abiCallOk_of_v4_noTpidrWith_exclFuel_ctx {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    {abiSpec : AbiSpec} {post : MachineRegs → List Val → SepProp}
    (hStack : stackNeed ≤ abiSpec.stackNeed)
    (hPost : ∀ rb rb' : MachineRegs, CalleeSavedPreservedFor flavor rb rb' →
      post rb (readCallConvRets cc rb') ⊢ abiSpec.post rb rb')
    (hLower : Arm64AbiLowerSoundTermNoTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fn)
    (hWp : ∀ (fuel : Nat) (rb : MachineRegs) (ab : AllocaId → BitVec 64), abPred ab →
      (ctx ∗ exclFuel fuel ∗ abiSpec.pre rb ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ post rb rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ post rb rets))
          (fun out _ => onExit out) (readCallConvArgs cc rb)) :
    AbiCallOk onExit entry ctx abiSpec flavor := by
  let abiSpec' : AbiSpec := { abiSpec with pre := fun rb => ctx ∗ abiSpec.pre rb }
  have hOk' : AbiCallOk onExit entry ctx abiSpec' flavor :=
    abiCallOk_of_v4_noTpidrWith_exclFuel (abiSpec := abiSpec') (post := post) hStack hPost hLower
      fun fuel rb ab hab =>
        Entails.trans (by dsimp only [abiSpec']; sep_frame) (hWp fuel rb ab hab)
  rw [AbiCallOk.def_iff] at hOk' ⊢
  intro rb cap hsp hcap
  refine Reaches.mono_pre ?_ (hOk' rb cap hsp hcap)
  dsimp only [abiSpec']
  have hdup : ctx ⊢ ctx ∗ ctx := by rw [← pers_dup ctx]; exact Entails.rfl
  exact Entails.trans (sepConj_mono_left _ hdup) (by sep_frame)

/-- `Arm64AbiLowerSoundTermTpidrWith` + `Reaches.intro_exclFuel` duplicating persistent `ctx`. -/
theorem abiCallOk_of_v4_tpidrWith_exclFuel_ctx {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    {abiSpec : AbiSpec} {post : MachineRegs → List Val → SepProp}
    (hStack : stackNeed ≤ abiSpec.stackNeed)
    (hPreSplit : ∀ rb : MachineRegs,
      abiSpec.pre rb ⊢ ∃ₛ (tp : BitVec 64), tpidrOwn .discarded tp ∗ abiSpec.pre rb)
    (hPost : ∀ rb rb' : MachineRegs, CalleeSavedPreservedFor flavor rb rb' →
      post rb (readCallConvRets cc rb') ⊢ abiSpec.post rb rb')
    (hLower : Arm64AbiLowerSoundTermTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fn)
    (hWp : ∀ (fuel : Nat) (tp : BitVec 64) (rb : MachineRegs) (ab : AllocaId → BitVec 64), abPred ab →
      (ctx ∗ exclFuel fuel ∗ abiSpec.pre rb ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ post rb rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ post rb rets))
          (fun out _ => onExit out) (readCallConvArgs cc rb)) :
    AbiCallOk onExit entry ctx abiSpec flavor := by
  let abiSpec' : AbiSpec := { abiSpec with pre := fun rb => ctx ∗ abiSpec.pre rb }
  have hOk' : AbiCallOk onExit entry ctx abiSpec' flavor :=
    abiCallOk_of_v4_tpidrWith_exclFuel (abiSpec := abiSpec') (post := post) hStack
      (fun rb => by
        dsimp only [abiSpec']
        refine Entails.trans (sepConj_mono_right _ (hPreSplit rb)) ?_
        rw [sepExists_sepConj_right]
        exact sepExists_elim fun tp => Entails.trans (by sep_frame)
          (sepExists_intro (fun t => tpidrOwn .discarded t ∗ (ctx ∗ abiSpec.pre rb)) tp))
      hPost hLower
      fun fuel tp rb ab hab =>
        Entails.trans (by dsimp only [abiSpec']; sep_frame) (hWp fuel tp rb ab hab)
  rw [AbiCallOk.def_iff] at hOk' ⊢
  intro rb cap hsp hcap
  refine Reaches.mono_pre ?_ (hOk' rb cap hsp hcap)
  dsimp only [abiSpec']
  have hdup : ctx ⊢ ctx ∗ ctx := by rw [← pers_dup ctx]; exact Entails.rfl
  exact Entails.trans (sepConj_mono_left _ hdup) (by sep_frame)

/-- Convert an `AbiCallOk` contract into `ctx ⊢ FnSpecAt onExit addr (V4CallSpec.toCallSpec sig v4Spec)`. -/
theorem fnSpecAt_of_abiCallOk_v4_cc {onExit : ProcessOutcome → Prop}
    {addr : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {sig : CallSig}
    {abiSpec : AbiSpec} {v4Spec : V4CallSpec SepProp}
    (hSig : callConvToCallSig? cc stackNeed .sysv = some sig)
    (hFlavor : sig.flavor = .sysv)
    (hStack : abiSpec.stackNeed ≤ stackNeed)
    (hPre : ∀ rb : MachineRegs, v4Spec.pre (readCallConvArgs cc rb) ⊢ abiSpec.pre rb)
    (hPost : ∀ rb rb' : MachineRegs,
      abiSpec.post rb rb' ⊢ v4Spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb'))
    (hOk : AbiCallOk onExit addr ctx abiSpec) :
    ctx ⊢ FnSpecAt onExit addr (V4CallSpec.toCallSpec sig v4Spec) := by
  apply fnSpecAt_of_abiCallOk
  rw [V4CallSpec.toCallSpec_toAbiSpec_eq hSig]
  change AbiCallOk onExit addr ctx (V4CallSpec.toAbiSpec cc stackNeed v4Spec) sig.flavor
  rw [hFlavor]
  exact AbiCallOk.conseq hStack hPre hPost hOk

/-- Lift any `AbiCallOk` contract directly via `V4CallSpec.ofAbiSpec ccId cc abiSpec` into
    `FnSpecAt` (0/1/2/3/4/6 args, 0/1/2 rets). -/
theorem v4CallSpec_of_abiCallOk {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx]
    (ccId : CallConvId) {cc : CallConv Arm64Loc} {stackNeed : Nat} {sig : CallSig}
    {abiSpec : AbiSpec}
    (hSig : callConvToCallSig? cc stackNeed .sysv = some sig) (hFlav : sig.flavor = .sysv)
    (hStack : abiSpec.stackNeed ≤ stackNeed)
    (hPre : ∀ rb : MachineRegs,
      abiSpec.pre (writeCallConvLocs {} cc.argLocs (readCallConvArgs cc rb)) ⊢ abiSpec.pre rb)
    (hPost : ∀ rb rb' : MachineRegs,
      abiSpec.post rb rb' ⊢
        abiSpec.post (writeCallConvLocs {} cc.argLocs (readCallConvArgs cc rb))
          (writeCallConvLocs {} cc.retLocs (readCallConvRets cc rb')))
    (hOk : AbiCallOk onExit entry ctx abiSpec) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig (V4CallSpec.ofAbiSpec ccId cc abiSpec)) :=
  fnSpecAt_of_abiCallOk_v4_cc hSig hFlav hStack hPre hPost hOk

/-! ## 3. Offset-Based `Shallow` Load / Store Steppers -/

/-- Step a `Shallow.interp` load at `(oid, off)` directly over `MemState`. -/
theorem wpOps_cons_load_shallow_off_erased
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {w : MemW} {addrVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {st : MemState} {oid : OriginId} {o : Origin} {off : Nat}
    {F : SepProp}
    (hO : st.origins[oid]? = some (some o))
    (hNw : o.ext.NoWrap)
    (hWs : st.WellSized)
    (hAddr : (envGet env addrVar).as64 = o.ext.base + BitVec.ofNat 64 off)
    (hBnd : off + w.bytes ≤ o.ext.len)
    (hCont :
      (Shallow.interp (L := arm64V4Arch.logic) st ∗ F) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
          (st.loadVal w ⟨oid, off, w.bytes⟩ :: env) k) :
    (Shallow.interp (L := arm64V4Arch.logic) st ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load w addrVar :: rest) env k := by
  let s : Slice := ⟨oid, off, w.bytes⟩
  have hRes : Resolves st.origins (o.ext.base + BitVec.ofNat 64 off) w.bytes s :=
    ⟨rfl, o, hO, hNw, hBnd, rfl⟩
  exact wpOps_cons_load_shallow_erased (s := s) hAddr hRes hWs hCont

/-- Step a `Shallow.interpWorld` load at `(oid, off)` directly over `WorldState U`. -/
theorem wpOps_cons_load_world_off_erased {U : Type}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {stSpec : ShallowState U SepProp} {w : MemW} {addrVar : VarId}
    {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {world : WorldState U} {oid : OriginId} {o : Origin} {off : Nat} {F : SepProp}
    (hO : world.mem.origins[oid]? = some (some o))
    (hNw : o.ext.NoWrap)
    (hWs : world.mem.WellSized)
    (hAddr : (envGet env addrVar).as64 = o.ext.base + BitVec.ofNat 64 off)
    (hBnd : off + w.bytes ≤ o.ext.len)
    (hCont :
      (Shallow.interpWorld (L := arm64V4Arch.logic) stSpec world ∗ F) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
          (world.mem.loadVal w ⟨oid, off, w.bytes⟩ :: env) k) :
    (Shallow.interpWorld (L := arm64V4Arch.logic) stSpec world ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load w addrVar :: rest) env k := by
  let s : Slice := ⟨oid, off, w.bytes⟩
  have hRes : Resolves world.mem.origins (o.ext.base + BitVec.ofNat 64 off) w.bytes s :=
    ⟨rfl, o, hO, hNw, hBnd, rfl⟩
  exact wpOps_cons_load_world_erased (s := s) hAddr hRes hWs hCont

/-- Step a `Shallow.interp` store at `(oid, off)` directly over `MemState`. -/
theorem wpOps_cons_store_shallow_off_erased
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {w : MemW} {addrVar valVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {st : MemState} {oid : OriginId} {o : Origin} {off : Nat}
    {F : SepProp}
    (hO : st.origins[oid]? = some (some o))
    (hMut : o.kind = .mut)
    (hNw : o.ext.NoWrap)
    (hWs : st.WellSized)
    (hAddr : (envGet env addrVar).as64 = o.ext.base + BitVec.ofNat 64 off)
    (hBnd : off + w.bytes ≤ o.ext.len)
    (hCont :
      (Shallow.interp (L := arm64V4Arch.logic)
        (st.storeVal w ⟨oid, off, w.bytes⟩ (envGet env valVar)) ∗ F) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (Shallow.interp (L := arm64V4Arch.logic) st ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k := by
  let s : Slice := ⟨oid, off, w.bytes⟩
  have hRes : Resolves st.origins (o.ext.base + BitVec.ofNat 64 off) w.bytes s :=
    ⟨rfl, o, hO, hNw, hBnd, rfl⟩
  have hWr : Writable st.origins s := ⟨o, hO, hMut, hNw, hBnd⟩
  exact wpOps_cons_store_shallow_erased (s := s) hAddr hWr hRes hWs hCont

/-- Step a `Shallow.interpWorld` store at `(oid, off)` directly over `WorldState U`. -/
theorem wpOps_cons_store_world_off_erased {U : Type}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {stSpec : ShallowState U SepProp} {w : MemW} {addrVar valVar : VarId}
    {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {world : WorldState U} {oid : OriginId} {o : Origin} {off : Nat} {F : SepProp}
    (hO : world.mem.origins[oid]? = some (some o))
    (hMut : o.kind = .mut)
    (hNw : o.ext.NoWrap)
    (hWs : world.mem.WellSized)
    (hAddr : (envGet env addrVar).as64 = o.ext.base + BitVec.ofNat 64 off)
    (hBnd : off + w.bytes ≤ o.ext.len)
    (hCont :
      (Shallow.interpWorld (L := arm64V4Arch.logic) stSpec
        (world.withMem (world.mem.storeVal w ⟨oid, off, w.bytes⟩ (envGet env valVar))) ∗ F) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (Shallow.interpWorld (L := arm64V4Arch.logic) stSpec world ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k := by
  let s : Slice := ⟨oid, off, w.bytes⟩
  have hRes : Resolves world.mem.origins (o.ext.base + BitVec.ofNat 64 off) w.bytes s :=
    ⟨rfl, o, hO, hNw, hBnd, rfl⟩
  have hWr : Writable world.mem.origins s := ⟨o, hO, hMut, hNw, hBnd⟩
  exact wpOps_cons_store_world_erased (s := s) hAddr hWr hRes hWs hCont

/-! ## 4. Typed Cell, Uninit-Load, & LL/SC Steppers over `Arm64ErasedSteps` -/

section ErasedSteppers

variable {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
  {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
  {rest : List Op} {env : List Val} {k : List Val → SepProp} {P : SepProp}

/-- Typed `ptsToU8` load stepper built on `Arm64ErasedSteps.wpOps_cons_load_erased`. -/
theorem wpOps_load_u8_erased {addrVar : VarId} {addr : BitVec 64} {dq : Dfrac} {v : BitVec 8}
    (hAddr : (envGet env addrVar).as64 = addr)
    (hCont : (ptsToU8 addr dq v ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w8 v :: env) k) :
    (ptsToU8 addr dq v ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load .w8 addrVar :: rest) env k := by
  unfold ptsToU8 at hCont ⊢
  refine wpOps_cons_load_erased envCtx cfg ab onExit .w8 addrVar rest env k P addr dq [v]
    hAddr rfl ?_
  have hDec : Val.decodeLE .w8 [v] = .int .w8 v := by simp [Val.decodeLE]
  rw [hDec]; exact Entails.trans (by sep_perm) hCont

/-- Typed `ptsToU16` load stepper built on `Arm64ErasedSteps.wpOps_cons_load_erased`. -/
theorem wpOps_load_u16_erased {addrVar : VarId} {addr : BitVec 64} {dq : Dfrac} {v : BitVec 16}
    (hAddr : (envGet env addrVar).as64 = addr)
    (hCont : (ptsToU16 addr dq v ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w16 v :: env) k) :
    (ptsToU16 addr dq v ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load .w16 addrVar :: rest) env k := by
  unfold ptsToU16 at hCont ⊢
  refine wpOps_cons_load_erased envCtx cfg ab onExit .w16 addrVar rest env k P addr dq (leBytes16 v)
    hAddr (AtomSep.Pure.leBytes16_length v) ?_
  have hDec : Val.decodeLE .w16 (leBytes16 v) = .int .w16 v := by
    simp only [Val.decodeLE, AtomSep.Pure.word16OfBytesLE_leBytes16]
  rw [hDec]; exact Entails.trans (by sep_perm) hCont

/-- Typed `ptsToU32` load stepper built on `Arm64ErasedSteps.wpOps_cons_load_erased`. -/
theorem wpOps_load_u32_erased {addrVar : VarId} {addr : BitVec 64} {dq : Dfrac} {v : BitVec 32}
    (hAddr : (envGet env addrVar).as64 = addr)
    (hCont : (ptsToU32 addr dq v ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w32 v :: env) k) :
    (ptsToU32 addr dq v ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load .w32 addrVar :: rest) env k := by
  unfold ptsToU32 at hCont ⊢
  refine wpOps_cons_load_erased envCtx cfg ab onExit .w32 addrVar rest env k P addr dq (leBytes32 v)
    hAddr (AtomSep.Pure.leBytes32_length v) ?_
  have hDec : Val.decodeLE .w32 (leBytes32 v) = .int .w32 v := by
    simp only [Val.decodeLE, AtomSep.Pure.word32OfBytesLE_leBytes32]
  rw [hDec]; exact Entails.trans (by sep_perm) hCont

/-- Typed `ptsToU64` load stepper built on `Arm64ErasedSteps.wpOps_cons_load_erased`. -/
theorem wpOps_load_u64_erased {addrVar : VarId} {addr : BitVec 64} {dq : Dfrac} {v : BitVec 64}
    (hAddr : (envGet env addrVar).as64 = addr)
    (hCont : (ptsToU64 addr dq v ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w64 v :: env) k) :
    (ptsToU64 addr dq v ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load .w64 addrVar :: rest) env k := by
  unfold ptsToU64 at hCont ⊢
  refine wpOps_cons_load_erased envCtx cfg ab onExit .w64 addrVar rest env k P addr dq (leBytes64 v)
    hAddr (AtomSep.Pure.leBytes64_length v) ?_
  have hDec : Val.decodeLE .w64 (leBytes64 v) = .int .w64 v := by
    simp only [Val.decodeLE, AtomSep.Pure.word64OfBytesLE_leBytes64]
  rw [hDec]; exact Entails.trans (by sep_perm) hCont

/-- Persistent read-only `ptsToU{8,16,64}` load steppers (for `.rodata` / `__libc` tables). -/
theorem wpOps_load_u8_ro_erased {ro : SepProp} [SepPersistent ro]
    {addrVar : VarId} {addr : BitVec 64} {v : BitVec 8}
    (hRo : ro ⊢ ptsToU8 addr .discarded v) (hAddr : (envGet env addrVar).as64 = addr)
    (hCont : (ro ∗ P) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w8 v :: env) k) :
    (ro ∗ P) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load .w8 addrVar :: rest) env k := by
  have hdup : ro ⊢ ptsToU8 addr .discarded v ∗ ro :=
    Entails.trans (by rw [← pers_dup ro]; exact Entails.rfl) (sepConj_mono_left ro hRo)
  refine Entails.trans (Entails.trans (sepConj_mono_left _ hdup) (by sep_frame))
    (wpOps_load_u8_erased (P := ro ∗ P) hAddr ?_)
  exact Entails.trans (by sep_frame) hCont

theorem wpOps_load_u16_ro_erased {ro : SepProp} [SepPersistent ro]
    {addrVar : VarId} {addr : BitVec 64} {v : BitVec 16}
    (hRo : ro ⊢ ptsToU16 addr .discarded v) (hAddr : (envGet env addrVar).as64 = addr)
    (hCont : (ro ∗ P) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w16 v :: env) k) :
    (ro ∗ P) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load .w16 addrVar :: rest) env k := by
  have hdup : ro ⊢ ptsToU16 addr .discarded v ∗ ro :=
    Entails.trans (by rw [← pers_dup ro]; exact Entails.rfl) (sepConj_mono_left ro hRo)
  refine Entails.trans (Entails.trans (sepConj_mono_left _ hdup) (by sep_frame))
    (wpOps_load_u16_erased (P := ro ∗ P) hAddr ?_)
  exact Entails.trans (by sep_frame) hCont

theorem wpOps_load_u64_ro_erased {ro : SepProp} [SepPersistent ro]
    {addrVar : VarId} {addr : BitVec 64} {v : BitVec 64}
    (hRo : ro ⊢ ptsToU64 addr .discarded v) (hAddr : (envGet env addrVar).as64 = addr)
    (hCont : (ro ∗ P) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w64 v :: env) k) :
    (ro ∗ P) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load .w64 addrVar :: rest) env k := by
  have hdup : ro ⊢ ptsToU64 addr .discarded v ∗ ro :=
    Entails.trans (by rw [← pers_dup ro]; exact Entails.rfl) (sepConj_mono_left ro hRo)
  refine Entails.trans (Entails.trans (sepConj_mono_left _ hdup) (by sep_frame))
    (wpOps_load_u64_erased (P := ro ∗ P) hAddr ?_)
  exact Entails.trans (by sep_frame) hCont

/-- Typed `ptsToU{8,16,32,64}` store steppers built on `Arm64ErasedSteps.wpOps_cons_store_full_erased`. -/
theorem wpOps_store_u8_erased {addrVar valVar : VarId} {addr : BitVec 64} {oldV newV : BitVec 8}
    (hAddr : (envGet env addrVar).as64 = addr) (hVal : envGet env valVar = .int .w8 newV)
    (hCont : (ptsToU8 addr .full newV ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (ptsToU8 addr .full oldV ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store .w8 addrVar valVar :: rest) env k := by
  unfold ptsToU8 at hCont ⊢
  refine wpOps_cons_store_full_erased envCtx cfg ab onExit .w8 addrVar valVar rest env k P addr [oldV]
    hAddr rfl ?_
  rw [hVal]; change (P ∗ ptsTo addr .full [newV]) ⊢ _; exact Entails.trans (by sep_perm) hCont

theorem wpOps_store_u16_erased {addrVar valVar : VarId} {addr : BitVec 64} {oldV newV : BitVec 16}
    (hAddr : (envGet env addrVar).as64 = addr) (hVal : envGet env valVar = .int .w16 newV)
    (hCont : (ptsToU16 addr .full newV ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (ptsToU16 addr .full oldV ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store .w16 addrVar valVar :: rest) env k := by
  unfold ptsToU16 at hCont ⊢
  refine wpOps_cons_store_full_erased envCtx cfg ab onExit .w16 addrVar valVar rest env k P addr (leBytes16 oldV)
    hAddr (AtomSep.Pure.leBytes16_length oldV) ?_
  rw [hVal]; change (P ∗ ptsTo addr .full (leBytes16 newV)) ⊢ _; exact Entails.trans (by sep_perm) hCont

theorem wpOps_store_u32_erased {addrVar valVar : VarId} {addr : BitVec 64} {oldV newV : BitVec 32}
    (hAddr : (envGet env addrVar).as64 = addr) (hVal : envGet env valVar = .int .w32 newV)
    (hCont : (ptsToU32 addr .full newV ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (ptsToU32 addr .full oldV ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store .w32 addrVar valVar :: rest) env k := by
  unfold ptsToU32 at hCont ⊢
  refine wpOps_cons_store_full_erased envCtx cfg ab onExit .w32 addrVar valVar rest env k P addr (leBytes32 oldV)
    hAddr (AtomSep.Pure.leBytes32_length oldV) ?_
  rw [hVal]; change (P ∗ ptsTo addr .full (leBytes32 newV)) ⊢ _; exact Entails.trans (by sep_perm) hCont

theorem wpOps_store_u64_erased {addrVar valVar : VarId} {addr : BitVec 64} {oldV newV : BitVec 64}
    (hAddr : (envGet env addrVar).as64 = addr) (hVal : envGet env valVar = .int .w64 newV)
    (hCont : (ptsToU64 addr .full newV ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (ptsToU64 addr .full oldV ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store .w64 addrVar valVar :: rest) env k := by
  unfold ptsToU64 at hCont ⊢
  refine wpOps_cons_store_full_erased envCtx cfg ab onExit .w64 addrVar valVar rest env k P addr (leBytes64 oldV)
    hAddr (AtomSep.Pure.leBytes64_length oldV) ?_
  rw [hVal]; change (P ∗ ptsTo addr .full (leBytes64 newV)) ⊢ _; exact Entails.trans (by sep_perm) hCont

/-- Typed `ptsToUninit` store steppers built on `Arm64ErasedSteps.wpOps_cons_store_uninit_erased`. -/
theorem wpOps_store_uninit_u8_erased {addrVar valVar : VarId} {addr : BitVec 64} {newV : BitVec 8}
    (hAddr : (envGet env addrVar).as64 = addr) (hVal : envGet env valVar = .int .w8 newV)
    (hCont : (ptsToU8 addr .full newV ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (ptsToUninit addr 1 ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store .w8 addrVar valVar :: rest) env k := by
  unfold ptsToU8 at hCont
  refine wpOps_cons_store_uninit_erased envCtx cfg ab onExit .w8 addrVar valVar rest env k P addr hAddr ?_
  rw [hVal]; change (P ∗ ptsTo addr .full [newV]) ⊢ _; exact Entails.trans (by sep_perm) hCont

theorem wpOps_store_uninit_u16_erased {addrVar valVar : VarId} {addr : BitVec 64} {newV : BitVec 16}
    (hAddr : (envGet env addrVar).as64 = addr) (hVal : envGet env valVar = .int .w16 newV)
    (hCont : (ptsToU16 addr .full newV ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (ptsToUninit addr 2 ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store .w16 addrVar valVar :: rest) env k := by
  unfold ptsToU16 at hCont
  refine wpOps_cons_store_uninit_erased envCtx cfg ab onExit .w16 addrVar valVar rest env k P addr hAddr ?_
  rw [hVal]; change (P ∗ ptsTo addr .full (leBytes16 newV)) ⊢ _; exact Entails.trans (by sep_perm) hCont

theorem wpOps_store_uninit_u32_erased {addrVar valVar : VarId} {addr : BitVec 64} {newV : BitVec 32}
    (hAddr : (envGet env addrVar).as64 = addr) (hVal : envGet env valVar = .int .w32 newV)
    (hCont : (ptsToU32 addr .full newV ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (ptsToUninit addr 4 ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store .w32 addrVar valVar :: rest) env k := by
  unfold ptsToU32 at hCont
  refine wpOps_cons_store_uninit_erased envCtx cfg ab onExit .w32 addrVar valVar rest env k P addr hAddr ?_
  rw [hVal]; change (P ∗ ptsTo addr .full (leBytes32 newV)) ⊢ _; exact Entails.trans (by sep_perm) hCont

theorem wpOps_store_uninit_u64_erased {addrVar valVar : VarId} {addr : BitVec 64} {newV : BitVec 64}
    (hAddr : (envGet env addrVar).as64 = addr) (hVal : envGet env valVar = .int .w64 newV)
    (hCont : (ptsToU64 addr .full newV ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (ptsToUninit addr 8 ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store .w64 addrVar valVar :: rest) env k := by
  unfold ptsToU64 at hCont
  refine wpOps_cons_store_uninit_erased envCtx cfg ab onExit .w64 addrVar valVar rest env k P addr hAddr ?_
  rw [hVal]; change (P ∗ ptsTo addr .full (leBytes64 newV)) ⊢ _; exact Entails.trans (by sep_perm) hCont

/-- Uninitialized-memory load stepper (for C bitfield RMW on `ptsToUninit`), materializing
    `ptsToUninit` into `ptsTo addr .full bs` of length `w.bytes`. -/
theorem wpOps_cons_load_uninit_erased {w : MemW} {addrVar : VarId} {addr : BitVec 64}
    (hAddr : (envGet env addrVar).as64 = addr)
    (hCont : ∀ bs : List (BitVec 8), bs.length = w.bytes →
      (ptsTo addr .full bs ∗ P) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (Val.decodeLE w bs :: env) k) :
    (ptsToUninit addr w.bytes ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load w addrVar :: rest) env k := by
  refine wpOp_load_uninit_erased_intro arm64V4Arch envCtx cfg ab onExit w addrVar env
    (fun env' => wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env' k)
    (by change (ptsToUninit addr w.bytes ∗ P) ⊢ (ptsToUninit (envGet env addrVar).as64 w.bytes ∗ P)
        rw [hAddr]; exact Entails.refl _)
    (fun bs hLen => by
      change (ptsTo (envGet env addrVar).as64 .full bs ∗ P) ⊢ _
      rw [hAddr]; exact hCont bs hLen)

theorem wpOps_cons_load_uninit_w8_erased {addrVar : VarId} {addr : BitVec 64}
    (hAddr : (envGet env addrVar).as64 = addr)
    (hCont : ∀ v : BitVec 8, (ptsToU8 addr .full v ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w8 v :: env) k) :
    (ptsToUninit addr 1 ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load .w8 addrVar :: rest) env k := by
  refine wpOps_cons_load_uninit_erased (w := .w8) hAddr fun bs hLen => ?_
  match bs, hLen with
  | [b0], _ =>
    have hDec : Val.decodeLE .w8 [b0] = .int .w8 b0 := by simp [Val.decodeLE]
    rw [hDec]; exact hCont b0

theorem wpOps_cons_load_uninit_w16_erased {addrVar : VarId} {addr : BitVec 64}
    (hAddr : (envGet env addrVar).as64 = addr)
    (hCont : ∀ v : BitVec 16, (ptsToU16 addr .full v ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w16 v :: env) k) :
    (ptsToUninit addr 2 ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load .w16 addrVar :: rest) env k := by
  refine wpOps_cons_load_uninit_erased (w := .w16) hAddr fun bs hLen => ?_
  simp only [MemW.bytes] at hLen
  let v := Arm64.word16OfBytesLE bs 0
  have hBs : bs = Arm64.leBytes16 v := by
    have h := AtomSep.Pure.leBytes16_word16OfBytesLE (xs := bs) (off := 0) (by omega)
    rw [List.drop_zero, List.take_of_length_le (by omega)] at h
    exact h.symm
  have hPts : ptsTo addr .full bs = ptsToU16 addr .full v := by unfold ptsToU16; rw [hBs]
  change (ptsTo addr .full bs ∗ P) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w16 v :: env) k
  rw [hPts]; exact hCont v

theorem wpOps_cons_load_uninit_w32_erased {addrVar : VarId} {addr : BitVec 64}
    (hAddr : (envGet env addrVar).as64 = addr)
    (hCont : ∀ v : BitVec 32, (ptsToU32 addr .full v ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w32 v :: env) k) :
    (ptsToUninit addr 4 ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load .w32 addrVar :: rest) env k := by
  refine wpOps_cons_load_uninit_erased (w := .w32) hAddr fun bs hLen => ?_
  simp only [MemW.bytes] at hLen
  let v := Arm64.word32OfBytesLE bs 0
  have hBs : bs = Arm64.leBytes32 v := by
    have h := AtomSep.Pure.leBytes32_word32OfBytesLE (xs := bs) (off := 0) (by omega)
    rw [List.drop_zero, List.take_of_length_le (by omega)] at h
    exact h.symm
  have hPts : ptsTo addr .full bs = ptsToU32 addr .full v := by unfold ptsToU32; rw [hBs]
  change (ptsTo addr .full bs ∗ P) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w32 v :: env) k
  rw [hPts]; exact hCont v

theorem wpOps_cons_load_uninit_w64_erased {addrVar : VarId} {addr : BitVec 64}
    (hAddr : (envGet env addrVar).as64 = addr)
    (hCont : ∀ v : BitVec 64, (ptsToU64 addr .full v ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w64 v :: env) k) :
    (ptsToUninit addr 8 ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load .w64 addrVar :: rest) env k := by
  refine wpOps_cons_load_uninit_erased (w := .w64) hAddr fun bs hLen => ?_
  simp only [MemW.bytes] at hLen
  let v := Arm64.word64OfBytesLE bs 0
  have hBs : bs = Arm64.leBytes64 v := by
    have h := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := 0) (by omega)
    rw [List.drop_zero, List.take_of_length_le (by omega)] at h
    exact h.symm
  have hPts : ptsTo addr .full bs = ptsToU64 addr .full v := by unfold ptsToU64; rw [hBs]
  change (ptsTo addr .full bs ∗ P) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w64 v :: env) k
  rw [hPts]; exact hCont v

/-- Step a 32-bit `LDAXR` (`Op.loadAtm .w32`) over `ptsToU32 addr dq v`. -/
theorem wpOps_cons_loadAtm_w32_erased {ord : AtomOrd} {addrVar : VarId}
    {addr : BitVec 64} {dq : Dfrac} {v : BitVec 32}
    (hAddr : (envGet env addrVar).as64 = addr)
    (hCont : (ptsToU32 addr dq v ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w32 v :: env) k) :
    (ptsToU32 addr dq v ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.loadAtm .w32 ord addrVar :: rest) env k := by
  unfold ptsToU32 at *
  refine wpOps_cons_loadAtm_erased envCtx cfg ab onExit .w32 ord addrVar rest env k P addr dq (leBytes32 v)
    hAddr (AtomSep.Pure.leBytes32_length v) ?_
  have hDec : Val.decodeLE .w32 (leBytes32 v) = .int .w32 v := by
    simp only [Val.decodeLE, AtomSep.Pure.word32OfBytesLE_leBytes32]
  rw [hDec]
  exact Entails.trans (by sep_perm) hCont

/-- Step a 32-bit `STLXR` (`Op.storeExcl .w32`) over `exclFuel fuel ∗ ptsToU32 addr .full oldV`. -/
theorem wpOps_cons_storeExcl_w32_erased {ord : AtomOrd} {addrVar valVar : VarId}
    {fuel : Nat} {addr : BitVec 64} {oldV newV : BitVec 32}
    (hAddr : (envGet env addrVar).as64 = addr)
    (hVal : Val.encodeLE .w32 (envGet env valVar) = leBytes32 newV)
    (hSucc : (ptsToU32 addr .full newV ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.bool true :: env) k)
    (hFail : 0 < fuel → (exclFuel (fuel - 1) ∗ ptsToU32 addr .full oldV ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.bool false :: env) k) :
    (exclFuel fuel ∗ ptsToU32 addr .full oldV ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.storeExcl .w32 ord addrVar valVar :: rest) env k := by
  unfold ptsToU32 at *
  refine Entails.trans (Q := arm64V4Arch.exclFuel fuel ∗ ptsTo addr .full (leBytes32 oldV) ∗ P)
    (by rw [arm64V4Arch_exclFuel]; exact Entails.refl _) ?_
  refine wpOps_cons_storeExcl_full_erased envCtx cfg ab onExit .w32 ord addrVar valVar rest env k P fuel
    addr (leBytes32 oldV) hAddr (AtomSep.Pure.leBytes32_length oldV) ?_ ?_
  · rw [hVal]; exact Entails.trans (by sep_perm) hSucc
  · intro hPos
    rw [arm64V4Arch_exclFuel]
    exact Entails.trans (by sep_perm) (hFail hPos)

/-- Step a 128-bit store into `ptsToUninit addr 16` (e.g. `STP xzr, xzr`). -/
theorem wpOps_cons_store_uninit_w128_erased {addrVar valVar : VarId}
    {addr : BitVec 64} {bs : List (BitVec 8)}
    (hAddr : (envGet env addrVar).as64 = addr)
    (hVal : Val.encodeLE .w128 (envGet env valVar) = bs)
    (hCont : (ptsTo addr .full bs ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (ptsToUninit addr 16 ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store .w128 addrVar valVar :: rest) env k := by
  refine wpOps_cons_store_uninit_erased envCtx cfg ab onExit .w128 addrVar valVar rest env k P addr hAddr ?_
  rw [hVal]
  exact Entails.trans (by sep_perm) hCont

/-- Step an 8-bit store into `|==> ptsToUninit addr 1` (ghost-updated uninit cell). -/
theorem wpOps_cons_store_uninit_w8_bupd_erased {addrVar valVar : VarId}
    {addr : BitVec 64} {newV : BitVec 8}
    (hAddr : (envGet env addrVar).as64 = addr)
    (hVal : Val.encodeLE .w8 (envGet env valVar) = [newV])
    (hCont : (ptsToU8 addr .full newV ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    ((|==> ptsToUninit addr 1) ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store .w8 addrVar valVar :: rest) env k := by
  have h1 := wpOp_store_bupd_intro arm64V4Arch .erased envCtx cfg ab onExit .w8 addrVar valVar env
    (fun env' => wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env' k) (P := (|==> ptsToUninit addr 1) ∗ P)
    (by
      rw [hAddr]
      refine Entails.trans (bupd_frame_r _ P) (bupd_mono ?_)
      refine sepConj_mono (by unfold wpWritable; change ptsToUninit addr 1 ⊢ ptsToUninit addr 1 ∨ₛ _; exact sepOr_intro_left _ _)
        (sepImp_intro ?_)
      rw [hVal]
      change (P ∗ ptsToU8 addr .full newV) ⊢ _
      exact Entails.trans (by sep_perm) hCont)
  change (emp ∗ ((|==> ptsToUninit addr 1) ∗ P)) ⊢ _ at h1
  exact Entails.trans (by sep_perm) h1

/-! ## 5. Stateful Calls (0/1/2-Return), Tail Calls, & `RegionLiftTerm` Loop Wrapper -/

/-- Step a direct `.call` over `Shallow.interpWorld` using an arbitrary `V4CallSpec` + frame `F'`. -/
theorem wpOps_cons_call_world_sep_erased {U : Type}
    {stSpec : ShallowState U SepProp} {sym : SymId} {cc : CallConvId}
    {argVars : List VarId} {world : WorldState U} {F F' : SepProp} {spec : V4CallSpec SepProp}
    (hCall : envCtx.calls sym cc spec)
    (hPre : (Shallow.interpWorld (L := arm64V4Arch.logic) stSpec world ∗ F) ⊢
      (spec.pre (envGetList env argVars) ∗ F'))
    (hCont : ∀ rets : List Val,
      (spec.post (envGetList env argVars) rets ∗ F') ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (rets.reverse ++ env) k) :
    (Shallow.interpWorld (L := arm64V4Arch.logic) stSpec world ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.call sym cc argVars :: rest) env k :=
  wpOps_call_erased_rule arm64V4Arch envCtx cfg ab onExit hCall hPre hCont

/-- Step a 0-return `.call` (`cc1_0`, e.g. `__lock`, `__unlock`, `__libc_free`). -/
theorem wpOps_cons_call_0_erased {sym : SymId} {cc : CallConvId} {argVars : List VarId}
    {spec : V4CallSpec SepProp} {QPost : SepProp}
    (hCall : envCtx.calls sym cc spec)
    (hPost : spec.post (envGetList env argVars) [] ⊢ QPost)
    (hPostOther : ∀ r, r ≠ [] → spec.post (envGetList env argVars) r ⊢ ⌜False⌝)
    (hCont : (QPost ∗ P) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (spec.pre (envGetList env argVars) ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.call sym cc argVars :: rest) env k := by
  refine wpOps_cons_call_erased envCtx cfg ab onExit sym cc argVars rest env k spec P hCall fun retVals => ?_
  cases retVals with
  | nil =>
    exact Entails.trans (sepConj_mono_right P hPost) (Entails.trans (by sep_perm) hCont)
  | cons v vs =>
    exact Entails.trans (sepConj_mono_right P (hPostOther (v :: vs) (by simp)))
      (Entails.trans (Entails.of_eq (sepConj_comm _ _)) (pure_sepConj_elim_left False.elim))

/-- Step a 1-return 64-bit `.call` (`cc*_1`, e.g. `malloc`, `__mmap`, `memcpy`, `memset`). -/
theorem wpOps_cons_call_1_erased {sym : SymId} {cc : CallConvId} {argVars : List VarId}
    {spec : V4CallSpec SepProp} {QPost : BitVec 64 → SepProp}
    (hCall : envCtx.calls sym cc spec)
    (hPost : ∀ r : BitVec 64, spec.post (envGetList env argVars) [.int .w64 r] ⊢ QPost r)
    (hPostOther : ∀ retVals, (∀ r : BitVec 64, retVals ≠ [.int .w64 r]) →
      spec.post (envGetList env argVars) retVals ⊢ ⌜False⌝)
    (hCont : ∀ r : BitVec 64, (QPost r ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w64 r :: env) k) :
    (spec.pre (envGetList env argVars) ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.call sym cc argVars :: rest) env k := by
  refine wpOps_cons_call_erased envCtx cfg ab onExit sym cc argVars rest env k spec P hCall fun retVals => ?_
  have elimOther : ∀ {Q : SepProp}, (∀ r : BitVec 64, retVals ≠ [.int .w64 r]) →
      (P ∗ spec.post (envGetList env argVars) retVals) ⊢ Q := fun hNe =>
    Entails.trans (sepConj_mono_right P (hPostOther retVals hNe))
      (Entails.trans (Entails.of_eq (sepConj_comm _ _)) (pure_sepConj_elim_left False.elim))
  cases retVals with
  | nil => exact elimOther (fun _ h => by cases h)
  | cons v tl =>
    cases tl with
    | cons _ _ => exact elimOther (fun _ h => by cases h)
    | nil =>
      cases v with
      | int w r =>
        cases w with
        | w64 =>
          exact Entails.trans (sepConj_mono_right P (hPost r)) (Entails.trans (by sep_perm) (hCont r))
        | _ => exact elimOther (fun _ h => by cases h)
      | _ => exact elimOther (fun _ h => by cases h)

/-- Step a 2-return `(x0, x1)` `.call` (`cc2_2`, e.g. `nontrivial_free`). -/
theorem wpOps_cons_call_2_erased {sym : SymId} {cc : CallConvId} {argVars : List VarId}
    {spec : V4CallSpec SepProp} {QPost : BitVec 64 → BitVec 64 → SepProp}
    (hCall : envCtx.calls sym cc spec)
    (hPost : ∀ r0 r1 : BitVec 64,
      spec.post (envGetList env argVars) [.int .w64 r0, .int .w64 r1] ⊢ QPost r0 r1)
    (hPostOther : ∀ retVals, (∀ r0 r1 : BitVec 64, retVals ≠ [.int .w64 r0, .int .w64 r1]) →
      spec.post (envGetList env argVars) retVals ⊢ ⌜False⌝)
    (hCont : ∀ r0 r1 : BitVec 64, (QPost r0 r1 ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w64 r1 :: .int .w64 r0 :: env) k) :
    (spec.pre (envGetList env argVars) ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.call sym cc argVars :: rest) env k := by
  refine wpOps_cons_call_erased envCtx cfg ab onExit sym cc argVars rest env k spec P hCall fun retVals => ?_
  have elimOther : ∀ {Q : SepProp}, (∀ r0 r1 : BitVec 64, retVals ≠ [.int .w64 r0, .int .w64 r1]) →
      (P ∗ spec.post (envGetList env argVars) retVals) ⊢ Q := fun hNe =>
    Entails.trans (sepConj_mono_right P (hPostOther retVals hNe))
      (Entails.trans (Entails.of_eq (sepConj_comm _ _)) (pure_sepConj_elim_left False.elim))
  cases retVals with
  | nil => exact elimOther (fun _ _ h => by cases h)
  | cons v0 tl0 =>
    cases tl0 with
    | nil => exact elimOther (fun _ _ h => by cases h)
    | cons v1 tl1 =>
      cases tl1 with
      | cons _ _ => exact elimOther (fun _ _ h => by cases h)
      | nil =>
        cases v0 with
        | int w0 r0 =>
          cases w0 with
          | w64 =>
            cases v1 with
            | int w1 r1 =>
              cases w1 with
              | w64 =>
                exact Entails.trans (sepConj_mono_right P (hPost r0 r1))
                  (Entails.trans (by sep_perm) (hCont r0 r1))
              | _ => exact elimOther (fun _ _ h => by cases h)
            | _ => exact elimOther (fun _ _ h => by cases h)
          | _ => exact elimOther (fun _ _ h => by cases h)
        | _ => exact elimOther (fun _ _ h => by cases h)

/-- Step a `.tailCall` terminator over `Shallow.interpWorld`. -/
theorem wpTerm_tailCall_world_erased {U : Type}
    {blkId : BlockId} {jump : BlockId → List Val → SepProp}
    {post tailPost : List Val → SepProp} {stSpec : ShallowState U SepProp}
    {sym : SymId} {cc : CallConvId} {argVars : List VarId}
    {world : WorldState U} {F F' : SepProp} {spec : V4CallSpec SepProp}
    (hCall : envCtx.calls sym cc spec)
    (hPre : (Shallow.interpWorld (L := arm64V4Arch.logic) stSpec world ∗ F) ⊢
      (spec.pre (envGetList env argVars) ∗ F'))
    (hCont : ∀ rets : List Val,
      (spec.post (envGetList env argVars) rets ∗ F') ⊢ tailPost rets) :
    (Shallow.interpWorld (L := arm64V4Arch.logic) stSpec world ∗ F) ⊢
      wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost (.tailCall sym cc argVars) env :=
  wpTerm_tailCall_erased (A := arm64V4Arch) hCall hPre hCont

/-- Concise single-block-body multi-exit loop combinator over `RegionLiftTerm`. -/
theorem regionLiftTerm_loop_erased {U : Type}
    {fn : V4Fn} {post tailPost : List Val → SepProp}
    {stSpec : ShallowState U SepProp} {rv : RegionView} {blk : V4Block}
    (inv : List Val → WorldState U → Prop)
    (meas : List Val → WorldState U → Nat)
    (exitPost : RegionPost U)
    (hBlk : fn.blocks[rv.entry]? = some blk)
    (hStep : ∀ (m : Nat) (bArgs : List Val) (w : WorldState U) (F : SepProp),
      inv bArgs w → meas bArgs w = m →
      (∀ (tgt : BlockId) (tArgs : List Val) (w' : WorldState U),
        tgt ∈ (rv.entry :: rv.exits) →
        ((tgt = rv.entry ∧ inv tArgs w' ∧ meas tArgs w' < m) ∨
          (tgt ∈ rv.exits ∧ exitPost tgt tArgs w')) →
        (Shallow.interpWorld (L := arm64V4Arch.logic) stSpec w' ∗ F) ⊢
          wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit tgt tArgs) →
      (Shallow.interpWorld (L := arm64V4Arch.logic) stSpec w ∗ F) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab onExit blk.ops bArgs.reverse
          (fun env => wpTerm arm64V4Arch .erased envCtx rv.entry
            (wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit)
            post tailPost blk.term env)) :
    RegionLiftTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit
      stSpec rv inv exitPost := by
  refine regionLiftTerm_loop inv meas exitPost fun m => ?_
  refine regionLiftTerm_single_block_erased
    (rv := { entry := rv.entry, bodyBlocks := rv.bodyBlocks, exits := rv.entry :: rv.exits })
    hBlk fun bArgs w F ⟨hInv, hMeas⟩ hExit => ?_
  exact hStep m bArgs w F hInv hMeas hExit

/-! ## 6. `Op.isaRaw` (`UMULH`) & `SYS_BRK` Syscall Steppers -/

/-- Step `Op.isaRaw 10` (`UMULH`, 64×64→high-64 unsigned multiplication) used by `calloc`. -/
theorem wpOps_cons_umulh_erased {aVar bVar : VarId} {a b : BitVec 64}
    (hIn : envGetList env [aVar, bVar] = [.int .w64 a, .int .w64 b])
    (hCont : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.int .w64 (BitVec.ofNat 64 ((a.toNat * b.toNat) / 2 ^ 64)) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.isaRaw 10 [aVar, bVar] :: rest) env k := by
  refine ProofLib.Arm64.V4.Bridges.wpOps_cons_isaRaw_erased (eff := .pureDet) (timing := .ditSafe)
    (retTys := [.int .w64]) rfl fun outs hRel _ => ?_
  rw [hIn] at hRel
  have hUm := (arm64RawRel_umulh cfg [.int .w64 a, .int .w64 b] outs).mp hRel
  rcases hUm with ⟨a', b', hEq, rfl⟩
  cases hEq
  dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]
  have hUmulh : ((a.zeroExtend 128 * b.zeroExtend 128) >>> 64).truncate 64 =
      BitVec.ofNat 64 ((a.toNat * b.toNat) / 2 ^ 64) := by
    apply BitVec.eq_of_toNat_eq
    have ha := a.isLt
    have hb := b.isLt
    have hmul : a.toNat * b.toNat < 2 ^ 128 := by
      calc a.toNat * b.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' ha hb
        _ = 2 ^ 128 := by decide
    simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (Nat.lt_trans ha (by decide : 2 ^ 64 < 2 ^ 128)),
      Nat.mod_eq_of_lt (Nat.lt_trans hb (by decide : 2 ^ 64 < 2 ^ 128)),
      Nat.mod_eq_of_lt hmul]
  rw [hUmulh]
  exact hCont

/-- General non-exiting erased-mode syscall stepper wrapping `arm64V4Arch_wpSyscall_of_reachesEffAt`. -/
theorem wpOps_syscall_erased {nrVar : VarId} {argVars : List VarId} {sc : SyscallId}
    (hWl : arm64SyscallContract.whitelist (envGet env nrVar).as64 = some sc) (hNonExit : sc.isExiting = false)
    (hReach : ∀ (onExit' : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop),
      (∀ o tr, onExit o tr → onExit' o tr) →
      ∀ (pc : BitVec 64) (rb : MachineRegs) (dq : Dfrac),
        pc.toNat % 4 = 0 → arm64SyscallRegsMatch (envGet env nrVar).as64 (envGetList env argVars) rb →
        ∃ (retVal : BitVec 64),
          ReachesEffAt onExit' pc (P ∗ arm64SyscallSite pc rb dq cfg.tlsBase) (pc + 4#64)
            (tpidrOwn dq cfg.tlsBase ∗ regsOwn { rb with x0 := retVal } ∗
              wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w64 retVal :: env) k)) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.syscall nrVar argVars :: rest) env k := by
  change P ⊢ wpOp arm64V4Arch .erased envCtx cfg ab onExit (.syscall nrVar argVars) env _
  rw [wpOp_syscall_erased_eq arm64V4Arch envCtx cfg ab onExit nrVar argVars env _]
  refine arm64V4Arch_wpSyscall_of_reachesEffAt hWl hNonExit fun onExit' hSub pc rb dq tr hAl hMatch => ?_
  obtain ⟨retVal, hStep⟩ := hReach onExit' hSub pc rb dq hAl hMatch
  exact ⟨retVal, tr, ReachesEffAt.conseq (by simp only [arm64SyscallLeakRes_erased]; sep_perm) hStep
    (by simp only [arm64DitInv, arm64SyscallLeakRes_erased]; sep_perm)⟩

/-- Disjunctive non-exiting erased-mode syscall stepper (for `SYS_brk` growth/failure). -/
theorem wpOps_syscall_erased_disj {nrVar : VarId} {argVars : List VarId} {sc : SyscallId}
    (hWl : arm64SyscallContract.whitelist (envGet env nrVar).as64 = some sc) (hNonExit : sc.isExiting = false)
    (hReach : ∀ (onExit' : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop),
      (∀ o tr, onExit o tr → onExit' o tr) →
      ∀ (pc : BitVec 64) (rb : MachineRegs) (dq : Dfrac),
        pc.toNat % 4 = 0 → arm64SyscallRegsMatch (envGet env nrVar).as64 (envGetList env argVars) rb →
        ReachesEff onExit' pc (P ∗ arm64SyscallSite pc rb dq cfg.tlsBase)
          (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ tpidrOwn dq cfg.tlsBase ∗
            ∃ₛ r : BitVec 64, regsOwn { rb with x0 := r } ∗
              wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w64 r :: env) k)) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.syscall nrVar argVars :: rest) env k := by
  change P ⊢ wpOp arm64V4Arch .erased envCtx cfg ab onExit (.syscall nrVar argVars) env _
  rw [wpOp_syscall_erased_eq arm64V4Arch envCtx cfg ab onExit nrVar argVars env _]
  dsimp only [arm64V4Arch, arm64WpSyscall]
  simp only [hWl, hNonExit, Bool.false_eq_true, ↓reduceIte, arm64SyscallLeakRes_erased, arm64DitInv]
  refine sepForall_intro fun pc => sepForall_intro fun rb => sepForall_intro fun dq => sepForall_intro fun tr => sepImp_intro ?_
  rw [sepConj_comm]
  refine pure_sepConj_elim_left fun ⟨hAl, hMatch⟩ => sepImp_intro (sepForall_intro fun onExit' => sepImp_intro ?_)
  rw [sepConj_comm]
  refine pure_sepConj_elim_left fun hSub => ?_
  have hWp := wpAtEff_of_reachesEff (hReach onExit' hSub pc rb dq hAl hMatch)
  refine Entails.trans (by sep_perm) (Entails.trans hWp (wpAtEff_mono fun pc' => ?_))
  refine Entails.trans (Q := ⌜pc' = pc + 4#64⌝ ∗ emp ∗ tpidrOwn dq cfg.tlsBase ∗
    (∃ₛ r : BitVec 64, regsOwn { rb with x0 := r } ∗
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w64 r :: env) k))
    (by sep_perm) ?_
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepExists_mono fun r => ?_)))
  exact Entails.trans (by sep_perm) (sepExists_intro _ tr)

/-- Erased-mode `SYS_brk` query (`reqBrk = 0` or `reqBrk < brkStart`) returning `curBrk`. -/
theorem wpOps_syscall_brk_query {nrVar x0Var : VarId} {restArgs : List VarId}
    {reqBrk brkStart curBrk : BitVec 64}
    (hNr : (envGet env nrVar).as64 = SYS_BRK)
    (hX0 : (envGet env x0Var).as64 = reqBrk)
    (hQuery : reqBrk = 0#64 ∨ reqBrk.ult brkStart = true)
    (hCont : (effErased ∗ brkOwn brkStart curBrk ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w64 curBrk :: env) k) :
    (effErased ∗ brkOwn brkStart curBrk ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.syscall nrVar (x0Var :: restArgs) :: rest) env k := by
  refine wpOps_syscall_erased (sc := .brk) (by rw [hNr]; decide) rfl fun onExit' _ pc rb dq hAl hMatch => ?_
  have hRb8 : rb.x8 = SYS_BRK := by rw [arm64SyscallRegsMatch_x8 hMatch, hNr]
  have hRb0 : rb.x0 = reqBrk := by
    have h0 := arm64SyscallRegsMatch_x0 hMatch (v := envGet env x0Var) rfl
    rw [h0, hX0]
  have hStep := step_sys_brk_query_eff (onExit := onExit') (pc := pc) (rb := rb)
    (brkStart := brkStart) (curBrk := curBrk) hAl hRb8 (by rw [hRb0]; exact hQuery)
  have hDup : effErased ⊢ effErased ∗ effErased := Entails.of_eq (pers_dup effErased)
  refine ⟨curBrk, ReachesEffAt.conseq ?_ (ReachesEffAt.frame (tpidrOwn dq cfg.tlsBase ∗ effErased ∗ P) hStep) ?_⟩
  · unfold arm64SyscallSite
    refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ hDup)) ?_
    refine Entails.trans
      (Q := (codeAt pc (leBytes32 svc0InstrWord) ∗ effErased ∗ (regsOwn rb ∗ brkOwn brkStart curBrk)) ∗
        (tpidrOwn dq cfg.tlsBase ∗ effErased ∗ P))
      (by sep_perm) ?_
    exact sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_left _ effErased_to_channels))
  · refine Entails.trans
      (Q := (tpidrOwn dq cfg.tlsBase ∗ regsOwn { rb with x0 := curBrk } ∗
          (effErased ∗ brkOwn brkStart curBrk ∗ P)) ∗
        (effectsIgnored ∗ ctTraceIgnored ∗ syscallTraceIgnored ∗ memCreditsUnbounded))
      (by sep_perm) ?_
    exact Entails.trans (sepConj_elim_left _ _) (sepConj_mono_right _ (sepConj_mono_right _ hCont))

/-- Erased-mode disjunctive `SYS_brk` grow/same-page at VA granularity `g`. -/
theorem wpOps_syscall_brk_at (g : VaGranularity) {nrVar x0Var : VarId} {restArgs : List VarId}
    {reqBrk brkStart curBrk : BitVec 64}
    (hNr : (envGet env nrVar).as64 = SYS_BRK)
    (hX0 : (envGet env x0Var).as64 = reqBrk)
    (hne0 : reqBrk ≠ 0#64)
    (hge_start : reqBrk.ult brkStart = false)
    (hnosh : Arm64.pageAlignUp curBrk.toNat ≤ Arm64.pageAlignUp reqBrk.toNat)
    (hgrow_slot : Arm64.pageAlignUp reqBrk.toNat - Arm64.pageAlignUp curBrk.toNat ≤ g.slotBytes)
    (hOk : let oldPage := Arm64.pageAlignUp curBrk.toNat
           let growBytes := Arm64.pageAlignUp reqBrk.toNat - oldPage
           (effErased ∗ brkOwn brkStart reqBrk ∗
             ptsToUninit (BitVec.ofNat 64 oldPage) growBytes ∗
             anonRange (BitVec.ofNat 64 oldPage) growBytes ∗ P) ⊢
             wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w64 reqBrk :: env) k)
    (hFail : let growBytes := Arm64.pageAlignUp reqBrk.toNat - Arm64.pageAlignUp curBrk.toNat
             (effErased ∗ brkOwn brkStart curBrk ∗ physMem growBytes ∗ vaSlotsAt g 2 ∗ P) ⊢
               wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w64 curBrk :: env) k) :
    let growBytes := Arm64.pageAlignUp reqBrk.toNat - Arm64.pageAlignUp curBrk.toNat
    (effErased ∗ brkOwn brkStart curBrk ∗ physMem growBytes ∗ vaSlotsAt g 2 ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.syscall nrVar (x0Var :: restArgs) :: rest) env k := by
  refine wpOps_syscall_erased_disj (sc := .brk) (by rw [hNr]; decide) rfl fun onExit' _ pc rb dq hAl hMatch => ?_
  have hRb8 : rb.x8 = SYS_BRK := by rw [arm64SyscallRegsMatch_x8 hMatch, hNr]
  have hRb0 : rb.x0 = reqBrk := by
    have h0 := arm64SyscallRegsMatch_x0 hMatch (v := envGet env x0Var) rfl
    rw [h0, hX0]
  have hStep := step_sys_brk_at_eff g (onExit := onExit') (pc := pc) (rb := rb)
    (brkStart := brkStart) (curBrk := curBrk) hAl hRb8
    (by rw [hRb0]; exact hne0) (by rw [hRb0]; exact hge_start)
    (by rw [hRb0]; exact hnosh) (by rw [hRb0]; exact hgrow_slot)
  rw [hRb0] at hStep
  have hDup : effErased ⊢ effErased ∗ effErased := Entails.of_eq (pers_dup effErased)
  refine ReachesEffAt.conseq ?_ (ReachesEffAt.frame (tpidrOwn dq cfg.tlsBase ∗ effErased ∗ P) hStep) ?_
  · unfold arm64SyscallSite
    refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ hDup)) ?_
    refine Entails.trans
      (Q := (codeAt pc (leBytes32 svc0InstrWord) ∗ effErased ∗
          (regsOwn rb ∗ brkOwn brkStart curBrk ∗
            physMem (Arm64.pageAlignUp reqBrk.toNat - Arm64.pageAlignUp curBrk.toNat) ∗
            vaSlotsAt g 2)) ∗
        (tpidrOwn dq cfg.tlsBase ∗ effErased ∗ P))
      (by sep_perm) ?_
    exact sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_left _ effErased_to_channels))
  · let oldPage := Arm64.pageAlignUp curBrk.toNat
    let growBytes := Arm64.pageAlignUp reqBrk.toNat - oldPage
    have hRbEq : { rb with x0 := reqBrk } = rb := by rw [← hRb0]
    refine Entails.trans
      (Q := (tpidrOwn dq cfg.tlsBase ∗
        (((regsOwn rb ∗ brkOwn brkStart reqBrk ∗
            ptsToUninit (BitVec.ofNat 64 oldPage) growBytes ∗
            anonRange (BitVec.ofNat 64 oldPage) growBytes) ∨ₛ
          (regsOwn { rb with x0 := curBrk } ∗ brkOwn brkStart curBrk ∗
            physMem growBytes ∗ vaSlotsAt g 2)) ∗ (effErased ∗ P))) ∗
        (effectsIgnored ∗ ctTraceIgnored ∗ syscallTraceIgnored ∗ memCreditsUnbounded))
      (by sep_perm) ?_
    refine Entails.trans (sepConj_elim_left _ _) (sepConj_mono_right _ ?_)
    rw [sepOr_sepConj_left]
    refine sepOr_elim ?_ ?_
    · refine Entails.trans ?_ (sepExists_intro _ reqBrk)
      rw [hRbEq]
      exact Entails.trans
        (Q := regsOwn rb ∗
          (effErased ∗ brkOwn brkStart reqBrk ∗
            ptsToUninit (BitVec.ofNat 64 oldPage) growBytes ∗
            anonRange (BitVec.ofNat 64 oldPage) growBytes ∗ P))
        (by sep_perm) (sepConj_mono_right _ hOk)
    · refine Entails.trans ?_ (sepExists_intro _ curBrk)
      exact Entails.trans
        (Q := regsOwn { rb with x0 := curBrk } ∗
          (effErased ∗ brkOwn brkStart curBrk ∗ physMem growBytes ∗ vaSlotsAt g 2 ∗ P))
        (by sep_perm) (sepConj_mono_right _ hFail)

end ErasedSteppers

/-! ## 7. Dead-Veneer Placement Transport Helpers -/

theorem relocSiteAt_some_mem_off {rs : List RelocSite} {off : Nat} {r : RelocSite}
    (h : relocSiteAt rs off = some r) : r ∈ rs ∧ r.offset = off := by
  induction rs with
  | nil => simp [relocSiteAt] at h
  | cons x xs ih =>
    simp only [relocSiteAt, List.find?] at h
    cases hx : (x.offset == off) with
    | true =>
      simp only [hx, Option.some.injEq] at h
      subst h
      exact ⟨List.Mem.head _, beq_iff_eq.mp hx⟩
    | false =>
      simp only [hx] at h
      have ⟨hm, ho⟩ := ih h
      exact ⟨List.Mem.tail _ hm, ho⟩

theorem codeAtomRealizesWords_congr (a1 a2 : CodeAtom) (pl1 pl2 : LinkPlacement)
    (base : BitVec 64)
    (hAdrp : ∀ off, relaxableAdrpAddAt a1 off = relaxableAdrpAddAt a2 off)
    (hGot : ∀ off, relaxableGotPairAt a1 off = relaxableGotPairAt a2 off)
    (hTls : ∀ off, relaxableTlsIePairAt a1 off = relaxableTlsIePairAt a2 off)
    (hAdrpPl : ∀ off rd r1, relaxableAdrpAddAt a1 off = some (rd, r1) →
      pl1.resolveTarget r1.target r1.addend = pl2.resolveTarget r1.target r1.addend)
    (hGotPl : ∀ off rd r1, relaxableGotPairAt a1 off = some (rd, r1) →
      pl1.targetBase r1.target = pl2.targetBase r1.target ∧
      pl1.gotSlot r1.target = pl2.gotSlot r1.target)
    (hTlsPl : ∀ off rd r1, relaxableTlsIePairAt a1 off = some (rd, r1) →
      pl1.targetBase r1.target = pl2.targetBase r1.target ∧
      pl1.gotSlot r1.target = pl2.gotSlot r1.target)
    (hSingle : ∀ pc off w0 wElf,
      (match relocSiteAt a1.relocs off with
       | none => wElf == w0
       | some r => singleRelocRealizesWord a1.id pl1 pc off w0 wElf r) =
      (match relocSiteAt a2.relocs off with
       | none => wElf == w0
       | some r => singleRelocRealizesWord a2.id pl2 pc off w0 wElf r))
    (n : Nat) : ∀ (off : Nat) (bs1 bs2 : List (BitVec 8)),
    codeAtomRealizesWords a1 pl1 base n off bs1 bs2 =
    codeAtomRealizesWords a2 pl2 base n off bs1 bs2 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro off bs1 bs2
    match n with
    | 0 => rfl
    | 1 =>
      simp only [codeAtomRealizesWords]
      exact hSingle _ _ _ _
    | k + 2 =>
      simp only [codeAtomRealizesWords, ← hAdrp off, ← hGot off, ← hTls off]
      cases hA : relaxableAdrpAddAt a1 off with
      | some p =>
        rcases p with ⟨rd, r1⟩
        simp only [hAdrpPl off rd r1 hA, ih k (by omega)]
      | none =>
        cases hG : relaxableGotPairAt a1 off with
        | some p =>
          rcases p with ⟨rd, r1⟩
          obtain ⟨h1, h2⟩ := hGotPl off rd r1 hG
          simp only [h1, h2, ih k (by omega)]
        | none =>
          cases hT : relaxableTlsIePairAt a1 off with
          | some p =>
            rcases p with ⟨rd, r1⟩
            obtain ⟨h1, h2⟩ := hTlsPl off rd r1 hT
            simp only [h1, h2, ih k (by omega)]
          | none =>
            dsimp only
            congr 1
            · exact hSingle _ _ _ _
            · exact ih (k + 1) (by omega) _ _ _

theorem codeAtomRealizesSlice_congr (a1 a2 : CodeAtom) (pl1 pl2 : LinkPlacement)
    (slice : List (BitVec 8))
    (hBytes : a1.bytes = a2.bytes) (hAlign : a1.align = a2.align)
    (hAddr : pl1.atomAddr a1.id = pl2.atomAddr a2.id)
    (hAll : a1.relocs.all (fun r => r.offset % 4 == 0 && decide (r.offset + 4 ≤ a2.bytes.length)) =
            a2.relocs.all (fun r => r.offset % 4 == 0 && decide (r.offset + 4 ≤ a2.bytes.length)))
    (hWords : codeAtomRealizesWords a1 pl1 (pl2.atomAddr a2.id) (a2.bytes.length / 4) 0 a2.bytes slice =
              codeAtomRealizesWords a2 pl2 (pl2.atomAddr a2.id) (a2.bytes.length / 4) 0 a2.bytes slice) :
    codeAtomRealizesSlice a1 pl1 slice = codeAtomRealizesSlice a2 pl2 slice := by
  unfold codeAtomRealizesSlice
  dsimp only
  rw [hAddr, hBytes, hAlign, hAll, hWords]

end

end VerifiedLibraries.Mallocng.ShallowHelpers
