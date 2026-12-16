/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Upper
public import ProofLib.Core.V4.Tactics
public import CaseStudies.Hashbrown.Proofs.Base
import ProofLib.Pure.Bytes
import ProofLib.Sep.Tactics
import ProofLib.Sep.Focus

/-!
# ProofLib V4 `Shallow` Bridges & Hashbrown Memory Abstractions (`ShallowHelpers`)

Local `ProofLib.V4.Shallow` glue for `CaseStudies/Hashbrown/Proofs/` (`Role::Proof`, `0 TCB`).
Sections 1–2 are general-purpose `Arm64AtomBridge` ↔ `Shallow` infrastructure (upstreaming
candidates for `ProofLib/Arm64/V4/` and `ProofLib/Core/V4/Shallow/`):

1. **`Arm64AtomBridge` (`NoTpidr[With]`) ↔ `RegionLiftTerm` bridges**:
   - `reaches_of_regionLiftTerm_noTpidr[_With]` (works directly after `Reaches.materialize_uninit`),
   - `abiCallOk_of_regionLiftTerm_noTpidr[_noAllocas]`,
   - `abiCallOk_of_regionLiftTerm_noTpidrWith[_noAllocas]`,
   - `reaches_materialize_flatSlab` & `reaches_materialize_tableBucketsOwn` (bridges `ptsToUninit`
     at `Reaches` entry into initialized `FlatSlab` / `Origins` without changing `Spec/` or `MapSpecs`).
2. **Shallow `.erased` WP steppers over `WorldState` (`Origins`) & `FlatFallback` (`FlatSlab`)**:
   - `wpOps_load_world`, `wpOps_store_world` (`interp_focus_{read,write}`),
   - `wpOps_load_flatSlab`, `wpOps_store_flatSlab` (`FlatSlab` direct load/store),
   - `world_malloc_carve`, `world_free_absorb`, `world_origin_to_flat` (`FlatFallback` ↔ `WorldState`),
   - `wpOps_call_world_summary` (`V4CallSpec.ofShallowSummaryAt` on `interpWorld`).
3. **Hashbrown `Origins` / `FlatSlab` / `CallSummary` representations**:
   - `rawMapHdrBytes`, `rawMapHdrOwn_eq_ptsTo`, `rawMapHdrBytes_take_{0,8,16,24}`,
   - `FlatSlabMatchesEntries`, `flatSlab_to_tableBucketsOwn`, `flatSlab_to_ptsToUninit`,
   - `memsetSummary`, `bytesEqSummary`, `stripPrefixSummary`.
-/

set_option autoImplicit false

namespace CaseStudies.Hashbrown.Shallow

open _root_.Arm64 _root_.Arm64.Process
open AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics
open ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open CaseStudies.Hashbrown CaseStudies.Hashbrown.Pure

public section

/-! ## 1. `AtomSep` `IpmLogic` Normalization, `sepPropState`, & `RegionLiftTerm` Bridges -/

private abbrev atomIpm : AtomSep.IPM.IpmLogic SepProp := AtomSep.IPM.instIpmLogicAtomSep

/-- `ShallowState` pairing `MemState` (`Origins`) with an arbitrary opaque `AtomSep.SepProp`
    user resource (`block`, `ta.Pool`, `stdoutStream`/`stderrStream`/`stdinStream`, `allocaRes`),
    framed automatically across `MemState` updates via `interpWorld_frame_mem`. -/
@[expose] def sepPropState : ShallowState SepProp SepProp where
  interpState := id

/-- Concrete `AtomSep` unfolding of `Shallow.interpWorld`. -/
@[simp] theorem interpWorld_atom_eq {U : Type} (stSpec : ShallowState U SepProp) (w : WorldState U) :
    interpWorld (L := AtomSep.IPM.instIpmLogicAtomSep) stSpec w =
      (interp (L := AtomSep.IPM.instIpmLogicAtomSep) w.mem ∗ stSpec.interpState w.user) := rfl

@[simp] theorem sepPropState_interp (P : SepProp) : sepPropState.interpState P = P := rfl

/-- Close a `∀ₛ rb', ⌜readCallConvRets cc rb' = rets⌝ -∗ post rb'` return postcondition. -/
theorem retPost_intro {cc : CallConv Arm64Loc} {rets : List Val} {P : SepProp}
    {post : MachineRegs → SepProp}
    (h : ∀ rb' : MachineRegs, readCallConvRets cc rb' = rets → P ⊢ post rb') :
    P ⊢ ∀ₛ rb' : MachineRegs, ⌜readCallConvRets cc rb' = rets⌝ -∗ post rb' :=
  sepForall_intro fun rb' => sepImp_intro (pure_sepConj_elim_right (h rb'))

/-- Low-level `Reaches` lift from `RegionLiftTerm` + `Arm64AbiLowerSoundTermNoTpidrWith`
    (composable with `Reaches.materialize_uninit` / `reaches_materialize_tableBucketsOwn`!). -/
theorem reaches_of_regionLiftTerm_noTpidrWith {U : Type}
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop}
    {fn : V4Fn} {stSpec : ShallowState U SepProp} {rv : RegionView}
    {rb : MachineRegs} {cap : Nat} {preP : SepProp} {postRb : MachineRegs → SepProp}
    {pre : (AllocaId → BitVec 64) → List Val → WorldState U → Prop}
    {exitPost : RegionPost U}
    (hEntry : rv.entry = fn.entry := by rfl)
    (hExits : rv.exits = [] := by rfl)
    (hsp : rb.sp.toNat % 16 = 0)
    (hcap : stackNeed ≤ cap)
    (hLower : Arm64AbiLowerSoundTermNoTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fn)
    (hPre : ∀ ab : AllocaId → BitVec 64, abPred ab →
      (preP ∗ allocaRes fn.allocas ab) ⊢
        ∃ₛ w : WorldState U, ⌜pre ab (readCallConvArgs cc rb) w⌝ ∗
          interpWorld (L := AtomSep.IPM.instIpmLogicAtomSep) stSpec w)
    (hLift : ∀ ab : AllocaId → BitVec 64, abPred ab →
      RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
        (fun rets => |==> (allocaRes fn.allocas ab ∗
          ∀ₛ rb' : MachineRegs, ⌜readCallConvRets cc rb' = rets⌝ -∗ postRb rb'))
        (fun rets => |==> (allocaRes fn.allocas ab ∗
          ∀ₛ rb' : MachineRegs, ⌜readCallConvRets cc rb' = rets⌝ -∗ postRb rb'))
        (fun out _ => onExit out) stSpec rv (pre ab) exitPost) :
    Reaches onExit entry (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ preP)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp cap ∗ postRb rb') := by
  let args := readCallConvArgs cc rb
  let post : List Val → SepProp :=
    fun rets => ∀ₛ rb' : MachineRegs, ⌜readCallConvRets cc rb' = rets⌝ -∗ postRb rb'
  obtain ⟨ab, hAb, hReach⟩ := hLower 0#64 rb cap post post hsp hcap
  have hWp : (preP ∗ allocaRes fn.allocas ab) ⊢
      wpFnTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
        (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
        (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
        (fun out _ => onExit out) args := by
    refine Entails.trans (hPre ab hAb) (sepExists_elim fun w => pure_sepConj_elim_left fun hPreW => ?_)
    have hBase : (interpWorld (L := atomIpm) stSpec w ∗ emp) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
          (fun out _ => onExit out) args :=
      wpFnTerm_of_regionLiftTerm hEntry hExits (hLift ab hAb) hPreW (F := emp)
    exact Entails.trans (Entails.of_eq (sepConj_emp _).symm) hBase
  refine Reaches.conseq
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro hWp))))
    (fun pc' => sepConj_mono_right _ (sepExists_mono fun rb' =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))) hReach
  refine sepOr_elim ?_ ?_ <;>
    exact Entails.trans (sepForall_elim _ rb')
      (Entails.trans (Entails.of_eq (sepConj_emp _).symm)
        (Entails.trans (sepConj_mono_right _ (pure_intro rfl)) (sepImp_elim (Entails.refl _))))

/-- Low-level `Reaches` lift from `RegionLiftTerm` + `Arm64AbiLowerSoundTermNoTpidr` (keeping `|==>`
    on `post` when `fn.allocas = []` so `flatSlab_to_tableBucketsOwn` / `flatSlab_to_ptsToUninit`
    work directly at `Term.ret`). -/
theorem reaches_of_regionLiftTerm_noTpidr_bupd {U : Type}
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {fn : V4Fn} {stSpec : ShallowState U SepProp} {rv : RegionView}
    {rb : MachineRegs} {cap : Nat} {preP : SepProp} {postRb : MachineRegs → SepProp}
    {pre : List Val → WorldState U → Prop} {exitPost : RegionPost U}
    (hAlloc : fn.allocas = [] := by rfl)
    (hEntry : rv.entry = fn.entry := by rfl)
    (hExits : rv.exits = [] := by rfl)
    (hsp : rb.sp.toNat % 16 = 0)
    (hcap : stackNeed ≤ cap)
    (hLower : Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx cc stackNeed flavor fn)
    (hPre : preP ⊢ ∃ₛ w : WorldState U, ⌜pre (readCallConvArgs cc rb) w⌝ ∗
      interpWorld (L := AtomSep.IPM.instIpmLogicAtomSep) stSpec w)
    (hLift : ∀ ab : AllocaId → BitVec 64,
      RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
        (fun rets => |==> (∀ₛ rb' : MachineRegs, ⌜readCallConvRets cc rb' = rets⌝ -∗ postRb rb'))
        (fun rets => |==> (∀ₛ rb' : MachineRegs, ⌜readCallConvRets cc rb' = rets⌝ -∗ postRb rb'))
        (fun out _ => onExit out) stSpec rv pre exitPost) :
    Reaches onExit entry (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ preP)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp cap ∗ postRb rb') := by
  have hLowerWith : Arm64AbiLowerSoundTermNoTpidrWith onExit entry ctx envCtx cc stackNeed flavor
      (fun _ => True) fn := fun tp rb' cap' post tailPost hsp' hcap' => by
    obtain ⟨ab, hR⟩ := hLower tp rb' cap' post tailPost hsp' hcap'
    exact ⟨ab, trivial, hR⟩
  refine reaches_of_regionLiftTerm_noTpidrWith (pre := fun _ => pre) (exitPost := exitPost)
    hEntry hExits hsp hcap hLowerWith
    (fun ab _ => by rw [hAlloc, allocaRes_nil, sepConj_emp]; exact hPre)
    (fun ab _ => ?_)
  rw [hAlloc, allocaRes_nil]
  intro args w F hP _
  have hEmpty : ∀ b a' w', b ∈ rv.exits → exitPost b a' w' →
      arm64V4Arch.logic.Entails (arm64V4Arch.logic.sepConj (interpWorld stSpec w') F)
        (wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
          (fun rets => |==> (∀ₛ rb', ⌜readCallConvRets cc rb' = rets⌝ -∗ postRb rb'))
          (fun rets => |==> (∀ₛ rb', ⌜readCallConvRets cc rb' = rets⌝ -∗ postRb rb'))
          (fun out _ => onExit out) b a') := by
    intro b _ _ hb; rw [hExits] at hb; cases hb
  have hStep : (interpWorld (L := atomIpm) stSpec w ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
        (fun rets => |==> (∀ₛ rb', ⌜readCallConvRets cc rb' = rets⌝ -∗ postRb rb'))
        (fun rets => |==> (∀ₛ rb', ⌜readCallConvRets cc rb' = rets⌝ -∗ postRb rb'))
        (fun out _ => onExit out) rv.entry args :=
    hLift ab args w F hP hEmpty
  exact Entails.trans hStep
    (wpBlockTerm_mono arm64V4Arch .erased envCtx _ fn ab
      (fun _ => by rw [emp_sepConj]; exact Entails.refl _)
      (fun _ => by rw [emp_sepConj]; exact Entails.refl _)
      (fun _ _ h => h) rv.entry args)

/-- Lift a whole-function `RegionLiftTerm` + `Arm64AbiLowerSoundTermNoTpidr` (when `fn.allocas = []`)
    directly into any `AbiSpec`, eliminating `V4CallSpec` wrappers, `SepNoTpidr`, `allocaRes []`,
    and `|==>`. -/
theorem abiCallOk_of_regionLiftTerm_noTpidr_noAllocas {U : Type}
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {fn : V4Fn} {abiSpec : AbiSpec} {stSpec : ShallowState U SepProp}
    {rv : RegionView} {pre : MachineRegs → List Val → WorldState U → Prop}
    {exitPost : RegionPost U}
    (hAlloc : fn.allocas = [] := by rfl)
    (hEntry : rv.entry = fn.entry := by rfl)
    (hExits : rv.exits = [] := by rfl)
    (hStack : stackNeed ≤ abiSpec.stackNeed)
    (hLower : Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx cc stackNeed flavor fn)
    (hPre : ∀ rb : MachineRegs,
      abiSpec.pre rb ⊢ ∃ₛ w : WorldState U, ⌜pre rb (readCallConvArgs cc rb) w⌝ ∗
        interpWorld (L := AtomSep.IPM.instIpmLogicAtomSep) stSpec w)
    (hLift : ∀ (rb : MachineRegs) (ab : AllocaId → BitVec 64),
      RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
        (fun rets => ∀ₛ rb' : MachineRegs, ⌜readCallConvRets cc rb' = rets⌝ -∗ abiSpec.post rb rb')
        (fun rets => ∀ₛ rb' : MachineRegs, ⌜readCallConvRets cc rb' = rets⌝ -∗ abiSpec.post rb rb')
        (fun out _ => onExit out) stSpec rv (pre rb) exitPost) :
    AbiCallOk onExit entry ctx abiSpec flavor := by
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  refine reaches_of_regionLiftTerm_noTpidr_bupd (pre := pre rb) (exitPost := exitPost)
    hAlloc hEntry hExits hsp (Nat.le_trans hStack hcap) hLower (hPre rb) fun ab => ?_
  intro args w F hP _
  have hEmpty : ∀ b a' w', b ∈ rv.exits → exitPost b a' w' →
      arm64V4Arch.logic.Entails (arm64V4Arch.logic.sepConj (interpWorld stSpec w') F)
        (wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
          (fun rets => ∀ₛ rb', ⌜readCallConvRets cc rb' = rets⌝ -∗ abiSpec.post rb rb')
          (fun rets => ∀ₛ rb', ⌜readCallConvRets cc rb' = rets⌝ -∗ abiSpec.post rb rb')
          (fun out _ => onExit out) b a') := by
    intro b _ _ hb; rw [hExits] at hb; cases hb
  have hStep : (interpWorld (L := atomIpm) stSpec w ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
        (fun rets => ∀ₛ rb', ⌜readCallConvRets cc rb' = rets⌝ -∗ abiSpec.post rb rb')
        (fun rets => ∀ₛ rb', ⌜readCallConvRets cc rb' = rets⌝ -∗ abiSpec.post rb rb')
        (fun out _ => onExit out) rv.entry args :=
    hLift rb ab args w F hP hEmpty
  exact Entails.trans hStep
    (wpBlockTerm_mono arm64V4Arch .erased envCtx _ fn ab
      (fun _ => bupd_intro _) (fun _ => bupd_intro _) (fun _ _ h => h) rv.entry args)

/-- Lift a whole-function `RegionLiftTerm` + `Arm64AbiLowerSoundTermNoTpidrWith` directly into
    any `AbiSpec` (exposing `abPred ab` and threading `allocaRes fn.allocas ab`). -/
theorem abiCallOk_of_regionLiftTerm_noTpidrWith {U : Type}
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop}
    {fn : V4Fn} {abiSpec : AbiSpec} {stSpec : ShallowState U SepProp}
    {rv : RegionView}
    {pre : MachineRegs → (AllocaId → BitVec 64) → List Val → WorldState U → Prop}
    {exitPost : RegionPost U}
    (hEntry : rv.entry = fn.entry := by rfl)
    (hExits : rv.exits = [] := by rfl)
    (hStack : stackNeed ≤ abiSpec.stackNeed)
    (hLower : Arm64AbiLowerSoundTermNoTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fn)
    (hPre : ∀ (rb : MachineRegs) (ab : AllocaId → BitVec 64), abPred ab →
      (abiSpec.pre rb ∗ allocaRes fn.allocas ab) ⊢
        ∃ₛ w : WorldState U, ⌜pre rb ab (readCallConvArgs cc rb) w⌝ ∗
          interpWorld (L := AtomSep.IPM.instIpmLogicAtomSep) stSpec w)
    (hLift : ∀ (rb : MachineRegs) (ab : AllocaId → BitVec 64), abPred ab →
      RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
        (fun rets => |==> (allocaRes fn.allocas ab ∗
          ∀ₛ rb' : MachineRegs, ⌜readCallConvRets cc rb' = rets⌝ -∗ abiSpec.post rb rb'))
        (fun rets => |==> (allocaRes fn.allocas ab ∗
          ∀ₛ rb' : MachineRegs, ⌜readCallConvRets cc rb' = rets⌝ -∗ abiSpec.post rb rb'))
        (fun out _ => onExit out) stSpec rv (pre rb ab) exitPost) :
    AbiCallOk onExit entry ctx abiSpec flavor := by
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  exact reaches_of_regionLiftTerm_noTpidrWith hEntry hExits hsp (Nat.le_trans hStack hcap)
    hLower (hPre rb) (hLift rb)

/-- Lift a whole-function `RegionLiftTerm` + `Arm64AbiLowerSoundTermNoTpidrWith` when `fn.allocas = []`
    directly into any `AbiSpec` (zero `allocaRes []`, zero `|==>`, exposes `abPred ab`). -/
theorem abiCallOk_of_regionLiftTerm_noTpidrWith_noAllocas {U : Type}
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop}
    {fn : V4Fn} {abiSpec : AbiSpec} {stSpec : ShallowState U SepProp}
    {rv : RegionView}
    {pre : MachineRegs → List Val → WorldState U → Prop}
    {exitPost : RegionPost U}
    (hAlloc : fn.allocas = [] := by rfl)
    (hEntry : rv.entry = fn.entry := by rfl)
    (hExits : rv.exits = [] := by rfl)
    (hStack : stackNeed ≤ abiSpec.stackNeed)
    (hLower : Arm64AbiLowerSoundTermNoTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fn)
    (hPre : ∀ rb : MachineRegs,
      abiSpec.pre rb ⊢ ∃ₛ w : WorldState U, ⌜pre rb (readCallConvArgs cc rb) w⌝ ∗
        interpWorld (L := AtomSep.IPM.instIpmLogicAtomSep) stSpec w)
    (hLift : ∀ (rb : MachineRegs) (ab : AllocaId → BitVec 64), abPred ab →
      RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
        (fun rets => ∀ₛ rb' : MachineRegs, ⌜readCallConvRets cc rb' = rets⌝ -∗ abiSpec.post rb rb')
        (fun rets => ∀ₛ rb' : MachineRegs, ⌜readCallConvRets cc rb' = rets⌝ -∗ abiSpec.post rb rb')
        (fun out _ => onExit out) stSpec rv (pre rb) exitPost) :
    AbiCallOk onExit entry ctx abiSpec flavor := by
  refine abiCallOk_of_regionLiftTerm_noTpidrWith (pre := fun rb _ => pre rb) (exitPost := exitPost)
    hEntry hExits hStack hLower
    (fun rb ab _ => by rw [hAlloc, allocaRes_nil, sepConj_emp]; exact hPre rb)
    (fun rb ab hAb => ?_)
  intro args w F hP _
  have hEmpty : ∀ b a' w', b ∈ rv.exits → exitPost b a' w' →
      arm64V4Arch.logic.Entails (arm64V4Arch.logic.sepConj (interpWorld stSpec w') F)
        (wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
          (fun rets => ∀ₛ rb', ⌜readCallConvRets cc rb' = rets⌝ -∗ abiSpec.post rb rb')
          (fun rets => ∀ₛ rb', ⌜readCallConvRets cc rb' = rets⌝ -∗ abiSpec.post rb rb')
          (fun out _ => onExit out) b a') := by
    intro b _ _ hb; rw [hExits] at hb; cases hb
  have hStep : (interpWorld (L := atomIpm) stSpec w ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
        (fun rets => ∀ₛ rb', ⌜readCallConvRets cc rb' = rets⌝ -∗ abiSpec.post rb rb')
        (fun rets => ∀ₛ rb', ⌜readCallConvRets cc rb' = rets⌝ -∗ abiSpec.post rb rb')
        (fun out _ => onExit out) rv.entry args :=
    hLift rb ab hAb args w F hP hEmpty
  exact Entails.trans hStep
    (wpBlockTerm_mono arm64V4Arch .erased envCtx _ fn ab
      (fun rets => by rw [hAlloc, allocaRes_nil, emp_sepConj]; exact bupd_intro _)
      (fun rets => by rw [hAlloc, allocaRes_nil, emp_sepConj]; exact bupd_intro _)
      (fun _ _ h => h) rv.entry args)

/-! ## 2. Shallow `.erased` WP Steppers over `WorldState` (`Origins`) & `FlatFallback` (`FlatSlab`) -/

/-- Length of `st.readSlice s` when `Resolves st.origins addr n s` and `st.WellSized`. -/
theorem readSlice_length_of_resolves {st : MemState} {addr : BitVec 64} {n : Nat} {s : Slice}
    (hRes : Resolves st.origins addr n s) (hWs : st.WellSized) :
    (st.readSlice s).length = n := by
  rcases hRes with ⟨hlen, o, ho, _, hbound, _⟩
  have hbs := hWs s.origin o ho
  unfold MemState.readSlice
  simp only [List.length_take, List.length_drop, hbs]
  omega

/-- Step a V4 `.load` directly against an `Origins` slice inside `interpWorld stSpec w ∗ F`. -/
theorem wpOps_load_world {U : Type} {stSpec : ShallowState U SepProp}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {wMem : MemW} {addrVar : VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp} {w : WorldState U} {F : SepProp}
    {addr : BitVec 64} {s : Slice} {o : Origin}
    (hAddr : (envGet env addrVar).as64 = addr)
    (ho : w.mem.origins[s.origin]? = some (some o))
    (hRes : Resolves w.mem.origins addr wMem.bytes s)
    (hWs : w.mem.WellSized)
    (hCont : (interpWorld (L := AtomSep.IPM.instIpmLogicAtomSep) stSpec w ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
        (Val.decodeLE wMem (w.mem.readSlice s) :: env) k) :
    (interpWorld (L := AtomSep.IPM.instIpmLogicAtomSep) stSpec w ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load wMem addrVar :: rest) env k := by
  have hFoc : interp (L := atomIpm) w.mem ⊢
      ptsTo addr o.kind.dq (w.mem.readSlice s) ∗
        (ptsTo addr o.kind.dq (w.mem.readSlice s) -∗ interp (L := atomIpm) w.mem) :=
    interp_focus_read (L := atomIpm) ho hRes hWs
  have hLen : (w.mem.readSlice s).length = wMem.bytes :=
    readSlice_length_of_resolves hRes hWs
  rw [interpWorld_atom_eq] at hCont ⊢
  refine Entails.trans (sepConj_mono_left F (sepConj_mono_left (stSpec.interpState w.user) hFoc)) ?_
  refine Entails.trans (Q := ptsTo addr o.kind.dq (w.mem.readSlice s) ∗
      ((ptsTo addr o.kind.dq (w.mem.readSlice s) -∗ interp (L := atomIpm) w.mem) ∗
        stSpec.interpState w.user ∗ F)) (by sep_perm) ?_
  refine wpOps_load_ptsTo_erased (A := arm64V4Arch) hAddr hLen ?_
  change (ptsTo addr o.kind.dq (w.mem.readSlice s) ∗
      ((ptsTo addr o.kind.dq (w.mem.readSlice s) -∗ interp (L := atomIpm) w.mem) ∗
        stSpec.interpState w.user ∗ F)) ⊢ _
  refine Entails.trans ?_ hCont
  refine Entails.trans (Q := ((ptsTo addr o.kind.dq (w.mem.readSlice s) -∗ interp (L := atomIpm) w.mem) ∗
      ptsTo addr o.kind.dq (w.mem.readSlice s)) ∗
      stSpec.interpState w.user ∗ F) (by sep_perm) ?_
  refine Entails.trans (sepConj_mono_left _ (sepImp_elim (Entails.refl _))) ?_
  sep_perm

/-- Step a V4 `.store` directly against a `.mut` `Origins` slice inside `interpWorld stSpec w ∗ F`,
    updating `w` to `w.withMem (w.mem.writeSlice s (Val.encodeLE wMem (envGet env valVar)))`. -/
theorem wpOps_store_world {U : Type} {stSpec : ShallowState U SepProp}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {wMem : MemW} {addrVar valVar : VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp} {w : WorldState U} {F : SepProp}
    {addr : BitVec 64} {s : Slice}
    (hAddr : (envGet env addrVar).as64 = addr)
    (hWr : Writable w.mem.origins s)
    (hRes : Resolves w.mem.origins addr wMem.bytes s)
    (hWs : w.mem.WellSized)
    (hCont : (interpWorld (L := AtomSep.IPM.instIpmLogicAtomSep) stSpec
        (w.withMem (w.mem.writeSlice s (Val.encodeLE wMem (envGet env valVar)))) ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (interpWorld (L := AtomSep.IPM.instIpmLogicAtomSep) stSpec w ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store wMem addrVar valVar :: rest) env k := by
  have hFoc : interp (L := atomIpm) w.mem ⊢
      ptsTo addr .full (w.mem.readSlice s) ∗
        (∀ₛ newBs : Bytes, ⌜newBs.length = wMem.bytes⌝ -∗ ptsTo addr .full newBs -∗
          interp (L := atomIpm) (w.mem.writeSlice s newBs)) :=
    interp_focus_write (L := atomIpm) hWr hRes hWs
  have hLenOld : (w.mem.readSlice s).length = wMem.bytes :=
    readSlice_length_of_resolves hRes hWs
  have hLenNew : (Val.encodeLE wMem (envGet env valVar)).length = wMem.bytes :=
    Val.encodeLE_length wMem _
  rw [interpWorld_atom_eq] at hCont ⊢
  refine Entails.trans (sepConj_mono_left F (sepConj_mono_left (stSpec.interpState w.user) hFoc)) ?_
  refine Entails.trans (Q := ptsTo addr .full (w.mem.readSlice s) ∗
      ((∀ₛ newBs : Bytes, ⌜newBs.length = wMem.bytes⌝ -∗ ptsTo addr .full newBs -∗
          interp (L := atomIpm) (w.mem.writeSlice s newBs)) ∗
        stSpec.interpState w.user ∗ F)) (by sep_perm) ?_
  refine wpOps_store_full_erased (A := arm64V4Arch) hAddr hLenOld ?_
  let newBs := Val.encodeLE wMem (envGet env valVar)
  change (ptsTo addr .full newBs ∗
      ((∀ₛ bs : Bytes, ⌜bs.length = wMem.bytes⌝ -∗ ptsTo addr .full bs -∗
          interp (L := atomIpm) (w.mem.writeSlice s bs)) ∗
        stSpec.interpState w.user ∗ F)) ⊢ _
  refine Entails.trans ?_ hCont
  refine Entails.trans (Q :=
      ((∀ₛ bs : Bytes, ⌜bs.length = wMem.bytes⌝ -∗ ptsTo addr .full bs -∗
          interp (L := atomIpm) (w.mem.writeSlice s bs)) ∗ ptsTo addr .full newBs) ∗
      stSpec.interpState w.user ∗ F) (by sep_perm) ?_
  refine Entails.trans (Q := interp (L := atomIpm) (w.mem.writeSlice s newBs) ∗
      stSpec.interpState w.user ∗ F) (sepConj_mono_left _ ?_) ?_
  · refine Entails.trans (sepConj_mono_left _ (sepForall_elim _ newBs)) ?_
    refine Entails.trans (sepConj_mono_left _
        (Entails.trans (Entails.of_eq (sepConj_emp _).symm)
          (Entails.trans (sepConj_mono_right _ (pure_intro hLenNew)) (sepImp_elim (Entails.refl _))))) ?_
    exact sepImp_elim (Entails.refl _)
  · change (interp (L := atomIpm) (w.mem.writeSlice s newBs) ∗ stSpec.interpState w.user ∗ F) ⊢
      ((interp (L := atomIpm) (w.mem.writeSlice s newBs) ∗ stSpec.interpState w.user) ∗ F)
    sep_perm

/-- Step a V4 `.call` to a `V4CallSpec.ofShallowSummaryAt` callee directly on `interpWorld stSpec w ∗ F`,
    framing `w.user`, `F`, and all untouched origins in `w.mem` by `rfl`. -/
theorem wpOps_call_world_summary {U : Type} {stSpec : ShallowState U SepProp}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {sym : SymId} {cc : CallConvId} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp} {w : WorldState U} {F : SepProp}
    {S : CallSummary RegWidth} {σ : List Slice}
    (hCall : envCtx.calls sym cc (V4CallSpec.ofShallowSummaryAt cc S w.mem σ))
    (hInst : InstOk w.mem S σ)
    (hPre : S.pre (envGetList env argVars) (sliceExtents w.mem.origins σ) (σ.map w.mem.readSlice))
    (hCont : ∀ (rets : List Val) (outs : List Bytes) (fresh : List (Origin × Bytes)),
      S.post (envGetList env argVars) (sliceExtents w.mem.origins σ) (σ.map w.mem.readSlice)
        rets outs fresh →
      (interpWorld (L := AtomSep.IPM.instIpmLogicAtomSep) stSpec
        (w.withMem (w.mem.applyCall S.params σ outs S.consumed fresh)) ∗ F) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (rets.reverse ++ env) k) :
    (interpWorld (L := AtomSep.IPM.instIpmLogicAtomSep) stSpec w ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.call sym cc argVars :: rest) env k := by
  refine wpOps_call_erased_rule arm64V4Arch envCtx cfg ab onExit hCall
    (F := stSpec.interpState w.user ∗ F) ?_ fun rets => ?_
  · change (interpWorld (L := atomIpm) stSpec w ∗ F) ⊢
      ((⌜InstOk w.mem S σ ∧ S.pre (envGetList env argVars) (sliceExtents w.mem.origins σ)
          (σ.map w.mem.readSlice)⌝ ∗ interp (L := atomIpm) w.mem) ∗
        (stSpec.interpState w.user ∗ F))
    rw [interpWorld_atom_eq]
    refine Entails.trans (Q := interp (L := atomIpm) w.mem ∗ (stSpec.interpState w.user ∗ F))
      (by sep_perm) ?_
    exact sepConj_mono_left _ (pure_sepConj_intro_left ⟨hInst, hPre⟩ (Entails.refl _))
  · change ((∃ₛ outs : List Bytes, ∃ₛ fresh : List (Origin × Bytes),
        ⌜S.post (envGetList env argVars) (sliceExtents w.mem.origins σ)
          (σ.map w.mem.readSlice) rets outs fresh⌝ ∗
        interp (L := atomIpm) (w.mem.applyCall S.params σ outs S.consumed fresh)) ∗
        (stSpec.interpState w.user ∗ F)) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (rets.reverse ++ env) k
    rw [sepExists_sepConj_left]; refine sepExists_elim fun outs => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun fresh => ?_
    refine Entails.trans (Q := ⌜S.post (envGetList env argVars) (sliceExtents w.mem.origins σ)
        (σ.map w.mem.readSlice) rets outs fresh⌝ ∗
        (interpWorld (L := atomIpm) stSpec
          (w.withMem (w.mem.applyCall S.params σ outs S.consumed fresh)) ∗ F))
      (by rw [interpWorld_atom_eq]; sep_perm) ?_
    exact pure_sepConj_elim_left (hCont rets outs fresh)

/-- Step a V4 `.load` directly against a `FlatSlab` (`FlatFallback`) at offset `off`. -/
theorem wpOps_load_flatSlab {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {wMem : MemW} {addrVar : VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp} {s : FlatSlab} {F : SepProp}
    {off : Nat}
    (hAddr : (envGet env addrVar).as64 = s.base + BitVec.ofNat 64 off)
    (hBound : off + wMem.bytes ≤ s.len)
    (hCont : (s.interp (L := AtomSep.IPM.instIpmLogicAtomSep) ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
        (Val.decodeLE wMem (s.mem.readBytes (s.base + BitVec.ofNat 64 off) wMem.bytes) :: env) k) :
    (s.interp (L := AtomSep.IPM.instIpmLogicAtomSep) ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load wMem addrVar :: rest) env k := by
  have hCarve : s.interp (L := atomIpm) =
      ((s.carve off wMem.bytes hBound).1.interp (L := atomIpm) ∗
        ((s.carve off wMem.bytes hBound).2.1.interp (L := atomIpm) ∗
          (s.carve off wMem.bytes hBound).2.2.interp (L := atomIpm))) :=
    FlatSlab.interp_carve_eq (L := atomIpm) s off wMem.bytes hBound
  have hMid : (s.carve off wMem.bytes hBound).2.1.interp (L := atomIpm) =
      ptsTo (s.base + BitVec.ofNat 64 off) .full
        (s.mem.readBytes (s.base + BitVec.ofNat 64 off) wMem.bytes) := rfl
  have hLen : (s.mem.readBytes (s.base + BitVec.ofNat 64 off) wMem.bytes).length = wMem.bytes :=
    FlatMap.readBytes_length _ _ _
  refine Entails.trans (sepConj_mono_left F (Entails.of_eq hCarve)) ?_
  rw [hMid]
  refine Entails.trans (Q := ptsTo (s.base + BitVec.ofNat 64 off) .full
        (s.mem.readBytes (s.base + BitVec.ofNat 64 off) wMem.bytes) ∗
      (((s.carve off wMem.bytes hBound).1.interp (L := atomIpm) ∗
        (s.carve off wMem.bytes hBound).2.2.interp (L := atomIpm)) ∗ F))
    (by sep_perm) ?_
  refine wpOps_load_ptsTo_erased (A := arm64V4Arch) hAddr hLen ?_
  change (ptsTo (s.base + BitVec.ofNat 64 off) .full
        (s.mem.readBytes (s.base + BitVec.ofNat 64 off) wMem.bytes) ∗
      (((s.carve off wMem.bytes hBound).1.interp (L := atomIpm) ∗
        (s.carve off wMem.bytes hBound).2.2.interp (L := atomIpm)) ∗ F)) ⊢ _
  refine Entails.trans ?_ hCont
  refine Entails.trans ?_ (sepConj_mono_left F (Entails.of_eq hCarve.symm))
  rw [hMid]; sep_perm

/-- Step a V4 `.store` directly against a `FlatSlab` (`FlatFallback`) at offset `off`, producing
    `(s.writeRange off (Val.encodeLE wMem (envGet env valVar))).interp`. -/
theorem wpOps_store_flatSlab {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {wMem : MemW} {addrVar valVar : VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp} {s : FlatSlab} {F : SepProp}
    {off : Nat}
    (hAddr : (envGet env addrVar).as64 = s.base + BitVec.ofNat 64 off)
    (hBound : off + wMem.bytes ≤ s.len)
    (hCont : ((s.writeRange off (Val.encodeLE wMem (envGet env valVar))).interp
        (L := AtomSep.IPM.instIpmLogicAtomSep) ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (s.interp (L := AtomSep.IPM.instIpmLogicAtomSep) ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store wMem addrVar valVar :: rest) env k := by
  let newBs := Val.encodeLE wMem (envGet env valVar)
  have hNewLen : newBs.length = wMem.bytes := Val.encodeLE_length wMem _
  have hCarve : s.interp (L := atomIpm) =
      ((s.carve off wMem.bytes hBound).1.interp (L := atomIpm) ∗
        ((s.carve off wMem.bytes hBound).2.1.interp (L := atomIpm) ∗
          (s.carve off wMem.bytes hBound).2.2.interp (L := atomIpm))) :=
    FlatSlab.interp_carve_eq (L := atomIpm) s off wMem.bytes hBound
  have hMid : (s.carve off wMem.bytes hBound).2.1.interp (L := atomIpm) =
      ptsTo (s.base + BitVec.ofNat 64 off) .full
        (s.mem.readBytes (s.base + BitVec.ofNat 64 off) wMem.bytes) := rfl
  have hLenOld : (s.mem.readBytes (s.base + BitVec.ofNat 64 off) wMem.bytes).length = wMem.bytes :=
    FlatMap.readBytes_length _ _ _
  refine Entails.trans (sepConj_mono_left F (Entails.of_eq hCarve)) ?_
  rw [hMid]
  refine Entails.trans (Q := ptsTo (s.base + BitVec.ofNat 64 off) .full
        (s.mem.readBytes (s.base + BitVec.ofNat 64 off) wMem.bytes) ∗
      (((s.carve off wMem.bytes hBound).1.interp (L := atomIpm) ∗
        (s.carve off wMem.bytes hBound).2.2.interp (L := atomIpm)) ∗ F))
    (by sep_perm) ?_
  refine wpOps_store_full_erased (A := arm64V4Arch) hAddr hLenOld ?_
  change (ptsTo (s.base + BitVec.ofNat 64 off) .full newBs ∗
      (((s.carve off wMem.bytes hBound).1.interp (L := atomIpm) ∗
        (s.carve off wMem.bytes hBound).2.2.interp (L := atomIpm)) ∗ F)) ⊢ _
  refine Entails.trans ?_ hCont
  have hReass :
      ((s.carve off wMem.bytes hBound).1.interp (L := atomIpm) ∗
        (ptsTo (s.base + BitVec.ofNat 64 off) .full newBs ∗
          (s.carve off wMem.bytes hBound).2.2.interp (L := atomIpm))) =
      (s.writeRange off newBs).interp (L := atomIpm) := by
    have hSuf : (s.carve off wMem.bytes hBound).1.base +
        BitVec.ofNat 64 ((s.carve off wMem.bytes hBound).1.len + newBs.length) =
        (s.carve off wMem.bytes hBound).2.2.base := by
      simp [FlatSlab.carve, hNewLen]
    have hNw : (s.carve off wMem.bytes hBound).1.base.toNat +
        ((s.carve off wMem.bytes hBound).1.len + newBs.length +
          (s.carve off wMem.bytes hBound).2.2.len) ≤ 2 ^ 64 := by
      simp only [FlatSlab.carve]; have := s.noWrap; omega
    have hAbs :
        ((s.carve off wMem.bytes hBound).1.interp (L := atomIpm) ∗
          (ptsTo (s.base + BitVec.ofNat 64 off) .full newBs ∗
            (s.carve off wMem.bytes hBound).2.2.interp (L := atomIpm))) =
        ((s.carve off wMem.bytes hBound).1.absorb newBs
          (s.carve off wMem.bytes hBound).2.2 hSuf hNw).interp (L := atomIpm) :=
      FlatSlab.interp_absorb_eq (L := atomIpm)
        (s.carve off wMem.bytes hBound).1 newBs (s.carve off wMem.bytes hBound).2.2 hSuf hNw
    rw [hAbs]
    unfold FlatSlab.interp
    have hBaseEq : ((s.carve off wMem.bytes hBound).1.absorb newBs
        (s.carve off wMem.bytes hBound).2.2 hSuf hNw).base = (s.writeRange off newBs).base := rfl
    have hBytesEq : ((s.carve off wMem.bytes hBound).1.absorb newBs
        (s.carve off wMem.bytes hBound).2.2 hSuf hNw).toBytes = (s.writeRange off newBs).toBytes := by
      rw [FlatSlab.toBytes_absorb, FlatSlab.toBytes_writeRange s off newBs (by omega)]
      unfold spliceBytes FlatSlab.toBytes FlatSlab.carve
      dsimp only
      rw [hNewLen, FlatMap.readBytes_take s.mem s.base (by omega),
        FlatMap.readBytes_drop s.mem s.base (by omega), List.append_assoc]
    rw [hBaseEq, hBytesEq]
  refine Entails.trans ?_ (sepConj_mono_left F (Entails.of_eq hReass))
  sep_perm

/-- Carve `[off, off + n)` out of a `FlatSlab` into a fresh `.mut` origin in `w.mem` via
    `Shallow.interp_malloc_carve` inside any entailment. -/
theorem world_malloc_carve {U : Type} {stSpec : ShallowState U SepProp}
    {w : WorldState U} (s : FlatSlab) (off n : Nat) (h : off + n ≤ s.len) {F : SepProp} :
    let c := s.carve off n h
    let o : Origin := ⟨.mut, ⟨s.base + BitVec.ofNat 64 off, n⟩⟩
    (interpWorld (L := AtomSep.IPM.instIpmLogicAtomSep) stSpec w ∗
      s.interp (L := AtomSep.IPM.instIpmLogicAtomSep) ∗ F) ⊢
      (interpWorld (L := AtomSep.IPM.instIpmLogicAtomSep) stSpec
        (w.withMem (w.mem.alloc o c.2.1.toBytes).1) ∗
        (c.1.interp (L := AtomSep.IPM.instIpmLogicAtomSep) ∗
          c.2.2.interp (L := AtomSep.IPM.instIpmLogicAtomSep)) ∗ F) := by
  dsimp only
  have hCarve : (interp (L := atomIpm) w.mem ∗ s.interp (L := atomIpm)) ⊢
      (interp (L := atomIpm) (w.mem.alloc ⟨.mut, ⟨s.base + BitVec.ofNat 64 off, n⟩⟩
          (s.carve off n h).2.1.toBytes).1 ∗
        ((s.carve off n h).1.interp (L := atomIpm) ∗ (s.carve off n h).2.2.interp (L := atomIpm))) :=
    interp_malloc_carve (L := atomIpm) w.mem s off n h
  rw [interpWorld_atom_eq, interpWorld_atom_eq]
  refine Entails.trans (Q := (interp (L := atomIpm) w.mem ∗ s.interp (L := atomIpm)) ∗
      (stSpec.interpState w.user ∗ F)) (by sep_perm) ?_
  refine Entails.trans (sepConj_mono_left _ hCarve) ?_
  sep_perm

/-- Free a `.mut` origin `oid` in `w.mem` and coalesce it between `pre` and `suf` into a single
    `FlatSlab` via `Shallow.interp_free_absorb`. -/
theorem world_free_absorb {U : Type} {stSpec : ShallowState U SepProp}
    {w : WorldState U} {oid : OriginId} {o : Origin}
    (ho : w.mem.origins[oid]? = some (some o)) (hmut : o.kind = .mut) (hws : w.mem.WellSized)
    (pre suf : FlatSlab) (hbase : o.ext.base = pre.base + BitVec.ofNat 64 pre.len)
    (hsuf : pre.base + BitVec.ofNat 64 (pre.len + o.ext.len) = suf.base)
    (hnw : pre.base.toNat + (pre.len + o.ext.len + suf.len) ≤ 2 ^ 64) {F : SepProp} :
    let hlen : (w.mem.bytes oid).length = o.ext.len := hws oid o ho
    let merged := pre.absorb (w.mem.bytes oid) suf (by rw [hlen]; exact hsuf) (by omega)
    (interpWorld (L := AtomSep.IPM.instIpmLogicAtomSep) stSpec w ∗
      (pre.interp (L := AtomSep.IPM.instIpmLogicAtomSep) ∗
        suf.interp (L := AtomSep.IPM.instIpmLogicAtomSep)) ∗ F) ⊢
      (interpWorld (L := AtomSep.IPM.instIpmLogicAtomSep) stSpec (w.withMem (w.mem.free oid)) ∗
        merged.interp (L := AtomSep.IPM.instIpmLogicAtomSep) ∗ F) := by
  dsimp only
  have hlen : (w.mem.bytes oid).length = o.ext.len := hws oid o ho
  have hAbs : (interp (L := atomIpm) w.mem ∗ (pre.interp (L := atomIpm) ∗ suf.interp (L := atomIpm))) ⊢
      (interp (L := atomIpm) (w.mem.free oid) ∗
        (pre.absorb (w.mem.bytes oid) suf (by rw [hlen]; exact hsuf) (by omega)).interp
          (L := atomIpm)) :=
    interp_free_absorb (L := atomIpm) ho hmut hws pre suf hbase hsuf hnw
  rw [interpWorld_atom_eq, interpWorld_atom_eq]
  refine Entails.trans (Q := (interp (L := atomIpm) w.mem ∗
      (pre.interp (L := atomIpm) ∗ suf.interp (L := atomIpm))) ∗ (stSpec.interpState w.user ∗ F))
    (by sep_perm) ?_
  refine Entails.trans (sepConj_mono_left _ hAbs) ?_
  sep_perm

/-- Open a `.mut` origin `oid` in `w.mem` into a `FlatSlab` via `interp_origin_to_flat`, run `hBody`
    to obtain any updated `FlatSlab` `s'` with matching base/length, and restore `w.mem.writeOrigin oid s'.toBytes`
    via `interp_flat_to_origin_wand`. -/
theorem world_origin_to_flat {U : Type} {stSpec : ShallowState U SepProp}
    {w : WorldState U} {oid : OriginId} {o : Origin}
    (ho : w.mem.origins[oid]? = some (some o)) (hmut : o.kind = .mut)
    (hnw : o.ext.base.toNat + (w.mem.bytes oid).length ≤ 2 ^ 64) {F Q : SepProp}
    (hBody :
      ((FlatSlab.ofBytes o.ext.base (w.mem.bytes oid) hnw).interp (L := AtomSep.IPM.instIpmLogicAtomSep) ∗
        (∀ₛ s' : FlatSlab, ⌜s'.base = o.ext.base⌝ -∗ ⌜s'.len = o.ext.len⌝ -∗
          s'.interp (L := AtomSep.IPM.instIpmLogicAtomSep) -∗
          interp (L := AtomSep.IPM.instIpmLogicAtomSep) (w.mem.writeOrigin oid s'.toBytes)) ∗
        stSpec.interpState w.user ∗ F) ⊢ Q) :
    (interpWorld (L := AtomSep.IPM.instIpmLogicAtomSep) stSpec w ∗ F) ⊢ Q := by
  have hOpen : interp (L := atomIpm) w.mem ⊢
      ((FlatSlab.ofBytes o.ext.base (w.mem.bytes oid) hnw).interp (L := atomIpm) ∗
        (∀ₛ s' : FlatSlab, ⌜s'.base = o.ext.base⌝ -∗ ⌜s'.len = o.ext.len⌝ -∗
          s'.interp (L := atomIpm) -∗ interp (L := atomIpm) (w.mem.writeOrigin oid s'.toBytes))) :=
    interp_origin_to_flat (L := atomIpm) ho hmut hnw
  rw [interpWorld_atom_eq]
  refine Entails.trans (sepConj_mono_left F (sepConj_mono_left (stSpec.interpState w.user) hOpen)) ?_
  refine Entails.trans ?_ hBody
  sep_perm

/-! ## 3. Hashbrown `Origins`, `FlatSlab`, & `CallSummary` Bridges -/

/-- 32-byte little-endian serialization of `RawMapHdr` matching `rawMapHdrOwn`. -/
@[expose] def rawMapHdrBytes (h : RawMapHdr) : Bytes :=
  leBytes64 h.ctrl ++ leBytes64 h.bucketMask ++ leBytes64 h.growthLeft ++ leBytes64 h.items

@[simp] theorem rawMapHdrBytes_length (h : RawMapHdr) : (rawMapHdrBytes h).length = 32 := by
  simp [rawMapHdrBytes, AsmCore.leBytes64]

/-- Exact equality turning `rawMapHdrOwn mapPtr dq h` into a single 32-byte `ptsTo` origin. -/
theorem rawMapHdrOwn_eq_ptsTo (mapPtr : BitVec 64) (dq : Dfrac) (h : RawMapHdr) :
    rawMapHdrOwn mapPtr dq h = ptsTo mapPtr dq (rawMapHdrBytes h) := by
  unfold rawMapHdrOwn rawMapHdrBytes ptsToU64
  rw [List.append_assoc, List.append_assoc]
  rw [ptsTo_append (by simp [AsmCore.leBytes64]),
      ptsTo_append (by simp [AsmCore.leBytes64]),
      ptsTo_append (by simp [AsmCore.leBytes64])]
  have h1 : (leBytes64 h.ctrl).length = 8 := by simp [AsmCore.leBytes64]
  have h2 : (leBytes64 h.bucketMask).length = 8 := by simp [AsmCore.leBytes64]
  have h3 : (leBytes64 h.growthLeft).length = 8 := by simp [AsmCore.leBytes64]
  rw [h1, h2, h3]
  have ha8 : BitVec.ofNat 64 8 = 8#64 := rfl
  have ha16 : mapPtr + 8#64 + 8#64 = mapPtr + 16#64 := by
    rw [BitVec.add_assoc]; congr 1
  have ha24 : mapPtr + 16#64 + 8#64 = mapPtr + 24#64 := by
    rw [BitVec.add_assoc]; congr 1
  rw [ha8, ha16, ha24]

theorem rawMapHdrBytes_take_0 (h : RawMapHdr) :
    ((rawMapHdrBytes h).drop 0).take 8 = leBytes64 h.ctrl := by
  simp [rawMapHdrBytes, AsmCore.leBytes64]

theorem rawMapHdrBytes_take_8 (h : RawMapHdr) :
    ((rawMapHdrBytes h).drop 8).take 8 = leBytes64 h.bucketMask := by
  simp [rawMapHdrBytes, AsmCore.leBytes64]

theorem rawMapHdrBytes_take_16 (h : RawMapHdr) :
    ((rawMapHdrBytes h).drop 16).take 8 = leBytes64 h.growthLeft := by
  simp [rawMapHdrBytes, AsmCore.leBytes64]

theorem rawMapHdrBytes_take_24 (h : RawMapHdr) :
    ((rawMapHdrBytes h).drop 24).take 8 = leBytes64 h.items := by
  simp [rawMapHdrBytes, AsmCore.leBytes64]

/-- Materialize `ptsToUninit base n` at `Reaches` entry into a `FlatSlab` (`FlatFallback`). -/
theorem reaches_materialize_flatSlab {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (base : BitVec 64) (n : Nat) (hnw : base.toNat + n ≤ 2 ^ 64)
    (h : ∀ s : FlatSlab, s.base = base → s.len = n →
      Reaches onExit pc (s.interp (L := AtomSep.IPM.instIpmLogicAtomSep) ∗ R) post) :
    Reaches onExit pc (ptsToUninit base n ∗ R) post := by
  refine Reaches.materialize_uninit base n fun bs hLen => ?_
  let s := FlatSlab.ofBytes base bs (by rw [hLen]; exact hnw)
  have hEq : ptsTo base .full bs = s.interp (L := atomIpm) := by
    unfold FlatSlab.interp; rw [FlatSlab.ofBytes_toBytes]; rfl
  rw [hEq]
  exact h s rfl hLen

/-- Pack any `FlatSlab` back into `ptsToUninit s.base s.len` via `|==>`. -/
theorem flatSlab_to_ptsToUninit (s : FlatSlab) :
    s.interp (L := AtomSep.IPM.instIpmLogicAtomSep) ⊢ |==> ptsToUninit s.base s.len := by
  have hLen := s.toBytes_length
  change ptsTo s.base .full s.toBytes ⊢ |==> ptsToUninit s.base s.len
  rw [← hLen]
  exact ptsTo_uninit_of_full s.base s.toBytes

/-- Pure specification linking a contiguous `FlatSlab` (`[ctrl - 16 * entries.length, ctrl)`)
    to `TableBucketsOwn ctrl entries`: every `.full k v` bucket slot `idx` stores
    `leBytes64 k ++ leBytes64 v` at `bucketSlotAddr ctrl idx`. -/
@[expose] def FlatSlabMatchesEntries (ctrl : BitVec 64) (entries : List BucketEntry)
    (s : FlatSlab) : Prop :=
  s.base = ctrl - BitVec.ofNat 64 (16 * entries.length) ∧
  s.len = 16 * entries.length ∧
  ∀ (idx : Nat) (k v : BitVec 64),
    entries[idx]? = some (.full k v) →
    s.mem.readBytes (bucketSlotAddr ctrl idx) 16 = leBytes64 k ++ leBytes64 v

/-- Helper: materialize `TableBucketsPrefixOwn ctrl entries n` into a `FlatSlab` at `Reaches` entry. -/
private theorem reaches_materialize_tableBucketsPrefixOwn {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {post : BitVec 64 → SepProp}
    (ctrl : BitVec 64) (entries : List BucketEntry) :
    ∀ (n : Nat) (R : SepProp), n ≤ entries.length → 16 * n ≤ ctrl.toNat →
      (∀ s : FlatSlab,
        s.base = ctrl - BitVec.ofNat 64 (16 * n) → s.len = 16 * n →
        (∀ (idx : Nat) (k v : BitVec 64), idx < n →
          entries[idx]? = some (.full k v) →
          s.mem.readBytes (bucketSlotAddr ctrl idx) 16 = leBytes64 k ++ leBytes64 v) →
        Reaches onExit pc (s.interp (L := AtomSep.IPM.instIpmLogicAtomSep) ∗ R) post) →
      Reaches onExit pc (TableBucketsPrefixOwn ctrl entries n ∗ R) post
  | 0, R, _, _, hCont => by
      dsimp only [TableBucketsPrefixOwn]
      let s0 : FlatSlab := ⟨ctrl, 0, by have := ctrl.isLt; omega, fun _ => 0#8⟩
      have hEq : (emp ∗ R) = (s0.interp (L := atomIpm) ∗ R) := by
        change (emp ∗ R) = (ptsTo ctrl .full [] ∗ R); rw [ptsTo_nil]
      rw [hEq]
      exact hCont s0 (by simp [s0]) rfl (fun idx _ _ hlt => by omega)
  | n + 1, R, hle, hctrl, hCont => by
      dsimp only [TableBucketsPrefixOwn]
      refine Reaches.mono_pre (P' := TableBucketsPrefixOwn ctrl entries n ∗
          (BucketSlotOwn (bucketSlotAddr ctrl n) (entries[n]?.getD .empty) ∗ R))
        (by sep_perm) ?_
      refine reaches_materialize_tableBucketsPrefixOwn ctrl entries n
        (BucketSlotOwn (bucketSlotAddr ctrl n) (entries[n]?.getD .empty) ∗ R)
        (by omega) (by omega) fun sPre hsBase hsLen hsMatch => ?_
      have hSlotStep :
          (∀ bs : Bytes, bs.length = 16 →
            (∀ k v, entries[n]? = some (.full k v) → bs = leBytes64 k ++ leBytes64 v) →
            Reaches onExit pc (ptsTo (bucketSlotAddr ctrl n) .full bs ∗
              (sPre.interp (L := atomIpm) ∗ R)) post) →
          Reaches onExit pc (sPre.interp (L := atomIpm) ∗
            (BucketSlotOwn (bucketSlotAddr ctrl n) (entries[n]?.getD .empty) ∗ R)) post := by
        intro hBs
        refine Reaches.mono_pre (P' := BucketSlotOwn (bucketSlotAddr ctrl n) (entries[n]?.getD .empty) ∗
            (sPre.interp (L := atomIpm) ∗ R)) (by sep_perm) ?_
        cases hEn : entries[n]? with
        | none =>
          simp only [Option.getD, BucketSlotOwn]
          exact Reaches.materialize_uninit _ 16 fun bs hL => hBs bs hL (fun _ _ h => by rw [hEn] at h; cases h)
        | some e =>
          cases e with
          | empty =>
            simp only [Option.getD, BucketSlotOwn]
            exact Reaches.materialize_uninit _ 16 fun bs hL => hBs bs hL (fun _ _ h => by rw [hEn] at h; cases h)
          | deleted =>
            simp only [Option.getD, BucketSlotOwn]
            exact Reaches.materialize_uninit _ 16 fun bs hL => hBs bs hL (fun _ _ h => by rw [hEn] at h; cases h)
          | full k v =>
            simp only [Option.getD, BucketSlotOwn]
            exact hBs (leBytes64 k ++ leBytes64 v) (by simp [AsmCore.leBytes64])
              (fun k' v' h => by rw [hEn] at h; cases h; rfl)
      refine hSlotStep fun bs hbsLen hbsMatch => ?_
      have hltC := ctrl.isLt
      have hm1 : 16 * (n + 1) < 2 ^ 64 := by omega
      have hm2 : 16 * n < 2 ^ 64 := by omega
      have hSlotNw : (bucketSlotAddr ctrl n).toNat + bs.length ≤ 2 ^ 64 := by
        unfold bucketSlotAddr
        rw [hbsLen, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm1]
        omega
      let sHead := FlatSlab.ofBytes (bucketSlotAddr ctrl n) bs hSlotNw
      have hAdj : sHead.base + BitVec.ofNat 64 sHead.len = sPre.base := by
        dsimp only [sHead, FlatSlab.ofBytes]
        rw [hsBase, hbsLen]; unfold bucketSlotAddr
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt hm1, Nat.mod_eq_of_lt hm2, Nat.mod_eq_of_lt (by decide : 16 < 2 ^ 64)]
        omega
      have hMergeNw : sHead.base.toNat + (sHead.len + sPre.len) ≤ 2 ^ 64 := by
        dsimp only [sHead, FlatSlab.ofBytes]
        rw [hbsLen, hsLen]; unfold bucketSlotAddr
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm1]
        omega
      let sAll := sHead.merge sPre hAdj hMergeNw
      have hMergeEq : (sHead.interp (L := atomIpm) ∗ sPre.interp (L := atomIpm)) =
          sAll.interp (L := atomIpm) :=
        FlatSlab.interp_merge_eq (L := atomIpm) sHead sPre hAdj hMergeNw
      have hHeadInterp : sHead.interp (L := atomIpm) = ptsTo (bucketSlotAddr ctrl n) .full bs := by
        unfold FlatSlab.interp; rw [FlatSlab.ofBytes_toBytes]; rfl
      refine Reaches.mono_pre (P' := sAll.interp (L := atomIpm) ∗ R)
        (by rw [← hMergeEq, hHeadInterp]; sep_perm) ?_
      refine hCont sAll rfl (by dsimp only [sAll, FlatSlab.merge, sHead, FlatSlab.ofBytes]; rw [hbsLen, hsLen]; omega) ?_
      intro idx k v hlt hEn
      by_cases hEq : idx = n
      · subst hEq
        have hbs := hbsMatch k v hEn
        rw [← hbs]
        have hRead : sAll.mem.readBytes (bucketSlotAddr ctrl idx) 16 =
            sHead.mem.readBytes (bucketSlotAddr ctrl idx) 16 := by
          apply FlatMap.readBytes_congr; intro j hj
          dsimp only [sAll, FlatSlab.merge, sHead, FlatSlab.ofBytes]
          have hto : (bucketSlotAddr ctrl idx + BitVec.ofNat 64 j).toNat =
              (bucketSlotAddr ctrl idx).toNat + j := by
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)]
            exact Nat.mod_eq_of_lt (by omega)
          split <;> first | rfl | omega
        rw [hRead]
        have hOf := FlatSlab.ofBytes_toBytes (bucketSlotAddr ctrl idx) bs hSlotNw
        simpa [sHead, FlatSlab.toBytes, FlatSlab.ofBytes, hbsLen] using hOf
      · have hltN : idx < n := by omega
        have hRead : sAll.mem.readBytes (bucketSlotAddr ctrl idx) 16 =
            sPre.mem.readBytes (bucketSlotAddr ctrl idx) 16 := by
          apply FlatMap.readBytes_congr; intro j hj
          dsimp only [sAll, FlatSlab.merge, sHead, FlatSlab.ofBytes]
          have hHeadTo : (bucketSlotAddr ctrl n).toNat = ctrl.toNat - 16 * (n + 1) := by
            unfold bucketSlotAddr; rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm1]
            omega
          have hmIdx : 16 * (idx + 1) < 2 ^ 64 := by omega
          have hIdxTo : (bucketSlotAddr ctrl idx).toNat = ctrl.toNat - 16 * (idx + 1) := by
            unfold bucketSlotAddr; rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmIdx]
            omega
          have hAddTo : (bucketSlotAddr ctrl idx + BitVec.ofNat 64 j).toNat =
              (bucketSlotAddr ctrl idx).toNat + j := by
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)]
            exact Nat.mod_eq_of_lt (by omega)
          split <;> first | omega | rfl
        rw [hRead]
        exact hsMatch idx k v hltN hEn

/-- Materialize `TableBucketsOwn ctrl entries` into a contiguous `FlatSlab` (`FlatFallback`)
    covering `[ctrl - 16 * entries.length, ctrl)` at `Reaches` entry. -/
theorem reaches_materialize_tableBucketsOwn {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (ctrl : BitVec 64) (entries : List BucketEntry)
    (hctrl : 16 * entries.length ≤ ctrl.toNat)
    (hCont : ∀ s : FlatSlab, FlatSlabMatchesEntries ctrl entries s →
      Reaches onExit pc (s.interp (L := AtomSep.IPM.instIpmLogicAtomSep) ∗ R) post) :
    Reaches onExit pc (TableBucketsOwn ctrl entries ∗ R) post := by
  unfold TableBucketsOwn
  exact reaches_materialize_tableBucketsPrefixOwn ctrl entries entries.length R (Nat.le_refl _) hctrl
    fun s h1 h2 h3 => hCont s ⟨h1, h2, fun idx k v hEn =>
      h3 idx k v (List.getElem?_eq_some_iff.mp hEn).1 hEn⟩

/-- Helper: pack a `FlatSlab` covering `[ctrl - 16 * n, ctrl)` back into `TableBucketsPrefixOwn`. -/
private theorem flatSlab_to_tableBucketsPrefixOwn (ctrl : BitVec 64) (entries : List BucketEntry) :
    ∀ (n : Nat) (s : FlatSlab),
      n ≤ entries.length → 16 * n ≤ ctrl.toNat →
      s.base = ctrl - BitVec.ofNat 64 (16 * n) → s.len = 16 * n →
      (∀ (idx : Nat) (k v : BitVec 64), idx < n →
        entries[idx]? = some (.full k v) →
        s.mem.readBytes (bucketSlotAddr ctrl idx) 16 = leBytes64 k ++ leBytes64 v) →
      s.interp (L := AtomSep.IPM.instIpmLogicAtomSep) ⊢ |==> TableBucketsPrefixOwn ctrl entries n
  | 0, s, _, _, _, hLen, _ => by
      dsimp only [TableBucketsPrefixOwn]
      unfold FlatSlab.interp
      have hNil : s.toBytes = [] := by
        cases h : s.toBytes with
        | nil => rfl
        | cons _ _ => have := s.toBytes_length; rw [h, hLen] at this; simp at this
      change ptsTo s.base .full s.toBytes ⊢ |==> emp
      rw [hNil, ptsTo_nil]
      exact bupd_intro _
  | n + 1, s, hle, hctrl, hBase, hLen, hMatch => by
      dsimp only [TableBucketsPrefixOwn]
      have hSplit : s.interp (L := atomIpm) =
          ((s.splitAt 16 (by omega)).1.interp (L := atomIpm) ∗
            (s.splitAt 16 (by omega)).2.interp (L := atomIpm)) :=
        FlatSlab.interp_splitAt_eq (L := atomIpm) s 16 (by omega)
      let p := s.splitAt 16 (by omega)
      have hPreBase : p.2.base = ctrl - BitVec.ofNat 64 (16 * n) := by
        dsimp only [p, FlatSlab.splitAt]; rw [hBase]
        apply BitVec.eq_of_toNat_eq
        have hlt := ctrl.isLt
        have hm1 : 16 * (n + 1) < 2 ^ 64 := by omega
        have hm2 : 16 * n < 2 ^ 64 := by omega
        simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt hm1, Nat.mod_eq_of_lt hm2, Nat.mod_eq_of_lt (by decide : 16 < 2 ^ 64)]
        omega
      have hPreLen : p.2.len = 16 * n := by dsimp only [p, FlatSlab.splitAt]; omega
      have ih := flatSlab_to_tableBucketsPrefixOwn ctrl entries n p.2 (by omega) (by omega)
        hPreBase hPreLen (fun idx k v hlt hEn => hMatch idx k v (by omega) hEn)
      have hHeadSlot : p.1.interp (L := atomIpm) ⊢
          |==> BucketSlotOwn (bucketSlotAddr ctrl n) (entries[n]?.getD .empty) := by
        have hHeadBase : p.1.base = bucketSlotAddr ctrl n := hBase
        have hHeadLen : p.1.len = 16 := rfl
        cases hEn : entries[n]? with
        | none =>
          simp only [Option.getD, BucketSlotOwn]
          simpa [hHeadBase, hHeadLen] using flatSlab_to_ptsToUninit p.1
        | some e =>
          cases e with
          | empty =>
            simp only [Option.getD, BucketSlotOwn]
            simpa [hHeadBase, hHeadLen] using flatSlab_to_ptsToUninit p.1
          | deleted =>
            simp only [Option.getD, BucketSlotOwn]
            simpa [hHeadBase, hHeadLen] using flatSlab_to_ptsToUninit p.1
          | full k v =>
            simp only [Option.getD, BucketSlotOwn]
            have hEq := hMatch n k v (by omega) hEn
            change ptsTo p.1.base .full (s.mem.readBytes p.1.base p.1.len) ⊢ _
            rw [hHeadBase, hHeadLen, hEq]
            exact bupd_intro _
      refine Entails.trans (Entails.of_eq hSplit) ?_
      refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_
      exact Entails.trans (sepConj_mono ih hHeadSlot) (bupd_sepConj _ _)

/-- Pack a `FlatSlab` satisfying `FlatSlabMatchesEntries ctrl entries s` back into
    `|==> TableBucketsOwn ctrl entries`. -/
theorem flatSlab_to_tableBucketsOwn (ctrl : BitVec 64) (entries : List BucketEntry)
    (s : FlatSlab) (hctrl : 16 * entries.length ≤ ctrl.toNat)
    (hM : FlatSlabMatchesEntries ctrl entries s) :
    s.interp (L := AtomSep.IPM.instIpmLogicAtomSep) ⊢ |==> TableBucketsOwn ctrl entries :=
  flatSlab_to_tableBucketsPrefixOwn ctrl entries entries.length s (Nat.le_refl _) hctrl
    hM.1 hM.2.1 (fun idx k v _ hEn => hM.2.2 idx k v hEn)

/-! ## 4. Compact `MemState` Constructors (`mkMem1`–`mkMem3`) & `FlatSlab` Bucket Accessors -/

/-- Construct a 1-origin `MemState`. -/
@[expose] def mkMem1 (o0 : Origin) (bs0 : Bytes) : MemState where
  origins := [some o0]
  bytes | 0 => bs0 | _ => []

/-- Construct a 2-origin `MemState`. -/
@[expose] def mkMem2 (o0 : Origin) (bs0 : Bytes) (o1 : Origin) (bs1 : Bytes) : MemState where
  origins := [some o0, some o1]
  bytes | 0 => bs0 | 1 => bs1 | _ => []

/-- Construct a 3-origin `MemState`. -/
@[expose] def mkMem3 (o0 : Origin) (bs0 : Bytes) (o1 : Origin) (bs1 : Bytes)
    (o2 : Origin) (bs2 : Bytes) : MemState where
  origins := [some o0, some o1, some o2]
  bytes | 0 => bs0 | 1 => bs1 | 2 => bs2 | _ => []

theorem interp_mkMem1_eq (o0 : Origin) (bs0 : Bytes) :
    interp (L := AtomSep.IPM.instIpmLogicAtomSep) (mkMem1 o0 bs0) =
      ptsTo o0.ext.base o0.kind.dq bs0 := by
  change (ptsTo o0.ext.base o0.kind.dq bs0 ∗ emp) = _
  exact sepConj_emp _

theorem interp_mkMem2_eq (o0 : Origin) (bs0 : Bytes) (o1 : Origin) (bs1 : Bytes) :
    interp (L := AtomSep.IPM.instIpmLogicAtomSep) (mkMem2 o0 bs0 o1 bs1) =
      (ptsTo o0.ext.base o0.kind.dq bs0 ∗ ptsTo o1.ext.base o1.kind.dq bs1) := by
  change (ptsTo o0.ext.base o0.kind.dq bs0 ∗ (ptsTo o1.ext.base o1.kind.dq bs1 ∗ emp)) = _
  rw [sepConj_emp]

theorem interp_mkMem3_eq (o0 : Origin) (bs0 : Bytes) (o1 : Origin) (bs1 : Bytes)
    (o2 : Origin) (bs2 : Bytes) :
    interp (L := AtomSep.IPM.instIpmLogicAtomSep) (mkMem3 o0 bs0 o1 bs1 o2 bs2) =
      (ptsTo o0.ext.base o0.kind.dq bs0 ∗ ptsTo o1.ext.base o1.kind.dq bs1 ∗
        ptsTo o2.ext.base o2.kind.dq bs2) := by
  change (ptsTo o0.ext.base o0.kind.dq bs0 ∗
    (ptsTo o1.ext.base o1.kind.dq bs1 ∗ (ptsTo o2.ext.base o2.kind.dq bs2 ∗ emp))) = _
  rw [sepConj_emp]

theorem wellSized_mkMem1 {o0 : Origin} {bs0 : Bytes} (h0 : bs0.length = o0.ext.len) :
    (mkMem1 o0 bs0).WellSized := by
  intro i o ho; rcases i with _ | _ <;> simp [mkMem1] at ho
  subst ho; exact h0

theorem wellSized_mkMem2 {o0 o1 : Origin} {bs0 bs1 : Bytes}
    (h0 : bs0.length = o0.ext.len) (h1 : bs1.length = o1.ext.len) :
    (mkMem2 o0 bs0 o1 bs1).WellSized := by
  intro i o ho; rcases i with _ | _ | _ <;> simp [mkMem2] at ho
  · subst ho; exact h0
  · subst ho; exact h1

theorem wellSized_mkMem3 {o0 o1 o2 : Origin} {bs0 bs1 bs2 : Bytes}
    (h0 : bs0.length = o0.ext.len) (h1 : bs1.length = o1.ext.len) (h2 : bs2.length = o2.ext.len) :
    (mkMem3 o0 bs0 o1 bs1 o2 bs2).WellSized := by
  intro i o ho; rcases i with _ | _ | _ | _ <;> simp [mkMem3] at ho
  · subst ho; exact h0
  · subst ho; exact h1
  · subst ho; exact h2

/-- Offset `16 * (entries.length - 1 - idx)` from `s.base = ctrl - 16 * entries.length`
    equals `bucketSlotAddr ctrl idx`. -/
theorem flatSlab_bucketSlot_addr {ctrl : BitVec 64} {entries : List BucketEntry} {s : FlatSlab}
    {idx : Nat} (hctrl : 16 * entries.length ≤ ctrl.toNat) (hidx : idx < entries.length)
    (hBase : s.base = ctrl - BitVec.ofNat 64 (16 * entries.length)) :
    s.base + BitVec.ofNat 64 (16 * (entries.length - 1 - idx)) = bucketSlotAddr ctrl idx := by
  rw [hBase]; unfold bucketSlotAddr
  apply BitVec.eq_of_toNat_eq
  have hlt := ctrl.isLt
  have hm1 : 16 * entries.length < 2 ^ 64 := by omega
  have hm2 : 16 * (entries.length - 1 - idx) < 2 ^ 64 := by omega
  have hm3 : 16 * (idx + 1) < 2 ^ 64 := by omega
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hm1, Nat.mod_eq_of_lt hm2, Nat.mod_eq_of_lt hm3]
  omega

/-- Offset `16 * (entries.length - 1 - idx) + 8` equals `bucketSlotAddr ctrl idx + 8#64`. -/
theorem flatSlab_bucketVal_addr {ctrl : BitVec 64} {entries : List BucketEntry} {s : FlatSlab}
    {idx : Nat} (hctrl : 16 * entries.length ≤ ctrl.toNat) (hidx : idx < entries.length)
    (hBase : s.base = ctrl - BitVec.ofNat 64 (16 * entries.length)) :
    s.base + BitVec.ofNat 64 (16 * (entries.length - 1 - idx) + 8) =
      bucketSlotAddr ctrl idx + 8#64 := by
  have h0 := flatSlab_bucketSlot_addr hctrl hidx hBase
  rw [← h0, BitVec.add_assoc]
  congr 1; apply BitVec.eq_of_toNat_eq
  have hlt := ctrl.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : 16 * (entries.length - 1 - idx) + 8 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 16 * (entries.length - 1 - idx) < 2 ^ 64)]
  omega

/-- Read the 64-bit key of a `.full k v` bucket slot directly from `s : FlatSlab`. -/
theorem flatSlab_readBucket_key {ctrl : BitVec 64} {entries : List BucketEntry} {s : FlatSlab}
    {idx : Nat} {k v : BitVec 64}
    (hM : FlatSlabMatchesEntries ctrl entries s) (hEn : entries[idx]? = some (.full k v)) :
    Val.decodeLE .w64 (s.mem.readBytes (bucketSlotAddr ctrl idx) 8) = .int .w64 k := by
  have h16 := hM.2.2 idx k v hEn
  have hSplit := FlatMap.readBytes_append s.mem (bucketSlotAddr ctrl idx) 8 8
  rw [show (8 : Nat) + 8 = 16 by rfl, h16] at hSplit
  have hTake := congrArg (List.take 8) hSplit
  have hL : (leBytes64 k).length = 8 := by simp [AsmCore.leBytes64]
  have hL8 : (s.mem.readBytes (bucketSlotAddr ctrl idx) 8).length = 8 :=
    FlatMap.readBytes_length _ _ 8
  rw [List.take_left' hL, List.take_left' hL8] at hTake
  rw [← hTake, val_decodeLE_w64]

/-- Read the 64-bit value of a `.full k v` bucket slot directly from `s : FlatSlab`. -/
theorem flatSlab_readBucket_val {ctrl : BitVec 64} {entries : List BucketEntry} {s : FlatSlab}
    {idx : Nat} {k v : BitVec 64}
    (hM : FlatSlabMatchesEntries ctrl entries s) (hEn : entries[idx]? = some (.full k v)) :
    Val.decodeLE .w64 (s.mem.readBytes (bucketSlotAddr ctrl idx + 8#64) 8) = .int .w64 v := by
  have h16 := hM.2.2 idx k v hEn
  have hSplit := FlatMap.readBytes_append s.mem (bucketSlotAddr ctrl idx) 8 8
  rw [show (8 : Nat) + 8 = 16 by rfl, h16] at hSplit
  have hDrop := congrArg (List.drop 8) hSplit
  have hL : (leBytes64 k).length = 8 := by simp [AsmCore.leBytes64]
  have hL8 : (s.mem.readBytes (bucketSlotAddr ctrl idx) 8).length = 8 :=
    FlatMap.readBytes_length _ _ 8
  rw [List.drop_left' hL, List.drop_left' hL8] at hDrop
  change Val.decodeLE .w64 (s.mem.readBytes (bucketSlotAddr ctrl idx + BitVec.ofNat 64 8) 8) = _
  rw [← hDrop, val_decodeLE_w64]

/-- Erasing a bucket slot (to `.empty` or `.deleted`) preserves `FlatSlabMatchesEntries`
    without modifying `s`. -/
theorem flatSlabMatchesEntries_erase {ctrl : BitVec 64} {entries : List BucketEntry} {s : FlatSlab}
    (idx : Nat) (e : BucketEntry) (hNotFull : ∀ k v, e ≠ .full k v)
    (hM : FlatSlabMatchesEntries ctrl entries s) :
    FlatSlabMatchesEntries ctrl (entries.set idx e) s := by
  refine ⟨by simp [hM.1], by simp [hM.2.1], fun j k v hj => ?_⟩
  by_cases hEq : j = idx
  · subst hEq
    by_cases hLt : j < entries.length
    · rw [List.getElem?_set_self hLt] at hj; cases hj; exact False.elim (hNotFull k v rfl)
    · rw [List.getElem?_eq_none (by simp; omega)] at hj; cases hj
  · rw [List.getElem?_set_ne (Ne.symm hEq)] at hj
    exact hM.2.2 j k v hj

/-- Writing a 16-byte `(k, v)` pair to bucket slot `idx` updates `FlatSlabMatchesEntries` cleanly
    via `FlatMap.readBytes_writeBytes_{eq,disjoint}`. -/
theorem flatSlabMatchesEntries_writeSlot {ctrl : BitVec 64} {entries : List BucketEntry} {s : FlatSlab}
    {idx : Nat} (k v : BitVec 64)
    (hctrl : 16 * entries.length ≤ ctrl.toNat) (hidx : idx < entries.length)
    (hM : FlatSlabMatchesEntries ctrl entries s) :
    FlatSlabMatchesEntries ctrl (entries.set idx (.full k v))
      (s.writeRange (16 * (entries.length - 1 - idx)) (leBytes64 k ++ leBytes64 v)) := by
  have hBase := hM.1
  have hLen := hM.2.1
  have hAddr := flatSlab_bucketSlot_addr hctrl hidx hBase
  have hBytesLen : (leBytes64 k ++ leBytes64 v).length = 16 := by simp [AsmCore.leBytes64]
  refine ⟨by simp [FlatSlab.writeRange, hBase], by simp [FlatSlab.writeRange, hLen], fun j k' v' hj => ?_⟩
  dsimp only [FlatSlab.writeRange]
  rw [hAddr]
  by_cases hEq : j = idx
  · subst hEq
    rw [List.getElem?_set_self hidx] at hj; cases hj
    rw [← hBytesLen]
    exact FlatMap.readBytes_writeBytes_eq s.mem (bucketSlotAddr ctrl j) _ (by rw [hBytesLen]; decide)
  · rw [List.getElem?_set_ne (Ne.symm hEq)] at hj
    have hjLt : j < entries.length := (List.getElem?_eq_some_iff.mp hj).1
    have hltC := ctrl.isLt
    have hSlotTo : ∀ i, i < entries.length → (bucketSlotAddr ctrl i).toNat = ctrl.toNat - 16 * (i + 1) := by
      intro i hi; unfold bucketSlotAddr
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 16 * (i + 1) < 2 ^ 64)]
      omega
    have hjTo := hSlotTo j hjLt
    have hiTo := hSlotTo idx hidx
    rw [FlatMap.readBytes_writeBytes_disjoint s.mem (bucketSlotAddr ctrl j) (bucketSlotAddr ctrl idx)
        16 (leBytes64 k ++ leBytes64 v) (by omega) (by rw [hBytesLen]; omega)
        (by rw [hBytesLen]; exact if hlt : idx < j then Or.inl (by omega) else Or.inr (by omega))]
    exact hM.2.2 j k' v' hj

/-- Shallow `CallSummary` for `memset(dst, c, len)` (`params := [true]`). -/
@[expose] def memsetSummary (byte : BitVec 8) : CallSummary RegWidth where
  params := [true]
  pre := fun args exts _ =>
    match args, exts with
    | [.int .w64 dst, .int .w64 c, .int .w64 n], [e] =>
        dst = e.base ∧ n.toNat = e.len ∧ c.truncate 8 = byte
    | _, _ => False
  post := fun args exts _ rets outs fresh =>
    match args, exts with
    | [.int .w64 dst, _, _], [e] =>
        rets = [.int .w64 dst] ∧ outs = [List.replicate e.len byte] ∧ fresh = []
    | _, _ => False

/-- Shallow `CallSummary` for `bytes_eq(aPtr, aLen, bPtr, bLen)` (`params := [false, false]`,
    allowing aliased immutable borrows via `InstOk.of_params2_immut_immut`). -/
@[expose] def bytesEqSummary : CallSummary RegWidth where
  params := [false, false]
  pre := fun args exts _ =>
    match args, exts with
    | [.int .w64 aPtr, .int .w64 aLen, .int .w64 bPtr, .int .w64 bLen], [ea, eb] =>
        aPtr = ea.base ∧ aLen.toNat = ea.len ∧ bPtr = eb.base ∧ bLen.toNat = eb.len
    | _, _ => False
  post := fun _ _ ins rets outs fresh =>
    match ins with
    | [bsA, bsB] =>
        rets = [.int .w64 (if bsA == bsB then 1#64 else 0#64)] ∧ outs = [] ∧ fresh = []
    | _ => False

/-- Shallow `CallSummary` for `strip_prefix(sPtr, sLen, pPtr, pLen)` (`params := [false, false]`). -/
@[expose] def stripPrefixSummary : CallSummary RegWidth where
  params := [false, false]
  pre := fun args exts _ =>
    match args, exts with
    | [.int .w64 sPtr, .int .w64 sLen, .int .w64 pPtr, .int .w64 pLen], [es, ep] =>
        sPtr = es.base ∧ sLen.toNat = es.len ∧ pPtr = ep.base ∧ pLen.toNat = ep.len
    | _, _ => False
  post := fun args _ ins rets outs fresh =>
    match args, ins with
    | [.int .w64 sPtr, _, _, _], [bsS, bsP] =>
        outs = [] ∧ fresh = [] ∧
        if bsP.isPrefixOf bsS then
          rets = [.int .w64 (sPtr + BitVec.ofNat 64 bsP.length),
                  .int .w64 (BitVec.ofNat 64 (bsS.length - bsP.length))]
        else
          rets = [.int .w64 0#64, .int .w64 0#64]
    | _, _ => False

end -- public section

end CaseStudies.Hashbrown.Shallow
