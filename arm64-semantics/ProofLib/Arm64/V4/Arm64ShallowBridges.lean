/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Arm64AtomBridge
public import ProofLib.Arm64.V4.Arm64ErasedBridges

import ProofLib.Core.V4.WP.Algebra
import ProofLib.Core.V4.Tactics.ErasedStep
import ProofLib.Core.V4.Tactics.Call
import ProofLib.Sep.Tactics

/-!
# AArch64 ProofLib V4 Shallow-Layer Ergonomic Bridges (`ProofLib.Arm64.V4.Arm64ShallowBridges`)

Closes the boundary gaps between the ISA-agnostic shallow verification layer
(`ProofLib.V4.Shallow`: `Origins`, `MemState`, `CallSummary`, `InstOk`, `WorldState`,
`ShallowState`, `RegionLiftTerm`, `FlatFallback`) and AArch64 `Arm64AtomBridge` /
`Arm64ErasedBridges` / `wp_erased_*` (`prooflib-arm64`, `Role::Proof`, `0 TCB`):

1. **`SepNoTpidr` instances & `IpmLogic` `@[simp]` bridges** on `AtomSep.SepProp` for
   `Shallow.interpFrom`, `Shallow.interp`, `Shallow.interpFresh`, `Shallow.interpWorld`,
   `ShallowState.{unit,prod,map,withPure}`, `Shallow.uninitRegionState`, `Shallow.FlatSlab.interp`,
   `V4CallSpec.ofShallow{Summary,World}At`, `V4CallSpec.ofWorldSummaryAt`, plus `arm64Ipm_*`.
2. **`RegionLiftTerm` ↔ `Arm64AtomBridge` bridges**: `regionLiftTerm_arm64{,NoTpidr}_{single_block,loop}`,
   `NoTpidr`, `NoTpidrWith`, `Tpidr`, and `NoTpidrSvc` adapters (`*_noAllocas`, `*_args`,
   `*_conseq`, `*_effErased`, plus `MemState`-only wrappers).
3. **Concrete-`AtomSep` `.erased` `wpOps` steppers & `UninitRegion` materialization** directly on
   `Shallow.interp` and `Shallow.interpWorld` (`wpOps_cons_{load,store,call}_{shallow,world}_erased`,
   `wpOps_cons_call_world_summary_erased`, `wpOps_cons_call_shallow_ro_mut_erased`,
   `wpOps_cons_call_shallowWorld{,_mut1}`, `fnSpecAt_of_{shallowSummary1,worldCallSummary1}_abiCallOk`,
   `wpOps_bupd_left_erased`, `wpBlockTerm_bupd_left_erased`, `wpOps_materialize_uninit{,_prod}`).
4. **Cyclic `FlatFallback` & `FlatSlab` bridges** for `wpBlockTerm`, `wpFnTerm`, and `wpOps`
   (`arm64Wp{Block,Fn}Term_of_flatFallback_{carve,scoped,absorb}`, `shallow_ptsTo{,Uninit}_noWrap`,
   `wpOps_cons_{load,store}_slab_erased`, `shallow_interp_{origin_to_flat,flat_to_origin}`).
5. **Shallow GPR spec builders & `AtomSep` normalization lemmas** (`mkV4GprShallowSpec`,
   `mkV4GprMemSpec`, `shallow_interp_*`, `shallow_interpWorld_unit`).
6. **Pre-built Linux `FdTable` / `SyscallTransition` soundness** (`ProofLib.Arm64.V4.LinuxSyscalls`:
   `stdinFdState`, `stdoutFdState`, `stdioFdState`, `wpOps_syscall_erased_step{,_noTpidr}`,
   `sysReadStdinTransition{,_sound,_sound_noTpidr}`, `sysWriteStdoutTransition{,_sound,_sound_noTpidr}`).
-/

set_option autoImplicit false

namespace ProofLib.Arm64.V4

open _root_.Arm64 _root_.Arm64.Process
open AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L1

public section

namespace Bridges

/-! ## 1. `SepNoTpidr` Instances for `ProofLib.V4.Shallow` Predicates -/

instance sepNoTpidr_shallow_interpFrom (bytes : Shallow.Contents) :
    (i : Nat) → (os : Shallow.Origins) →
    SepNoTpidr (Shallow.interpFrom (L := AtomSep.IPM.instIpmLogicAtomSep) bytes i os)
  | _, [] => sepNoTpidr_emp
  | i, none :: rest => sepNoTpidr_shallow_interpFrom bytes (i + 1) rest
  | i, some o :: rest =>
      @sepNoTpidr_sepConj _ _
        (sepNoTpidr_ptsTo o.ext.base o.kind.dq (bytes i))
        (sepNoTpidr_shallow_interpFrom bytes (i + 1) rest)

instance sepNoTpidr_shallow_interp (st : Shallow.MemState) :
    SepNoTpidr (Shallow.interp (L := AtomSep.IPM.instIpmLogicAtomSep) st) :=
  sepNoTpidr_shallow_interpFrom st.bytes 0 st.origins

instance sepNoTpidr_shallow_interpFresh :
    (fresh : List (Shallow.Origin × Shallow.Bytes)) →
    SepNoTpidr (Shallow.interpFresh (L := AtomSep.IPM.instIpmLogicAtomSep) fresh)
  | [] => sepNoTpidr_emp
  | (o, bs) :: rest =>
      @sepNoTpidr_sepConj _ _
        (sepNoTpidr_ptsTo o.ext.base o.kind.dq bs)
        (sepNoTpidr_shallow_interpFresh rest)

instance sepNoTpidr_shallowState_unit (u : Unit) :
    SepNoTpidr ((Shallow.ShallowState.unit (L := AtomSep.IPM.instIpmLogicAtomSep)).interpState u) :=
  sepNoTpidr_emp

instance sepNoTpidr_shallowState_prod {S₁ S₂ : Type}
    (A : Shallow.ShallowState S₁ SepProp) (B : Shallow.ShallowState S₂ SepProp)
    [∀ s₁, SepNoTpidr (A.interpState s₁)] [∀ s₂, SepNoTpidr (B.interpState s₂)] (p : S₁ × S₂) :
    SepNoTpidr ((Shallow.ShallowState.prod (L := AtomSep.IPM.instIpmLogicAtomSep) A B).interpState p) :=
  sepNoTpidr_sepConj (A.interpState p.1) (B.interpState p.2)

instance sepNoTpidr_shallowState_map {S T : Type} (f : T → S)
    (A : Shallow.ShallowState S SepProp) [∀ s, SepNoTpidr (A.interpState s)] (t : T) :
    SepNoTpidr ((A.map f).interpState t) :=
  inferInstanceAs (SepNoTpidr (A.interpState (f t)))

instance sepNoTpidr_shallowState_withPure {S : Type} (inv : S → Prop)
    (A : Shallow.ShallowState S SepProp) [∀ s, SepNoTpidr (A.interpState s)] (s : S) :
    SepNoTpidr ((Shallow.ShallowState.withPure (L := AtomSep.IPM.instIpmLogicAtomSep) inv A).interpState s) :=
  sepNoTpidr_sepConj ⌜inv s⌝ (A.interpState s)

instance sepNoTpidr_shallow_interpWorld {U : Type} (spec : Shallow.ShallowState U SepProp)
    [∀ u, SepNoTpidr (spec.interpState u)] (w : Shallow.WorldState U) :
    SepNoTpidr (Shallow.interpWorld (L := AtomSep.IPM.instIpmLogicAtomSep) spec w) :=
  sepNoTpidr_sepConj (Shallow.interp (L := AtomSep.IPM.instIpmLogicAtomSep) w.mem)
    (spec.interpState w.user)

instance sepNoTpidr_shallow_flatSlab_interp (s : Shallow.FlatSlab) :
    SepNoTpidr (s.interp (L := AtomSep.IPM.instIpmLogicAtomSep)) :=
  sepNoTpidr_ptsTo s.base .full s.toBytes

instance sepNoTpidr_v4CallSpec_ofShallowSummaryAt_pre (ccId : CallConvId)
    (S : Shallow.CallSummary RegWidth) (st : Shallow.MemState) (σ : List Shallow.Slice)
    (args : List Val) :
    SepNoTpidr ((V4CallSpec.ofShallowSummaryAt ccId S st σ).pre args) := by
  dsimp only [V4CallSpec.ofShallowSummaryAt]; infer_instance

instance sepNoTpidr_v4CallSpec_ofShallowSummaryAt_post (ccId : CallConvId)
    (S : Shallow.CallSummary RegWidth) (st : Shallow.MemState) (σ : List Shallow.Slice)
    (args rets : List Val) :
    SepNoTpidr ((V4CallSpec.ofShallowSummaryAt ccId S st σ).post args rets) := by
  dsimp only [V4CallSpec.ofShallowSummaryAt]; infer_instance

instance sepNoTpidr_v4CallSpec_ofShallowWorldAt_pre {U : Type} (ccId : CallConvId)
    (spec : Shallow.ShallowState U SepProp) [∀ u, SepNoTpidr (spec.interpState u)]
    (S : Shallow.CallSummary RegWidth) (w : Shallow.WorldState U) (σ : List Shallow.Slice)
    (args : List Val) :
    SepNoTpidr ((V4CallSpec.ofShallowWorldAt ccId spec S w σ).pre args) := by
  dsimp only [V4CallSpec.ofShallowWorldAt]; infer_instance

instance sepNoTpidr_v4CallSpec_ofShallowWorldAt_post {U : Type} (ccId : CallConvId)
    (spec : Shallow.ShallowState U SepProp) [∀ u, SepNoTpidr (spec.interpState u)]
    (S : Shallow.CallSummary RegWidth) (w : Shallow.WorldState U) (σ : List Shallow.Slice)
    (args rets : List Val) :
    SepNoTpidr ((V4CallSpec.ofShallowWorldAt ccId spec S w σ).post args rets) := by
  dsimp only [V4CallSpec.ofShallowWorldAt]; infer_instance

instance sepNoTpidr_v4CallSpec_ofWorldCallSummaryAt_pre {U : Type} (ccId : CallConvId)
    (spec : Shallow.ShallowState U SepProp) [∀ u, SepNoTpidr (spec.interpState u)]
    (S : Shallow.WorldCallSummary U RegWidth) (w : Shallow.WorldState U)
    (σ : List Shallow.Slice) (args : List Val) :
    SepNoTpidr ((V4CallSpec.ofWorldSummaryAt ccId spec S w σ).pre args) := by
  dsimp only [V4CallSpec.ofWorldSummaryAt]; infer_instance

instance sepNoTpidr_v4CallSpec_ofWorldCallSummaryAt_post {U : Type} (ccId : CallConvId)
    (spec : Shallow.ShallowState U SepProp) [∀ u, SepNoTpidr (spec.interpState u)]
    (S : Shallow.WorldCallSummary U RegWidth) (w : Shallow.WorldState U)
    (σ : List Shallow.Slice) (args rets : List Val) :
    SepNoTpidr ((V4CallSpec.ofWorldSummaryAt ccId spec S w σ).post args rets) := by
  dsimp only [V4CallSpec.ofWorldSummaryAt]; infer_instance

instance sepNoTpidr_shallow_uninitRegionState (u : Shallow.UninitRegion) :
    SepNoTpidr ((Shallow.uninitRegionState (L := AtomSep.IPM.instIpmLogicAtomSep)).interpState u) :=
  sepNoTpidr_ptsToUninit u.base u.len

/-! ### `AtomSep.IPM.instIpmLogicAtomSep` `@[simp]` Normalization Bridges -/

@[simp] theorem arm64Ipm_emp :
    AtomSep.IPM.instIpmLogicAtomSep.emp = AtomSep.emp := rfl

@[simp] theorem arm64Ipm_pure (φ : Prop) :
    AtomSep.IPM.instIpmLogicAtomSep.pure φ = AtomSep.pure φ := rfl

@[simp] theorem arm64Ipm_sepConj (P Q : SepProp) :
    AtomSep.IPM.instIpmLogicAtomSep.sepConj P Q = AtomSep.sepConj P Q := rfl

@[simp] theorem arm64Ipm_sepImp (P Q : SepProp) :
    AtomSep.IPM.instIpmLogicAtomSep.sepImp P Q = AtomSep.sepImp P Q := rfl

@[simp] theorem arm64Ipm_sepExistsT {α : Type} (Φ : α → SepProp) :
    AtomSep.IPM.instIpmLogicAtomSep.sepExistsT Φ = AtomSep.sepExists Φ := rfl

@[simp] theorem arm64Ipm_sepForallT {α : Type} (Φ : α → SepProp) :
    AtomSep.IPM.instIpmLogicAtomSep.sepForallT Φ = AtomSep.sepForall Φ := rfl

@[simp] theorem arm64Ipm_bupd (P : SepProp) :
    AtomSep.IPM.instIpmLogicAtomSep.bupd P = AtomSep.bupd P := rfl

@[simp] theorem arm64Ipm_sepOr (P Q : SepProp) :
    AtomSep.IPM.instIpmLogicAtomSep.sepOr P Q = AtomSep.sepOr P Q := rfl

@[simp] theorem arm64Ipm_ptsTo (a : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    AtomSep.IPM.instIpmLogicAtomSep.ptsTo a dq bs = AtomSep.ptsTo a dq bs := rfl

@[simp] theorem arm64Ipm_ptsToUninit (a : BitVec 64) (n : Nat) :
    AtomSep.IPM.instIpmLogicAtomSep.ptsToUninit a n = AtomSep.ptsToUninit a n := rfl

@[simp] theorem arm64Ipm_entails (P Q : SepProp) :
    AtomSep.IPM.instIpmLogicAtomSep.Entails P Q = AtomSep.Entails P Q := rfl

/-! ## 2. `RegionLiftTerm` ↔ `Arm64AtomBridge` Bridges -/

/-- `.erased` concrete-`AtomSep` single-block constructor for `Shallow.RegionLiftTerm`
    (eliminating `emitLeak .erased (.blockEntry _)` and polymorphic `IpmLogic` heads). -/
theorem regionLiftTerm_single_block_erased {U : Type}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {stSpec : Shallow.ShallowState U SepProp} {rv : Shallow.RegionView} {blk : V4Block}
    {pre : List Val → Shallow.WorldState U → Prop} {exitPost : Shallow.RegionPost U}
    (hBlk : fn.blocks[rv.entry]? = some blk := by rfl)
    (hStep : ∀ (args : List Val) (w : Shallow.WorldState U) (F : SepProp),
      pre args w →
      (∀ (exitBlk : BlockId) (exitArgs : List Val) (w' : Shallow.WorldState U),
        exitBlk ∈ rv.exits → exitPost exitBlk exitArgs w' →
        (Shallow.interpWorld stSpec w' ∗ F) ⊢
          wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit exitBlk exitArgs) →
      (Shallow.interpWorld stSpec w ∗ F) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab onExit blk.ops args.reverse fun env' =>
          wpTerm arm64V4Arch .erased envCtx rv.entry
            (wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit)
            post tailPost blk.term env') :
    Shallow.RegionLiftTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit
      stSpec rv pre exitPost :=
  Shallow.regionLiftTerm_single_block hBlk fun args w F hPre hExit => by
    change (Shallow.interpWorld stSpec w ∗ F) ⊢ (emp ∗ _)
    rw [emp_sepConj]
    exact hStep args w F hPre hExit

private theorem wpFnTerm_strip_noAllocas_cfg {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {fn : V4Fn} {ab : AllocaId → BitVec 64} {spec : V4CallSpec SepProp}
    {onExit : ProcessOutcome → Prop} {args : List Val}
    (hAlloc : fn.allocas = [])
    (hWp : spec.pre args ⊢ wpFnTerm arm64V4Arch .erased envCtx cfg fn ab
      (spec.post args) (spec.post args) (fun out _ => onExit out) args) :
    (spec.pre args ∗ allocaRes fn.allocas ab) ⊢
      wpFnTerm arm64V4Arch .erased envCtx cfg fn ab
        (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
        (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
        (fun out _ => onExit out) args := by
  rw [hAlloc, allocaRes_nil, sepConj_emp]
  exact Entails.trans hWp (wpFnTerm_mono arm64V4Arch .erased envCtx cfg fn ab
    (fun _ => by rw [emp_sepConj]; exact bupd_intro _)
    (fun _ => by rw [emp_sepConj]; exact bupd_intro _)
    (fun _ _ h => h) args)

/-- Lift `Shallow.RegionLiftTerm` + `Arm64AbiLowerSoundTermNoTpidr` into `AbiCallOk`
    (zero `SepNoTpidr` or `tpidrOwn` obligations). -/
theorem abiCallOk_of_regionLiftTerm_abiNoTpidr {U : Type}
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {fn : V4Fn} {stSpec : Shallow.ShallowState U SepProp} {rv : Shallow.RegionView}
    {pre : (AllocaId → BitVec 64) → List Val → Shallow.WorldState U → Prop}
    {exitPost : Shallow.RegionPost U} {callSpec : V4CallSpec SepProp}
    (hLower : Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx cc stackNeed flavor fn)
    (hPre : ∀ args ab, (callSpec.pre args ∗ allocaRes fn.allocas ab) ⊢
      ∃ₛ w : Shallow.WorldState U, ⌜pre ab args w⌝ ∗ Shallow.interpWorld stSpec w)
    (hLift : ∀ (args : List Val) (ab : AllocaId → BitVec 64) (w0 : Shallow.WorldState U),
      pre ab args w0 →
      Shallow.RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
        (fun rets => |==> (allocaRes fn.allocas ab ∗ callSpec.post args rets))
        (fun rets => |==> (allocaRes fn.allocas ab ∗ callSpec.post args rets))
        (fun out _ => onExit out) stSpec rv (pre ab) exitPost)
    (hEntry : rv.entry = fn.entry := by rfl) (hExits : rv.exits = [] := by rfl) :
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed callSpec) flavor := by
  refine abiCallOk_of_abiLowerSoundTermNoTpidr hLower (fun args ab =>
    Entails.trans (hPre args ab) (sepExists_elim fun w => pure_sepConj_elim_left fun hPreW => ?_))
  refine Entails.trans (Entails.of_eq (sepConj_emp _).symm)
    (Shallow.wpFnTerm_of_regionLiftTerm hEntry hExits (hLift args ab w hPreW) hPreW)

/-- Lift `Shallow.RegionLiftTerm` + `Arm64AbiLowerSoundTermNoTpidr` into persistent `FnSpecAt`
    (zero `SepNoTpidr` or `tpidrOwn` obligations). -/
theorem fnSpecAt_of_regionLiftTerm_abiNoTpidr {U : Type}
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {fn : V4Fn} {stSpec : Shallow.ShallowState U SepProp} {rv : Shallow.RegionView}
    {pre : (AllocaId → BitVec 64) → List Val → Shallow.WorldState U → Prop}
    {exitPost : Shallow.RegionPost U} {callSpec : V4CallSpec SepProp} {sig : CallSig}
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig)
    (hLower : Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx cc stackNeed flavor fn)
    (hPre : ∀ args ab, (callSpec.pre args ∗ allocaRes fn.allocas ab) ⊢
      ∃ₛ w : Shallow.WorldState U, ⌜pre ab args w⌝ ∗ Shallow.interpWorld stSpec w)
    (hLift : ∀ (args : List Val) (ab : AllocaId → BitVec 64) (w0 : Shallow.WorldState U),
      pre ab args w0 →
      Shallow.RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
        (fun rets => |==> (allocaRes fn.allocas ab ∗ callSpec.post args rets))
        (fun rets => |==> (allocaRes fn.allocas ab ∗ callSpec.post args rets))
        (fun out _ => onExit out) stSpec rv (pre ab) exitPost)
    (hEntry : rv.entry = fn.entry := by rfl) (hExits : rv.exits = [] := by rfl) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig callSpec) := by
  refine fnSpecAt_of_abiLowerSoundTermNoTpidr hSig hLower (fun args ab =>
    Entails.trans (hPre args ab) (sepExists_elim fun w => pure_sepConj_elim_left fun hPreW => ?_))
  refine Entails.trans (Entails.of_eq (sepConj_emp _).symm)
    (Shallow.wpFnTerm_of_regionLiftTerm hEntry hExits (hLift args ab w hPreW) hPreW)

/-- Lift `Shallow.RegionLiftTerm` + `Arm64AbiLowerSoundTermNoTpidr` into `AbiCallOk` when
    `fn.allocas = []` (eliminating `allocaRes []`, `|==>`, and `SepNoTpidr` boilerplate). -/
theorem abiCallOk_of_regionLiftTerm_abiNoTpidr_noAllocas {U : Type}
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {fn : V4Fn} {stSpec : Shallow.ShallowState U SepProp} {rv : Shallow.RegionView}
    {pre : List Val → Shallow.WorldState U → Prop} {exitPost : Shallow.RegionPost U}
    {callSpec : V4CallSpec SepProp}
    (hLower : Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx cc stackNeed flavor fn)
    (hPre : ∀ args, callSpec.pre args ⊢
      ∃ₛ w : Shallow.WorldState U, ⌜pre args w⌝ ∗ Shallow.interpWorld stSpec w)
    (hLift : ∀ (args : List Val) (ab : AllocaId → BitVec 64) (w0 : Shallow.WorldState U),
      pre args w0 →
      Shallow.RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
        (callSpec.post args) (callSpec.post args) (fun out _ => onExit out) stSpec rv pre exitPost)
    (hAlloc : fn.allocas = [] := by rfl)
    (hEntry : rv.entry = fn.entry := by rfl) (hExits : rv.exits = [] := by rfl) :
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed callSpec) flavor := by
  refine abiCallOk_of_abiLowerSoundTermNoTpidr hLower fun args ab =>
    wpFnTerm_strip_noAllocas_cfg hAlloc <|
      Entails.trans (hPre args) (sepExists_elim fun w => pure_sepConj_elim_left fun hPreW =>
        Entails.trans (Entails.of_eq (sepConj_emp _).symm)
          (Shallow.wpFnTerm_of_regionLiftTerm hEntry hExits (hLift args ab w hPreW) hPreW))

/-- Lift `Shallow.RegionLiftTerm` + `Arm64AbiLowerSoundTermNoTpidr` into persistent `FnSpecAt`
    when `fn.allocas = []` (eliminating `allocaRes []`, `|==>`, and `SepNoTpidr` boilerplate). -/
theorem fnSpecAt_of_regionLiftTerm_abiNoTpidr_noAllocas {U : Type}
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {fn : V4Fn} {stSpec : Shallow.ShallowState U SepProp} {rv : Shallow.RegionView}
    {pre : List Val → Shallow.WorldState U → Prop} {exitPost : Shallow.RegionPost U}
    {callSpec : V4CallSpec SepProp} {sig : CallSig}
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig)
    (hLower : Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx cc stackNeed flavor fn)
    (hPre : ∀ args, callSpec.pre args ⊢
      ∃ₛ w : Shallow.WorldState U, ⌜pre args w⌝ ∗ Shallow.interpWorld stSpec w)
    (hLift : ∀ (args : List Val) (ab : AllocaId → BitVec 64) (w0 : Shallow.WorldState U),
      pre args w0 →
      Shallow.RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
        (callSpec.post args) (callSpec.post args) (fun out _ => onExit out) stSpec rv pre exitPost)
    (hAlloc : fn.allocas = [] := by rfl)
    (hEntry : rv.entry = fn.entry := by rfl) (hExits : rv.exits = [] := by rfl) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig callSpec) := by
  refine fnSpecAt_of_abiLowerSoundTermNoTpidr_noAllocas hAlloc hSig hLower (fun args ab =>
    Entails.trans (hPre args) (sepExists_elim fun w => pure_sepConj_elim_left fun hPreW => ?_))
  refine Entails.trans (Entails.of_eq (sepConj_emp _).symm)
    (Shallow.wpFnTerm_of_regionLiftTerm hEntry hExits (hLift args ab w hPreW) hPreW)

/-- Lift `Shallow.RegionLiftTerm` + `Arm64AbiLowerSoundTermNoTpidrWith` into `AbiCallOk`. -/
theorem abiCallOk_of_regionLiftTerm_abiNoTpidrWith {U : Type}
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    {stSpec : Shallow.ShallowState U SepProp} {rv : Shallow.RegionView}
    {pre : (AllocaId → BitVec 64) → List Val → Shallow.WorldState U → Prop}
    {exitPost : Shallow.RegionPost U} {callSpec : V4CallSpec SepProp}
    (hLower : Arm64AbiLowerSoundTermNoTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fn)
    (hPre : ∀ args ab, abPred ab → (callSpec.pre args ∗ allocaRes fn.allocas ab) ⊢
      ∃ₛ w : Shallow.WorldState U, ⌜pre ab args w⌝ ∗ Shallow.interpWorld stSpec w)
    (hLift : ∀ (args : List Val) (ab : AllocaId → BitVec 64) (w0 : Shallow.WorldState U),
      abPred ab → pre ab args w0 →
      Shallow.RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
        (fun rets => |==> (allocaRes fn.allocas ab ∗ callSpec.post args rets))
        (fun rets => |==> (allocaRes fn.allocas ab ∗ callSpec.post args rets))
        (fun out _ => onExit out) stSpec rv (pre ab) exitPost)
    (hEntry : rv.entry = fn.entry := by rfl) (hExits : rv.exits = [] := by rfl) :
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed callSpec) flavor := by
  refine abiCallOk_of_abiLowerSoundTermNoTpidrWith hLower (fun args ab hAb =>
    Entails.trans (hPre args ab hAb) (sepExists_elim fun w => pure_sepConj_elim_left fun hPreW => ?_))
  refine Entails.trans (Entails.of_eq (sepConj_emp _).symm)
    (Shallow.wpFnTerm_of_regionLiftTerm hEntry hExits (hLift args ab w hAb hPreW) hPreW)

/-- Lift `Shallow.RegionLiftTerm` + `Arm64AbiLowerSoundTermNoTpidrWith` into persistent `FnSpecAt`. -/
theorem fnSpecAt_of_regionLiftTerm_abiNoTpidrWith {U : Type}
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    {stSpec : Shallow.ShallowState U SepProp} {rv : Shallow.RegionView}
    {pre : (AllocaId → BitVec 64) → List Val → Shallow.WorldState U → Prop}
    {exitPost : Shallow.RegionPost U} {callSpec : V4CallSpec SepProp} {sig : CallSig}
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig)
    (hLower : Arm64AbiLowerSoundTermNoTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fn)
    (hPre : ∀ args ab, abPred ab → (callSpec.pre args ∗ allocaRes fn.allocas ab) ⊢
      ∃ₛ w : Shallow.WorldState U, ⌜pre ab args w⌝ ∗ Shallow.interpWorld stSpec w)
    (hLift : ∀ (args : List Val) (ab : AllocaId → BitVec 64) (w0 : Shallow.WorldState U),
      abPred ab → pre ab args w0 →
      Shallow.RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
        (fun rets => |==> (allocaRes fn.allocas ab ∗ callSpec.post args rets))
        (fun rets => |==> (allocaRes fn.allocas ab ∗ callSpec.post args rets))
        (fun out _ => onExit out) stSpec rv (pre ab) exitPost)
    (hEntry : rv.entry = fn.entry := by rfl) (hExits : rv.exits = [] := by rfl) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig callSpec) := by
  refine fnSpecAt_of_abiLowerSoundTermNoTpidrWith hSig hLower (fun args ab hAb =>
    Entails.trans (hPre args ab hAb) (sepExists_elim fun w => pure_sepConj_elim_left fun hPreW => ?_))
  refine Entails.trans (Entails.of_eq (sepConj_emp _).symm)
    (Shallow.wpFnTerm_of_regionLiftTerm hEntry hExits (hLift args ab w hAb hPreW) hPreW)

/-- Lift `Shallow.RegionLiftTerm` + `Arm64AbiLowerSoundTermNoTpidrWith` into `AbiCallOk` when
    `fn.allocas = []` (matching `v4_emit_with = true` + `v4_no_tpidr = true`). -/
theorem abiCallOk_of_regionLiftTerm_abiNoTpidrWith_noAllocas {U : Type}
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    {stSpec : Shallow.ShallowState U SepProp} {rv : Shallow.RegionView}
    {pre : List Val → Shallow.WorldState U → Prop} {exitPost : Shallow.RegionPost U}
    {callSpec : V4CallSpec SepProp}
    (hLower : Arm64AbiLowerSoundTermNoTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fn)
    (hPre : ∀ args, callSpec.pre args ⊢
      ∃ₛ w : Shallow.WorldState U, ⌜pre args w⌝ ∗ Shallow.interpWorld stSpec w)
    (hLift : ∀ (args : List Val) (ab : AllocaId → BitVec 64) (w0 : Shallow.WorldState U),
      abPred ab → pre args w0 →
      Shallow.RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
        (callSpec.post args) (callSpec.post args) (fun out _ => onExit out) stSpec rv pre exitPost)
    (hAlloc : fn.allocas = [] := by rfl)
    (hEntry : rv.entry = fn.entry := by rfl) (hExits : rv.exits = [] := by rfl) :
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed callSpec) flavor := by
  refine abiCallOk_of_abiLowerSoundTermNoTpidrWith hLower fun args ab hAb =>
    wpFnTerm_strip_noAllocas_cfg hAlloc <|
      Entails.trans (hPre args) (sepExists_elim fun w => pure_sepConj_elim_left fun hPreW =>
        Entails.trans (Entails.of_eq (sepConj_emp _).symm)
          (Shallow.wpFnTerm_of_regionLiftTerm hEntry hExits (hLift args ab w hAb hPreW) hPreW))

/-- Lift `Shallow.RegionLiftTerm` + `Arm64AbiLowerSoundTermNoTpidrWith` into persistent `FnSpecAt`
    when `fn.allocas = []` (matching `v4_emit_with = true` + `v4_no_tpidr = true`). -/
theorem fnSpecAt_of_regionLiftTerm_abiNoTpidrWith_noAllocas {U : Type}
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    {stSpec : Shallow.ShallowState U SepProp} {rv : Shallow.RegionView}
    {pre : List Val → Shallow.WorldState U → Prop} {exitPost : Shallow.RegionPost U}
    {callSpec : V4CallSpec SepProp} {sig : CallSig}
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig)
    (hLower : Arm64AbiLowerSoundTermNoTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fn)
    (hPre : ∀ args, callSpec.pre args ⊢
      ∃ₛ w : Shallow.WorldState U, ⌜pre args w⌝ ∗ Shallow.interpWorld stSpec w)
    (hLift : ∀ (args : List Val) (ab : AllocaId → BitVec 64) (w0 : Shallow.WorldState U),
      abPred ab → pre args w0 →
      Shallow.RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
        (callSpec.post args) (callSpec.post args) (fun out _ => onExit out) stSpec rv pre exitPost)
    (hAlloc : fn.allocas = [] := by rfl)
    (hEntry : rv.entry = fn.entry := by rfl) (hExits : rv.exits = [] := by rfl) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig callSpec) := by
  refine fnSpecAt_of_abiLowerSoundTermNoTpidrWith hSig hLower fun args ab hAb =>
    wpFnTerm_strip_noAllocas_cfg hAlloc <|
      Entails.trans (hPre args) (sepExists_elim fun w => pure_sepConj_elim_left fun hPreW =>
        Entails.trans (Entails.of_eq (sepConj_emp _).symm)
          (Shallow.wpFnTerm_of_regionLiftTerm hEntry hExits (hLift args ab w hAb hPreW) hPreW))

/-- Lift `Shallow.RegionLiftTerm` + `Arm64AbiLowerSoundTermTpidr` into `AbiCallOk`
    (complementing `fnSpecAt_of_regionLiftTerm_abi`). -/
theorem abiCallOk_of_regionLiftTerm_abiTpidr {U : Type}
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {fn : V4Fn} {stSpec : Shallow.ShallowState U SepProp} {rv : Shallow.RegionView}
    {pre : (AllocaId → BitVec 64) → List Val → Shallow.WorldState U → Prop}
    {exitPost : Shallow.RegionPost U} {callSpec : V4CallSpec SepProp}
    [∀ args, SepNoTpidr (callSpec.pre args)] [∀ args rets, SepNoTpidr (callSpec.post args rets)]
    (hLower : Arm64AbiLowerSoundTermTpidr onExit entry ctx envCtx cc stackNeed flavor fn)
    (hPre : ∀ args ab, (callSpec.pre args ∗ allocaRes fn.allocas ab) ⊢
      ∃ₛ w : Shallow.WorldState U, ⌜pre ab args w⌝ ∗ Shallow.interpWorld stSpec w)
    (hLift : ∀ (tp : BitVec 64) (args : List Val) (ab : AllocaId → BitVec 64)
        (w0 : Shallow.WorldState U), pre ab args w0 →
      Shallow.RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
        (fun rets => |==> (allocaRes fn.allocas ab ∗ callSpec.post args rets))
        (fun rets => |==> (allocaRes fn.allocas ab ∗ callSpec.post args rets))
        (fun out _ => onExit out) stSpec rv (pre ab) exitPost)
    (hEntry : rv.entry = fn.entry := by rfl) (hExits : rv.exits = [] := by rfl) :
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed callSpec) flavor := by
  refine abiCallOk_of_abiLowerSoundTermTpidr hLower (fun tp args ab =>
    Entails.trans (hPre args ab) (sepExists_elim fun w => pure_sepConj_elim_left fun hPreW => ?_))
  refine Entails.trans (Entails.of_eq (sepConj_emp _).symm)
    (Shallow.wpFnTerm_of_regionLiftTerm hEntry hExits (hLift tp args ab w hPreW) hPreW)

/-- Lift `Shallow.RegionLiftTerm` + `Arm64AbiLowerSoundTermTpidr` into `AbiCallOk` when
    `fn.allocas = []` (eliminating `allocaRes []` and `|==>` boilerplate). -/
theorem abiCallOk_of_regionLiftTerm_abiTpidr_noAllocas {U : Type}
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {fn : V4Fn} {stSpec : Shallow.ShallowState U SepProp} {rv : Shallow.RegionView}
    {pre : List Val → Shallow.WorldState U → Prop} {exitPost : Shallow.RegionPost U}
    {callSpec : V4CallSpec SepProp}
    [∀ args, SepNoTpidr (callSpec.pre args)] [∀ args rets, SepNoTpidr (callSpec.post args rets)]
    (hLower : Arm64AbiLowerSoundTermTpidr onExit entry ctx envCtx cc stackNeed flavor fn)
    (hPre : ∀ args, callSpec.pre args ⊢
      ∃ₛ w : Shallow.WorldState U, ⌜pre args w⌝ ∗ Shallow.interpWorld stSpec w)
    (hLift : ∀ (tp : BitVec 64) (args : List Val) (ab : AllocaId → BitVec 64)
        (w0 : Shallow.WorldState U), pre args w0 →
      Shallow.RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
        (callSpec.post args) (callSpec.post args) (fun out _ => onExit out) stSpec rv pre exitPost)
    (hAlloc : fn.allocas = [] := by rfl)
    (hEntry : rv.entry = fn.entry := by rfl) (hExits : rv.exits = [] := by rfl) :
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed callSpec) flavor := by
  refine abiCallOk_of_abiLowerSoundTermTpidr_noAllocas hAlloc hLower (fun tp args ab =>
    Entails.trans (hPre args) (sepExists_elim fun w => pure_sepConj_elim_left fun hPreW => ?_))
  refine Entails.trans (Entails.of_eq (sepConj_emp _).symm)
    (Shallow.wpFnTerm_of_regionLiftTerm hEntry hExits (hLift tp args ab w hPreW) hPreW)

/-- Lift `Shallow.RegionLiftTerm` + `Arm64AbiLowerSoundTermTpidr` into persistent `FnSpecAt`
    when `fn.allocas = []` (eliminating `allocaRes []` and `|==>` boilerplate). -/
theorem fnSpecAt_of_regionLiftTerm_abiTpidr_noAllocas {U : Type}
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {fn : V4Fn} {stSpec : Shallow.ShallowState U SepProp} {rv : Shallow.RegionView}
    {pre : List Val → Shallow.WorldState U → Prop} {exitPost : Shallow.RegionPost U}
    {callSpec : V4CallSpec SepProp} {sig : CallSig}
    [∀ args, SepNoTpidr (callSpec.pre args)] [∀ args rets, SepNoTpidr (callSpec.post args rets)]
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig)
    (hLower : Arm64AbiLowerSoundTermTpidr onExit entry ctx envCtx cc stackNeed flavor fn)
    (hPre : ∀ args, callSpec.pre args ⊢
      ∃ₛ w : Shallow.WorldState U, ⌜pre args w⌝ ∗ Shallow.interpWorld stSpec w)
    (hLift : ∀ (tp : BitVec 64) (args : List Val) (ab : AllocaId → BitVec 64)
        (w0 : Shallow.WorldState U), pre args w0 →
      Shallow.RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
        (callSpec.post args) (callSpec.post args) (fun out _ => onExit out) stSpec rv pre exitPost)
    (hAlloc : fn.allocas = [] := by rfl)
    (hEntry : rv.entry = fn.entry := by rfl) (hExits : rv.exits = [] := by rfl) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig callSpec) := by
  refine fnSpecAt_of_abiLowerSoundTermTpidr_noAllocas hAlloc hSig hLower (fun tp args ab =>
    Entails.trans (hPre args) (sepExists_elim fun w => pure_sepConj_elim_left fun hPreW => ?_))
  refine Entails.trans (Entails.of_eq (sepConj_emp _).symm)
    (Shallow.wpFnTerm_of_regionLiftTerm hEntry hExits (hLift tp args ab w hPreW) hPreW)

/-- `MemState`-only (`U = Unit`) convenience specialization of
    `abiCallOk_of_regionLiftTerm_abiNoTpidr_noAllocas`. -/
theorem abiCallOk_of_regionLiftTerm_mem_abiNoTpidr_noAllocas
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {fn : V4Fn} {rv : Shallow.RegionView}
    {pre : List Val → Shallow.MemState → Prop} {exitPost : Shallow.RegionPost Unit}
    {callSpec : V4CallSpec SepProp}
    (hLower : Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx cc stackNeed flavor fn)
    (hPre : ∀ args, callSpec.pre args ⊢
      ∃ₛ st : Shallow.MemState, ⌜pre args st⌝ ∗ Shallow.interp st)
    (hLift : ∀ (args : List Val) (ab : AllocaId → BitVec 64) (st0 : Shallow.MemState),
      pre args st0 →
      Shallow.RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
        (callSpec.post args) (callSpec.post args) (fun out _ => onExit out)
        (Shallow.ShallowState.unit (L := AtomSep.IPM.instIpmLogicAtomSep)) rv
        (fun vs w => pre vs w.mem) exitPost)
    (hAlloc : fn.allocas = [] := by rfl)
    (hEntry : rv.entry = fn.entry := by rfl) (hExits : rv.exits = [] := by rfl) :
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed callSpec) flavor :=
  abiCallOk_of_regionLiftTerm_abiNoTpidr_noAllocas hLower
    (fun args => Entails.trans (hPre args) (sepExists_elim fun st =>
      Entails.trans (by rw [← Shallow.interpWorld_unit_eq ⟨st, ()⟩]; exact Entails.refl _)
        (sepExists_intro _ ⟨st, ()⟩)))
    (fun args ab w0 hP => hLift args ab w0.mem hP) hAlloc hEntry hExits

/-- `MemState`-only (`U = Unit`) convenience specialization of
    `abiCallOk_of_regionLiftTerm_abiNoTpidrWith_noAllocas`. -/
theorem abiCallOk_of_regionLiftTerm_mem_abiNoTpidrWith_noAllocas
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn} {rv : Shallow.RegionView}
    {pre : List Val → Shallow.MemState → Prop} {exitPost : Shallow.RegionPost Unit}
    {callSpec : V4CallSpec SepProp}
    (hLower : Arm64AbiLowerSoundTermNoTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fn)
    (hPre : ∀ args, callSpec.pre args ⊢
      ∃ₛ st : Shallow.MemState, ⌜pre args st⌝ ∗ Shallow.interp st)
    (hLift : ∀ (args : List Val) (ab : AllocaId → BitVec 64) (st0 : Shallow.MemState),
      abPred ab → pre args st0 →
      Shallow.RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
        (callSpec.post args) (callSpec.post args) (fun out _ => onExit out)
        (Shallow.ShallowState.unit (L := AtomSep.IPM.instIpmLogicAtomSep)) rv
        (fun vs w => pre vs w.mem) exitPost)
    (hAlloc : fn.allocas = [] := by rfl)
    (hEntry : rv.entry = fn.entry := by rfl) (hExits : rv.exits = [] := by rfl) :
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed callSpec) flavor :=
  abiCallOk_of_regionLiftTerm_abiNoTpidrWith_noAllocas hLower
    (fun args => Entails.trans (hPre args) (sepExists_elim fun st =>
      Entails.trans (by rw [← Shallow.interpWorld_unit_eq ⟨st, ()⟩]; exact Entails.refl _)
        (sepExists_intro _ ⟨st, ()⟩)))
    (fun args ab w0 hAb hP => hLift args ab w0.mem hAb hP) hAlloc hEntry hExits

/-- `MemState`-only (`U = Unit`) convenience specialization of
    `fnSpecAt_of_regionLiftTerm_abiNoTpidr_noAllocas`. -/
theorem fnSpecAt_of_regionLiftTerm_mem_abiNoTpidr_noAllocas
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {fn : V4Fn} {rv : Shallow.RegionView}
    {pre : List Val → Shallow.MemState → Prop} {exitPost : Shallow.RegionPost Unit}
    {callSpec : V4CallSpec SepProp} {sig : CallSig}
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig)
    (hLower : Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx cc stackNeed flavor fn)
    (hPre : ∀ args, callSpec.pre args ⊢
      ∃ₛ st : Shallow.MemState, ⌜pre args st⌝ ∗ Shallow.interp st)
    (hLift : ∀ (args : List Val) (ab : AllocaId → BitVec 64) (st0 : Shallow.MemState),
      pre args st0 →
      Shallow.RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
        (callSpec.post args) (callSpec.post args) (fun out _ => onExit out)
        (Shallow.ShallowState.unit (L := AtomSep.IPM.instIpmLogicAtomSep)) rv
        (fun vs w => pre vs w.mem) exitPost)
    (hAlloc : fn.allocas = [] := by rfl)
    (hEntry : rv.entry = fn.entry := by rfl) (hExits : rv.exits = [] := by rfl) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig callSpec) :=
  fnSpecAt_of_regionLiftTerm_abiNoTpidr_noAllocas hSig hLower
    (fun args => Entails.trans (hPre args) (sepExists_elim fun st =>
      Entails.trans (by rw [← Shallow.interpWorld_unit_eq ⟨st, ()⟩]; exact Entails.refl _)
        (sepExists_intro _ ⟨st, ()⟩)))
    (fun args ab w0 hP => hLift args ab w0.mem hP) hAlloc hEntry hExits

/-- `MemState`-only (`U = Unit`) convenience specialization of
    `fnSpecAt_of_regionLiftTerm_abiNoTpidrWith_noAllocas`. -/
theorem fnSpecAt_of_regionLiftTerm_mem_abiNoTpidrWith_noAllocas
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn} {rv : Shallow.RegionView}
    {pre : List Val → Shallow.MemState → Prop} {exitPost : Shallow.RegionPost Unit}
    {callSpec : V4CallSpec SepProp} {sig : CallSig}
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig)
    (hLower : Arm64AbiLowerSoundTermNoTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fn)
    (hPre : ∀ args, callSpec.pre args ⊢
      ∃ₛ st : Shallow.MemState, ⌜pre args st⌝ ∗ Shallow.interp st)
    (hLift : ∀ (args : List Val) (ab : AllocaId → BitVec 64) (st0 : Shallow.MemState),
      abPred ab → pre args st0 →
      Shallow.RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
        (callSpec.post args) (callSpec.post args) (fun out _ => onExit out)
        (Shallow.ShallowState.unit (L := AtomSep.IPM.instIpmLogicAtomSep)) rv
        (fun vs w => pre vs w.mem) exitPost)
    (hAlloc : fn.allocas = [] := by rfl)
    (hEntry : rv.entry = fn.entry := by rfl) (hExits : rv.exits = [] := by rfl) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig callSpec) :=
  fnSpecAt_of_regionLiftTerm_abiNoTpidrWith_noAllocas hSig hLower
    (fun args => Entails.trans (hPre args) (sepExists_elim fun st =>
      Entails.trans (by rw [← Shallow.interpWorld_unit_eq ⟨st, ()⟩]; exact Entails.refl _)
        (sepExists_intro _ ⟨st, ()⟩)))
    (fun args ab w0 hAb hP => hLift args ab w0.mem hAb hP) hAlloc hEntry hExits

/-- Whole-function flat CFG invariant-table entry bridge for `FnSpecAt` over arbitrary
    `ShallowState U SepProp` and `Arm64AbiLowerSoundTermNoTpidr` (design adopted from Kraken's
    `MachineWP.cfg` + `cfg_cases`). Drops directly into a `∀ b ∈ blocks, ...` goal ready for
    `v4_cfg_cases` + `v4_vcgen`. -/
theorem fnSpecAt_of_cfgTable_abiNoTpidr_noAllocas {U : Type}
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {fn : V4Fn} {stSpec : Shallow.ShallowState U SepProp}
    {pre : List Val → Shallow.WorldState U → Prop}
    {callSpec : V4CallSpec SepProp} {sig : CallSig}
    (blocks : List BlockId)
    (T : List Val → (AllocaId → BitVec 64) → Shallow.WorldState U →
      BlockId → List Val → Shallow.WorldState U → Prop)
    (μ : List Val → (AllocaId → BitVec 64) → Shallow.WorldState U →
      BlockId → List Val → Shallow.WorldState U → Nat)
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig)
    (hLower : Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx cc stackNeed flavor fn)
    (hPre : ∀ args, callSpec.pre args ⊢
      ∃ₛ w : Shallow.WorldState U, ⌜pre args w⌝ ∗ Shallow.interpWorld stSpec w)
    (hEntryMem : fn.entry ∈ blocks := by decide)
    (hInit : ∀ (args : List Val) (ab : AllocaId → BitVec 64) (w0 : Shallow.WorldState U),
      pre args w0 → T args ab w0 fn.entry args w0)
    (hStep : ∀ (args0 : List Val) (ab : AllocaId → BitVec 64) (w0 : Shallow.WorldState U),
      pre args0 w0 →
      ∀ (b : BlockId), b ∈ blocks →
      ∀ (args : List Val) (w : Shallow.WorldState U) (F : SepProp) (m : Nat),
      T args0 ab w0 b args w → μ args0 ab w0 b args w = m →
      (∀ (b' : BlockId), b' ∈ blocks →
        ∀ (args' : List Val) (w' : Shallow.WorldState U),
        T args0 ab w0 b' args' w' → μ args0 ab w0 b' args' w' < m →
        (Shallow.interpWorld stSpec w' ∗ F) ⊢
          wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
            (callSpec.post args0) (callSpec.post args0) (fun out _ => onExit out) b' args') →
      (Shallow.interpWorld stSpec w ∗ F) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
          (callSpec.post args0) (callSpec.post args0) (fun out _ => onExit out) b args)
    (hAlloc : fn.allocas = [] := by rfl) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig callSpec) := by
  refine fnSpecAt_of_abiLowerSoundTermNoTpidr_noAllocas hAlloc hSig hLower fun args0 ab => ?_
  refine Entails.trans (hPre args0) (sepExists_elim fun w0 => ?_)
  refine pure_sepConj_elim_left fun hPre0 => ?_
  refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
  exact Shallow.wpFnTerm_of_cfgTable_blocks (A := arm64V4Arch) (lm := .erased)
    (envCtx := envCtx) (cfg := { tlsBase := 0#64 }) (fn := fn) (ab := ab)
    (post := callSpec.post args0) (tailPost := callSpec.post args0)
    (onExit := fun out _ => onExit out) (spec := stSpec)
    blocks (T args0 ab w0) (μ args0 ab w0)
    (fun b hb args w F m hT hm hJump => hStep args0 ab w0 hPre0 b hb args w F m hT hm hJump)
    hEntryMem (hInit args0 ab w0 hPre0)

/-- `MemState`-only (`U = Unit`) flat CFG invariant-table entry bridge for `FnSpecAt` over
    `Arm64AbiLowerSoundTermNoTpidr` (design adopted from Kraken's `MachineWP.cfg` + `cfg_cases`). -/
theorem fnSpecAt_of_cfgTable_mem_abiNoTpidr_noAllocas
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {fn : V4Fn} {pre : List Val → Shallow.MemState → Prop}
    {callSpec : V4CallSpec SepProp} {sig : CallSig}
    (blocks : List BlockId)
    (T : List Val → (AllocaId → BitVec 64) → Shallow.MemState →
      BlockId → List Val → Shallow.MemState → Prop)
    (μ : List Val → (AllocaId → BitVec 64) → Shallow.MemState →
      BlockId → List Val → Shallow.MemState → Nat)
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig)
    (hLower : Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx cc stackNeed flavor fn)
    (hPre : ∀ args, callSpec.pre args ⊢
      ∃ₛ st : Shallow.MemState, ⌜pre args st⌝ ∗ Shallow.interp st)
    (hEntryMem : fn.entry ∈ blocks := by decide)
    (hInit : ∀ (args : List Val) (ab : AllocaId → BitVec 64) (st0 : Shallow.MemState),
      pre args st0 → T args ab st0 fn.entry args st0)
    (hStep : ∀ (args0 : List Val) (ab : AllocaId → BitVec 64) (st0 : Shallow.MemState),
      pre args0 st0 →
      ∀ (b : BlockId), b ∈ blocks →
      ∀ (args : List Val) (st : Shallow.MemState) (F : SepProp) (m : Nat),
      T args0 ab st0 b args st → μ args0 ab st0 b args st = m →
      (∀ (b' : BlockId), b' ∈ blocks →
        ∀ (args' : List Val) (st' : Shallow.MemState),
        T args0 ab st0 b' args' st' → μ args0 ab st0 b' args' st' < m →
        (Shallow.interp st' ∗ F) ⊢
          wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
            (callSpec.post args0) (callSpec.post args0) (fun out _ => onExit out) b' args') →
      (Shallow.interp st ∗ F) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
          (callSpec.post args0) (callSpec.post args0) (fun out _ => onExit out) b args)
    (hAlloc : fn.allocas = [] := by rfl) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig callSpec) := by
  refine fnSpecAt_of_cfgTable_abiNoTpidr_noAllocas
    (stSpec := Shallow.ShallowState.unit (L := AtomSep.IPM.instIpmLogicAtomSep))
    (pre := fun vs w => pre vs w.mem) blocks
    (fun args0 ab w0 b args w => T args0 ab w0.mem b args w.mem)
    (fun args0 ab w0 b args w => μ args0 ab w0.mem b args w.mem)
    hSig hLower
    (fun args => Entails.trans (hPre args) (sepExists_elim fun st =>
      Entails.trans (by rw [← Shallow.interpWorld_unit_eq ⟨st, ()⟩]; exact Entails.refl _)
        (sepExists_intro _ ⟨st, ()⟩)))
    hEntryMem (fun args ab w0 hP => hInit args ab w0.mem hP) ?_ hAlloc
  intro args0 ab w0 hPre0 b hb args w F m hT hm hJump
  rw [Shallow.interpWorld_unit_eq]
  exact hStep args0 ab w0.mem hPre0 b hb args w.mem F m hT hm fun b' hb' args' st' hT' hlt => by
    have hJ := hJump b' hb' args' ⟨st', ()⟩ hT' hlt
    rwa [Shallow.interpWorld_unit_eq] at hJ

/-- `MemState`-only (`U = Unit`) flat CFG invariant-table entry bridge for `FnSpecAt` over
    `Arm64AbiLowerSoundTermNoTpidrWith` (`abPred`, design adopted from Kraken's `MachineWP.cfg`). -/
theorem fnSpecAt_of_cfgTable_mem_abiNoTpidrWith_noAllocas
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop}
    {fn : V4Fn} {pre : List Val → Shallow.MemState → Prop}
    {callSpec : V4CallSpec SepProp} {sig : CallSig}
    (blocks : List BlockId)
    (T : List Val → (AllocaId → BitVec 64) → Shallow.MemState →
      BlockId → List Val → Shallow.MemState → Prop)
    (μ : List Val → (AllocaId → BitVec 64) → Shallow.MemState →
      BlockId → List Val → Shallow.MemState → Nat)
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig)
    (hLower : Arm64AbiLowerSoundTermNoTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fn)
    (hPre : ∀ args, callSpec.pre args ⊢
      ∃ₛ st : Shallow.MemState, ⌜pre args st⌝ ∗ Shallow.interp st)
    (hEntryMem : fn.entry ∈ blocks := by decide)
    (hInit : ∀ (args : List Val) (ab : AllocaId → BitVec 64) (st0 : Shallow.MemState),
      abPred ab → pre args st0 → T args ab st0 fn.entry args st0)
    (hStep : ∀ (args0 : List Val) (ab : AllocaId → BitVec 64) (st0 : Shallow.MemState),
      abPred ab → pre args0 st0 →
      ∀ (b : BlockId), b ∈ blocks →
      ∀ (args : List Val) (st : Shallow.MemState) (F : SepProp) (m : Nat),
      T args0 ab st0 b args st → μ args0 ab st0 b args st = m →
      (∀ (b' : BlockId), b' ∈ blocks →
        ∀ (args' : List Val) (st' : Shallow.MemState),
        T args0 ab st0 b' args' st' → μ args0 ab st0 b' args' st' < m →
        (Shallow.interp st' ∗ F) ⊢
          wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
            (callSpec.post args0) (callSpec.post args0) (fun out _ => onExit out) b' args') →
      (Shallow.interp st ∗ F) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
          (callSpec.post args0) (callSpec.post args0) (fun out _ => onExit out) b args)
    (hAlloc : fn.allocas = [] := by rfl) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig callSpec) := by
  refine fnSpecAt_of_abiLowerSoundTermNoTpidrWith hSig hLower fun args0 ab hAb =>
    wpFnTerm_strip_noAllocas_cfg hAlloc ?_
  refine Entails.trans (hPre args0) (sepExists_elim fun st0 => ?_)
  refine pure_sepConj_elim_left fun hPre0 => ?_
  refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
  have hWp := Shallow.wpFnTerm_of_cfgTable_blocks (A := arm64V4Arch) (lm := .erased)
    (envCtx := envCtx) (cfg := { tlsBase := 0#64 }) (fn := fn) (ab := ab)
    (post := callSpec.post args0) (tailPost := callSpec.post args0)
    (onExit := fun out _ => onExit out)
    (spec := Shallow.ShallowState.unit (L := AtomSep.IPM.instIpmLogicAtomSep))
    (args := args0) (w := ⟨st0, ()⟩) (F := emp)
    blocks
    (fun b a' w' => T args0 ab st0 b a' w'.mem)
    (fun b a' w' => μ args0 ab st0 b a' w'.mem)
    (fun b hb a' w' F' m hT hm hJump => by
      change (Shallow.interpWorld (Shallow.ShallowState.unit (L := AtomSep.IPM.instIpmLogicAtomSep)) w' ∗ F') ⊢ _
      rw [Shallow.interpWorld_unit_eq]
      exact hStep args0 ab st0 hAb hPre0 b hb a' w'.mem F' m hT hm fun b' hb' a'' st'' hT' hlt => by
        have hJ := hJump b' hb' a'' ⟨st'', ()⟩ hT' hlt
        change (Shallow.interpWorld (Shallow.ShallowState.unit (L := AtomSep.IPM.instIpmLogicAtomSep)) ⟨st'', ()⟩ ∗ F') ⊢ _ at hJ
        rwa [Shallow.interpWorld_unit_eq] at hJ)
    hEntryMem (hInit args0 ab st0 hAb hPre0)
  change (Shallow.interpWorld (Shallow.ShallowState.unit (L := AtomSep.IPM.instIpmLogicAtomSep)) ⟨st0, ()⟩ ∗ emp) ⊢ _ at hWp
  rwa [Shallow.interpWorld_unit_eq] at hWp

/-- Concrete-`AtomSep` single-block `RegionLiftTerm` constructor specialized to `arm64V4Arch` and
    `LeakModel.erased` (normalizing `arm64V4Arch.logic` and `emitLeak .erased`). -/
protected theorem regionLiftTerm_arm64_single_block {U : Type}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {stSpec : Shallow.ShallowState U SepProp} {rv : Shallow.RegionView} {blk : V4Block}
    {pre : List Val → Shallow.WorldState U → Prop} {exitPost : Shallow.RegionPost U}
    (hBlk : fn.blocks[rv.entry]? = some blk := by rfl)
    (hStep : ∀ (args : List Val) (w : Shallow.WorldState U) (F : SepProp),
      pre args w →
      (∀ (exitBlk : BlockId) (exitArgs : List Val) (w' : Shallow.WorldState U),
        exitBlk ∈ rv.exits → exitPost exitBlk exitArgs w' →
        (Shallow.interpWorld stSpec w' ∗ F) ⊢
          wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit exitBlk exitArgs) →
      (Shallow.interpWorld stSpec w ∗ F) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab onExit blk.ops args.reverse fun env' =>
          wpTerm arm64V4Arch .erased envCtx rv.entry
            (wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit)
            post tailPost blk.term env') :
    Shallow.RegionLiftTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit
      stSpec rv pre exitPost :=
  regionLiftTerm_single_block_erased hBlk hStep

/-- Concrete-`AtomSep` well-founded multi-exit loop rule for `RegionLiftTerm` specialized to
    `arm64V4Arch` and `LeakModel.erased`. -/
protected theorem regionLiftTerm_arm64_loop {U : Type}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {stSpec : Shallow.ShallowState U SepProp} {rv : Shallow.RegionView}
    (inv : List Val → Shallow.WorldState U → Prop)
    (μ : List Val → Shallow.WorldState U → Nat)
    (exitPost : Shallow.RegionPost U)
    (hBody : ∀ (m : Nat),
      Shallow.RegionLiftTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit stSpec
        { entry := rv.entry, bodyBlocks := rv.bodyBlocks, exits := rv.entry :: rv.exits }
        (fun args w => inv args w ∧ μ args w = m)
        (fun b args' w' =>
          (b = rv.entry ∧ inv args' w' ∧ μ args' w' < m) ∨
          (b ∈ rv.exits ∧ exitPost b args' w'))) :
    Shallow.RegionLiftTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit
      stSpec rv inv exitPost :=
  Shallow.regionLiftTerm_loop inv μ exitPost hBody

/-- Concrete-`AtomSep` single-block `RegionLiftTerm` constructor specialized to `arm64V4ArchNoTpidr`
    and `LeakModel.erased`. -/
theorem regionLiftTerm_arm64NoTpidr_single_block {U : Type}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {stSpec : Shallow.ShallowState U SepProp} {rv : Shallow.RegionView} {blk : V4Block}
    {pre : List Val → Shallow.WorldState U → Prop} {exitPost : Shallow.RegionPost U}
    (hBlk : fn.blocks[rv.entry]? = some blk := by rfl)
    (hStep : ∀ (args : List Val) (w : Shallow.WorldState U) (F : SepProp),
      pre args w →
      (∀ (exitBlk : BlockId) (exitArgs : List Val) (w' : Shallow.WorldState U),
        exitBlk ∈ rv.exits → exitPost exitBlk exitArgs w' →
        (Shallow.interpWorld stSpec w' ∗ F) ⊢
          wpBlockTerm arm64V4ArchNoTpidr .erased envCtx cfg fn ab post tailPost onExit exitBlk exitArgs) →
      (Shallow.interpWorld stSpec w ∗ F) ⊢
        wpOps arm64V4ArchNoTpidr .erased envCtx cfg ab onExit blk.ops args.reverse fun env' =>
          wpTerm arm64V4ArchNoTpidr .erased envCtx rv.entry
            (wpBlockTerm arm64V4ArchNoTpidr .erased envCtx cfg fn ab post tailPost onExit)
            post tailPost blk.term env') :
    Shallow.RegionLiftTerm arm64V4ArchNoTpidr .erased envCtx cfg fn ab post tailPost onExit
      stSpec rv pre exitPost :=
  Shallow.regionLiftTerm_single_block hBlk fun args w F hPre hExit => by
    change (Shallow.interpWorld stSpec w ∗ F) ⊢ (emp ∗ _)
    rw [emp_sepConj]
    exact hStep args w F hPre hExit

/-- Concrete-`AtomSep` well-founded multi-exit loop rule for `RegionLiftTerm` specialized to
    `arm64V4ArchNoTpidr` and `LeakModel.erased`. -/
theorem regionLiftTerm_arm64NoTpidr_loop {U : Type}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {stSpec : Shallow.ShallowState U SepProp} {rv : Shallow.RegionView}
    (inv : List Val → Shallow.WorldState U → Prop)
    (μ : List Val → Shallow.WorldState U → Nat)
    (exitPost : Shallow.RegionPost U)
    (hBody : ∀ (m : Nat),
      Shallow.RegionLiftTerm arm64V4ArchNoTpidr .erased envCtx cfg fn ab post tailPost onExit stSpec
        { entry := rv.entry, bodyBlocks := rv.bodyBlocks, exits := rv.entry :: rv.exits }
        (fun args w => inv args w ∧ μ args w = m)
        (fun b args' w' =>
          (b = rv.entry ∧ inv args' w' ∧ μ args' w' < m) ∨
          (b ∈ rv.exits ∧ exitPost b args' w'))) :
    Shallow.RegionLiftTerm arm64V4ArchNoTpidr .erased envCtx cfg fn ab post tailPost onExit
      stSpec rv inv exitPost :=
  Shallow.regionLiftTerm_loop inv μ exitPost hBody

/-! ### `args`-Aware & `ab`-Parameterized `RegionLiftTerm` ↔ `Arm64AtomBridge` Bridges -/

/-- `args`-aware and `ab`-parameterized `RegionLiftTerm` → `AbiCallOk` bridge for
    `Arm64AbiLowerSoundTermNoTpidr`. -/
theorem abiCallOk_of_regionLiftTerm_abiNoTpidr_args {U : Type}
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {fn : V4Fn} {stSpec : (AllocaId → BitVec 64) → Shallow.ShallowState U SepProp}
    {rv : Shallow.RegionView}
    {pre : (AllocaId → BitVec 64) → List Val → List Val → Shallow.WorldState U → Prop}
    {exitPost : (AllocaId → BitVec 64) → List Val → Shallow.RegionPost U}
    {callSpec : V4CallSpec SepProp}
    (hLower : Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx cc stackNeed flavor fn)
    (hPre : ∀ args ab, (callSpec.pre args ∗ allocaRes fn.allocas ab) ⊢
      ∃ₛ w : Shallow.WorldState U, ⌜pre ab args args w⌝ ∗ Shallow.interpWorld (stSpec ab) w)
    (hLift : ∀ (args : List Val) (ab : AllocaId → BitVec 64) (w0 : Shallow.WorldState U),
      pre ab args args w0 →
      Shallow.RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
        (fun rets => |==> (allocaRes fn.allocas ab ∗ callSpec.post args rets))
        (fun rets => |==> (allocaRes fn.allocas ab ∗ callSpec.post args rets))
        (fun out _ => onExit out) (stSpec ab) rv (pre ab args) (exitPost ab args))
    (hEntry : rv.entry = fn.entry := by rfl) (hExits : rv.exits = [] := by rfl) :
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed callSpec) flavor := by
  refine abiCallOk_of_abiLowerSoundTermNoTpidr hLower (fun args ab =>
    Entails.trans (hPre args ab) (sepExists_elim fun w => pure_sepConj_elim_left fun hPreW => ?_))
  refine Entails.trans (Entails.of_eq (sepConj_emp _).symm)
    (Shallow.wpFnTerm_of_regionLiftTerm hEntry hExits (hLift args ab w hPreW) hPreW)

/-- `args`-aware and `ab`-parameterized `RegionLiftTerm` → `FnSpecAt` bridge for
    `Arm64AbiLowerSoundTermNoTpidr`. -/
theorem fnSpecAt_of_regionLiftTerm_abiNoTpidr_args {U : Type}
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {fn : V4Fn} {stSpec : (AllocaId → BitVec 64) → Shallow.ShallowState U SepProp}
    {rv : Shallow.RegionView}
    {pre : (AllocaId → BitVec 64) → List Val → List Val → Shallow.WorldState U → Prop}
    {exitPost : (AllocaId → BitVec 64) → List Val → Shallow.RegionPost U}
    {callSpec : V4CallSpec SepProp} {sig : CallSig}
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig)
    (hLower : Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx cc stackNeed flavor fn)
    (hPre : ∀ args ab, (callSpec.pre args ∗ allocaRes fn.allocas ab) ⊢
      ∃ₛ w : Shallow.WorldState U, ⌜pre ab args args w⌝ ∗ Shallow.interpWorld (stSpec ab) w)
    (hLift : ∀ (args : List Val) (ab : AllocaId → BitVec 64) (w0 : Shallow.WorldState U),
      pre ab args args w0 →
      Shallow.RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
        (fun rets => |==> (allocaRes fn.allocas ab ∗ callSpec.post args rets))
        (fun rets => |==> (allocaRes fn.allocas ab ∗ callSpec.post args rets))
        (fun out _ => onExit out) (stSpec ab) rv (pre ab args) (exitPost ab args))
    (hEntry : rv.entry = fn.entry := by rfl) (hExits : rv.exits = [] := by rfl) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig callSpec) := by
  refine fnSpecAt_of_abiLowerSoundTermNoTpidr hSig hLower (fun args ab =>
    Entails.trans (hPre args ab) (sepExists_elim fun w => pure_sepConj_elim_left fun hPreW => ?_))
  refine Entails.trans (Entails.of_eq (sepConj_emp _).symm)
    (Shallow.wpFnTerm_of_regionLiftTerm hEntry hExits (hLift args ab w hPreW) hPreW)

/-- `args`-aware `RegionLiftTerm` → `AbiCallOk` bridge for `Arm64AbiLowerSoundTermNoTpidr`
    when `fn.allocas = []`. -/
theorem abiCallOk_of_regionLiftTerm_abiNoTpidr_noAllocas_args {U : Type}
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {fn : V4Fn} {stSpec : Shallow.ShallowState U SepProp} {rv : Shallow.RegionView}
    {pre : List Val → List Val → Shallow.WorldState U → Prop}
    {exitPost : List Val → Shallow.RegionPost U} {callSpec : V4CallSpec SepProp}
    (hLower : Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx cc stackNeed flavor fn)
    (hPre : ∀ args, callSpec.pre args ⊢
      ∃ₛ w : Shallow.WorldState U, ⌜pre args args w⌝ ∗ Shallow.interpWorld stSpec w)
    (hLift : ∀ (args : List Val) (ab : AllocaId → BitVec 64) (w0 : Shallow.WorldState U),
      pre args args w0 →
      Shallow.RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
        (callSpec.post args) (callSpec.post args) (fun out _ => onExit out)
        stSpec rv (pre args) (exitPost args))
    (hAlloc : fn.allocas = [] := by rfl)
    (hEntry : rv.entry = fn.entry := by rfl) (hExits : rv.exits = [] := by rfl) :
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed callSpec) flavor := by
  refine abiCallOk_of_abiLowerSoundTermNoTpidr hLower fun args ab =>
    wpFnTerm_strip_noAllocas_cfg hAlloc <|
      Entails.trans (hPre args) (sepExists_elim fun w => pure_sepConj_elim_left fun hPreW =>
        Entails.trans (Entails.of_eq (sepConj_emp _).symm)
          (Shallow.wpFnTerm_of_regionLiftTerm hEntry hExits (hLift args ab w hPreW) hPreW))

/-- `args`-aware `RegionLiftTerm` → `FnSpecAt` bridge for `Arm64AbiLowerSoundTermNoTpidr`
    when `fn.allocas = []`. -/
theorem fnSpecAt_of_regionLiftTerm_abiNoTpidr_noAllocas_args {U : Type}
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {fn : V4Fn} {stSpec : Shallow.ShallowState U SepProp} {rv : Shallow.RegionView}
    {pre : List Val → List Val → Shallow.WorldState U → Prop}
    {exitPost : List Val → Shallow.RegionPost U} {callSpec : V4CallSpec SepProp} {sig : CallSig}
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig)
    (hLower : Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx cc stackNeed flavor fn)
    (hPre : ∀ args, callSpec.pre args ⊢
      ∃ₛ w : Shallow.WorldState U, ⌜pre args args w⌝ ∗ Shallow.interpWorld stSpec w)
    (hLift : ∀ (args : List Val) (ab : AllocaId → BitVec 64) (w0 : Shallow.WorldState U),
      pre args args w0 →
      Shallow.RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
        (callSpec.post args) (callSpec.post args) (fun out _ => onExit out)
        stSpec rv (pre args) (exitPost args))
    (hAlloc : fn.allocas = [] := by rfl)
    (hEntry : rv.entry = fn.entry := by rfl) (hExits : rv.exits = [] := by rfl) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig callSpec) := by
  refine fnSpecAt_of_abiLowerSoundTermNoTpidr_noAllocas hAlloc hSig hLower (fun args ab =>
    Entails.trans (hPre args) (sepExists_elim fun w => pure_sepConj_elim_left fun hPreW => ?_))
  refine Entails.trans (Entails.of_eq (sepConj_emp _).symm)
    (Shallow.wpFnTerm_of_regionLiftTerm hEntry hExits (hLift args ab w hPreW) hPreW)

/-- `args`-aware and `ab`-parameterized `RegionLiftTerm` → `AbiCallOk` bridge for
    `Arm64AbiLowerSoundTermNoTpidrWith`. -/
theorem abiCallOk_of_regionLiftTerm_abiNoTpidrWith_args {U : Type}
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    {stSpec : (AllocaId → BitVec 64) → Shallow.ShallowState U SepProp}
    {rv : Shallow.RegionView}
    {pre : (AllocaId → BitVec 64) → List Val → List Val → Shallow.WorldState U → Prop}
    {exitPost : (AllocaId → BitVec 64) → List Val → Shallow.RegionPost U}
    {callSpec : V4CallSpec SepProp}
    (hLower : Arm64AbiLowerSoundTermNoTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fn)
    (hPre : ∀ args ab, abPred ab → (callSpec.pre args ∗ allocaRes fn.allocas ab) ⊢
      ∃ₛ w : Shallow.WorldState U, ⌜pre ab args args w⌝ ∗ Shallow.interpWorld (stSpec ab) w)
    (hLift : ∀ (args : List Val) (ab : AllocaId → BitVec 64) (w0 : Shallow.WorldState U),
      abPred ab → pre ab args args w0 →
      Shallow.RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
        (fun rets => |==> (allocaRes fn.allocas ab ∗ callSpec.post args rets))
        (fun rets => |==> (allocaRes fn.allocas ab ∗ callSpec.post args rets))
        (fun out _ => onExit out) (stSpec ab) rv (pre ab args) (exitPost ab args))
    (hEntry : rv.entry = fn.entry := by rfl) (hExits : rv.exits = [] := by rfl) :
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed callSpec) flavor := by
  refine abiCallOk_of_abiLowerSoundTermNoTpidrWith hLower (fun args ab hAb =>
    Entails.trans (hPre args ab hAb) (sepExists_elim fun w => pure_sepConj_elim_left fun hPreW => ?_))
  refine Entails.trans (Entails.of_eq (sepConj_emp _).symm)
    (Shallow.wpFnTerm_of_regionLiftTerm hEntry hExits (hLift args ab w hAb hPreW) hPreW)

/-- `args`-aware and `ab`-parameterized `RegionLiftTerm` → `FnSpecAt` bridge for
    `Arm64AbiLowerSoundTermNoTpidrWith`. -/
theorem fnSpecAt_of_regionLiftTerm_abiNoTpidrWith_args {U : Type}
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    {stSpec : (AllocaId → BitVec 64) → Shallow.ShallowState U SepProp}
    {rv : Shallow.RegionView}
    {pre : (AllocaId → BitVec 64) → List Val → List Val → Shallow.WorldState U → Prop}
    {exitPost : (AllocaId → BitVec 64) → List Val → Shallow.RegionPost U}
    {callSpec : V4CallSpec SepProp} {sig : CallSig}
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig)
    (hLower : Arm64AbiLowerSoundTermNoTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fn)
    (hPre : ∀ args ab, abPred ab → (callSpec.pre args ∗ allocaRes fn.allocas ab) ⊢
      ∃ₛ w : Shallow.WorldState U, ⌜pre ab args args w⌝ ∗ Shallow.interpWorld (stSpec ab) w)
    (hLift : ∀ (args : List Val) (ab : AllocaId → BitVec 64) (w0 : Shallow.WorldState U),
      abPred ab → pre ab args args w0 →
      Shallow.RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
        (fun rets => |==> (allocaRes fn.allocas ab ∗ callSpec.post args rets))
        (fun rets => |==> (allocaRes fn.allocas ab ∗ callSpec.post args rets))
        (fun out _ => onExit out) (stSpec ab) rv (pre ab args) (exitPost ab args))
    (hEntry : rv.entry = fn.entry := by rfl) (hExits : rv.exits = [] := by rfl) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig callSpec) := by
  refine fnSpecAt_of_abiLowerSoundTermNoTpidrWith hSig hLower (fun args ab hAb =>
    Entails.trans (hPre args ab hAb) (sepExists_elim fun w => pure_sepConj_elim_left fun hPreW => ?_))
  refine Entails.trans (Entails.of_eq (sepConj_emp _).symm)
    (Shallow.wpFnTerm_of_regionLiftTerm hEntry hExits (hLift args ab w hAb hPreW) hPreW)

/-- `args`-aware `RegionLiftTerm` → `AbiCallOk` bridge for `Arm64AbiLowerSoundTermNoTpidrWith`
    when `fn.allocas = []`. -/
theorem abiCallOk_of_regionLiftTerm_abiNoTpidrWith_noAllocas_args {U : Type}
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    {stSpec : Shallow.ShallowState U SepProp} {rv : Shallow.RegionView}
    {pre : List Val → List Val → Shallow.WorldState U → Prop}
    {exitPost : List Val → Shallow.RegionPost U} {callSpec : V4CallSpec SepProp}
    (hLower : Arm64AbiLowerSoundTermNoTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fn)
    (hPre : ∀ args, callSpec.pre args ⊢
      ∃ₛ w : Shallow.WorldState U, ⌜pre args args w⌝ ∗ Shallow.interpWorld stSpec w)
    (hLift : ∀ (args : List Val) (ab : AllocaId → BitVec 64) (w0 : Shallow.WorldState U),
      abPred ab → pre args args w0 →
      Shallow.RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
        (callSpec.post args) (callSpec.post args) (fun out _ => onExit out)
        stSpec rv (pre args) (exitPost args))
    (hAlloc : fn.allocas = [] := by rfl)
    (hEntry : rv.entry = fn.entry := by rfl) (hExits : rv.exits = [] := by rfl) :
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed callSpec) flavor := by
  refine abiCallOk_of_abiLowerSoundTermNoTpidrWith hLower fun args ab hAb =>
    wpFnTerm_strip_noAllocas_cfg hAlloc <|
      Entails.trans (hPre args) (sepExists_elim fun w => pure_sepConj_elim_left fun hPreW =>
        Entails.trans (Entails.of_eq (sepConj_emp _).symm)
          (Shallow.wpFnTerm_of_regionLiftTerm hEntry hExits (hLift args ab w hAb hPreW) hPreW))

/-- `args`-aware `RegionLiftTerm` → `FnSpecAt` bridge for `Arm64AbiLowerSoundTermNoTpidrWith`
    when `fn.allocas = []`. -/
theorem fnSpecAt_of_regionLiftTerm_abiNoTpidrWith_noAllocas_args {U : Type}
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    {stSpec : Shallow.ShallowState U SepProp} {rv : Shallow.RegionView}
    {pre : List Val → List Val → Shallow.WorldState U → Prop}
    {exitPost : List Val → Shallow.RegionPost U} {callSpec : V4CallSpec SepProp} {sig : CallSig}
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig)
    (hLower : Arm64AbiLowerSoundTermNoTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fn)
    (hPre : ∀ args, callSpec.pre args ⊢
      ∃ₛ w : Shallow.WorldState U, ⌜pre args args w⌝ ∗ Shallow.interpWorld stSpec w)
    (hLift : ∀ (args : List Val) (ab : AllocaId → BitVec 64) (w0 : Shallow.WorldState U),
      abPred ab → pre args args w0 →
      Shallow.RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
        (callSpec.post args) (callSpec.post args) (fun out _ => onExit out)
        stSpec rv (pre args) (exitPost args))
    (hAlloc : fn.allocas = [] := by rfl)
    (hEntry : rv.entry = fn.entry := by rfl) (hExits : rv.exits = [] := by rfl) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig callSpec) := by
  refine fnSpecAt_of_abiLowerSoundTermNoTpidrWith hSig hLower fun args ab hAb =>
    wpFnTerm_strip_noAllocas_cfg hAlloc <|
      Entails.trans (hPre args) (sepExists_elim fun w => pure_sepConj_elim_left fun hPreW =>
        Entails.trans (Entails.of_eq (sepConj_emp _).symm)
          (Shallow.wpFnTerm_of_regionLiftTerm hEntry hExits (hLift args ab w hAb hPreW) hPreW))

/-- `RegionLiftTerm` → `AbiCallOk` bridge for `Arm64AbiLowerSoundTermNoTpidr` when
    `fn.allocas = []` with explicit postcondition weakening `post' args rets ⊢ callSpec.post args rets`. -/
theorem abiCallOk_of_regionLiftTerm_abiNoTpidr_noAllocas_conseq {U : Type}
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {fn : V4Fn} {stSpec : Shallow.ShallowState U SepProp} {rv : Shallow.RegionView}
    {pre : List Val → List Val → Shallow.WorldState U → Prop}
    {exitPost : List Val → Shallow.RegionPost U}
    {post' : List Val → List Val → SepProp} {callSpec : V4CallSpec SepProp}
    (hLower : Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx cc stackNeed flavor fn)
    (hPre : ∀ args, callSpec.pre args ⊢
      ∃ₛ w : Shallow.WorldState U, ⌜pre args args w⌝ ∗ Shallow.interpWorld stSpec w)
    (hPost : ∀ args rets, post' args rets ⊢ callSpec.post args rets)
    (hLift : ∀ (args : List Val) (ab : AllocaId → BitVec 64) (w0 : Shallow.WorldState U),
      pre args args w0 →
      Shallow.RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
        (post' args) (post' args) (fun out _ => onExit out)
        stSpec rv (pre args) (exitPost args))
    (hAlloc : fn.allocas = [] := by rfl)
    (hEntry : rv.entry = fn.entry := by rfl) (hExits : rv.exits = [] := by rfl) :
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed callSpec) flavor := by
  refine abiCallOk_of_abiLowerSoundTermNoTpidr hLower fun args ab =>
    wpFnTerm_strip_noAllocas_cfg hAlloc <|
      Entails.trans (hPre args) (sepExists_elim fun w => pure_sepConj_elim_left fun hPreW => ?_)
  refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
  exact Entails.trans
    (Shallow.wpFnTerm_of_regionLiftTerm hEntry hExits (hLift args ab w hPreW) hPreW)
    (wpFnTerm_mono arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
      (hPost args) (hPost args) (fun _ _ h => h) args)

/-- `RegionLiftTerm` → `AbiCallOk` bridge for `Arm64AbiLowerSoundTermNoTpidrWith` with
    `ab`-parameterized `stSpec` and postcondition weakening `post' ab args rets ⊢ |==> (allocaRes … ∗ callSpec.post …)`. -/
theorem abiCallOk_of_regionLiftTerm_abiNoTpidrWith_conseq {U : Type}
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    {stSpec : (AllocaId → BitVec 64) → Shallow.ShallowState U SepProp}
    {rv : Shallow.RegionView}
    {pre : (AllocaId → BitVec 64) → List Val → List Val → Shallow.WorldState U → Prop}
    {exitPost : (AllocaId → BitVec 64) → List Val → Shallow.RegionPost U}
    {post' : (AllocaId → BitVec 64) → List Val → List Val → SepProp}
    {callSpec : V4CallSpec SepProp}
    (hLower : Arm64AbiLowerSoundTermNoTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fn)
    (hPre : ∀ args ab, abPred ab → (callSpec.pre args ∗ allocaRes fn.allocas ab) ⊢
      ∃ₛ w : Shallow.WorldState U, ⌜pre ab args args w⌝ ∗ Shallow.interpWorld (stSpec ab) w)
    (hPost : ∀ ab args rets, abPred ab →
      post' ab args rets ⊢ |==> (allocaRes fn.allocas ab ∗ callSpec.post args rets))
    (hLift : ∀ (args : List Val) (ab : AllocaId → BitVec 64) (w0 : Shallow.WorldState U),
      abPred ab → pre ab args args w0 →
      Shallow.RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
        (post' ab args) (post' ab args) (fun out _ => onExit out)
        (stSpec ab) rv (pre ab args) (exitPost ab args))
    (hEntry : rv.entry = fn.entry := by rfl) (hExits : rv.exits = [] := by rfl) :
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed callSpec) flavor := by
  refine abiCallOk_of_abiLowerSoundTermNoTpidrWith hLower fun args ab hAb =>
    Entails.trans (hPre args ab hAb) (sepExists_elim fun w => pure_sepConj_elim_left fun hPreW => ?_)
  refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
  exact Entails.trans
    (Shallow.wpFnTerm_of_regionLiftTerm hEntry hExits (hLift args ab w hAb hPreW) hPreW)
    (wpFnTerm_mono arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
      (fun rets => hPost ab args rets hAb) (fun rets => hPost ab args rets hAb)
      (fun _ _ h => h) args)

private theorem reaches_intro_effErased_local {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (effErased ∗ P) post) : Reaches onExit pc P post := by
  rw [Reaches.iff_execAt] at h ⊢
  refine Entails.trans (Q := effErased -∗ ExecAt onExit pc) ?_ effErased_elim_execAt
  exact sepImp_intro (Entails.trans (by sep_perm) h)

/-- `args`-aware and `ab`-parameterized `RegionLiftTerm` → `AbiCallOk` bridge for
    `Arm64AbiLowerSoundTermTpidr`. -/
theorem abiCallOk_of_regionLiftTerm_abiTpidr_args {U : Type}
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {fn : V4Fn} {stSpec : (AllocaId → BitVec 64) → Shallow.ShallowState U SepProp}
    {rv : Shallow.RegionView}
    {pre : (AllocaId → BitVec 64) → List Val → List Val → Shallow.WorldState U → Prop}
    {exitPost : (AllocaId → BitVec 64) → List Val → Shallow.RegionPost U}
    {callSpec : V4CallSpec SepProp}
    [∀ args, SepNoTpidr (callSpec.pre args)] [∀ args rets, SepNoTpidr (callSpec.post args rets)]
    (hLower : Arm64AbiLowerSoundTermTpidr onExit entry ctx envCtx cc stackNeed flavor fn)
    (hPre : ∀ args ab, (callSpec.pre args ∗ allocaRes fn.allocas ab) ⊢
      ∃ₛ w : Shallow.WorldState U, ⌜pre ab args args w⌝ ∗ Shallow.interpWorld (stSpec ab) w)
    (hLift : ∀ (tp : BitVec 64) (args : List Val) (ab : AllocaId → BitVec 64)
        (w0 : Shallow.WorldState U), pre ab args args w0 →
      Shallow.RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
        (fun rets => |==> (allocaRes fn.allocas ab ∗ callSpec.post args rets))
        (fun rets => |==> (allocaRes fn.allocas ab ∗ callSpec.post args rets))
        (fun out _ => onExit out) (stSpec ab) rv (pre ab args) (exitPost ab args))
    (hEntry : rv.entry = fn.entry := by rfl) (hExits : rv.exits = [] := by rfl) :
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed callSpec) flavor := by
  refine abiCallOk_of_abiLowerSoundTermTpidr hLower (fun tp args ab =>
    Entails.trans (hPre args ab) (sepExists_elim fun w => pure_sepConj_elim_left fun hPreW => ?_))
  refine Entails.trans (Entails.of_eq (sepConj_emp _).symm)
    (Shallow.wpFnTerm_of_regionLiftTerm hEntry hExits (hLift tp args ab w hPreW) hPreW)

/-- `args`-aware `RegionLiftTerm` → `AbiCallOk` bridge for `Arm64AbiLowerSoundTermTpidr`
    when `fn.allocas = []`. -/
theorem abiCallOk_of_regionLiftTerm_abiTpidr_noAllocas_args {U : Type}
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {fn : V4Fn} {stSpec : Shallow.ShallowState U SepProp} {rv : Shallow.RegionView}
    {pre : List Val → List Val → Shallow.WorldState U → Prop}
    {exitPost : List Val → Shallow.RegionPost U} {callSpec : V4CallSpec SepProp}
    [∀ args, SepNoTpidr (callSpec.pre args)] [∀ args rets, SepNoTpidr (callSpec.post args rets)]
    (hLower : Arm64AbiLowerSoundTermTpidr onExit entry ctx envCtx cc stackNeed flavor fn)
    (hPre : ∀ args, callSpec.pre args ⊢
      ∃ₛ w : Shallow.WorldState U, ⌜pre args args w⌝ ∗ Shallow.interpWorld stSpec w)
    (hLift : ∀ (tp : BitVec 64) (args : List Val) (ab : AllocaId → BitVec 64)
        (w0 : Shallow.WorldState U), pre args args w0 →
      Shallow.RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
        (callSpec.post args) (callSpec.post args) (fun out _ => onExit out)
        stSpec rv (pre args) (exitPost args))
    (hAlloc : fn.allocas = [] := by rfl)
    (hEntry : rv.entry = fn.entry := by rfl) (hExits : rv.exits = [] := by rfl) :
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed callSpec) flavor := by
  refine abiCallOk_of_abiLowerSoundTermTpidr_noAllocas hAlloc hLower (fun tp args ab =>
    Entails.trans (hPre args) (sepExists_elim fun w => pure_sepConj_elim_left fun hPreW => ?_))
  refine Entails.trans (Entails.of_eq (sepConj_emp _).symm)
    (Shallow.wpFnTerm_of_regionLiftTerm hEntry hExits (hLift tp args ab w hPreW) hPreW)

/-- `RegionLiftTerm` → `AbiCallOk` bridge for `Arm64AbiLowerSoundTermTpidr` introducing persistent
    `effErased` inside `hPre` after eliminating `tpidrOwn .discarded tp`, so `stSpec` can bundle
    `effErased` for Linux syscalls without needing `SepNoTpidr` on `stSpec`. -/
theorem abiCallOk_of_regionLiftTerm_abiTpidr_effErased {U : Type}
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {fn : V4Fn} {stSpec : (AllocaId → BitVec 64) → Shallow.ShallowState U SepProp}
    {rv : Shallow.RegionView}
    {pre : (AllocaId → BitVec 64) → List Val → List Val → Shallow.WorldState U → Prop}
    {exitPost : (AllocaId → BitVec 64) → List Val → Shallow.RegionPost U}
    {callSpec : V4CallSpec SepProp}
    [∀ args, SepNoTpidr (callSpec.pre args)] [∀ args rets, SepNoTpidr (callSpec.post args rets)]
    (hLower : Arm64AbiLowerSoundTermTpidr onExit entry ctx envCtx cc stackNeed flavor fn)
    (hPre : ∀ args ab, (effErased ∗ callSpec.pre args ∗ allocaRes fn.allocas ab) ⊢
      ∃ₛ w : Shallow.WorldState U, ⌜pre ab args args w⌝ ∗ Shallow.interpWorld (stSpec ab) w)
    (hLift : ∀ (tp : BitVec 64) (args : List Val) (ab : AllocaId → BitVec 64)
        (w0 : Shallow.WorldState U), pre ab args args w0 →
      Shallow.RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
        (fun rets => |==> (allocaRes fn.allocas ab ∗ callSpec.post args rets))
        (fun rets => |==> (allocaRes fn.allocas ab ∗ callSpec.post args rets))
        (fun out _ => onExit out) (stSpec ab) rv (pre ab args) (exitPost ab args))
    (hEntry : rv.entry = fn.entry := by rfl) (hExits : rv.exits = [] := by rfl) :
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed callSpec) flavor := by
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  dsimp only [V4CallSpec.toAbiSpec]
  let args := readCallConvArgs cc rb
  refine reaches_elim_tpidr_discarded fun tp => ?_
  refine reaches_intro_effErased_local ?_
  obtain ⟨ab, hReach⟩ := hLower tp rb cap (callSpec.post args) (callSpec.post args) hsp hcap
  have hWp : (effErased ∗ callSpec.pre args) ⊢
      (allocaRes fn.allocas ab -∗
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ callSpec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ callSpec.post args rets))
          (fun out _ => onExit out) args) := by
    refine sepImp_intro ?_
    refine Entails.trans (Q := effErased ∗ callSpec.pre args ∗ allocaRes fn.allocas ab)
      (by sep_perm) ?_
    refine Entails.trans (hPre args ab) (sepExists_elim fun w => pure_sepConj_elim_left fun hPreW => ?_)
    refine Entails.trans (Entails.of_eq (sepConj_emp _).symm)
      (Shallow.wpFnTerm_of_regionLiftTerm hEntry hExits (hLift tp args ab w hPreW) hPreW)
  refine Reaches.conseq ?_
    (fun pc' => sepConj_mono_left _ (sepConj_mono_right _ (sepExists_elim fun rb' => ?_))) hReach
  · refine Entails.trans (Q := (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        (effErased ∗ callSpec.pre args)) ∗ tpidrOwn .discarded tp) (by sep_perm) ?_
    exact sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hWp)))
  · refine Entails.trans ?_ (sepExists_intro _ rb')
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepOr_elim (Entails.refl _) (Entails.refl _))))

private theorem wpFnTermNoTpidr_strip_noAllocas_cfg {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {fn : V4Fn} {ab : AllocaId → BitVec 64} {spec : V4CallSpec SepProp}
    {onExit : ProcessOutcome → Prop} {args : List Val}
    (hAlloc : fn.allocas = [])
    (hWp : spec.pre args ⊢ wpFnTerm arm64V4ArchNoTpidr .erased envCtx cfg fn ab
      (spec.post args) (spec.post args) (fun out _ => onExit out) args) :
    (spec.pre args ∗ allocaRes fn.allocas ab) ⊢
      wpFnTerm arm64V4ArchNoTpidr .erased envCtx cfg fn ab
        (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
        (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
        (fun out _ => onExit out) args := by
  rw [hAlloc, allocaRes_nil, sepConj_emp]
  exact Entails.trans hWp (wpFnTerm_mono arm64V4ArchNoTpidr .erased envCtx cfg fn ab
    (fun _ => by rw [emp_sepConj]; exact bupd_intro _)
    (fun _ => by rw [emp_sepConj]; exact bupd_intro _)
    (fun _ _ h => h) args)

/-- `args`-aware and `ab`-parameterized `RegionLiftTerm` → `AbiCallOk` bridge for
    `Arm64AbiLowerSoundTermNoTpidrSvc` over `arm64V4ArchNoTpidr` (zero `SepNoTpidr` / `tpidrOwn`
    obligations, supporting `SVC #0` syscalls). -/
theorem abiCallOk_of_regionLiftTerm_abiNoTpidrSvc_args {U : Type}
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {fn : V4Fn} {stSpec : (AllocaId → BitVec 64) → Shallow.ShallowState U SepProp}
    {rv : Shallow.RegionView}
    {pre : (AllocaId → BitVec 64) → List Val → List Val → Shallow.WorldState U → Prop}
    {exitPost : (AllocaId → BitVec 64) → List Val → Shallow.RegionPost U}
    {callSpec : V4CallSpec SepProp}
    (hLower : Arm64AbiLowerSoundTermNoTpidrSvc onExit entry ctx envCtx cc stackNeed flavor fn)
    (hPre : ∀ args ab, (effErased ∗ callSpec.pre args ∗ allocaRes fn.allocas ab) ⊢
      ∃ₛ w : Shallow.WorldState U, ⌜pre ab args args w⌝ ∗ Shallow.interpWorld (stSpec ab) w)
    (hLift : ∀ (args : List Val) (ab : AllocaId → BitVec 64) (w0 : Shallow.WorldState U),
      pre ab args args w0 →
      Shallow.RegionLiftTerm arm64V4ArchNoTpidr .erased envCtx { tlsBase := 0#64 } fn ab
        (fun rets => |==> (allocaRes fn.allocas ab ∗ callSpec.post args rets))
        (fun rets => |==> (allocaRes fn.allocas ab ∗ callSpec.post args rets))
        (fun out _ => onExit out) (stSpec ab) rv (pre ab args) (exitPost ab args))
    (hEntry : rv.entry = fn.entry := by rfl) (hExits : rv.exits = [] := by rfl) :
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed callSpec) flavor := by
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  dsimp only [V4CallSpec.toAbiSpec]
  let args := readCallConvArgs cc rb
  refine reaches_intro_effErased_local ?_
  obtain ⟨ab, hReach⟩ := hLower 0#64 rb cap (callSpec.post args) (callSpec.post args) hsp hcap
  have hWp : (effErased ∗ callSpec.pre args) ⊢
      (allocaRes fn.allocas ab -∗
        wpFnTerm arm64V4ArchNoTpidr .erased envCtx { tlsBase := 0#64 } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ callSpec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ callSpec.post args rets))
          (fun out _ => onExit out) args) := by
    refine sepImp_intro ?_
    refine Entails.trans (Q := effErased ∗ callSpec.pre args ∗ allocaRes fn.allocas ab)
      (by sep_perm) ?_
    refine Entails.trans (hPre args ab) (sepExists_elim fun w => pure_sepConj_elim_left fun hPreW => ?_)
    refine Entails.trans (Entails.of_eq (sepConj_emp _).symm)
      (Shallow.wpFnTerm_of_regionLiftTerm hEntry hExits (hLift args ab w hPreW) hPreW)
  refine Reaches.conseq ?_
    (fun pc' => sepConj_mono_right _ (sepExists_elim fun rb' => ?_)) hReach
  · refine Entails.trans (Q := ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        (effErased ∗ callSpec.pre args)) (by sep_perm) ?_
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hWp))
  · refine Entails.trans ?_ (sepExists_intro _ rb')
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepOr_elim (Entails.refl _) (Entails.refl _))))

/-- `args`-aware and `ab`-parameterized `RegionLiftTerm` → `AbiCallOk` bridge for
    `Arm64AbiLowerSoundTermNoTpidrSvcWith` over `arm64V4ArchNoTpidr` (zero `SepNoTpidr` /
    `tpidrOwn` obligations, supporting `SVC #0` syscalls and `abPred`). -/
theorem abiCallOk_of_regionLiftTerm_abiNoTpidrSvcWith_args {U : Type}
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    {stSpec : (AllocaId → BitVec 64) → Shallow.ShallowState U SepProp}
    {rv : Shallow.RegionView}
    {pre : (AllocaId → BitVec 64) → List Val → List Val → Shallow.WorldState U → Prop}
    {exitPost : (AllocaId → BitVec 64) → List Val → Shallow.RegionPost U}
    {callSpec : V4CallSpec SepProp}
    (hLower : Arm64AbiLowerSoundTermNoTpidrSvcWith onExit entry ctx envCtx cc stackNeed flavor abPred fn)
    (hPre : ∀ args ab, abPred ab → (effErased ∗ callSpec.pre args ∗ allocaRes fn.allocas ab) ⊢
      ∃ₛ w : Shallow.WorldState U, ⌜pre ab args args w⌝ ∗ Shallow.interpWorld (stSpec ab) w)
    (hLift : ∀ (args : List Val) (ab : AllocaId → BitVec 64) (w0 : Shallow.WorldState U),
      abPred ab → pre ab args args w0 →
      Shallow.RegionLiftTerm arm64V4ArchNoTpidr .erased envCtx { tlsBase := 0#64 } fn ab
        (fun rets => |==> (allocaRes fn.allocas ab ∗ callSpec.post args rets))
        (fun rets => |==> (allocaRes fn.allocas ab ∗ callSpec.post args rets))
        (fun out _ => onExit out) (stSpec ab) rv (pre ab args) (exitPost ab args))
    (hEntry : rv.entry = fn.entry := by rfl) (hExits : rv.exits = [] := by rfl) :
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed callSpec) flavor := by
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  dsimp only [V4CallSpec.toAbiSpec]
  let args := readCallConvArgs cc rb
  refine reaches_intro_effErased_local ?_
  obtain ⟨ab, hAb, hReach⟩ := hLower 0#64 rb cap (callSpec.post args) (callSpec.post args) hsp hcap
  have hWp : (effErased ∗ callSpec.pre args) ⊢
      (allocaRes fn.allocas ab -∗
        wpFnTerm arm64V4ArchNoTpidr .erased envCtx { tlsBase := 0#64 } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ callSpec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ callSpec.post args rets))
          (fun out _ => onExit out) args) := by
    refine sepImp_intro ?_
    refine Entails.trans (Q := effErased ∗ callSpec.pre args ∗ allocaRes fn.allocas ab)
      (by sep_perm) ?_
    refine Entails.trans (hPre args ab hAb) (sepExists_elim fun w => pure_sepConj_elim_left fun hPreW => ?_)
    refine Entails.trans (Entails.of_eq (sepConj_emp _).symm)
      (Shallow.wpFnTerm_of_regionLiftTerm hEntry hExits (hLift args ab w hAb hPreW) hPreW)
  refine Reaches.conseq ?_
    (fun pc' => sepConj_mono_right _ (sepExists_elim fun rb' => ?_)) hReach
  · refine Entails.trans (Q := ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        (effErased ∗ callSpec.pre args)) (by sep_perm) ?_
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hWp))
  · refine Entails.trans ?_ (sepExists_intro _ rb')
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepOr_elim (Entails.refl _) (Entails.refl _))))

/-- `args`-aware `RegionLiftTerm` → `AbiCallOk` bridge for `Arm64AbiLowerSoundTermNoTpidrSvc`
    when `fn.allocas = []` (introducing persistent `effErased` in `hPre`). -/
theorem abiCallOk_of_regionLiftTerm_abiNoTpidrSvc_noAllocas_args {U : Type}
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {fn : V4Fn} {stSpec : Shallow.ShallowState U SepProp} {rv : Shallow.RegionView}
    {pre : List Val → List Val → Shallow.WorldState U → Prop}
    {exitPost : List Val → Shallow.RegionPost U} {callSpec : V4CallSpec SepProp}
    (hLower : Arm64AbiLowerSoundTermNoTpidrSvc onExit entry ctx envCtx cc stackNeed flavor fn)
    (hPre : ∀ args, (effErased ∗ callSpec.pre args) ⊢
      ∃ₛ w : Shallow.WorldState U, ⌜pre args args w⌝ ∗ Shallow.interpWorld stSpec w)
    (hLift : ∀ (args : List Val) (ab : AllocaId → BitVec 64) (w0 : Shallow.WorldState U),
      pre args args w0 →
      Shallow.RegionLiftTerm arm64V4ArchNoTpidr .erased envCtx { tlsBase := 0#64 } fn ab
        (callSpec.post args) (callSpec.post args) (fun out _ => onExit out)
        stSpec rv (pre args) (exitPost args))
    (hAlloc : fn.allocas = [] := by rfl)
    (hEntry : rv.entry = fn.entry := by rfl) (hExits : rv.exits = [] := by rfl) :
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed callSpec) flavor := by
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  dsimp only [V4CallSpec.toAbiSpec]
  let args := readCallConvArgs cc rb
  refine reaches_intro_effErased_local ?_
  obtain ⟨ab, hReach⟩ := hLower 0#64 rb cap (callSpec.post args) (callSpec.post args) hsp hcap
  have hWp : (effErased ∗ callSpec.pre args) ⊢
      (allocaRes fn.allocas ab -∗
        wpFnTerm arm64V4ArchNoTpidr .erased envCtx { tlsBase := 0#64 } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ callSpec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ callSpec.post args rets))
          (fun out _ => onExit out) args) := by
    refine sepImp_intro ?_
    rw [hAlloc, allocaRes_nil, sepConj_emp]
    refine Entails.trans (hPre args) (sepExists_elim fun w => pure_sepConj_elim_left fun hPreW => ?_)
    refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
    exact Entails.trans
      (Shallow.wpFnTerm_of_regionLiftTerm hEntry hExits (hLift args ab w hPreW) hPreW)
      (wpFnTerm_mono arm64V4ArchNoTpidr .erased envCtx { tlsBase := 0#64 } fn ab
        (fun _ => by rw [emp_sepConj]; exact bupd_intro _)
        (fun _ => by rw [emp_sepConj]; exact bupd_intro _)
        (fun _ _ h => h) args)
  refine Reaches.conseq ?_
    (fun pc' => sepConj_mono_right _ (sepExists_elim fun rb' => ?_)) hReach
  · refine Entails.trans (Q := ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        (effErased ∗ callSpec.pre args)) (by sep_perm) ?_
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hWp))
  · refine Entails.trans ?_ (sepExists_intro _ rb')
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepOr_elim (Entails.refl _) (Entails.refl _))))

/-! ## 3. Concrete-`AtomSep` `.erased` `wpOps` Steppers on `Shallow.interp` / `Shallow.interpWorld` -/

/-- Step `Op.load` directly against `Shallow.interp st ∗ F`, preserving `Shallow.interp st`
    and binding `st.loadVal w s` in the continuation environment. -/
theorem wpOps_cons_load_shallow_erased
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {w : MemW} {addrVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {st : Shallow.MemState} {F : SepProp}
    {addr : BitVec 64} {s : Shallow.Slice}
    (hAddr : (envGet env addrVar).as64 = addr)
    (hRes : Shallow.Resolves st.origins addr w.bytes s)
    (hWs : st.WellSized)
    (hCont : (Shallow.interp st ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (st.loadVal w s :: env) k) :
    (Shallow.interp st ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load w addrVar :: rest) env k := by
  have ⟨hSLen, o, ho, _, hBound, _⟩ := hRes
  have hBytesLen : (st.readSlice s).length = w.bytes := by
    have hSz := hWs s.origin o ho
    simp only [Shallow.MemState.readSlice, List.length_take, List.length_drop]
    omega
  have hFocus : Shallow.interp st ⊢
      (ptsTo addr o.kind.dq (st.readSlice s) ∗
        (ptsTo addr o.kind.dq (st.readSlice s) -∗ Shallow.interp st)) :=
    Shallow.interp_focus_read (L := AtomSep.IPM.instIpmLogicAtomSep) ho hRes hWs
  refine Entails.trans (sepConj_mono_left F hFocus) ?_
  rw [sepConj_assoc]
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := arm64V4Arch) hAddr hBytesLen ?_
  change (ptsTo addr o.kind.dq (st.readSlice s) ∗
    (ptsTo addr o.kind.dq (st.readSlice s) -∗ Shallow.interp st) ∗ F) ⊢ _
  rw [← sepConj_assoc]
  refine Entails.trans (sepConj_mono_left F ?_) hCont
  rw [sepConj_comm (ptsTo addr o.kind.dq (st.readSlice s))]
  exact sepImp_elim (Entails.refl _)

/-- Step `Op.load` directly against `Shallow.interpWorld stSpec ws ∗ F`, framing user state
    `ws.user` untouched. -/
theorem wpOps_cons_load_world_erased {U : Type}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {w : MemW} {addrVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {stSpec : Shallow.ShallowState U SepProp}
    {ws : Shallow.WorldState U} {F : SepProp}
    {addr : BitVec 64} {s : Shallow.Slice}
    (hAddr : (envGet env addrVar).as64 = addr)
    (hRes : Shallow.Resolves ws.mem.origins addr w.bytes s)
    (hWs : ws.mem.WellSized)
    (hCont : (Shallow.interpWorld stSpec ws ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (ws.mem.loadVal w s :: env) k) :
    (Shallow.interpWorld stSpec ws ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load w addrVar :: rest) env k := by
  change ((Shallow.interp ws.mem ∗ stSpec.interpState ws.user) ∗ F) ⊢ _ at hCont ⊢
  rw [sepConj_assoc] at hCont ⊢
  exact wpOps_cons_load_shallow_erased hAddr hRes hWs hCont

/-- Step `Op.store` directly against `Shallow.interp st ∗ F`, updating `st` to
    `st.storeVal w s (envGet env valVar)` while framing all other origins by `rfl`. -/
theorem wpOps_cons_store_shallow_erased
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {w : MemW} {addrVar valVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {st : Shallow.MemState} {F : SepProp}
    {addr : BitVec 64} {s : Shallow.Slice}
    (hAddr : (envGet env addrVar).as64 = addr)
    (hWr : Shallow.Writable st.origins s)
    (hRes : Shallow.Resolves st.origins addr w.bytes s)
    (hWs : st.WellSized)
    (hCont : (Shallow.interp (st.storeVal w s (envGet env valVar)) ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (Shallow.interp st ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k := by
  have ⟨hSLen, o, ho, _, hBound, _⟩ := hRes
  have hOldLen : (st.readSlice s).length = w.bytes := by
    have hSz := hWs s.origin o ho
    simp only [Shallow.MemState.readSlice, List.length_take, List.length_drop]
    omega
  have hFocus : Shallow.interp st ⊢
      (ptsTo addr .full (st.readSlice s) ∗
        (∀ₛ bs' : Shallow.Bytes, ⌜bs'.length = w.bytes⌝ -∗ ptsTo addr .full bs' -∗
          Shallow.interp (st.writeSlice s bs'))) :=
    Shallow.interp_focus_write (L := AtomSep.IPM.instIpmLogicAtomSep) hWr hRes hWs
  refine Entails.trans (sepConj_mono_left F hFocus) ?_
  rw [sepConj_assoc]
  refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := arm64V4Arch) hAddr hOldLen ?_
  change (ptsTo addr .full (Val.encodeLE w (envGet env valVar)) ∗
    (∀ₛ bs' : Shallow.Bytes, ⌜bs'.length = w.bytes⌝ -∗ ptsTo addr .full bs' -∗
      Shallow.interp (st.writeSlice s bs')) ∗ F) ⊢ _
  rw [← sepConj_assoc]
  refine Entails.trans (sepConj_mono_left F ?_) hCont
  let newBs := Val.encodeLE w (envGet env valVar)
  have hNewLen : newBs.length = w.bytes := Val.encodeLE_length w (envGet env valVar)
  have hInst :
      (∀ₛ bs' : Shallow.Bytes, ⌜bs'.length = w.bytes⌝ -∗ ptsTo addr .full bs' -∗
        Shallow.interp (st.writeSlice s bs')) ⊢
      (ptsTo addr .full newBs -∗ Shallow.interp (st.writeSlice s newBs)) :=
    Entails.trans (sepForall_elim _ newBs)
      (Entails.trans (Entails.of_eq (sepConj_emp _).symm)
        (Entails.trans (sepConj_mono_right _ (pure_intro hNewLen))
          (sepImp_elim (Entails.refl _))))
  refine Entails.trans (sepConj_mono_right _ hInst) ?_
  rw [sepConj_comm (ptsTo addr .full newBs)]
  exact sepImp_elim (Entails.refl _)

/-- Step `Op.store` directly against `Shallow.interpWorld stSpec ws ∗ F`, updating memory to
    `ws.withMem (ws.mem.storeVal w s (envGet env valVar))` and framing `ws.user`. -/
theorem wpOps_cons_store_world_erased {U : Type}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {w : MemW} {addrVar valVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {stSpec : Shallow.ShallowState U SepProp}
    {ws : Shallow.WorldState U} {F : SepProp}
    {addr : BitVec 64} {s : Shallow.Slice}
    (hAddr : (envGet env addrVar).as64 = addr)
    (hWr : Shallow.Writable ws.mem.origins s)
    (hRes : Shallow.Resolves ws.mem.origins addr w.bytes s)
    (hWs : ws.mem.WellSized)
    (hCont : (Shallow.interpWorld stSpec (ws.withMem (ws.mem.storeVal w s (envGet env valVar))) ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (Shallow.interpWorld stSpec ws ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k := by
  change ((Shallow.interp (ws.mem.storeVal w s (envGet env valVar)) ∗ stSpec.interpState ws.user) ∗ F) ⊢ _ at hCont
  change ((Shallow.interp ws.mem ∗ stSpec.interpState ws.user) ∗ F) ⊢ _
  rw [sepConj_assoc] at hCont ⊢
  exact wpOps_cons_store_shallow_erased hAddr hWr hRes hWs hCont

/-- Step `Op.call` directly against a shallow `CallSummary` registered via
    `V4CallSpec.ofShallowSummaryAt`, unpacking `outs`/`fresh` and framing `F`. -/
theorem wpOps_cons_call_shallow_erased
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {sym : SymId} {cc : CallConvId} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp}
    {S : Shallow.CallSummary RegWidth} {st : Shallow.MemState} {σ : List Shallow.Slice}
    {F : SepProp}
    (hCall : envCtx.calls sym cc (V4CallSpec.ofShallowSummaryAt cc S st σ))
    (hInst : Shallow.InstOk st S σ)
    (hPre : S.pre (envGetList env argVars) (sliceExtents st.origins σ) (σ.map st.readSlice))
    (hCont : ∀ (rets : List Val) (outs : List Shallow.Bytes)
        (fresh : List (Shallow.Origin × Shallow.Bytes)),
      S.post (envGetList env argVars) (sliceExtents st.origins σ) (σ.map st.readSlice)
        rets outs fresh →
      (Shallow.interp (st.applyCall S.params σ outs S.consumed fresh) ∗ F) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (rets.reverse ++ env) k) :
    (Shallow.interp st ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.call sym cc argVars :: rest) env k := by
  refine ProofLib.V4.Tactics.wpOps_call_erased_rule arm64V4Arch envCtx cfg ab onExit hCall
    (F := F) ?_ fun rets => ?_
  · dsimp only [V4CallSpec.ofShallowSummaryAt]
    exact sepConj_mono_left F (pure_sepConj_intro_left ⟨hInst, hPre⟩ (Entails.refl _))
  · change ((∃ₛ outs : List Shallow.Bytes, ∃ₛ fresh : List (Shallow.Origin × Shallow.Bytes),
      ⌜S.post (envGetList env argVars) (sliceExtents st.origins σ) (σ.map st.readSlice)
        rets outs fresh⌝ ∗
      Shallow.interp (st.applyCall S.params σ outs S.consumed fresh)) ∗ F) ⊢ _
    rw [sepExists_sepConj_left]
    refine sepExists_elim fun outs => ?_
    rw [sepExists_sepConj_left]
    refine sepExists_elim fun fresh => ?_
    rw [sepConj_assoc]
    exact pure_sepConj_elim_left fun hPost => hCont rets outs fresh hPost

/-- Step `Op.call` directly against a `WorldState` `CallSummary` registered via
    `V4CallSpec.ofShallowWorldAt`, unpacking `outs`/`fresh` and framing `F`. -/
theorem wpOps_cons_call_world_erased {U : Type}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {sym : SymId} {cc : CallConvId} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp}
    {stSpec : Shallow.ShallowState U SepProp} {S : Shallow.CallSummary RegWidth}
    {ws : Shallow.WorldState U} {σ : List Shallow.Slice} {F : SepProp}
    (hCall : envCtx.calls sym cc (V4CallSpec.ofShallowWorldAt cc stSpec S ws σ))
    (hInst : Shallow.InstOk ws.mem S σ)
    (hPre : S.pre (envGetList env argVars) (sliceExtents ws.mem.origins σ) (σ.map ws.mem.readSlice))
    (hCont : ∀ (rets : List Val) (outs : List Shallow.Bytes)
        (fresh : List (Shallow.Origin × Shallow.Bytes)),
      S.post (envGetList env argVars) (sliceExtents ws.mem.origins σ) (σ.map ws.mem.readSlice)
        rets outs fresh →
      (Shallow.interpWorld stSpec
          (ws.withMem (ws.mem.applyCall S.params σ outs S.consumed fresh)) ∗ F) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (rets.reverse ++ env) k) :
    (Shallow.interpWorld stSpec ws ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.call sym cc argVars :: rest) env k := by
  refine ProofLib.V4.Tactics.wpOps_call_erased_rule arm64V4Arch envCtx cfg ab onExit hCall
    (F := F) ?_ fun rets => ?_
  · dsimp only [V4CallSpec.ofShallowWorldAt]
    exact sepConj_mono_left F (pure_sepConj_intro_left ⟨hInst, hPre⟩ (Entails.refl _))
  · change ((∃ₛ outs : List Shallow.Bytes, ∃ₛ fresh : List (Shallow.Origin × Shallow.Bytes),
      ⌜S.post (envGetList env argVars) (sliceExtents ws.mem.origins σ) (σ.map ws.mem.readSlice)
        rets outs fresh⌝ ∗
      Shallow.interpWorld stSpec
        (ws.withMem (ws.mem.applyCall S.params σ outs S.consumed fresh))) ∗ F) ⊢ _
    rw [sepExists_sepConj_left]
    refine sepExists_elim fun outs => ?_
    rw [sepExists_sepConj_left]
    refine sepExists_elim fun fresh => ?_
    rw [sepConj_assoc]
    exact pure_sepConj_elim_left fun hPost => hCont rets outs fresh hPost

/-- Step `Op.call` against a memory-only `V4CallSpec.ofShallowSummaryAt` callee while holding
    `Shallow.interpWorld stSpec ws ∗ F`, framing `ws.user` untouched automatically. -/
theorem wpOps_cons_call_world_summary_erased {U : Type}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {sym : SymId} {cc : CallConvId} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp}
    {stSpec : Shallow.ShallowState U SepProp} {S : Shallow.CallSummary RegWidth}
    {ws : Shallow.WorldState U} {σ : List Shallow.Slice} {F : SepProp}
    (hCall : envCtx.calls sym cc (V4CallSpec.ofShallowSummaryAt cc S ws.mem σ))
    (hInst : Shallow.InstOk ws.mem S σ)
    (hPre : S.pre (envGetList env argVars) (sliceExtents ws.mem.origins σ) (σ.map ws.mem.readSlice))
    (hCont : ∀ (rets : List Val) (outs : List Shallow.Bytes)
        (fresh : List (Shallow.Origin × Shallow.Bytes)),
      S.post (envGetList env argVars) (sliceExtents ws.mem.origins σ) (σ.map ws.mem.readSlice)
        rets outs fresh →
      (Shallow.interpWorld stSpec
          (ws.withMem (ws.mem.applyCall S.params σ outs S.consumed fresh)) ∗ F) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (rets.reverse ++ env) k) :
    (Shallow.interpWorld stSpec ws ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.call sym cc argVars :: rest) env k := by
  change ((Shallow.interp ws.mem ∗ stSpec.interpState ws.user) ∗ F) ⊢ _
  rw [sepConj_assoc]
  exact wpOps_cons_call_shallow_erased hCall hInst hPre fun rets outs fresh hPost => by
    rw [← sepConj_assoc]
    exact hCont rets outs fresh hPost

/-- Step `Op.call` against a raw `ptsTo`-based `(ro, mut)` `V4CallSpec` from `Shallow.interp st ∗ F`
    using `Shallow.interp_call_write_frame_ro_mut_of_instOk`, framing all untouched origins by `rfl`. -/
theorem wpOps_cons_call_shallow_ro_mut_erased
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {sym : SymId} {cc : CallConvId} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp}
    {S : Shallow.CallSummary RegWidth} {st : Shallow.MemState}
    {addrRo addrMut : BitVec 64} {nRo nMut : Nat} {sRo sMut : Shallow.Slice}
    {oRo : Shallow.Origin} {spec : V4CallSpec SepProp} {F : SepProp}
    {postRel : List Val → Shallow.Bytes → Prop}
    (hCall : envCtx.calls sym cc spec)
    (hParams : S.params = [false, true])
    (hInst : Shallow.InstOk st S [sRo, sMut])
    (hoRo : st.origins[sRo.origin]? = some (some oRo))
    (hResRo : Shallow.Resolves st.origins addrRo nRo sRo)
    (hResMut : Shallow.Resolves st.origins addrMut nMut sMut)
    (hWs : st.WellSized)
    (hSpecPre : (ptsTo addrRo oRo.kind.dq (st.readSlice sRo) ∗
        ptsTo addrMut .full (st.readSlice sMut)) ⊢ spec.pre (envGetList env argVars))
    (hSpecPost : ∀ rets : List Val, spec.post (envGetList env argVars) rets ⊢
      ∃ₛ newBs : Shallow.Bytes, ⌜newBs.length = nMut ∧ postRel rets newBs⌝ ∗
        ptsTo addrRo oRo.kind.dq (st.readSlice sRo) ∗ ptsTo addrMut .full newBs)
    (hCont : ∀ (rets : List Val) (newBs : Shallow.Bytes),
      newBs.length = nMut → postRel rets newBs →
      (Shallow.interp (st.applyCall [false, true] [sRo, sMut] [[], newBs] [] []) ∗ F) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (rets.reverse ++ env) k) :
    (Shallow.interp st ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.call sym cc argVars :: rest) env k := by
  let W : SepProp :=
    ∀ₛ newBs : Shallow.Bytes, ⌜newBs.length = nMut⌝ -∗
      ptsTo addrRo oRo.kind.dq (st.readSlice sRo) -∗ ptsTo addrMut .full newBs -∗
      Shallow.interp (st.applyCall [false, true] [sRo, sMut] [[], newBs] [] [])
  have hFrame : Shallow.interp st ⊢
      (ptsTo addrRo oRo.kind.dq (st.readSlice sRo) ∗
        (ptsTo addrMut .full (st.readSlice sMut) ∗ W)) :=
    ProofLib.V4.Tactics.interp_call_write_frame_ro_mut_of_instOk_lit
      (L := AtomSep.IPM.instIpmLogicAtomSep) hParams hInst hoRo hResRo hResMut hWs
  refine ProofLib.V4.Tactics.wpOps_call_erased_rule arm64V4Arch envCtx cfg ab onExit hCall
    (F := W ∗ F) ?_ fun rets => ?_
  · change (Shallow.interp st ∗ F) ⊢ (spec.pre (envGetList env argVars) ∗ (W ∗ F))
    refine Entails.trans (sepConj_mono_left F hFrame) ?_
    refine Entails.trans (Q := (ptsTo addrRo oRo.kind.dq (st.readSlice sRo) ∗
        ptsTo addrMut .full (st.readSlice sMut)) ∗ (W ∗ F)) (by sep_perm) ?_
    exact sepConj_mono_left (W ∗ F) hSpecPre
  · change (spec.post (envGetList env argVars) rets ∗ (W ∗ F)) ⊢ _
    refine Entails.trans (sepConj_mono_left (W ∗ F) (hSpecPost rets)) ?_
    rw [sepExists_sepConj_left]
    refine sepExists_elim fun newBs => ?_
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨hLen, hRel⟩ => ?_
    have hW1 : W ⊢
        (ptsTo addrRo oRo.kind.dq (st.readSlice sRo) -∗ ptsTo addrMut .full newBs -∗
          Shallow.interp (st.applyCall [false, true] [sRo, sMut] [[], newBs] [] [])) :=
      Entails.trans (sepForall_elim _ newBs)
        (Entails.trans (Entails.of_eq (sepConj_emp _).symm)
          (Entails.trans (sepConj_mono_right _ (pure_intro hLen))
            (sepImp_elim (Entails.refl _))))
    have hRestore :
        ((ptsTo addrRo oRo.kind.dq (st.readSlice sRo) ∗ ptsTo addrMut .full newBs) ∗ W) ⊢
        Shallow.interp (st.applyCall [false, true] [sRo, sMut] [[], newBs] [] []) := by
      refine Entails.trans (sepConj_mono_right _ hW1) ?_
      refine Entails.trans (Q := ptsTo addrMut .full newBs ∗
          ((ptsTo addrRo oRo.kind.dq (st.readSlice sRo) -∗ ptsTo addrMut .full newBs -∗
            Shallow.interp (st.applyCall [false, true] [sRo, sMut] [[], newBs] [] [])) ∗
          ptsTo addrRo oRo.kind.dq (st.readSlice sRo))) (by sep_perm) ?_
      refine Entails.trans (sepConj_mono_right _ (sepImp_elim (Entails.refl _))) ?_
      rw [sepConj_comm (ptsTo addrMut .full newBs)]
      exact sepImp_elim (Entails.refl _)
    refine Entails.trans (Q := ((ptsTo addrRo oRo.kind.dq (st.readSlice sRo) ∗
        ptsTo addrMut .full newBs) ∗ W) ∗ F) (by sep_perm) ?_
    exact Entails.trans (sepConj_mono_left F hRestore) (hCont rets newBs hLen hRel)

/-- Step `Op.call` directly against a user-state-updating `Shallow.WorldCallSummary` registered
    via `V4CallSpec.ofWorldSummaryAt`, unpacking `outs`/`fresh`/`u'` and framing `F`. -/
protected theorem wpOps_cons_call_shallowWorld {U : Type}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {sym : SymId} {cc : CallConvId} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp}
    {stSpec : Shallow.ShallowState U SepProp} {S : Shallow.WorldCallSummary U RegWidth}
    {ws : Shallow.WorldState U} {σ : List Shallow.Slice} {F : SepProp}
    (hCall : envCtx.calls sym cc (V4CallSpec.ofWorldSummaryAt cc stSpec S ws σ))
    (hInst : S.instOk ws σ)
    (hPre : S.pre (envGetList env argVars) (sliceExtents ws.mem.origins σ)
      (σ.map ws.mem.readSlice) ws.user)
    (hCont : ∀ (rets : List Val) (outs : List Shallow.Bytes)
        (fresh : List (Shallow.Origin × Shallow.Bytes)) (u' : U),
      S.post (envGetList env argVars) (sliceExtents ws.mem.origins σ)
        (σ.map ws.mem.readSlice) ws.user rets outs fresh u' →
      (Shallow.interpWorld stSpec
          ⟨ws.mem.applyCall S.params σ outs S.consumed fresh, u'⟩ ∗ F) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (rets.reverse ++ env) k) :
    (Shallow.interpWorld stSpec ws ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.call sym cc argVars :: rest) env k := by
  refine ProofLib.V4.Tactics.wpOps_call_erased_rule arm64V4Arch envCtx cfg ab onExit hCall
    (F := F) ?_ fun rets => ?_
  · dsimp only [V4CallSpec.ofWorldSummaryAt]
    exact sepConj_mono_left F (pure_sepConj_intro_left ⟨hInst, hPre⟩ (Entails.refl _))
  · change ((∃ₛ outs : List Shallow.Bytes, ∃ₛ fresh : List (Shallow.Origin × Shallow.Bytes),
      ∃ₛ u' : U,
      ⌜S.post (envGetList env argVars) (sliceExtents ws.mem.origins σ)
        (σ.map ws.mem.readSlice) ws.user rets outs fresh u'⌝ ∗
      Shallow.interpWorld stSpec
        ⟨ws.mem.applyCall S.params σ outs S.consumed fresh, u'⟩) ∗ F) ⊢ _
    rw [sepExists_sepConj_left]
    refine sepExists_elim fun outs => ?_
    rw [sepExists_sepConj_left]
    refine sepExists_elim fun fresh => ?_
    rw [sepExists_sepConj_left]
    refine sepExists_elim fun u' => ?_
    rw [sepConj_assoc]
    exact pure_sepConj_elim_left fun hPost => hCont rets outs fresh u' hPost

/-- Step `Op.call` against a raw `ptsTo` + user-state `V4CallSpec` from `Shallow.interpWorld stSpec ws ∗ F`,
    framing all untouched memory origins via `Shallow.interpWorld_worldCall_mut1_frame_of_instOk`. -/
theorem wpOps_cons_call_shallowWorld_mut1 {U : Type}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {sym : SymId} {cc : CallConvId} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp}
    {stSpec : Shallow.ShallowState U SepProp} {S : Shallow.WorldCallSummary U RegWidth}
    {ws : Shallow.WorldState U} {addrMut : BitVec 64} {nMut : Nat} {sMut : Shallow.Slice}
    {spec : V4CallSpec SepProp} {F : SepProp} {postRel : List Val → Shallow.Bytes → U → Prop}
    (hCall : envCtx.calls sym cc spec)
    (hParams : S.params = [true]) (hCons : S.consumed = [])
    (hInst : S.instOk ws [sMut])
    (hResMut : Shallow.Resolves ws.mem.origins addrMut nMut sMut)
    (hWs : ws.mem.WellSized)
    (hSpecPre : (ptsTo addrMut .full (ws.mem.readSlice sMut) ∗ stSpec.interpState ws.user) ⊢
      spec.pre (envGetList env argVars))
    (hSpecPost : ∀ rets : List Val, spec.post (envGetList env argVars) rets ⊢
      ∃ₛ newBs : Shallow.Bytes, ∃ₛ u' : U,
        ⌜newBs.length = nMut ∧ postRel rets newBs u'⌝ ∗
        ptsTo addrMut .full newBs ∗ stSpec.interpState u')
    (hCont : ∀ (rets : List Val) (newBs : Shallow.Bytes) (u' : U),
      newBs.length = nMut → postRel rets newBs u' →
      (Shallow.interpWorld stSpec ⟨ws.mem.applyCall S.params [sMut] [newBs] S.consumed [], u'⟩ ∗ F) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (rets.reverse ++ env) k) :
    (Shallow.interpWorld stSpec ws ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.call sym cc argVars :: rest) env k := by
  let W : SepProp :=
    ∀ₛ newBs : Shallow.Bytes, ∀ₛ u' : U,
      ⌜newBs.length = nMut⌝ -∗
      (ptsTo addrMut .full newBs ∗ stSpec.interpState u') -∗
      Shallow.interpWorld stSpec ⟨ws.mem.applyCall S.params [sMut] [newBs] S.consumed [], u'⟩
  have hFrame : Shallow.interpWorld stSpec ws ⊢
      ((ptsTo addrMut .full (ws.mem.readSlice sMut) ∗ stSpec.interpState ws.user) ∗ W) :=
    Shallow.interpWorld_worldCall_mut1_frame_of_instOk (L := AtomSep.IPM.instIpmLogicAtomSep)
      stSpec hParams hCons hInst hResMut hWs
  refine ProofLib.V4.Tactics.wpOps_call_erased_rule arm64V4Arch envCtx cfg ab onExit hCall
    (F := W ∗ F) ?_ fun rets => ?_
  · change (Shallow.interpWorld stSpec ws ∗ F) ⊢ (spec.pre (envGetList env argVars) ∗ (W ∗ F))
    refine Entails.trans (sepConj_mono_left F hFrame) ?_
    refine Entails.trans (Q := (ptsTo addrMut .full (ws.mem.readSlice sMut) ∗
        stSpec.interpState ws.user) ∗ (W ∗ F)) (by sep_perm) ?_
    exact sepConj_mono_left (W ∗ F) hSpecPre
  · change (spec.post (envGetList env argVars) rets ∗ (W ∗ F)) ⊢ _
    refine Entails.trans (sepConj_mono_left (W ∗ F) (hSpecPost rets)) ?_
    rw [sepExists_sepConj_left]
    refine sepExists_elim fun newBs => ?_
    rw [sepExists_sepConj_left]
    refine sepExists_elim fun u' => ?_
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨hLen, hRel⟩ => ?_
    have hW1 : W ⊢
        ((ptsTo addrMut .full newBs ∗ stSpec.interpState u') -∗
          Shallow.interpWorld stSpec ⟨ws.mem.applyCall S.params [sMut] [newBs] S.consumed [], u'⟩) :=
      Entails.trans (sepForall_elim _ newBs)
        (Entails.trans (sepForall_elim _ u')
          (Entails.trans (Entails.of_eq (sepConj_emp _).symm)
            (Entails.trans (sepConj_mono_right _ (pure_intro hLen))
              (sepImp_elim (Entails.refl _)))))
    have hRestore :
        ((ptsTo addrMut .full newBs ∗ stSpec.interpState u') ∗ W) ⊢
        Shallow.interpWorld stSpec ⟨ws.mem.applyCall S.params [sMut] [newBs] S.consumed [], u'⟩ := by
      refine Entails.trans (sepConj_mono_right _ hW1) ?_
      rw [sepConj_comm]
      exact sepImp_elim (Entails.refl _)
    refine Entails.trans (Q := ((ptsTo addrMut .full newBs ∗ stSpec.interpState u') ∗ W) ∗ F)
      (by sep_perm) ?_
    exact Entails.trans (sepConj_mono_left F hRestore) (hCont rets newBs u' hLen hRel)

/-- Bridge a 1-mutable-slice V1 `AbiCallOk` callee directly into persistent `FnSpecAt` over
    `V4CallSpec.ofShallowSummaryAt`, automatically framing all untouched origins in `st`. -/
protected theorem fnSpecAt_of_shallowSummary1_abiCallOk {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {cc : CallConv Arm64Loc} {ccId : CallConvId}
    {stackNeed : Nat} {flavor : AbiFlavor} {sig : CallSig} {abiSpec : AbiSpec}
    {S : Shallow.CallSummary RegWidth} {st : Shallow.MemState}
    {addrMut : BitVec 64} {nMut : Nat} {sMut : Shallow.Slice}
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig)
    (hStack : abiSpec.stackNeed ≤ stackNeed)
    (hParams : S.params = [true]) (hCons : S.consumed = [])
    (hRes : Shallow.Resolves st.origins addrMut nMut sMut) (hWs : st.WellSized)
    (hPre : ∀ rb : MachineRegs,
      Shallow.InstOk st S [sMut] →
      S.pre (readCallConvArgs cc rb) (sliceExtents st.origins [sMut]) [st.readSlice sMut] →
      ptsTo addrMut .full (st.readSlice sMut) ⊢ abiSpec.pre rb)
    (hPost : ∀ rb rb' : MachineRegs,
      Shallow.InstOk st S [sMut] →
      S.pre (readCallConvArgs cc rb) (sliceExtents st.origins [sMut]) [st.readSlice sMut] →
      abiSpec.post rb rb' ⊢
        ∃ₛ newBs : Shallow.Bytes,
          ⌜newBs.length = nMut ∧
            S.post (readCallConvArgs cc rb) (sliceExtents st.origins [sMut]) [st.readSlice sMut]
              (readCallConvRets cc rb') [newBs] []⌝ ∗
          ptsTo addrMut .full newBs)
    (hOk : AbiCallOk onExit entry ctx abiSpec flavor) :
    ctx ⊢ FnSpecAt onExit entry
      (V4CallSpec.toCallSpec sig (V4CallSpec.ofShallowSummaryAt ccId S st [sMut])) := by
  have hFlav : sig.flavor = flavor := by
    unfold callConvToCallSig? at hSig
    cases hA : cc.argLocs.mapM arm64LocToRegLoc? <;>
      cases hR : cc.retLocs.mapM arm64LocToRegLoc? <;>
      simp [hA, hR, callConvToCallSigAux] at hSig
    subst hSig; rfl
  apply fnSpecAt_of_abiCallOk
  rw [V4CallSpec.toCallSpec_toAbiSpec_eq hSig]
  change AbiCallOk onExit entry ctx
    (V4CallSpec.toAbiSpec cc stackNeed (V4CallSpec.ofShallowSummaryAt ccId S st [sMut])) sig.flavor
  rw [hFlav, AbiCallOk.def_iff]
  intro rb cap hsp hcap
  dsimp only [V4CallSpec.toAbiSpec, V4CallSpec.ofShallowSummaryAt] at hcap ⊢
  simp only [List.map_cons, List.map_nil]
  refine Reaches.mono_pre (P' := ⌜Shallow.InstOk st S [sMut] ∧
      S.pre (readCallConvArgs cc rb) (sliceExtents st.origins [sMut]) [st.readSlice sMut]⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ Shallow.interp st)) (by sep_perm) ?_
  refine Reaches.pure_left fun ⟨hInst, hPreS⟩ => ?_
  have hwMut : Shallow.Writable st.origins sMut :=
    hInst.2.1 0 sMut rfl (by simp [hParams])
  let W : SepProp :=
    ∀ₛ newBs : Shallow.Bytes, ⌜newBs.length = nMut⌝ -∗
      ptsTo addrMut .full newBs -∗ Shallow.interp (st.writeSlice sMut newBs)
  have hFocus : Shallow.interp st ⊢ (ptsTo addrMut .full (st.readSlice sMut) ∗ W) :=
    Shallow.interp_focus_write (L := AtomSep.IPM.instIpmLogicAtomSep) hwMut hRes hWs
  have hFramed := (AbiCallOk.frame W hOk)
  rw [AbiCallOk.def_iff] at hFramed
  refine Reaches.conseq ?_ (fun pc' => ?_) (hFramed rb cap hsp (Nat.le_trans hStack hcap))
  · dsimp only [AbiSpec.frame]
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hFocus))) ?_
    refine Entails.trans (Q := ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        (ptsTo addrMut .full (st.readSlice sMut) ∗ W)) (by sep_perm) ?_
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_left W (hPre rb hInst hPreS))))
  · dsimp only [AbiSpec.frame]
    refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    refine Entails.trans (sepConj_mono_left W (hPost rb rb' hInst hPreS)) ?_
    rw [sepExists_sepConj_left]
    refine sepExists_elim fun newBs => ?_
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨hLen, hPostS⟩ => ?_
    refine Entails.trans ?_ (sepExists_intro _ [newBs])
    refine Entails.trans ?_ (sepExists_intro _ [])
    refine pure_sepConj_intro_left hPostS ?_
    have hW1 : W ⊢ (ptsTo addrMut .full newBs -∗ Shallow.interp (st.writeSlice sMut newBs)) :=
      Entails.trans (sepForall_elim _ newBs)
        (Entails.trans (Entails.of_eq (sepConj_emp _).symm)
          (Entails.trans (sepConj_mono_right _ (pure_intro hLen)) (sepImp_elim (Entails.refl _))))
    have hEq : st.applyCall S.params [sMut] [newBs] S.consumed [] = st.writeSlice sMut newBs := by
      simp [hParams, hCons, Shallow.MemState.applyCall, Shallow.MemState.applyWrites,
        Shallow.MemState.applyConsumed, Shallow.MemState.applyFresh]
    rw [hEq]
    refine Entails.trans (sepConj_mono_right _ hW1) ?_
    rw [sepConj_comm]
    exact sepImp_elim (Entails.refl _)

/-- Bridge a 1-mutable-slice + user-state V1 `AbiCallOk` callee directly into persistent `FnSpecAt`
    over `V4CallSpec.ofWorldSummaryAt`, automatically framing all untouched origins in `ws.mem`. -/
theorem fnSpecAt_of_worldCallSummary1_abiCallOk {U : Type} {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {cc : CallConv Arm64Loc}
    {ccId : CallConvId} {stackNeed : Nat} {flavor : AbiFlavor} {sig : CallSig} {abiSpec : AbiSpec}
    {stSpec : Shallow.ShallowState U SepProp} {S : Shallow.WorldCallSummary U RegWidth}
    {ws : Shallow.WorldState U} {addrMut : BitVec 64} {nMut : Nat} {sMut : Shallow.Slice}
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig)
    (hStack : abiSpec.stackNeed ≤ stackNeed)
    (hParams : S.params = [true]) (hCons : S.consumed = [])
    (hRes : Shallow.Resolves ws.mem.origins addrMut nMut sMut) (hWs : ws.mem.WellSized)
    (hPre : ∀ rb : MachineRegs,
      S.instOk ws [sMut] →
      S.pre (readCallConvArgs cc rb) (sliceExtents ws.mem.origins [sMut])
        [ws.mem.readSlice sMut] ws.user →
      (ptsTo addrMut .full (ws.mem.readSlice sMut) ∗ stSpec.interpState ws.user) ⊢ abiSpec.pre rb)
    (hPost : ∀ rb rb' : MachineRegs,
      S.instOk ws [sMut] →
      S.pre (readCallConvArgs cc rb) (sliceExtents ws.mem.origins [sMut])
        [ws.mem.readSlice sMut] ws.user →
      abiSpec.post rb rb' ⊢
        ∃ₛ newBs : Shallow.Bytes, ∃ₛ u' : U,
          ⌜newBs.length = nMut ∧
            S.post (readCallConvArgs cc rb) (sliceExtents ws.mem.origins [sMut])
              [ws.mem.readSlice sMut] ws.user (readCallConvRets cc rb') [newBs] [] u'⌝ ∗
          ptsTo addrMut .full newBs ∗ stSpec.interpState u')
    (hOk : AbiCallOk onExit entry ctx abiSpec flavor) :
    ctx ⊢ FnSpecAt onExit entry
      (V4CallSpec.toCallSpec sig (V4CallSpec.ofWorldSummaryAt ccId stSpec S ws [sMut])) := by
  have hFlav : sig.flavor = flavor := by
    unfold callConvToCallSig? at hSig
    cases hA : cc.argLocs.mapM arm64LocToRegLoc? <;>
      cases hR : cc.retLocs.mapM arm64LocToRegLoc? <;>
      simp [hA, hR, callConvToCallSigAux] at hSig
    subst hSig; rfl
  apply fnSpecAt_of_abiCallOk
  rw [V4CallSpec.toCallSpec_toAbiSpec_eq hSig]
  change AbiCallOk onExit entry ctx
    (V4CallSpec.toAbiSpec cc stackNeed (V4CallSpec.ofWorldSummaryAt ccId stSpec S ws [sMut]))
    sig.flavor
  rw [hFlav, AbiCallOk.def_iff]
  intro rb cap hsp hcap
  dsimp only [V4CallSpec.toAbiSpec, V4CallSpec.ofWorldSummaryAt] at hcap ⊢
  simp only [List.map_cons, List.map_nil]
  refine Reaches.mono_pre (P' := ⌜S.instOk ws [sMut] ∧
      S.pre (readCallConvArgs cc rb) (sliceExtents ws.mem.origins [sMut])
        [ws.mem.readSlice sMut] ws.user⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ Shallow.interpWorld stSpec ws)) (by sep_perm) ?_
  refine Reaches.pure_left fun ⟨hInst, hPreS⟩ => ?_
  let W : SepProp :=
    ∀ₛ newBs : Shallow.Bytes, ∀ₛ u' : U, ⌜newBs.length = nMut⌝ -∗
      (ptsTo addrMut .full newBs ∗ stSpec.interpState u') -∗
      Shallow.interpWorld stSpec ⟨ws.mem.applyCall S.params [sMut] [newBs] S.consumed [], u'⟩
  have hFocus : Shallow.interpWorld stSpec ws ⊢
      ((ptsTo addrMut .full (ws.mem.readSlice sMut) ∗ stSpec.interpState ws.user) ∗ W) :=
    Shallow.interpWorld_worldCall_mut1_frame_of_instOk (L := AtomSep.IPM.instIpmLogicAtomSep)
      stSpec hParams hCons hInst hRes hWs
  have hFramed := (AbiCallOk.frame W hOk)
  rw [AbiCallOk.def_iff] at hFramed
  refine Reaches.conseq ?_ (fun pc' => ?_) (hFramed rb cap hsp (Nat.le_trans hStack hcap))
  · dsimp only [AbiSpec.frame]
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hFocus))) ?_
    refine Entails.trans (Q := ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        ((ptsTo addrMut .full (ws.mem.readSlice sMut) ∗ stSpec.interpState ws.user) ∗ W)) (by sep_perm) ?_
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_left W (hPre rb hInst hPreS))))
  · dsimp only [AbiSpec.frame]
    refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    refine Entails.trans (sepConj_mono_left W (hPost rb rb' hInst hPreS)) ?_
    rw [sepExists_sepConj_left]
    refine sepExists_elim fun newBs => ?_
    rw [sepExists_sepConj_left]
    refine sepExists_elim fun u' => ?_
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨hLen, hPostS⟩ => ?_
    refine Entails.trans ?_ (sepExists_intro _ [newBs])
    refine Entails.trans ?_ (sepExists_intro _ [])
    refine Entails.trans ?_ (sepExists_intro _ u')
    refine pure_sepConj_intro_left hPostS ?_
    have hW1 : W ⊢
        ((ptsTo addrMut .full newBs ∗ stSpec.interpState u') -∗
          Shallow.interpWorld stSpec ⟨ws.mem.applyCall S.params [sMut] [newBs] S.consumed [], u'⟩) :=
      Entails.trans (sepForall_elim _ newBs)
        (Entails.trans (sepForall_elim _ u')
          (Entails.trans (Entails.of_eq (sepConj_emp _).symm)
            (Entails.trans (sepConj_mono_right _ (pure_intro hLen)) (sepImp_elim (Entails.refl _)))))
    refine Entails.trans (sepConj_mono_right _ hW1) ?_
    rw [sepConj_comm]
    exact sepImp_elim (Entails.refl _)

/-! ### `|==>` Elimination & `UninitRegion` Materialization Helpers -/

instance instElimBupd_wpOp_store_erased (envCtx : arm64V4Arch.EnvCtx) (cfg : arm64V4Arch.CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (w : MemW) (addrVar valVar : VarId) (env : List Val) (k : List Val → SepProp) :
    AtomSep.IPM.ElimBupd (wpOp arm64V4Arch .erased envCtx cfg ab onExit (.store w addrVar valVar) env k) where
  elim_bupd := by
    have hEq := wpOp_store_erased_eq arm64V4Arch envCtx cfg ab onExit w addrVar valVar env k
    change (|==> wpOp arm64V4Arch .erased envCtx cfg ab onExit (.store w addrVar valVar) env k) ⊢ _
    rw [hEq]
    exact Entails.of_eq (bupd_trans _)

instance instElimBupd_wpOp_storeAtm_erased (envCtx : arm64V4Arch.EnvCtx) (cfg : arm64V4Arch.CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (w : MemW) (ord : AtomOrd) (addrVar valVar : VarId) (env : List Val) (k : List Val → SepProp) :
    AtomSep.IPM.ElimBupd
      (wpOp arm64V4Arch .erased envCtx cfg ab onExit (.storeAtm w ord addrVar valVar) env k) where
  elim_bupd := by
    have hEq := wpOp_storeAtm_erased_eq arm64V4Arch envCtx cfg ab onExit w ord addrVar valVar env k
    change (|==> wpOp arm64V4Arch .erased envCtx cfg ab onExit (.storeAtm w ord addrVar valVar) env k) ⊢ _
    rw [hEq]
    exact Entails.of_eq (bupd_trans _)

instance instElimBupd_wpOps_nil (A : V4Arch SepProp) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (env : List Val) (k : List Val → SepProp) [h : AtomSep.IPM.ElimBupd (k env)] :
    AtomSep.IPM.ElimBupd (wpOps A lm envCtx cfg ab onExit [] env k) where
  elim_bupd := h.elim_bupd

instance instElimBupd_wpOps_store_erased (envCtx : arm64V4Arch.EnvCtx) (cfg : arm64V4Arch.CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (w : MemW) (addrVar valVar : VarId) (rest : List Op) (env : List Val) (k : List Val → SepProp) :
    AtomSep.IPM.ElimBupd
      (wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k) :=
  instElimBupd_wpOp_store_erased envCtx cfg ab onExit w addrVar valVar env _

instance instElimBupd_wpOps_storeAtm_erased (envCtx : arm64V4Arch.EnvCtx) (cfg : arm64V4Arch.CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (w : MemW) (ord : AtomOrd) (addrVar valVar : VarId) (rest : List Op)
    (env : List Val) (k : List Val → SepProp) :
    AtomSep.IPM.ElimBupd
      (wpOps arm64V4Arch .erased envCtx cfg ab onExit (.storeAtm w ord addrVar valVar :: rest) env k) :=
  instElimBupd_wpOp_storeAtm_erased envCtx cfg ab onExit w ord addrVar valVar env _

instance instElimBupd_wpTerm_ret_erased (A : V4Arch SepProp) (lm : LeakModel)
    (envCtx : A.EnvCtx) (blkId : BlockId)
    (jump : BlockId → List Val → SepProp) (post tailPost : List Val → SepProp)
    (retVars : List VarId) (env : List Val)
    [h : AtomSep.IPM.ElimBupd (post (envGetList env retVars))] :
    AtomSep.IPM.ElimBupd (wpTerm A lm envCtx blkId jump post tailPost (.ret retVars) env) where
  elim_bupd := h.elim_bupd

/-- Eliminate a `|==>` update on the LHS of an `.erased` `wpOps` goal whenever the goal absorbs
    `bupd` (e.g., head `.store`/`.storeAtm`, or empty `ops` before a `|==>`-wrapped `.ret`). -/
theorem wpOps_bupd_left_erased {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {ops : List Op} {env : List Val} {k : List Val → SepProp} {P P' : SepProp}
    (hUpd : P ⊢ |==> P')
    (hCont : P' ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit ops env k)
    (hElim : (|==> wpOps arm64V4Arch .erased envCtx cfg ab onExit ops env k) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit ops env k := by
        first
        | (dsimp only [wpOps, wpTerm]; exact Entails.of_eq (bupd_trans _))
        | exact AtomSep.IPM.ElimBupd.elim_bupd
        | (dsimp only [wpOps, wpTerm]; exact AtomSep.IPM.ElimBupd.elim_bupd)
        | exact (instElimBupd_wpOps_store_erased _ _ _ _ _ _ _ _ _ _).elim_bupd
        | exact (instElimBupd_wpOps_storeAtm_erased _ _ _ _ _ _ _ _ _ _ _).elim_bupd) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit ops env k :=
  Entails.trans hUpd (Entails.trans (bupd_mono hCont) hElim)

/-- Eliminate a `|==>` update on the LHS of an `.erased` `wpBlockTerm` goal by unfolding block
    `blkId` into an `ElimBupd`-absorbing `wpOps` body (such as `.store` head or `|==>` `.ret`). -/
theorem wpBlockTerm_bupd_left_erased {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {blkId : BlockId} {args : List Val} {blk : V4Block} {P P' : SepProp}
    (hBlk : fn.blocks[blkId]? = some blk := by rfl)
    (hUpd : P ⊢ |==> P')
    (hCont : P' ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit blk.ops args.reverse fun env' =>
      wpTerm arm64V4Arch .erased envCtx blkId
        (wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit)
        post tailPost blk.term env')
    (hElim : (|==> wpOps arm64V4Arch .erased envCtx cfg ab onExit blk.ops args.reverse fun env' =>
      wpTerm arm64V4Arch .erased envCtx blkId
        (wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit)
        post tailPost blk.term env') ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit blk.ops args.reverse fun env' =>
        wpTerm arm64V4Arch .erased envCtx blkId
          (wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit)
          post tailPost blk.term env' := by
        first
        | (dsimp only [wpOps, wpTerm]; exact Entails.of_eq (bupd_trans _))
        | exact AtomSep.IPM.ElimBupd.elim_bupd
        | (dsimp only [wpOps, wpTerm]; exact AtomSep.IPM.ElimBupd.elim_bupd)
        | exact (instElimBupd_wpOps_store_erased _ _ _ _ _ _ _ _ _ _).elim_bupd
        | exact (instElimBupd_wpOps_storeAtm_erased _ _ _ _ _ _ _ _ _ _ _).elim_bupd) :
    P ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit blkId args := by
  refine Entails.trans ?_
    (wpBlockTerm_unfold arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit blkId args)
  simp only [wpBlockStep, hBlk, arm64V4Arch_emitLeak_erased, arm64V4Arch_logic_sepConj, emp_sepConj]
  exact wpOps_bupd_left_erased hUpd hCont hElim

/-- Step `Op.store w addrVar valVar` against the start of `ws.user : Shallow.UninitRegion`,
    splitting off `w.bytes`, materializing the written bytes into a fresh `.mut` origin in
    `ws.mem`, and advancing `ws.user` by `w.bytes`. -/
theorem wpOps_materialize_uninit
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {w : MemW} {addrVar valVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {ws : Shallow.WorldState Shallow.UninitRegion} {F : SepProp}
    (hAddr : (envGet env addrVar).as64 = ws.user.base)
    (hLen : w.bytes ≤ ws.user.len)
    (hCont :
      (Shallow.interpWorld (Shallow.uninitRegionState (L := AtomSep.IPM.instIpmLogicAtomSep))
          ⟨(ws.mem.alloc ⟨.mut, ⟨ws.user.base, w.bytes⟩⟩
              (Val.encodeLE w (envGet env valVar))).1,
            ws.user.advance w.bytes⟩ ∗ F) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (Shallow.interpWorld (Shallow.uninitRegionState (L := AtomSep.IPM.instIpmLogicAtomSep)) ws ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k := by
  have hSplit :
      (Shallow.interpWorld (Shallow.uninitRegionState (L := AtomSep.IPM.instIpmLogicAtomSep)) ws ∗ F) ⊢
      (ptsToUninit ws.user.base w.bytes ∗
        (Shallow.interp ws.mem ∗
          (Shallow.uninitRegionState (L := AtomSep.IPM.instIpmLogicAtomSep)).interpState
            (ws.user.advance w.bytes) ∗ F)) := by
    change ((Shallow.interp ws.mem ∗
      (Shallow.uninitRegionState (L := AtomSep.IPM.instIpmLogicAtomSep)).interpState ws.user) ∗ F) ⊢ _
    refine Entails.trans
      (sepConj_mono_left F (sepConj_mono_right (Shallow.interp ws.mem)
        (Shallow.uninitRegion_split (L := AtomSep.IPM.instIpmLogicAtomSep) ws.user hLen))) ?_
    change ((Shallow.interp ws.mem ∗ (ptsToUninit ws.user.base w.bytes ∗
      (Shallow.uninitRegionState (L := AtomSep.IPM.instIpmLogicAtomSep)).interpState
        (ws.user.advance w.bytes))) ∗ F) ⊢ _
    sep_perm
  refine Entails.trans hSplit ?_
  refine ProofLib.V4.Tactics.wpOps_store_uninit_pulled_erased (A := arm64V4Arch) rfl hAddr ?_
  change (ptsTo ws.user.base .full (Val.encodeLE w (envGet env valVar)) ∗
    (Shallow.interp ws.mem ∗
      (Shallow.uninitRegionState (L := AtomSep.IPM.instIpmLogicAtomSep)).interpState
        (ws.user.advance w.bytes) ∗ F)) ⊢ _
  have hAlloc :
      (Shallow.interp ws.mem ∗ ptsTo ws.user.base .full (Val.encodeLE w (envGet env valVar))) ⊢
      Shallow.interp (ws.mem.alloc ⟨.mut, ⟨ws.user.base, w.bytes⟩⟩
        (Val.encodeLE w (envGet env valVar))).1 :=
    Shallow.interp_alloc (L := AtomSep.IPM.instIpmLogicAtomSep) ws.mem
      ⟨.mut, ⟨ws.user.base, w.bytes⟩⟩ (Val.encodeLE w (envGet env valVar))
  refine Entails.trans
    (Q := ((Shallow.interp ws.mem ∗ ptsTo ws.user.base .full (Val.encodeLE w (envGet env valVar))) ∗
      (Shallow.uninitRegionState (L := AtomSep.IPM.instIpmLogicAtomSep)).interpState
        (ws.user.advance w.bytes)) ∗ F) (by sep_perm) ?_
  refine Entails.trans (sepConj_mono_left F (sepConj_mono_left _ hAlloc)) ?_
  exact hCont

/-- Step `Op.store w addrVar valVar` against the `UninitRegion` component of
    `ws : Shallow.WorldState (U × Shallow.UninitRegion)`, framing `ws.user.1` untouched,
    materializing the written bytes into a fresh `.mut` origin in `ws.mem`, and advancing
    `ws.user.2` by `w.bytes`. -/
theorem wpOps_materialize_uninit_prod {U : Type}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {w : MemW} {addrVar valVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp}
    {specU : Shallow.ShallowState U SepProp}
    {ws : Shallow.WorldState (U × Shallow.UninitRegion)} {F : SepProp}
    (hAddr : (envGet env addrVar).as64 = ws.user.2.base)
    (hLen : w.bytes ≤ ws.user.2.len)
    (hCont :
      (Shallow.interpWorld
          (Shallow.ShallowState.prod (L := AtomSep.IPM.instIpmLogicAtomSep) specU
            (Shallow.uninitRegionState (L := AtomSep.IPM.instIpmLogicAtomSep)))
          ⟨(ws.mem.alloc ⟨.mut, ⟨ws.user.2.base, w.bytes⟩⟩
              (Val.encodeLE w (envGet env valVar))).1,
            (ws.user.1, ws.user.2.advance w.bytes)⟩ ∗ F) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (Shallow.interpWorld
        (Shallow.ShallowState.prod (L := AtomSep.IPM.instIpmLogicAtomSep) specU
          (Shallow.uninitRegionState (L := AtomSep.IPM.instIpmLogicAtomSep))) ws ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k := by
  change ((Shallow.interp ws.mem ∗ (specU.interpState ws.user.1 ∗
    (Shallow.uninitRegionState (L := AtomSep.IPM.instIpmLogicAtomSep)).interpState ws.user.2)) ∗ F) ⊢ _
  refine Entails.trans
    (Q := Shallow.interpWorld (Shallow.uninitRegionState (L := AtomSep.IPM.instIpmLogicAtomSep))
        ⟨ws.mem, ws.user.2⟩ ∗ (specU.interpState ws.user.1 ∗ F))
    (by change _ ⊢ ((Shallow.interp ws.mem ∗ _) ∗ _); sep_perm) ?_
  refine wpOps_materialize_uninit (ws := ⟨ws.mem, ws.user.2⟩) (F := specU.interpState ws.user.1 ∗ F)
    hAddr hLen ?_
  refine Entails.trans ?_ hCont
  change ((Shallow.interp _ ∗ _) ∗ (specU.interpState ws.user.1 ∗ F)) ⊢
    ((Shallow.interp _ ∗ (specU.interpState ws.user.1 ∗ _)) ∗ F)
  sep_perm

/-! ## 4. Cyclic `FlatFallback` ↔ `wpBlockTerm` / `wpFnTerm` Bridges -/

/-- Entry lift for allocator-carving blocks under cyclic `wpBlockTerm`: carves `[off, off + n)`
    out of a `FlatSlab` into a fresh mutable `Origin` in `Origins`. -/
theorem arm64WpBlockTerm_of_flatFallback_carve {lm : LeakModel} {envCtx : Arm64EnvCtx}
    {cfg : Arm64CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {blkId : BlockId} {entryArgs : List Val} {st : Shallow.MemState} {s : Shallow.FlatSlab}
    {off n : Nat} (h : off + n ≤ s.len) {F : SepProp}
    (hBody :
      let c := s.carve off n h
      let o : Shallow.Origin := ⟨.mut, ⟨s.base + BitVec.ofNat 64 off, n⟩⟩
      (Shallow.interp (st.alloc o c.2.1.toBytes).1 ∗ (c.1.interp ∗ c.2.2.interp) ∗ F) ⊢
        wpBlockTerm arm64V4Arch lm envCtx cfg fn ab post tailPost onExit blkId entryArgs) :
    (Shallow.interp st ∗ s.interp ∗ F) ⊢
      wpBlockTerm arm64V4Arch lm envCtx cfg fn ab post tailPost onExit blkId entryArgs := by
  have hCarve : (Shallow.interp st ∗ s.interp) ⊢
      (Shallow.interp (st.alloc ⟨.mut, ⟨s.base + BitVec.ofNat 64 off, n⟩⟩
          (s.carve off n h).2.1.toBytes).1 ∗
        ((s.carve off n h).1.interp ∗ (s.carve off n h).2.2.interp)) :=
    Shallow.interp_malloc_carve st s off n h
  dsimp only at hBody
  exact Entails.trans (by sep_perm)
    (Entails.trans (sepConj_mono_left F hCarve) (Entails.trans (by sep_perm) hBody))

/-- Entry lift for allocator-carving functions under cyclic `wpFnTerm`. -/
theorem arm64WpFnTerm_of_flatFallback_carve {lm : LeakModel} {envCtx : Arm64EnvCtx}
    {cfg : Arm64CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {entryArgs : List Val} {st : Shallow.MemState} {s : Shallow.FlatSlab}
    {off n : Nat} (h : off + n ≤ s.len) {F : SepProp}
    (hBody :
      let c := s.carve off n h
      let o : Shallow.Origin := ⟨.mut, ⟨s.base + BitVec.ofNat 64 off, n⟩⟩
      (Shallow.interp (st.alloc o c.2.1.toBytes).1 ∗ (c.1.interp ∗ c.2.2.interp) ∗ F) ⊢
        wpFnTerm arm64V4Arch lm envCtx cfg fn ab post tailPost onExit entryArgs) :
    (Shallow.interp st ∗ s.interp ∗ F) ⊢
      wpFnTerm arm64V4Arch lm envCtx cfg fn ab post tailPost onExit entryArgs :=
  arm64WpBlockTerm_of_flatFallback_carve h hBody

/-- Scoped entry/exit lift for raw-pointer blocks under cyclic `wpBlockTerm`: opens mutable
    origin `oid` into a `FlatSlab` while framing `st.free oid`, runs `wpBlockTerm`, and re-folds
    any returned `FlatSlab` `s'` (with `s'.base = o.ext.base`) back into
    `st.writeOrigin oid s'.toBytes`. -/
theorem arm64WpBlockTerm_of_flatFallback_scoped {lm : LeakModel} {envCtx : Arm64EnvCtx}
    {cfg : Arm64CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {blkId : BlockId} {entryArgs : List Val} {st : Shallow.MemState}
    {oid : Shallow.OriginId} {o : Shallow.Origin}
    {F : SepProp} {postRets tailRets : List Val → Shallow.FlatSlab → SepProp}
    (ho : st.origins[oid]? = some (some o)) (hmut : o.kind = .mut)
    (hnw : o.ext.base.toNat + (st.bytes oid).length ≤ 2 ^ 64)
    (hBody :
      ((Shallow.FlatSlab.ofBytes o.ext.base (st.bytes oid) hnw).interp ∗
        Shallow.interp (st.free oid) ∗ F) ⊢
        wpBlockTerm arm64V4Arch lm envCtx cfg fn ab
          (fun rets => ∃ₛ s' : Shallow.FlatSlab, ⌜s'.base = o.ext.base⌝ ∗
            s'.interp ∗ Shallow.interp (st.free oid) ∗ postRets rets s')
          (fun rets => ∃ₛ s' : Shallow.FlatSlab, ⌜s'.base = o.ext.base⌝ ∗
            s'.interp ∗ Shallow.interp (st.free oid) ∗ tailRets rets s')
          onExit blkId entryArgs) :
    (Shallow.interp st ∗ F) ⊢
      wpBlockTerm arm64V4Arch lm envCtx cfg fn ab
        (fun rets => ∃ₛ s' : Shallow.FlatSlab, ⌜s'.base = o.ext.base⌝ ∗
          Shallow.interp (st.writeOrigin oid s'.toBytes) ∗ postRets rets s')
        (fun rets => ∃ₛ s' : Shallow.FlatSlab, ⌜s'.base = o.ext.base⌝ ∗
          Shallow.interp (st.writeOrigin oid s'.toBytes) ∗ tailRets rets s')
        onExit blkId entryArgs := by
  have hOpen : Shallow.interp st =
      ((Shallow.FlatSlab.ofBytes o.ext.base (st.bytes oid) hnw).interp ∗
        Shallow.interp (st.free oid)) := by
    rw [Shallow.interp_free_eq ho, hmut]
    exact congrArg (fun p => p ∗ Shallow.interp (st.free oid))
      (Shallow.interp_mmap_slab_eq o.ext.base (st.bytes oid) hnw)
  have hFold : ∀ (R : List Val → Shallow.FlatSlab → SepProp) (rets : List Val),
      (∃ₛ s' : Shallow.FlatSlab, ⌜s'.base = o.ext.base⌝ ∗
        s'.interp ∗ Shallow.interp (st.free oid) ∗ R rets s') ⊢
      (∃ₛ s' : Shallow.FlatSlab, ⌜s'.base = o.ext.base⌝ ∗
        Shallow.interp (st.writeOrigin oid s'.toBytes) ∗ R rets s') := fun R rets =>
    sepExists_elim fun s' => pure_sepConj_elim_left fun hbase => by
      have hEq : (Shallow.interp (st.free oid) ∗ s'.interp) =
          Shallow.interp (st.writeOrigin oid s'.toBytes) :=
        Shallow.interp_flat_to_origin_eq ho hmut s' hbase
      refine Entails.trans ?_ (sepExists_intro _ s')
      exact pure_sepConj_intro_left hbase
        (Entails.trans (by sep_perm) (sepConj_mono_left (R rets s') (Entails.of_eq hEq)))
  refine Entails.trans ?_ (wpBlockTerm_mono arm64V4Arch lm envCtx cfg fn ab
    (hFold postRets) (hFold tailRets) (fun _ _ h => h) blkId entryArgs)
  rw [hOpen]; exact Entails.trans (by sep_perm) hBody

/-- Scoped entry/exit lift for raw-pointer functions under cyclic `wpFnTerm`. -/
theorem arm64WpFnTerm_of_flatFallback_scoped {lm : LeakModel} {envCtx : Arm64EnvCtx}
    {cfg : Arm64CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {entryArgs : List Val} {st : Shallow.MemState} {oid : Shallow.OriginId} {o : Shallow.Origin}
    {F : SepProp} {postRets tailRets : List Val → Shallow.FlatSlab → SepProp}
    (ho : st.origins[oid]? = some (some o)) (hmut : o.kind = .mut)
    (hnw : o.ext.base.toNat + (st.bytes oid).length ≤ 2 ^ 64)
    (hBody :
      ((Shallow.FlatSlab.ofBytes o.ext.base (st.bytes oid) hnw).interp ∗
        Shallow.interp (st.free oid) ∗ F) ⊢
        wpFnTerm arm64V4Arch lm envCtx cfg fn ab
          (fun rets => ∃ₛ s' : Shallow.FlatSlab, ⌜s'.base = o.ext.base⌝ ∗
            s'.interp ∗ Shallow.interp (st.free oid) ∗ postRets rets s')
          (fun rets => ∃ₛ s' : Shallow.FlatSlab, ⌜s'.base = o.ext.base⌝ ∗
            s'.interp ∗ Shallow.interp (st.free oid) ∗ tailRets rets s')
          onExit entryArgs) :
    (Shallow.interp st ∗ F) ⊢
      wpFnTerm arm64V4Arch lm envCtx cfg fn ab
        (fun rets => ∃ₛ s' : Shallow.FlatSlab, ⌜s'.base = o.ext.base⌝ ∗
          Shallow.interp (st.writeOrigin oid s'.toBytes) ∗ postRets rets s')
        (fun rets => ∃ₛ s' : Shallow.FlatSlab, ⌜s'.base = o.ext.base⌝ ∗
          Shallow.interp (st.writeOrigin oid s'.toBytes) ∗ tailRets rets s')
        onExit entryArgs :=
  arm64WpBlockTerm_of_flatFallback_scoped ho hmut hnw hBody

/-- Entry lift for deallocating a mutable origin back into surrounding prefix/suffix `FlatSlab`s
    before continuing with cyclic `wpBlockTerm`. -/
theorem arm64WpBlockTerm_of_flatFallback_absorb {lm : LeakModel} {envCtx : Arm64EnvCtx}
    {cfg : Arm64CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {blkId : BlockId} {entryArgs : List Val} {st : Shallow.MemState}
    {oid : Shallow.OriginId} {o : Shallow.Origin}
    (ho : st.origins[oid]? = some (some o)) (hmut : o.kind = .mut) (hws : st.WellSized)
    (pre suf : Shallow.FlatSlab) (hbase : o.ext.base = pre.base + BitVec.ofNat 64 pre.len)
    (hsuf : pre.base + BitVec.ofNat 64 (pre.len + o.ext.len) = suf.base)
    (hnw : pre.base.toNat + (pre.len + o.ext.len + suf.len) ≤ 2 ^ 64) {F : SepProp}
    (hBody :
      let hlen : (st.bytes oid).length = o.ext.len := hws oid o ho
      let merged := pre.absorb (st.bytes oid) suf (by rw [hlen]; exact hsuf) (by omega)
      (Shallow.interp (st.free oid) ∗ merged.interp ∗ F) ⊢
        wpBlockTerm arm64V4Arch lm envCtx cfg fn ab post tailPost onExit blkId entryArgs) :
    (Shallow.interp st ∗ (pre.interp ∗ suf.interp) ∗ F) ⊢
      wpBlockTerm arm64V4Arch lm envCtx cfg fn ab post tailPost onExit blkId entryArgs := by
  have hAbs : (Shallow.interp st ∗ (pre.interp ∗ suf.interp)) ⊢
      (Shallow.interp (st.free oid) ∗
        (pre.absorb (st.bytes oid) suf (by rw [hws oid o ho]; exact hsuf)
          (by rw [hws oid o ho]; omega)).interp) :=
    Shallow.interp_free_absorb ho hmut hws pre suf hbase hsuf hnw
  dsimp only at hBody
  exact Entails.trans (by sep_perm)
    (Entails.trans (sepConj_mono_left F hAbs) (Entails.trans (by sep_perm) hBody))

/-- Entry lift for deallocating a mutable origin back into surrounding prefix/suffix `FlatSlab`s
    before continuing with cyclic `wpFnTerm`. -/
theorem arm64WpFnTerm_of_flatFallback_absorb {lm : LeakModel} {envCtx : Arm64EnvCtx}
    {cfg : Arm64CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {entryArgs : List Val} {st : Shallow.MemState} {oid : Shallow.OriginId} {o : Shallow.Origin}
    (ho : st.origins[oid]? = some (some o)) (hmut : o.kind = .mut) (hws : st.WellSized)
    (pre suf : Shallow.FlatSlab) (hbase : o.ext.base = pre.base + BitVec.ofNat 64 pre.len)
    (hsuf : pre.base + BitVec.ofNat 64 (pre.len + o.ext.len) = suf.base)
    (hnw : pre.base.toNat + (pre.len + o.ext.len + suf.len) ≤ 2 ^ 64) {F : SepProp}
    (hBody :
      let hlen : (st.bytes oid).length = o.ext.len := hws oid o ho
      let merged := pre.absorb (st.bytes oid) suf (by rw [hlen]; exact hsuf) (by omega)
      (Shallow.interp (st.free oid) ∗ merged.interp ∗ F) ⊢
        wpFnTerm arm64V4Arch lm envCtx cfg fn ab post tailPost onExit entryArgs) :
    (Shallow.interp st ∗ (pre.interp ∗ suf.interp) ∗ F) ⊢
      wpFnTerm arm64V4Arch lm envCtx cfg fn ab post tailPost onExit entryArgs :=
  arm64WpBlockTerm_of_flatFallback_absorb ho hmut hws pre suf hbase hsuf hnw hBody

/-- Extract `addr.toNat + bs.length ≤ 2 ^ 64` from `ptsTo addr dq bs` without consuming it. -/
theorem shallow_ptsTo_noWrap (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    ptsTo addr dq bs ⊢ ⌜addr.toNat + bs.length ≤ 2 ^ 64⌝ ∗ ptsTo addr dq bs := by
  cases bs with
  | nil =>
      exact pure_sepConj_intro_left (by simp; omega) (Entails.refl _)
  | cons b rest =>
      refine assert_pure_left ?_
      refine Entails.trans (ptsTo_va_bound (by simp)) (pure_elim fun h => pure_intro ?_)
      have hlim : USER_VA_LIMIT ≤ 2 ^ 64 := by decide
      omega

/-- Extract `addr.toNat + len ≤ 2 ^ 64` from `ptsToUninit addr len` without consuming it. -/
theorem shallow_ptsToUninit_noWrap (addr : BitVec 64) (len : Nat) :
    ptsToUninit addr len ⊢ ⌜addr.toNat + len ≤ 2 ^ 64⌝ ∗ ptsToUninit addr len := by
  cases len with
  | zero =>
      exact pure_sepConj_intro_left (by simp; omega) (Entails.refl _)
  | succ n =>
      refine assert_pure_left ?_
      refine Entails.trans (ptsToUninit_va_bound (Nat.succ_pos n)) (pure_elim fun h => pure_intro ?_)
      have hlim : USER_VA_LIMIT ≤ 2 ^ 64 := by decide
      omega

/-- Step `Op.load` directly against `s.interp ∗ F` (`Shallow.FlatSlab`), preserving `s.interp`
    and binding `s.loadVal w off` in the continuation environment. -/
theorem wpOps_cons_load_slab_erased
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {w : MemW} {addrVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {s : Shallow.FlatSlab} {off : Nat} {F : SepProp}
    (hAddr : (envGet env addrVar).as64 = s.base + BitVec.ofNat 64 off)
    (hBnd : off + w.bytes ≤ s.len)
    (hCont : (s.interp ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (s.loadVal w off :: env) k) :
    (s.interp ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load w addrVar :: rest) env k := by
  let a := s.base + BitVec.ofNat 64 off
  let bs := s.readRange off w.bytes
  let W : SepProp := ptsTo a .full bs -∗ s.interp
  have hFocus : s.interp ⊢ (ptsTo a .full bs ∗ W) :=
    Shallow.FlatSlab.focus_read (L := AtomSep.IPM.instIpmLogicAtomSep) s off w.bytes hBnd
  have hLen : bs.length = w.bytes := Shallow.FlatSlab.readRange_length s off w.bytes
  refine Entails.trans (sepConj_mono_left F hFocus) ?_
  rw [sepConj_assoc]
  refine ProofLib.V4.Tactics.wpOps_load_ptsTo_erased (A := arm64V4Arch) hAddr hLen ?_
  change (ptsTo a .full bs ∗ (W ∗ F)) ⊢ _
  refine Entails.trans (Q := (W ∗ ptsTo a .full bs) ∗ F) (by sep_perm) ?_
  refine Entails.trans (sepConj_mono_left F (sepImp_elim (Entails.refl _))) ?_
  exact hCont

/-- Step `Op.store` directly against `s.interp ∗ F` (`Shallow.FlatSlab`), updating the slab to
    `(s.storeVal w off (envGet env valVar)).interp`. -/
theorem wpOps_cons_store_slab_erased
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {w : MemW} {addrVar valVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {s : Shallow.FlatSlab} {off : Nat} {F : SepProp}
    (hAddr : (envGet env addrVar).as64 = s.base + BitVec.ofNat 64 off)
    (hBnd : off + w.bytes ≤ s.len)
    (hCont : ((s.storeVal w off (envGet env valVar)).interp ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (s.interp ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k := by
  let a := s.base + BitVec.ofNat 64 off
  let oldBs := s.readRange off w.bytes
  let newBs := Val.encodeLE w (envGet env valVar)
  let W : SepProp :=
    ∀ₛ bs' : Shallow.Bytes, ⌜bs'.length = w.bytes⌝ -∗
      ptsTo a .full bs' -∗ (s.writeRange off bs').interp
  have hFocus : s.interp ⊢ (ptsTo a .full oldBs ∗ W) :=
    Shallow.FlatSlab.focus_range (L := AtomSep.IPM.instIpmLogicAtomSep) s off w.bytes hBnd
  have hOldLen : oldBs.length = w.bytes := Shallow.FlatSlab.readRange_length s off w.bytes
  have hNewLen : newBs.length = w.bytes := Val.encodeLE_length w (envGet env valVar)
  refine Entails.trans (sepConj_mono_left F hFocus) ?_
  rw [sepConj_assoc]
  refine ProofLib.V4.Tactics.wpOps_store_full_erased (A := arm64V4Arch) hAddr hOldLen ?_
  change (ptsTo a .full newBs ∗ (W ∗ F)) ⊢ _
  have hW1 : W ⊢ (ptsTo a .full newBs -∗ (s.writeRange off newBs).interp) :=
    Entails.trans (sepForall_elim _ newBs)
      (Entails.trans (Entails.of_eq (sepConj_emp _).symm)
        (Entails.trans (sepConj_mono_right _ (pure_intro hNewLen))
          (sepImp_elim (Entails.refl _))))
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left F hW1)) ?_
  refine Entails.trans
    (Q := ((ptsTo a .full newBs -∗ (s.writeRange off newBs).interp) ∗ ptsTo a .full newBs) ∗ F)
    (by sep_perm) ?_
  refine Entails.trans (sepConj_mono_left F (sepImp_elim (Entails.refl _))) ?_
  exact hCont

/-- Concrete-`AtomSep` specialization of `Shallow.interp_origin_to_flat`: temporarily drop a live
    `.mut` origin `oid` in `Shallow.interp st` down to a `FlatSlab` plus restoration wand. -/
theorem shallow_interp_origin_to_flat {st : Shallow.MemState} {oid : Shallow.OriginId}
    {o : Shallow.Origin} (ho : st.origins[oid]? = some (some o)) (hmut : o.kind = .mut)
    (hnw : o.ext.base.toNat + (st.bytes oid).length ≤ 2 ^ 64) :
    Shallow.interp (L := AtomSep.IPM.instIpmLogicAtomSep) st ⊢
      ((Shallow.FlatSlab.ofBytes o.ext.base (st.bytes oid) hnw).interp
          (L := AtomSep.IPM.instIpmLogicAtomSep) ∗
        (∀ₛ s' : Shallow.FlatSlab, ⌜s'.base = o.ext.base⌝ -∗ ⌜s'.len = o.ext.len⌝ -∗
          s'.interp (L := AtomSep.IPM.instIpmLogicAtomSep) -∗
          Shallow.interp (L := AtomSep.IPM.instIpmLogicAtomSep) (st.writeOrigin oid s'.toBytes))) :=
  Shallow.interp_origin_to_flat (L := AtomSep.IPM.instIpmLogicAtomSep) ho hmut hnw

/-- Concrete-`AtomSep` specialization of `Shallow.interp_flat_to_origin`: restore an updated
    `FlatSlab` back into `Shallow.interp (st.writeOrigin oid s'.toBytes)`. -/
theorem shallow_interp_flat_to_origin {st : Shallow.MemState} {oid : Shallow.OriginId}
    {o : Shallow.Origin} (ho : st.origins[oid]? = some (some o)) (hmut : o.kind = .mut)
    (s' : Shallow.FlatSlab) (hbase : s'.base = o.ext.base) :
    (Shallow.interp (L := AtomSep.IPM.instIpmLogicAtomSep) (st.free oid) ∗
      s'.interp (L := AtomSep.IPM.instIpmLogicAtomSep)) ⊢
      Shallow.interp (L := AtomSep.IPM.instIpmLogicAtomSep) (st.writeOrigin oid s'.toBytes) :=
  Shallow.interp_flat_to_origin (L := AtomSep.IPM.instIpmLogicAtomSep) ho hmut s' hbase

/-! ## 5. Shallow GPR Spec Builders & Concrete-`AtomSep` Normalization Lemmas -/

/-- Build a GPR-only `V4CallSpec SepProp` over `Shallow.WorldState U` with automatic `SepNoTpidr`
    instances. -/
@[expose] def mkV4GprShallowSpec {U : Type} (ccId : CallConvId) (nArgs nRets : Nat)
    (stSpec : Shallow.ShallowState U SepProp) (w0 : Shallow.WorldState U)
    (preP : List (BitVec 64) → Prop)
    (postP : List (BitVec 64) → List (BitVec 64) → Shallow.WorldState U → Prop) :
    V4CallSpec SepProp :=
  mkV4GprSpec ccId nArgs nRets
    (fun xs => ⌜preP xs⌝ ∗ Shallow.interpWorld stSpec w0)
    (fun xs rs => ∃ₛ w' : Shallow.WorldState U, ⌜postP xs rs w'⌝ ∗ Shallow.interpWorld stSpec w')

instance sepNoTpidr_mkV4GprShallowSpec_pre {U : Type} (ccId : CallConvId) (nArgs nRets : Nat)
    (stSpec : Shallow.ShallowState U SepProp) [∀ u, SepNoTpidr (stSpec.interpState u)]
    (w0 : Shallow.WorldState U) (preP : List (BitVec 64) → Prop)
    (postP : List (BitVec 64) → List (BitVec 64) → Shallow.WorldState U → Prop) (args : List Val) :
    SepNoTpidr ((mkV4GprShallowSpec ccId nArgs nRets stSpec w0 preP postP).pre args) := by
  dsimp only [mkV4GprShallowSpec]; infer_instance

instance sepNoTpidr_mkV4GprShallowSpec_post {U : Type} (ccId : CallConvId) (nArgs nRets : Nat)
    (stSpec : Shallow.ShallowState U SepProp) [∀ u, SepNoTpidr (stSpec.interpState u)]
    (w0 : Shallow.WorldState U) (preP : List (BitVec 64) → Prop)
    (postP : List (BitVec 64) → List (BitVec 64) → Shallow.WorldState U → Prop)
    (args rets : List Val) :
    SepNoTpidr ((mkV4GprShallowSpec ccId nArgs nRets stSpec w0 preP postP).post args rets) := by
  dsimp only [mkV4GprShallowSpec]; infer_instance

/-- Build a GPR-only `V4CallSpec SepProp` over `Shallow.MemState` with automatic `SepNoTpidr`
    instances. -/
@[expose] def mkV4GprMemSpec (ccId : CallConvId) (nArgs nRets : Nat)
    (st0 : Shallow.MemState) (preP : List (BitVec 64) → Prop)
    (postP : List (BitVec 64) → List (BitVec 64) → Shallow.MemState → Prop) :
    V4CallSpec SepProp :=
  mkV4GprSpec ccId nArgs nRets
    (fun xs => ⌜preP xs⌝ ∗ Shallow.interp st0)
    (fun xs rs => ∃ₛ st' : Shallow.MemState, ⌜postP xs rs st'⌝ ∗ Shallow.interp st')

instance sepNoTpidr_mkV4GprMemSpec_pre (ccId : CallConvId) (nArgs nRets : Nat)
    (st0 : Shallow.MemState) (preP : List (BitVec 64) → Prop)
    (postP : List (BitVec 64) → List (BitVec 64) → Shallow.MemState → Prop) (args : List Val) :
    SepNoTpidr ((mkV4GprMemSpec ccId nArgs nRets st0 preP postP).pre args) := by
  dsimp only [mkV4GprMemSpec]; infer_instance

instance sepNoTpidr_mkV4GprMemSpec_post (ccId : CallConvId) (nArgs nRets : Nat)
    (st0 : Shallow.MemState) (preP : List (BitVec 64) → Prop)
    (postP : List (BitVec 64) → List (BitVec 64) → Shallow.MemState → Prop)
    (args rets : List Val) :
    SepNoTpidr ((mkV4GprMemSpec ccId nArgs nRets st0 preP postP).post args rets) := by
  dsimp only [mkV4GprMemSpec]; infer_instance

@[simp] theorem shallow_interpFrom_nil (bytes : Shallow.Contents) (i : Nat) :
    Shallow.interpFrom (L := AtomSep.IPM.instIpmLogicAtomSep) bytes i [] = emp := rfl

@[simp] theorem shallow_interpFrom_cons_none (bytes : Shallow.Contents) (i : Nat)
    (rest : Shallow.Origins) :
    Shallow.interpFrom (L := AtomSep.IPM.instIpmLogicAtomSep) bytes i (none :: rest) =
      Shallow.interpFrom (L := AtomSep.IPM.instIpmLogicAtomSep) bytes (i + 1) rest := rfl

@[simp] theorem shallow_interpFrom_cons_some (bytes : Shallow.Contents) (i : Nat)
    (o : Shallow.Origin) (rest : Shallow.Origins) :
    Shallow.interpFrom (L := AtomSep.IPM.instIpmLogicAtomSep) bytes i (some o :: rest) =
      (ptsTo o.ext.base o.kind.dq (bytes i) ∗
        Shallow.interpFrom (L := AtomSep.IPM.instIpmLogicAtomSep) bytes (i + 1) rest) := rfl

@[simp] theorem shallow_interp_nil (bytes : Shallow.Contents) :
    Shallow.interp (L := AtomSep.IPM.instIpmLogicAtomSep) ⟨[], bytes⟩ = emp := rfl

@[simp] theorem shallow_interp_cons_some (o : Shallow.Origin) (rest : Shallow.Origins)
    (bytes : Shallow.Contents) :
    Shallow.interp (L := AtomSep.IPM.instIpmLogicAtomSep) ⟨some o :: rest, bytes⟩ =
      (ptsTo o.ext.base o.kind.dq (bytes 0) ∗
        Shallow.interpFrom (L := AtomSep.IPM.instIpmLogicAtomSep) bytes 1 rest) := rfl

@[simp] theorem shallow_interpWorld_unit (w : Shallow.WorldState Unit) :
    Shallow.interpWorld (L := AtomSep.IPM.instIpmLogicAtomSep)
      (Shallow.ShallowState.unit (L := AtomSep.IPM.instIpmLogicAtomSep)) w =
      Shallow.interp (L := AtomSep.IPM.instIpmLogicAtomSep) w.mem :=
  Shallow.interpWorld_unit_eq w

@[simp] theorem shallow_flatSlab_interp_eq (s : Shallow.FlatSlab) :
    s.interp (L := AtomSep.IPM.instIpmLogicAtomSep) = ptsTo s.base .full s.toBytes := rfl

private theorem shallow_interpFrom_congr {b₁ b₂ : Shallow.Contents} :
    ∀ (i : Nat) (os : Shallow.Origins),
      (∀ k o, os[k]? = some (some o) → b₁ (i + k) = b₂ (i + k)) →
      Shallow.interpFrom (L := AtomSep.IPM.instIpmLogicAtomSep) b₁ i os =
        Shallow.interpFrom (L := AtomSep.IPM.instIpmLogicAtomSep) b₂ i os
  | _, [], _ => rfl
  | i, none :: rest, h =>
      shallow_interpFrom_congr (i + 1) rest fun k o hk => by
        simpa [Nat.add_assoc, Nat.add_comm 1 k] using h (k + 1) o hk
  | i, some o :: rest, h => by
      have h0 : b₁ i = b₂ i := by simpa using h 0 o rfl
      simp only [shallow_interpFrom_cons_some, h0]
      exact congrArg (ptsTo o.ext.base o.kind.dq (b₂ i) ∗ ·)
        (shallow_interpFrom_congr (i + 1) rest fun k o' hk => by
          simpa [Nat.add_assoc, Nat.add_comm 1 k] using h (k + 1) o' hk)

private theorem shallow_interpFrom_append_none (bytes : Shallow.Contents) :
    ∀ (i : Nat) (os : Shallow.Origins),
      Shallow.interpFrom (L := AtomSep.IPM.instIpmLogicAtomSep) bytes i (os ++ [none]) =
        Shallow.interpFrom (L := AtomSep.IPM.instIpmLogicAtomSep) bytes i os
  | _, [] => rfl
  | i, none :: rest => shallow_interpFrom_append_none bytes (i + 1) rest
  | i, some o :: rest => by
      simp only [List.cons_append, shallow_interpFrom_cons_some,
        shallow_interpFrom_append_none bytes (i + 1) rest]

/-- Freeing origin `oid` after overwriting `oid` gives the same `Shallow.interp` as freeing `oid`
    directly. -/
theorem shallow_interp_free_writeOrigin (st : Shallow.MemState) (oid : Shallow.OriginId)
    (newBs : Shallow.Bytes) :
    Shallow.interp (L := AtomSep.IPM.instIpmLogicAtomSep) ((st.writeOrigin oid newBs).free oid) =
      Shallow.interp (L := AtomSep.IPM.instIpmLogicAtomSep) (st.free oid) := by
  refine shallow_interpFrom_congr 0 (st.origins.set oid none) fun k o hk => ?_
  have hne : k ≠ oid := by
    intro heq; subst heq
    by_cases hlt : k < st.origins.length
    · rw [List.getElem?_set_self hlt] at hk; cases hk
    · rw [List.getElem?_eq_none (by rw [List.length_set]; exact Nat.le_of_not_lt hlt)] at hk
      cases hk
  simp [Shallow.MemState.free, Shallow.MemState.writeOrigin, hne]

/-- Freeing a freshly allocated origin at `st.origins.length` restores `Shallow.interp st`
    definitionally up to trailing tombstone elimination. -/
theorem shallow_interp_free_alloc (st : Shallow.MemState) (o : Shallow.Origin)
    (bs : Shallow.Bytes) :
    Shallow.interp (L := AtomSep.IPM.instIpmLogicAtomSep)
        ((st.alloc o bs).1.free st.origins.length) =
      Shallow.interp (L := AtomSep.IPM.instIpmLogicAtomSep) st := by
  have hSet : (st.origins ++ [some o]).set st.origins.length none = st.origins ++ [none] := by
    simp
  change Shallow.interpFrom (L := AtomSep.IPM.instIpmLogicAtomSep)
      (fun i => if i == st.origins.length then bs else st.bytes i) 0
      ((st.origins ++ [some o]).set st.origins.length none) = _
  rw [hSet, shallow_interpFrom_append_none]
  refine shallow_interpFrom_congr 0 st.origins fun k o' hk => ?_
  have hlt : k < st.origins.length := by
    by_cases h : k < st.origins.length
    · exact h
    · rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hk; cases hk
  simp [Nat.ne_of_lt hlt]

end Bridges

/-! ## 6. Pre-Built Linux `FdTable` / `SyscallTransition` Soundness (`ProofLib.Arm64.V4.LinuxSyscalls`) -/

namespace LinuxSyscalls

/-- Unread suffix of a `Shallow.FdStream` starting at `s.pos`. -/
@[expose] def fdStreamRemaining (s : Shallow.FdStream) : Shallow.Bytes :=
  s.buf.drop s.pos

/-- Canonical open, readable `FdStream` representing `stdin` (`fd 0`) with remaining bytes `rem`. -/
@[expose] def stdinFdStream (rem : Shallow.Bytes) : Shallow.FdStream :=
  { pos := 0, buf := rem, closed := false, readable := true, writable := false }

/-- Canonical open, writable `FdStream` representing `stdout` (`fd 1`) with written prefix `outBytes`. -/
@[expose] def stdoutFdStream (outBytes : Shallow.Bytes) : Shallow.FdStream :=
  { pos := outBytes.length, buf := outBytes, closed := false, readable := false, writable := true }

/-- Build a `Shallow.FdTable` containing only `stdin` (`0#32`) with remaining bytes `rem`. -/
@[expose] def mkStdinFdTable (rem : Shallow.Bytes) : Shallow.FdTable :=
  fun fd => if fd == 0#32 then some (stdinFdStream rem) else none

/-- Build a `Shallow.FdTable` containing only `stdout` (`1#32`) with written bytes `outBytes`. -/
@[expose] def mkStdoutFdTable (outBytes : Shallow.Bytes) : Shallow.FdTable :=
  fun fd => if fd == 1#32 then some (stdoutFdStream outBytes) else none

/-- Build a `Shallow.FdTable` containing both `stdin` (`0#32`) and `stdout` (`1#32`). -/
@[expose] def mkStdioFdTable (rem outBytes : Shallow.Bytes) : Shallow.FdTable :=
  fun fd =>
    if fd == 0#32 then some (stdinFdStream rem)
    else if fd == 1#32 then some (stdoutFdStream outBytes)
    else none

@[simp] theorem fdStreamRemaining_stdinFdStream (rem : Shallow.Bytes) :
    fdStreamRemaining (stdinFdStream rem) = rem := rfl

@[simp] theorem mkStdinFdTable_zero (rem : Shallow.Bytes) :
    mkStdinFdTable rem 0#32 = some (stdinFdStream rem) := rfl

@[simp] theorem mkStdoutFdTable_one (outBytes : Shallow.Bytes) :
    mkStdoutFdTable outBytes 1#32 = some (stdoutFdStream outBytes) := rfl

@[simp] theorem mkStdioFdTable_zero (rem outBytes : Shallow.Bytes) :
    mkStdioFdTable rem outBytes 0#32 = some (stdinFdStream rem) := rfl

@[simp] theorem mkStdioFdTable_one (rem outBytes : Shallow.Bytes) :
    mkStdioFdTable rem outBytes 1#32 = some (stdoutFdStream outBytes) := rfl

/-- Pure-stream `stdin` (`fd 0`) `ShallowState` without `effErased` (synthesizes `SepNoTpidr`). -/
@[expose] def stdinStreamState : Shallow.ShallowState Shallow.FdTable SepProp where
  interpState := fun tbl =>
    match tbl 0#32 with
    | some s => stdinStream (fdStreamRemaining s)
    | none => ⌜False⌝

/-- Pure-stream `stdout` (`fd 1`) `ShallowState` without `effErased` (synthesizes `SepNoTpidr`). -/
@[expose] def stdoutStreamState : Shallow.ShallowState Shallow.FdTable SepProp where
  interpState := fun tbl =>
    match tbl 1#32 with
    | some s => stdoutStream s.buf
    | none => ⌜False⌝

/-- Pure-stream `stdin` + `stdout` `ShallowState` without `effErased` (synthesizes `SepNoTpidr`). -/
@[expose] def stdioStreamState : Shallow.ShallowState Shallow.FdTable SepProp where
  interpState := fun tbl =>
    match tbl 0#32, tbl 1#32 with
    | some sIn, some sOut => stdinStream (fdStreamRemaining sIn) ∗ stdoutStream sOut.buf
    | _, _ => ⌜False⌝

instance sepNoTpidr_stdinStreamState (tbl : Shallow.FdTable) :
    SepNoTpidr (stdinStreamState.interpState tbl) := by
  dsimp only [stdinStreamState]; cases tbl 0#32 <;> infer_instance

instance sepNoTpidr_stdoutStreamState (tbl : Shallow.FdTable) :
    SepNoTpidr (stdoutStreamState.interpState tbl) := by
  dsimp only [stdoutStreamState]; cases tbl 1#32 <;> infer_instance

instance sepNoTpidr_stdioStreamState (tbl : Shallow.FdTable) :
    SepNoTpidr (stdioStreamState.interpState tbl) := by
  dsimp only [stdioStreamState]
  cases tbl 0#32 <;> cases tbl 1#32 <;> infer_instance

/-- Linux `stdin` (`fd 0`) `ShallowState` bundling persistent `effErased` with `stdinStream` so
    `sysReadStdinTransition` discharges `wpSyscall` directly. -/
@[expose] def stdinFdState : Shallow.ShallowState Shallow.FdTable SepProp where
  interpState := fun tbl =>
    match tbl 0#32 with
    | some s => effErased ∗ stdinStream (fdStreamRemaining s)
    | none => ⌜False⌝

/-- Linux `stdout` (`fd 1`) `ShallowState` bundling persistent `effErased` with `stdoutStream` so
    `sysWriteStdoutTransition` discharges `wpSyscall` directly. -/
@[expose] def stdoutFdState : Shallow.ShallowState Shallow.FdTable SepProp where
  interpState := fun tbl =>
    match tbl 1#32 with
    | some s => effErased ∗ stdoutStream s.buf
    | none => ⌜False⌝

/-- Combined Linux `stdin` (`fd 0`) + `stdout` (`fd 1`) `ShallowState` bundling persistent
    `effErased` with both streams. -/
@[expose] def stdioFdState : Shallow.ShallowState Shallow.FdTable SepProp where
  interpState := fun tbl =>
    match tbl 0#32, tbl 1#32 with
    | some sIn, some sOut =>
        effErased ∗ stdinStream (fdStreamRemaining sIn) ∗ stdoutStream sOut.buf
    | _, _ => ⌜False⌝

instance sepNoTpidrOwn_stdinFdState (tbl : Shallow.FdTable) :
    SepNoTpidrOwn (stdinFdState.interpState tbl) := by
  dsimp only [stdinFdState]; cases tbl 0#32 <;> infer_instance

instance sepNoTpidrOwn_stdoutFdState (tbl : Shallow.FdTable) :
    SepNoTpidrOwn (stdoutFdState.interpState tbl) := by
  dsimp only [stdoutFdState]; cases tbl 1#32 <;> infer_instance

instance sepNoTpidrOwn_stdioFdState (tbl : Shallow.FdTable) :
    SepNoTpidrOwn (stdioFdState.interpState tbl) := by
  dsimp only [stdioFdState]
  cases tbl 0#32 <;> cases tbl 1#32 <;> infer_instance

/-- Step `Op.syscall` in `wpOps arm64V4Arch .erased` directly using any sound
    `Shallow.SyscallTransition`, framing `F`. -/
theorem wpOps_syscall_erased_step {U : Type}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {nrVar : VarId} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp}
    {stSpec : Shallow.ShallowState U SepProp} {tr : Shallow.SyscallTransition U RegWidth}
    {ws : Shallow.WorldState U} {F : SepProp}
    (hSound : tr.Sound arm64V4Arch .erased cfg stSpec)
    (hNr : (envGet env nrVar).as64 = tr.nr)
    (hPre : tr.pre (envGetList env argVars) ws)
    (hCont :
      (Shallow.interpWorld stSpec (tr.step (envGetList env argVars) ws).2.1 ∗ F) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
          ((tr.step (envGetList env argVars) ws).1 :: env) k) :
    (Shallow.interpWorld stSpec ws ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.syscall nrVar argVars :: rest) env k := by
  dsimp only [wpOps]
  have hEq := wpOp_syscall_erased_eq arm64V4Arch envCtx cfg ab onExit nrVar argVars env
    (fun env' => wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env' k)
  rw [hEq, hNr]
  exact Shallow.wpSyscall_of_shallowTransition hSound hPre hCont

/-- Step `Op.syscall` in `wpOps arm64V4ArchNoTpidr .erased` directly using any sound
    `Shallow.SyscallTransition`, framing `F` (zero `tpidrOwn` obligations). -/
theorem wpOps_syscall_erased_step_noTpidr {U : Type}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {nrVar : VarId} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp}
    {stSpec : Shallow.ShallowState U SepProp} {tr : Shallow.SyscallTransition U RegWidth}
    {ws : Shallow.WorldState U} {F : SepProp}
    (hSound : tr.Sound arm64V4ArchNoTpidr .erased cfg stSpec)
    (hNr : (envGet env nrVar).as64 = tr.nr)
    (hPre : tr.pre (envGetList env argVars) ws)
    (hCont :
      (Shallow.interpWorld stSpec (tr.step (envGetList env argVars) ws).2.1 ∗ F) ⊢
        wpOps arm64V4ArchNoTpidr .erased envCtx cfg ab onExit rest
          ((tr.step (envGetList env argVars) ws).1 :: env) k) :
    (Shallow.interpWorld stSpec ws ∗ F) ⊢
      wpOps arm64V4ArchNoTpidr .erased envCtx cfg ab onExit (.syscall nrVar argVars :: rest) env k := by
  dsimp only [wpOps]
  have hEq := wpOp_syscall_erased_eq arm64V4ArchNoTpidr envCtx cfg ab onExit nrVar argVars env
    (fun env' => wpOps arm64V4ArchNoTpidr .erased envCtx cfg ab onExit rest env' k)
  rw [hEq, hNr]
  exact Shallow.wpSyscall_of_shallowTransition hSound hPre hCont

private theorem effStep_of_effErased :
    EffStep (fun _ => True) (fun _ => True) id effErased emp := by
  refine EffStep.conseq
    (Pdelta1 := fun _ => True) (Pdit1 := fun _ => True)
    (Rpre1 := effectsIgnored ∗ ctTraceIgnored ∗ syscallTraceIgnored ∗ emp ∗ memCreditsUnbounded)
    (Rpost1 := effectsIgnored ∗ ctTraceIgnored ∗ syscallTraceIgnored ∗ emp ∗ memCreditsUnbounded)
    ?_ (AtomSep.IPM.IpmLogic.affine_elim (L := AtomSep.IPM.instIpmLogicAtomSep) _)
    (fun _ h => h) (fun _ h => h)
    (EffStep.ofChannels .ignored .ignored .ignored .any .unbounded)
  exact Entails.trans effErased_to_channels (by sep_perm)

/-- Shallow `SYS_read` (`63`) transition reading from `stdin` (`fd 0`) into a `Shallow.UninitRegion`:
    allocates the initialized chunk as a fresh `.mut` origin in `w.mem`, advances the `FdTable`
    stream on `fd 0`, and advances the remaining `UninitRegion`. -/
@[expose] def sysReadStdinTransition :
    Shallow.SyscallTransition (Shallow.FdTable × Shallow.UninitRegion) RegWidth where
  nr := 63#64
  pre := fun args w =>
    ∃ (fdVal bufVal countVal : Val) (s : Shallow.FdStream),
      args[0]? = some fdVal ∧
      args[1]? = some bufVal ∧
      args[2]? = some countVal ∧
      fdVal.as64.truncate 32 = 0#32 ∧
      bufVal.as64 = w.user.2.base ∧
      countVal.as64.toNat ≤ w.user.2.len ∧
      countVal.as64.toNat ≤ MAX_RW_COUNT ∧
      (countVal.as64 = 0#64 → bufVal.as64.toNat ≤ USER_VA_LIMIT) ∧
      w.user.1 0#32 = some s ∧
      s.closed = false ∧
      s.readable = true
  step := fun args w =>
    let count := (args[2]?.map Val.as64).getD 0#64
    let (tbl', chunk) := w.user.1.readFd 0#32 count.toNat
    let mem' := (w.mem.alloc ⟨.mut, ⟨w.user.2.base, chunk.length⟩⟩ chunk).1
    let u' := w.user.2.advance chunk.length
    (.int .w64 (BitVec.ofNat 64 chunk.length), ⟨mem', (tbl', u')⟩, [])

private theorem sysReadStdin_reachesEffAt
    {onExit' : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {args : List Val} {w : Shallow.WorldState (Shallow.FdTable × Shallow.UninitRegion)}
    {k : Val → SepProp} {pc : BitVec 64} {rb : MachineRegs}
    (hAlign : pc.toNat % 4 = 0)
    (hMatch : arm64SyscallRegsMatch 63#64 args rb)
    (hPre : sysReadStdinTransition.pre args w) :
    let stSpec := Shallow.ShallowState.prod (L := AtomSep.IPM.instIpmLogicAtomSep)
      stdinFdState (Shallow.uninitRegionState (L := AtomSep.IPM.instIpmLogicAtomSep))
    let stepRes := sysReadStdinTransition.step args w
    AtomSep.Effects.ReachesEffAt onExit' pc
      ((Shallow.interpWorld stSpec w ∗
          (Shallow.interpWorld stSpec stepRes.2.1 -∗ k stepRes.1)) ∗
        (codeAt pc (leBytes32 svc0InstrWord) ∗ regsOwn rb))
      (pc + 4#64)
      (regsOwn { rb with x0 := stepRes.1.as64 } ∗ k stepRes.1) := by
  intro stSpec stepRes
  rcases hPre with ⟨fdVal, bufVal, countVal, s, h0, h1, h2, hFd0, hBuf, hCntLe, hMax, hZero,
    hTbl0, hOpen, hRead⟩
  have hx8 : rb.x8 = SYS_READ := hMatch.1
  have hx0 : rb.x0 = fdVal.as64 := arm64SyscallRegsMatch_x0 hMatch h0
  have hx1 : rb.x1 = bufVal.as64 := arm64SyscallRegsMatch_x1 hMatch h1
  have hx2 : rb.x2 = countVal.as64 := arm64SyscallRegsMatch_x2 hMatch h2
  have hFdRb : rb.x0.truncate 32 = 0#32 := by rw [hx0]; exact hFd0
  have hMaxRb : rb.x2.toNat ≤ MAX_RW_COUNT := by rw [hx2]; exact hMax
  have hZeroRb : rb.x2 = 0#64 → rb.x1.toNat ≤ USER_VA_LIMIT := by
    rw [hx1, hx2]; exact hZero
  let rem := fdStreamRemaining s
  let chunk := rem.take countVal.as64.toNat
  have hCountEq : (args[2]?.map Val.as64).getD 0#64 = countVal.as64 := by simp [h2]
  have hReadFdEq : w.user.1.readFd 0#32 countVal.as64.toNat =
      (w.user.1.setFd 0#32 (some { s with pos := s.pos + chunk.length }), chunk) := by
    have hMin : min countVal.as64.toNat (s.buf.length - s.pos) = chunk.length := by
      simp [chunk, rem, fdStreamRemaining, List.length_take, List.length_drop]
    have hTakeEq : (s.buf.drop s.pos).take (min countVal.as64.toNat (s.buf.length - s.pos)) = chunk := by
      simp [chunk, rem, fdStreamRemaining, List.take_eq_take_iff]
    simp [Shallow.FdTable.readFd, Shallow.FdStream.readChunk, hTbl0, hOpen, hRead, hMin]
    rw [← hMin]; exact hTakeEq
  have hStepRet : stepRes.1 = .int .w64 (BitVec.ofNat 64 chunk.length) := by
    simp [stepRes, sysReadStdinTransition, hCountEq, hReadFdEq]
  have hStepRetAs64 : stepRes.1.as64 = BitVec.ofNat 64 chunk.length := by
    rw [hStepRet]
  have hStepState : stepRes.2.1 =
      ⟨(w.mem.alloc ⟨.mut, ⟨w.user.2.base, chunk.length⟩⟩ chunk).1,
        (w.user.1.setFd 0#32 (some { s with pos := s.pos + chunk.length }),
         w.user.2.advance chunk.length)⟩ := by
    simp [stepRes, sysReadStdinTransition, hCountEq, hReadFdEq]
  have hRemDrop : fdStreamRemaining { s with pos := s.pos + chunk.length } =
      rem.drop countVal.as64.toNat := by
    simp only [fdStreamRemaining, rem, List.drop_drop]
    by_cases hLe : countVal.as64.toNat ≤ s.buf.length - s.pos
    · have hcl : chunk.length = countVal.as64.toNat := by
        simp [chunk, rem, fdStreamRemaining, List.length_take, List.length_drop]; omega
      rw [hcl, Nat.add_comm]
    · have hcl : chunk.length = s.buf.length - s.pos := by
        simp [chunk, rem, fdStreamRemaining, List.length_take, List.length_drop]; omega
      rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]
  have hStep := ReachesEff.step_sys_read_stdin_eff (onExit := onExit') (pc := pc) (rb := rb)
    (rem := rem) hAlign hx8 hFdRb effStep_of_effErased trivial hMaxRb hZeroRb
  let restUninit := ptsToUninit (w.user.2.base + BitVec.ofNat 64 countVal.as64.toNat)
    (w.user.2.len - countVal.as64.toNat)
  let wand := Shallow.interpWorld stSpec stepRes.2.1 -∗ k stepRes.1
  have hFramed := AtomSep.Effects.ReachesEffAt.frame
    (effErased ∗ Shallow.interp w.mem ∗ restUninit ∗ wand) hStep
  have hRbBuf : rb.x1 = w.user.2.base := hx1.trans hBuf
  refine AtomSep.Effects.ReachesEffAt.conseq ?_ hFramed ?_
  · have hSplitU : ptsToUninit w.user.2.base w.user.2.len ⊢
        (ptsToUninit rb.x1 rb.x2.toNat ∗ restUninit) := by
      rw [hRbBuf, hx2]
      exact Shallow.uninitRegion_split (L := AtomSep.IPM.instIpmLogicAtomSep) w.user.2 hCntLe
    have hEffDup : effErased ⊢ (effErased ∗ effErased) := Entails.of_eq (pers_dup effErased)
    have hStateUnfold : Shallow.interpWorld stSpec w =
        (Shallow.interp w.mem ∗ ((effErased ∗ stdinStream rem) ∗ ptsToUninit w.user.2.base w.user.2.len)) := by
      simp [stSpec, Shallow.interpWorld, Shallow.ShallowState.prod, stdinFdState,
        Shallow.uninitRegionState, hTbl0, rem]
    rw [hStateUnfold]
    refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ (sepConj_mono_right _
      (sepConj_mono (sepConj_mono_left _ hEffDup) hSplitU)))) ?_
    sep_perm
  · have hChunkLe : chunk.length ≤ countVal.as64.toNat := by
      simp only [chunk, List.length_take]; omega
    have hMergeAddr : w.user.2.base + BitVec.ofNat 64 countVal.as64.toNat =
        (w.user.2.base + BitVec.ofNat 64 chunk.length) +
          BitVec.ofNat 64 (countVal.as64.toNat - chunk.length) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show chunk.length + (countVal.as64.toNat - chunk.length) =
        countVal.as64.toNat by omega]
    have hMergeLen : (countVal.as64.toNat - chunk.length) + (w.user.2.len - countVal.as64.toNat) =
        w.user.2.len - chunk.length := by omega
    have hMergeU :
        (ptsToUninit (w.user.2.base + BitVec.ofNat 64 chunk.length)
            (countVal.as64.toNat - chunk.length) ∗ restUninit) ⊢
        ptsToUninit (w.user.2.base + BitVec.ofNat 64 chunk.length) (w.user.2.len - chunk.length) := by
      have hm := AtomSep.IPM.ptsToUninit_merge_at (L := AtomSep.IPM.instIpmLogicAtomSep)
        (n := w.user.2.len - countVal.as64.toNat) hMergeAddr
      rw [hMergeLen] at hm; exact hm
    have hAlloc : (Shallow.interp w.mem ∗ ptsTo w.user.2.base .full chunk) ⊢
        Shallow.interp (w.mem.alloc ⟨.mut, ⟨w.user.2.base, chunk.length⟩⟩ chunk).1 :=
      Shallow.interp_alloc (L := AtomSep.IPM.instIpmLogicAtomSep) w.mem
        ⟨.mut, ⟨w.user.2.base, chunk.length⟩⟩ chunk
    have hPostWorld :
        (Shallow.interp (w.mem.alloc ⟨.mut, ⟨w.user.2.base, chunk.length⟩⟩ chunk).1 ∗
          ((effErased ∗ stdinStream (rem.drop countVal.as64.toNat)) ∗
            ptsToUninit (w.user.2.base + BitVec.ofNat 64 chunk.length)
              (w.user.2.len - chunk.length))) =
        Shallow.interpWorld stSpec stepRes.2.1 := by
      rw [hStepState]
      simp [stSpec, Shallow.interpWorld, Shallow.ShallowState.prod, stdinFdState,
        Shallow.uninitRegionState, Shallow.FdTable.setFd, Shallow.UninitRegion.advance, hRemDrop]
    have hRegEq : regsOwn { rb with x0 := BitVec.ofNat 64 (rem.take rb.x2.toNat).length } =
        regsOwn { rb with x0 := stepRes.1.as64 } := by
      rw [hStepRetAs64, hx2]
    have hPtsEq : ptsTo rb.x1 .full (rem.take rb.x2.toNat) =
        ptsTo w.user.2.base .full chunk := by rw [hRbBuf, hx2]
    have hUninitEq : ptsToUninit (rb.x1 + BitVec.ofNat 64 (rem.take rb.x2.toNat).length)
          (rb.x2.toNat - (rem.take rb.x2.toNat).length) =
        ptsToUninit (w.user.2.base + BitVec.ofNat 64 chunk.length)
          (countVal.as64.toNat - chunk.length) := by rw [hRbBuf, hx2]
    have hDropEq : stdinStream (rem.drop rb.x2.toNat) =
        stdinStream (rem.drop countVal.as64.toNat) := by rw [hx2]
    rw [hRegEq, hPtsEq, hUninitEq, hDropEq]
    refine Entails.trans
      (Q := regsOwn { rb with x0 := stepRes.1.as64 } ∗
        (wand ∗ ((Shallow.interp w.mem ∗ ptsTo w.user.2.base .full chunk) ∗
          ((effErased ∗ stdinStream (rem.drop countVal.as64.toNat)) ∗
            (ptsToUninit (w.user.2.base + BitVec.ofNat 64 chunk.length)
              (countVal.as64.toNat - chunk.length) ∗ restUninit)))))
      (by sep_perm) ?_
    refine sepConj_mono_right _ ?_
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono hAlloc (sepConj_mono_right _ hMergeU))) ?_
    rw [hPostWorld]
    exact sepImp_elim (Entails.refl _)

/-- Soundness of `sysReadStdinTransition` under `arm64V4Arch .erased` at any TLS base `tp`. -/
theorem sysReadStdinTransition_sound (tp : BitVec 64) :
    sysReadStdinTransition.Sound arm64V4Arch .erased { tlsBase := tp }
      (Shallow.ShallowState.prod (L := AtomSep.IPM.instIpmLogicAtomSep)
        stdinFdState (Shallow.uninitRegionState (L := AtomSep.IPM.instIpmLogicAtomSep))) := by
  intro onExit args w k hPre
  refine arm64V4Arch_wpSyscall_of_reachesEffAt (sc := .read) rfl rfl ?_
  intro onExit' _ pc rb dq tr hAlign hMatch
  refine ⟨(sysReadStdinTransition.step args w).1.as64, tr, ?_⟩
  have hStep := sysReadStdin_reachesEffAt (onExit' := onExit') (k := k) hAlign hMatch hPre
  have hFramed := AtomSep.Effects.ReachesEffAt.frame (tpidrOwn dq tp) hStep
  have hRetEq : Val.int .w64 (sysReadStdinTransition.step args w).1.as64 =
      (sysReadStdinTransition.step args w).1 := by
    simp [sysReadStdinTransition, Val.as64]
  refine AtomSep.Effects.ReachesEffAt.conseq ?_ hFramed ?_
  · simp only [arm64V4Arch_logic_sepConj, arm64V4Arch_logic_sepImp,
      arm64SyscallSite, arm64SyscallLeakRes]
    sep_perm
  · rw [hRetEq]
    dsimp only [arm64DitInv, arm64SyscallLeakRes]
    sep_perm

/-- Soundness of `sysReadStdinTransition` under `arm64V4ArchNoTpidr .erased` (zero `tpidrOwn`). -/
theorem sysReadStdinTransition_sound_noTpidr :
    sysReadStdinTransition.Sound arm64V4ArchNoTpidr .erased { tlsBase := 0#64 }
      (Shallow.ShallowState.prod (L := AtomSep.IPM.instIpmLogicAtomSep)
        stdinFdState (Shallow.uninitRegionState (L := AtomSep.IPM.instIpmLogicAtomSep))) := by
  intro onExit args w k hPre
  refine arm64V4ArchNoTpidr_wpSyscall_of_reachesEffAt (sc := .read) rfl rfl ?_
  intro onExit' _ pc rb tr hAlign hMatch
  refine ⟨(sysReadStdinTransition.step args w).1.as64, tr, ?_⟩
  have hStep := sysReadStdin_reachesEffAt (onExit' := onExit') (k := k) hAlign hMatch hPre
  have hRetEq : Val.int .w64 (sysReadStdinTransition.step args w).1.as64 =
      (sysReadStdinTransition.step args w).1 := by
    simp [sysReadStdinTransition, Val.as64]
  refine AtomSep.Effects.ReachesEffAt.conseq ?_ hStep ?_
  · simp only [arm64V4ArchNoTpidr_logic_sepConj, arm64V4ArchNoTpidr_logic_sepImp,
      arm64SyscallSiteNoTpidr, arm64SyscallLeakRes]
    sep_perm
  · rw [hRetEq]
    dsimp only [arm64DitInv, arm64SyscallLeakRes]
    sep_perm

/-- Shallow `SYS_write` (`64`) transition writing a resolved `Shallow.Slice` `s` from `w.mem` to
    `stdout` (`fd 1`), appending the slice bytes to `fd 1` in `w.user : Shallow.FdTable`. -/
@[expose] def sysWriteStdoutTransition (s : Shallow.Slice) :
    Shallow.SyscallTransition Shallow.FdTable RegWidth where
  nr := 64#64
  pre := fun args w =>
    ∃ (fdVal bufVal countVal : Val) (o : Shallow.Origin) (st : Shallow.FdStream),
      args[0]? = some fdVal ∧
      args[1]? = some bufVal ∧
      args[2]? = some countVal ∧
      fdVal.as64.truncate 32 = 1#32 ∧
      w.mem.origins[s.origin]? = some (some o) ∧
      Shallow.Resolves w.mem.origins bufVal.as64 countVal.as64.toNat s ∧
      w.mem.WellSized ∧
      countVal.as64.toNat ≤ MAX_RW_COUNT ∧
      (countVal.as64.toNat = 0 → bufVal.as64.toNat ≤ USER_VA_LIMIT) ∧
      w.user 1#32 = some st ∧
      st.closed = false ∧
      st.writable = true ∧
      st.pos = st.buf.length
  step := fun _args w =>
    let bs := w.mem.readSlice s
    let (tbl', n) := w.user.writeFd 1#32 bs
    (.int .w64 (BitVec.ofNat 64 n), ⟨w.mem, tbl'⟩, [])

private theorem sysWriteStdout_reachesEffAt (s : Shallow.Slice)
    {onExit' : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {args : List Val} {w : Shallow.WorldState Shallow.FdTable}
    {k : Val → SepProp} {pc : BitVec 64} {rb : MachineRegs}
    (hAlign : pc.toNat % 4 = 0)
    (hMatch : arm64SyscallRegsMatch 64#64 args rb)
    (hPre : (sysWriteStdoutTransition s).pre args w) :
    let stepRes := (sysWriteStdoutTransition s).step args w
    AtomSep.Effects.ReachesEffAt onExit' pc
      ((Shallow.interpWorld stdoutFdState w ∗
          (Shallow.interpWorld stdoutFdState stepRes.2.1 -∗ k stepRes.1)) ∗
        (codeAt pc (leBytes32 svc0InstrWord) ∗ regsOwn rb))
      (pc + 4#64)
      (regsOwn { rb with x0 := stepRes.1.as64 } ∗ k stepRes.1) := by
  intro stepRes
  rcases hPre with ⟨fdVal, bufVal, countVal, o, st, h0, h1, h2, hFd1, ho, hRes, hWs,
    hMax, hZero, hTbl1, hOpen, hWr, hEof⟩
  have hx8 : rb.x8 = SYS_WRITE := hMatch.1
  have hx0 : rb.x0 = fdVal.as64 := arm64SyscallRegsMatch_x0 hMatch h0
  have hx1 : rb.x1 = bufVal.as64 := arm64SyscallRegsMatch_x1 hMatch h1
  have hx2 : rb.x2 = countVal.as64 := arm64SyscallRegsMatch_x2 hMatch h2
  have hFdRb : rb.x0.truncate 32 = 1#32 := by rw [hx0]; exact hFd1
  let bs := w.mem.readSlice s
  have hBsLen : bs.length = countVal.as64.toNat := by
    have ⟨hSLen, o', ho', _, hBnd, _⟩ := hRes
    rw [ho] at ho'; injection ho' with hEq; cases hEq
    have hOLen : (w.mem.bytes s.origin).length = o.ext.len := hWs s.origin o ho
    simp only [bs, Shallow.MemState.readSlice, List.length_take, List.length_drop]
    omega
  have hLenRb : rb.x2.toNat = bs.length := by rw [hx2, hBsLen]
  have hMaxBs : bs.length ≤ MAX_RW_COUNT := by rw [hBsLen]; exact hMax
  have hZeroBs : bs = [] → rb.x1.toNat ≤ USER_VA_LIMIT := by
    intro hNil
    rw [hx1]
    exact hZero (by rw [← hBsLen, hNil]; rfl)
  have hWriteEq := Shallow.writeFd_append_eq bs hTbl1 hOpen hWr hEof
  have hStepRet : stepRes.1 = .int .w64 (BitVec.ofNat 64 bs.length) := by
    simp [stepRes, sysWriteStdoutTransition, bs, hWriteEq.2]
  have hStepRetAs64 : stepRes.1.as64 = BitVec.ofNat 64 bs.length := by
    rw [hStepRet]
  have hStep := ReachesEff.step_sys_write_stdout_eff (onExit := onExit') (pc := pc) (rb := rb)
    (dq := o.kind.dq) (bs := bs) (outBytes := st.buf) hAlign hx8 hFdRb hLenRb
    effStep_of_effErased trivial hMaxBs hZeroBs
  let restoreMem : SepProp := ptsTo bufVal.as64 o.kind.dq bs -∗ Shallow.interp w.mem
  let wand := Shallow.interpWorld stdoutFdState stepRes.2.1 -∗ k stepRes.1
  have hFocus : Shallow.interp w.mem ⊢ (ptsTo rb.x1 o.kind.dq bs ∗ restoreMem) := by
    rw [hx1]
    exact Shallow.interp_focus_read (L := AtomSep.IPM.instIpmLogicAtomSep) ho hRes hWs
  have hFramed := AtomSep.Effects.ReachesEffAt.frame (effErased ∗ restoreMem ∗ wand) hStep
  refine AtomSep.Effects.ReachesEffAt.conseq ?_ hFramed ?_
  · have hEffDup : effErased ⊢ (effErased ∗ effErased) := Entails.of_eq (pers_dup effErased)
    have hStateUnfold : Shallow.interpWorld stdoutFdState w =
        (Shallow.interp w.mem ∗ (effErased ∗ stdoutStream st.buf)) := by
      simp [Shallow.interpWorld, stdoutFdState, hTbl1]
    rw [hStateUnfold]
    refine Entails.trans
      (sepConj_mono_left _ (sepConj_mono_left _ (sepConj_mono hFocus (sepConj_mono_left _ hEffDup)))) ?_
    sep_perm
  · have hPtsEq : ptsTo rb.x1 o.kind.dq bs = ptsTo bufVal.as64 o.kind.dq bs := by rw [hx1]
    have hPostWorld :
        (Shallow.interp w.mem ∗ (effErased ∗ stdoutStream (st.buf ++ bs))) =
        Shallow.interpWorld stdoutFdState stepRes.2.1 := by
      simp [stepRes, sysWriteStdoutTransition, bs, Shallow.interpWorld, stdoutFdState, hWriteEq.1]
    rw [hStepRetAs64, hPtsEq]
    refine Entails.trans
      (Q := regsOwn { rb with x0 := BitVec.ofNat 64 bs.length } ∗
        (wand ∗ ((restoreMem ∗ ptsTo bufVal.as64 o.kind.dq bs) ∗
          (effErased ∗ stdoutStream (st.buf ++ bs)))))
      (by sep_perm) ?_
    refine sepConj_mono_right _ ?_
    refine Entails.trans
      (sepConj_mono_right _ (sepConj_mono_left _ (sepImp_elim (Entails.refl _)))) ?_
    rw [hPostWorld]
    exact sepImp_elim (Entails.refl _)

/-- Soundness of `sysWriteStdoutTransition` under `arm64V4Arch .erased` at any TLS base `tp`. -/
theorem sysWriteStdoutTransition_sound (s : Shallow.Slice) (tp : BitVec 64) :
    (sysWriteStdoutTransition s).Sound arm64V4Arch .erased { tlsBase := tp } stdoutFdState := by
  intro onExit args w k hPre
  refine arm64V4Arch_wpSyscall_of_reachesEffAt (sc := .write) rfl rfl ?_
  intro onExit' _ pc rb dq tr hAlign hMatch
  refine ⟨((sysWriteStdoutTransition s).step args w).1.as64, tr, ?_⟩
  have hStep := sysWriteStdout_reachesEffAt s (onExit' := onExit') (k := k) hAlign hMatch hPre
  have hFramed := AtomSep.Effects.ReachesEffAt.frame (tpidrOwn dq tp) hStep
  have hRetEq : Val.int .w64 ((sysWriteStdoutTransition s).step args w).1.as64 =
      ((sysWriteStdoutTransition s).step args w).1 := by
    simp [sysWriteStdoutTransition, Val.as64]
  refine AtomSep.Effects.ReachesEffAt.conseq ?_ hFramed ?_
  · simp only [arm64V4Arch_logic_sepConj, arm64V4Arch_logic_sepImp,
      arm64SyscallSite, arm64SyscallLeakRes]
    sep_perm
  · rw [hRetEq]
    dsimp only [arm64DitInv, arm64SyscallLeakRes]
    sep_perm

/-- Soundness of `sysWriteStdoutTransition` under `arm64V4ArchNoTpidr .erased` (zero `tpidrOwn`). -/
theorem sysWriteStdoutTransition_sound_noTpidr (s : Shallow.Slice) :
    (sysWriteStdoutTransition s).Sound arm64V4ArchNoTpidr .erased { tlsBase := 0#64 }
      stdoutFdState := by
  intro onExit args w k hPre
  refine arm64V4ArchNoTpidr_wpSyscall_of_reachesEffAt (sc := .write) rfl rfl ?_
  intro onExit' _ pc rb tr hAlign hMatch
  refine ⟨((sysWriteStdoutTransition s).step args w).1.as64, tr, ?_⟩
  have hStep := sysWriteStdout_reachesEffAt s (onExit' := onExit') (k := k) hAlign hMatch hPre
  have hRetEq : Val.int .w64 ((sysWriteStdoutTransition s).step args w).1.as64 =
      ((sysWriteStdoutTransition s).step args w).1 := by
    simp [sysWriteStdoutTransition, Val.as64]
  refine AtomSep.Effects.ReachesEffAt.conseq ?_ hStep ?_
  · simp only [arm64V4ArchNoTpidr_logic_sepConj, arm64V4ArchNoTpidr_logic_sepImp,
      arm64SyscallSiteNoTpidr, arm64SyscallLeakRes]
    sep_perm
  · rw [hRetEq]
    dsimp only [arm64DitInv, arm64SyscallLeakRes]
    sep_perm

end LinuxSyscalls

end -- public section

end ProofLib.Arm64.V4
