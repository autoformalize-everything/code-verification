/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Upper
public import ProofLib.Core.V4.Tactics
public import ProofLib.ABI.V2
import ProofLib.Sep.Tactics

/-!
# Local `ProofLib.V4.Shallow` Bridges & Steppers (`VerifiedLibraries.Musl.Proofs.ShallowHelpers`)

Reusable zero-TCB glue bridging `ProofLib.V4.Shallow` (`Origins`, `MemState`, `CallSummary`,
`WorldState`, `ShallowState`, `FdTable`, `SyscallTransition`, `RegionLiftTerm`, `FlatSlab`)
to `Arm64AtomBridge` (`NoTpidr`, `NoTpidrWith`, `Tpidr`) and `.erased` WP stepping (`wp_erased_*`)
for `VerifiedLibraries/Musl/Proofs/`.

Every bridge here is a candidate to upstream into `ProofLib/Arm64/V4/` and
`ProofLib/Core/V4/Tactics/ErasedStep.lean`:
1. `NoTpidr` / `NoTpidrWith` / `Tpidr` `RegionLiftTerm` → `AbiCallOk` entry bridges.
2. Concrete `AtomSep.SepProp` erased-mode load/store/call steppers directly over `Shallow.interp`,
   `Shallow.interpWorld`, and `FlatSlab.interp`.
3. Composable `UninitBuf` shallow user state (since `Origins.Kind` currently lacks `.uninit`).
4. `FdTable` + `SyscallTransition.Sound` instances for Linux `SYS_read` (stdin) and `SYS_write`
   (stdout) over `arm64V4Arch`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Proofs

open _root_.Arm64 _root_.Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2 AtomSep.Effects
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges

public section

/-! ## 1. `arm64V4Arch.logic` & `instIpmLogicAtomSep` → Concrete `AtomSep.SepProp` Normalization -/

theorem arm64_logic_entails (P Q : SepProp) :
    arm64V4Arch.logic.Entails P Q = (P ⊢ Q) := rfl

theorem arm64_logic_emp : arm64V4Arch.logic.emp = emp := rfl

theorem arm64_logic_pure (φ : Prop) : arm64V4Arch.logic.pure φ = ⌜φ⌝ := rfl

theorem arm64_logic_sepConj (P Q : SepProp) :
    arm64V4Arch.logic.sepConj P Q = (P ∗ Q) := rfl

theorem arm64_logic_sepImp (P Q : SepProp) :
    arm64V4Arch.logic.sepImp P Q = (P -∗ Q) := rfl

theorem arm64_logic_sepExistsT {α : Type} (Φ : α → SepProp) :
    arm64V4Arch.logic.sepExistsT Φ = (∃ₛ x, Φ x) := rfl

theorem arm64_logic_sepForallT {α : Type} (Φ : α → SepProp) :
    arm64V4Arch.logic.sepForallT Φ = (∀ₛ x, Φ x) := rfl

theorem arm64_logic_bupd (P : SepProp) : arm64V4Arch.logic.bupd P = (|==> P) := rfl

theorem arm64_logic_ptsTo (a : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    arm64V4Arch.logic.ptsTo a dq bs = ptsTo a dq bs := rfl

theorem arm64_logic_ptsToUninit (a : BitVec 64) (n : Nat) :
    arm64V4Arch.logic.ptsToUninit a n = ptsToUninit a n := rfl

theorem ipm_atomsep_entails (P Q : SepProp) :
    AtomSep.IPM.IpmLogic.Entails (self := AtomSep.IPM.instIpmLogicAtomSep) P Q = (P ⊢ Q) := rfl

theorem ipm_atomsep_emp :
    AtomSep.IPM.IpmLogic.emp (self := AtomSep.IPM.instIpmLogicAtomSep) = emp := rfl

theorem ipm_atomsep_pure (φ : Prop) :
    AtomSep.IPM.IpmLogic.pure (self := AtomSep.IPM.instIpmLogicAtomSep) φ = ⌜φ⌝ := rfl

theorem ipm_atomsep_sepConj (P Q : SepProp) :
    AtomSep.IPM.IpmLogic.sepConj (self := AtomSep.IPM.instIpmLogicAtomSep) P Q = (P ∗ Q) := rfl

theorem ipm_atomsep_sepImp (P Q : SepProp) :
    AtomSep.IPM.IpmLogic.sepImp (self := AtomSep.IPM.instIpmLogicAtomSep) P Q = (P -∗ Q) := rfl

theorem ipm_atomsep_sepExistsT {α : Type} (Φ : α → SepProp) :
    AtomSep.IPM.IpmLogic.sepExistsT (self := AtomSep.IPM.instIpmLogicAtomSep) Φ = (∃ₛ x, Φ x) := rfl

theorem ipm_atomsep_sepForallT {α : Type} (Φ : α → SepProp) :
    AtomSep.IPM.IpmLogic.sepForallT (self := AtomSep.IPM.instIpmLogicAtomSep) Φ = (∀ₛ x, Φ x) := rfl

theorem ipm_atomsep_bupd (P : SepProp) :
    AtomSep.IPM.IpmLogic.bupd (self := AtomSep.IPM.instIpmLogicAtomSep) P = (|==> P) := rfl

theorem ipm_atomsep_ptsTo (a : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    AtomSep.IPM.IpmLogic.ptsTo (self := AtomSep.IPM.instIpmLogicAtomSep) a dq bs =
      ptsTo a dq bs := rfl

theorem ipm_atomsep_ptsToUninit (a : BitVec 64) (n : Nat) :
    AtomSep.IPM.IpmLogic.ptsToUninit (self := AtomSep.IPM.instIpmLogicAtomSep) a n =
      ptsToUninit a n := rfl

theorem arm64_emitLeak_erased (ev : LeakEvent) :
    arm64V4Arch.emitLeak .erased ev = emp := rfl

/-! ## 2. `RegionLiftTerm` → `AbiCallOk` Bridges (`NoTpidr`, `NoTpidrWith`, `Tpidr`) -/

/-- Lift a `Shallow.RegionLiftTerm` proof directly into `AbiCallOk` for a `NoTpidr` atom with
    zero local allocas (`fn.allocas = []`), avoiding `SepNoTpidr`, `allocaRes []`, and `|==>`. -/
theorem abiCallOk_of_regionLiftTerm_noTpidr_noAllocas {U : Type}
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {fn : V4Fn} {stSpec : ShallowState U SepProp} {rv : RegionView}
    {pre : List Val → WorldState U → Prop} {exitPost : RegionPost U}
    {callSpec : V4CallSpec SepProp}
    (hAlloc : fn.allocas = [])
    (hEntry : rv.entry = fn.entry) (hExits : rv.exits = [])
    (hLower : Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx cc stackNeed flavor fn)
    (hPre : ∀ args, callSpec.pre args ⊢
      ∃ₛ w : WorldState U, ⌜pre args w⌝ ∗ interpWorld stSpec w)
    (hLift : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
        (fun rets => callSpec.post args rets)
        (fun rets => callSpec.post args rets)
        (fun out _ => onExit out) stSpec rv pre exitPost) :
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed callSpec) flavor := by
  refine abiCallOk_of_abiLowerSoundTermNoTpidr_noAllocas hAlloc hLower fun args ab => ?_
  refine Entails.trans (hPre args) (sepExists_elim fun w => pure_sepConj_elim_left fun hPreW => ?_)
  refine Entails.trans (Entails.of_eq (sepConj_emp _).symm)
    (wpFnTerm_of_regionLiftTerm hEntry hExits (hLift args ab) hPreW)

/-- Lift a `Shallow.RegionLiftTerm` proof directly into `AbiCallOk` for a `NoTpidr` atom with
    local stack allocas. -/
theorem abiCallOk_of_regionLiftTerm_noTpidr {U : Type}
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {fn : V4Fn} {stSpec : ShallowState U SepProp} {rv : RegionView}
    {pre : (AllocaId → BitVec 64) → List Val → WorldState U → Prop} {exitPost : RegionPost U}
    {callSpec : V4CallSpec SepProp}
    (hEntry : rv.entry = fn.entry) (hExits : rv.exits = [])
    (hLower : Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx cc stackNeed flavor fn)
    (hPre : ∀ args ab, (callSpec.pre args ∗ allocaRes fn.allocas ab) ⊢
      ∃ₛ w : WorldState U, ⌜pre ab args w⌝ ∗ interpWorld stSpec w)
    (hLift : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
        (fun rets => |==> (allocaRes fn.allocas ab ∗ callSpec.post args rets))
        (fun rets => |==> (allocaRes fn.allocas ab ∗ callSpec.post args rets))
        (fun out _ => onExit out) stSpec rv (pre ab) exitPost) :
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed callSpec) flavor := by
  refine abiCallOk_of_abiLowerSoundTermNoTpidr hLower fun args ab => ?_
  refine Entails.trans (hPre args ab) (sepExists_elim fun w => pure_sepConj_elim_left fun hPreW => ?_)
  refine Entails.trans (Entails.of_eq (sepConj_emp _).symm)
    (wpFnTerm_of_regionLiftTerm hEntry hExits (hLift args ab) hPreW)

/-- Lift a `Shallow.RegionLiftTerm` proof directly into `AbiCallOk` for a `NoTpidrWith` atom
    exposing `abPred ab` (e.g., `FrameChunksAbLayout` for exact alloca offsets and 16B alignment). -/
theorem abiCallOk_of_regionLiftTerm_noTpidrWith {U : Type}
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop}
    {fn : V4Fn} {stSpec : ShallowState U SepProp} {rv : RegionView}
    {pre : (AllocaId → BitVec 64) → List Val → WorldState U → Prop} {exitPost : RegionPost U}
    {callSpec : V4CallSpec SepProp}
    (hEntry : rv.entry = fn.entry) (hExits : rv.exits = [])
    (hLower : Arm64AbiLowerSoundTermNoTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fn)
    (hPre : ∀ args ab, abPred ab → (callSpec.pre args ∗ allocaRes fn.allocas ab) ⊢
      ∃ₛ w : WorldState U, ⌜pre ab args w⌝ ∗ interpWorld stSpec w)
    (hLift : ∀ (args : List Val) (ab : AllocaId → BitVec 64), abPred ab →
      RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
        (fun rets => |==> (allocaRes fn.allocas ab ∗ callSpec.post args rets))
        (fun rets => |==> (allocaRes fn.allocas ab ∗ callSpec.post args rets))
        (fun out _ => onExit out) stSpec rv (pre ab) exitPost) :
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed callSpec) flavor := by
  refine abiCallOk_of_abiLowerSoundTermNoTpidrWith hLower fun args ab hAb => ?_
  refine Entails.trans (hPre args ab hAb) (sepExists_elim fun w => pure_sepConj_elim_left fun hPreW => ?_)
  refine Entails.trans (Entails.of_eq (sepConj_emp _).symm)
    (wpFnTerm_of_regionLiftTerm hEntry hExits (hLift args ab hAb) hPreW)

/-- Eliminate `effErased` from the precondition of `Reaches` (always available in `.erased` mode). -/
theorem reaches_elim_effErased {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (effErased ∗ P) post) :
    Reaches onExit pc P post := by
  rw [reaches_iff_reachesEff_erased] at h ⊢
  refine ReachesEff.conseq ?_ h (fun _ => Entails.refl _)
  exact Entails.trans (sepConj_mono_left P (Entails.of_eq (pers_dup effErased))) (by sep_perm)

/-- Lift a `Shallow.RegionLiftTerm` proof into `AbiCallOk` for a `Tpidr` atom with `fn.allocas = []`
    that issues erased-mode syscalls (minting persistent `effErased` for `SyscallTransition`). -/
theorem abiCallOk_of_regionLiftTerm_tpidr_effErased {U : Type}
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {fn : V4Fn} {stSpec : ShallowState U SepProp} {rv : RegionView}
    {pre : List Val → WorldState U → Prop} {exitPost : RegionPost U}
    {callSpec : V4CallSpec SepProp}
    [∀ args, SepNoTpidr (callSpec.pre args)] [∀ args rets, SepNoTpidr (callSpec.post args rets)]
    (hAlloc : fn.allocas = [])
    (hEntry : rv.entry = fn.entry) (hExits : rv.exits = [])
    (hLower : Arm64AbiLowerSoundTermTpidr onExit entry ctx envCtx cc stackNeed flavor fn)
    (hPre : ∀ args, (effErased ∗ callSpec.pre args) ⊢
      ∃ₛ w : WorldState U, ⌜pre args w⌝ ∗ interpWorld stSpec w)
    (hLift : ∀ (tp : BitVec 64) (args : List Val) (ab : AllocaId → BitVec 64),
      RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
        (fun rets => |==> (allocaRes fn.allocas ab ∗ callSpec.post args rets))
        (fun rets => |==> (allocaRes fn.allocas ab ∗ callSpec.post args rets))
        (fun out _ => onExit out) stSpec rv pre exitPost) :
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed callSpec) flavor := by
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  dsimp only [V4CallSpec.toAbiSpec]
  let args := readCallConvArgs cc rb
  refine reaches_elim_tpidr_discarded fun tp => ?_
  refine reaches_elim_effErased ?_
  obtain ⟨ab, hReach⟩ := hLower tp rb cap (callSpec.post args) (callSpec.post args) hsp hcap
  refine Reaches.conseq ?_
    (fun pc' => sepConj_mono_left _ (sepConj_mono_right _ (sepExists_elim fun rb' => ?_))) hReach
  · refine Entails.trans
      (Q := (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ (effErased ∗ callSpec.pre args)) ∗
        tpidrOwn .discarded tp) (by sep_perm) ?_
    refine sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepImp_intro ?_))))
    rw [hAlloc, allocaRes_nil, sepConj_emp]
    refine Entails.trans (hPre args) (sepExists_elim fun w => pure_sepConj_elim_left fun hPreW => ?_)
    have hLiftW : (interpWorld stSpec w ∗ emp) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ callSpec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ callSpec.post args rets))
          (fun out _ => onExit out) args :=
      wpFnTerm_of_regionLiftTerm hEntry hExits (hLift tp args ab) hPreW
    rw [hAlloc, allocaRes_nil] at hLiftW
    exact Entails.trans (Entails.of_eq (sepConj_emp _).symm) hLiftW
  · refine Entails.trans ?_ (sepExists_intro _ rb')
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepOr_elim (Entails.refl _) (Entails.refl _))))

/-- Single-block `.erased` constructor for `RegionLiftTerm`, automatically discharging
    `emitLeak .erased (.blockEntry _) = emp` and normalizing `IpmLogic` heads to `AtomSep`. -/
theorem regionLiftTerm_single_erased {S : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {fn : V4Fn} {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {spec : ShallowState S SepProp} {rv : RegionView} {blk : V4Block}
    {pre : List Val → WorldState S → Prop} {exitPost : RegionPost S}
    (hBlk : fn.blocks[rv.entry]? = some blk)
    (hStep : ∀ (args : List Val) (w : WorldState S) (F : SepProp),
      pre args w →
      (∀ (exitBlk : BlockId) (exitArgs : List Val) (w' : WorldState S),
        exitBlk ∈ rv.exits → exitPost exitBlk exitArgs w' →
        (interpWorld spec w' ∗ F) ⊢
          wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit exitBlk exitArgs) →
      (interpWorld spec w ∗ F) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab onExit blk.ops args.reverse fun env' =>
          wpTerm arm64V4Arch .erased envCtx rv.entry
            (wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit)
            post tailPost blk.term env') :
    RegionLiftTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit spec rv pre exitPost :=
  regionLiftTerm_single_block hBlk fun args w F hPre hExit => by
    simp only [arm64_emitLeak_erased, arm64_logic_entails, arm64_logic_sepConj, emp_sepConj] at hExit ⊢
    exact hStep args w F hPre hExit

/-! ## 3. Concrete `Shallow.interp` / `interpWorld` / `FlatSlab` Erased WP Steppers -/

/-- Step `Op.load` directly over `Shallow.interp st ∗ F` using `Resolves` + `WellSized`,
    leaving `Shallow.interp st ∗ F` untouched in the continuation. -/
theorem wpOps_load_origin_erased {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {w : MemW} {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {st : MemState} {s : Slice} {o : Origin} {F : SepProp}
    (ho : st.origins[s.origin]? = some (some o))
    (hres : Resolves st.origins (envGet env addrVar).as64 w.bytes s)
    (hws : st.WellSized)
    (hCont : (interp st ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
        (Val.decodeLE w (st.readSlice s) :: env) k) :
    (interp st ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load w addrVar :: rest) env k := by
  have hLen : (st.readSlice s).length = w.bytes := by
    obtain ⟨hslen, o', ho', _, hbound, _⟩ := hres
    unfold MemState.readSlice
    have hblen := hws s.origin o' ho'
    simp only [List.length_take, List.length_drop, hblen]
    omega
  have hFocus : interp st ⊢
      (ptsTo (envGet env addrVar).as64 o.kind.dq (st.readSlice s) ∗
        (ptsTo (envGet env addrVar).as64 o.kind.dq (st.readSlice s) -∗ interp st)) :=
    interp_focus_read (L := AtomSep.IPM.instIpmLogicAtomSep) ho hres hws
  refine Entails.trans (sepConj_mono_left F hFocus) ?_
  refine Entails.trans (Q := ptsTo (envGet env addrVar).as64 o.kind.dq (st.readSlice s) ∗
      ((ptsTo (envGet env addrVar).as64 o.kind.dq (st.readSlice s) -∗ interp st) ∗ F))
    (by sep_perm) ?_
  refine wpOps_load_ptsTo_erased (A := arm64V4Arch) rfl hLen ?_
  simp only [arm64_logic_entails, arm64_logic_sepConj, arm64_logic_ptsTo]
  refine Entails.trans ?_ hCont
  refine Entails.trans (Q := ((ptsTo (envGet env addrVar).as64 o.kind.dq (st.readSlice s) -∗ interp st) ∗
      ptsTo (envGet env addrVar).as64 o.kind.dq (st.readSlice s)) ∗ F)
    (by sep_perm) ?_
  exact sepConj_mono_left F (sepImp_elim (Entails.refl _))

/-- Step `Op.store` directly over `Shallow.interp st ∗ F` using `Writable` + `Resolves` +
    `WellSized`, transitioning `st` to `st.writeSlice s (Val.encodeLE w val)`. -/
theorem wpOps_store_origin_erased {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {w : MemW} {addrVar valVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp}
    {st : MemState} {s : Slice} {F : SepProp}
    (hw : Writable st.origins s)
    (hres : Resolves st.origins (envGet env addrVar).as64 w.bytes s)
    (hws : st.WellSized)
    (hCont : (interp (st.writeSlice s (Val.encodeLE w (envGet env valVar))) ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (interp st ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k := by
  have hOldLen : (st.readSlice s).length = w.bytes := by
    obtain ⟨hslen, o', ho', _, hbound, _⟩ := hres
    unfold MemState.readSlice
    have hblen := hws s.origin o' ho'
    simp only [List.length_take, List.length_drop, hblen]
    omega
  have hNewLen : (Val.encodeLE w (envGet env valVar)).length = w.bytes :=
    Val.encodeLE_length w (envGet env valVar)
  have hFocus : interp st ⊢
      (ptsTo (envGet env addrVar).as64 .full (st.readSlice s) ∗
        (∀ₛ newBs : Bytes, ⌜newBs.length = w.bytes⌝ -∗
          ptsTo (envGet env addrVar).as64 .full newBs -∗ interp (st.writeSlice s newBs))) :=
    interp_focus_write (L := AtomSep.IPM.instIpmLogicAtomSep) hw hres hws
  refine Entails.trans (sepConj_mono_left F hFocus) ?_
  refine Entails.trans (Q := ptsTo (envGet env addrVar).as64 .full (st.readSlice s) ∗
      ((∀ₛ newBs : Bytes, ⌜newBs.length = w.bytes⌝ -∗
        ptsTo (envGet env addrVar).as64 .full newBs -∗ interp (st.writeSlice s newBs)) ∗ F))
    (by sep_perm) ?_
  refine wpOps_store_full_erased (A := arm64V4Arch) rfl hOldLen ?_
  simp only [arm64_logic_entails, arm64_logic_sepConj, arm64_logic_ptsTo]
  refine Entails.trans ?_ hCont
  refine Entails.trans (Q := ((∀ₛ newBs : Bytes, ⌜newBs.length = w.bytes⌝ -∗
        ptsTo (envGet env addrVar).as64 .full newBs -∗ interp (st.writeSlice s newBs)) ∗
      ptsTo (envGet env addrVar).as64 .full (Val.encodeLE w (envGet env valVar))) ∗ F)
    (by sep_perm) ?_
  refine sepConj_mono_left F ?_
  refine Entails.trans (sepConj_mono_left _ (sepForall_elim _ (Val.encodeLE w (envGet env valVar)))) ?_
  refine Entails.trans (Q := ((⌜(Val.encodeLE w (envGet env valVar)).length = w.bytes⌝ -∗
        ptsTo (envGet env addrVar).as64 .full (Val.encodeLE w (envGet env valVar)) -∗
          interp (st.writeSlice s (Val.encodeLE w (envGet env valVar)))) ∗
      ⌜(Val.encodeLE w (envGet env valVar)).length = w.bytes⌝) ∗
      ptsTo (envGet env addrVar).as64 .full (Val.encodeLE w (envGet env valVar)))
    (Entails.trans (pure_sepConj_intro_left hNewLen (Entails.refl _)) (by sep_perm)) ?_
  refine Entails.trans (sepConj_mono_left _ (sepImp_elim (Entails.refl _))) ?_
  exact sepImp_elim (Entails.refl _)

/-- Step `Op.load` directly over `Shallow.interpWorld spec w ∗ F`, preserving `w.user`. -/
theorem wpOps_load_world_erased {S : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {spec : ShallowState S SepProp}
    {mw : MemW} {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {w : WorldState S} {s : Slice} {o : Origin} {F : SepProp}
    (ho : w.mem.origins[s.origin]? = some (some o))
    (hres : Resolves w.mem.origins (envGet env addrVar).as64 mw.bytes s)
    (hws : w.mem.WellSized)
    (hCont : (interpWorld spec w ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
        (Val.decodeLE mw (w.mem.readSlice s) :: env) k) :
    (interpWorld spec w ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load mw addrVar :: rest) env k := by
  simp only [interpWorld, ipm_atomsep_sepConj] at hCont ⊢
  rw [sepConj_assoc] at hCont ⊢
  exact wpOps_load_origin_erased ho hres hws hCont

/-- Step `Op.store` directly over `Shallow.interpWorld spec w ∗ F`, updating only `w.mem`. -/
theorem wpOps_store_world_erased {S : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {spec : ShallowState S SepProp}
    {mw : MemW} {addrVar valVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp}
    {w : WorldState S} {s : Slice} {F : SepProp}
    (hw : Writable w.mem.origins s)
    (hres : Resolves w.mem.origins (envGet env addrVar).as64 mw.bytes s)
    (hws : w.mem.WellSized)
    (hCont : (interpWorld spec (w.withMem (w.mem.writeSlice s (Val.encodeLE mw (envGet env valVar)))) ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (interpWorld spec w ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store mw addrVar valVar :: rest) env k := by
  simp only [interpWorld, WorldState.withMem, ipm_atomsep_sepConj] at hCont ⊢
  rw [sepConj_assoc] at hCont ⊢
  exact wpOps_store_origin_erased hw hres hws hCont

/-- Step `Op.load` directly over `FlatSlab.interp s ∗ F`. -/
theorem wpOps_load_slab_erased {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {w : MemW} {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {s : FlatSlab} {off : Nat} {F : SepProp}
    (hAddr : (envGet env addrVar).as64 = s.base + BitVec.ofNat 64 off)
    (hBnd : off + w.bytes ≤ s.len)
    (hCont : (s.interp (L := AtomSep.IPM.instIpmLogicAtomSep) ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
        (Val.decodeLE w (AtomSep.Pure.readSlice s.toBytes off w.bytes) :: env) k) :
    (s.interp (L := AtomSep.IPM.instIpmLogicAtomSep) ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load w addrVar :: rest) env k := by
  simp only [FlatSlab.interp, ipm_atomsep_ptsTo] at hCont ⊢
  exact wpOps_load_slice_erased (A := arm64V4Arch) hAddr (by rw [s.toBytes_length]; exact hBnd) hCont

/-- Step `Op.store` directly over `FlatSlab.interp s ∗ F`, transitioning `s` to
    `s.writeRange off (Val.encodeLE w val)`. -/
theorem wpOps_store_slab_erased {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {w : MemW} {addrVar valVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp}
    {s : FlatSlab} {off : Nat} {F : SepProp}
    (hAddr : (envGet env addrVar).as64 = s.base + BitVec.ofNat 64 off)
    (hBnd : off + w.bytes ≤ s.len)
    (hCont : ((s.writeRange off (Val.encodeLE w (envGet env valVar))).interp
        (L := AtomSep.IPM.instIpmLogicAtomSep) ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (s.interp (L := AtomSep.IPM.instIpmLogicAtomSep) ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k := by
  have hLen : (Val.encodeLE w (envGet env valVar)).length = w.bytes :=
    Val.encodeLE_length w (envGet env valVar)
  simp only [FlatSlab.interp, ipm_atomsep_ptsTo] at hCont ⊢
  refine wpOps_store_slice_erased (A := arm64V4Arch) hAddr (by rw [s.toBytes_length]; exact hBnd) ?_
  simp only [arm64_logic_entails, arm64_logic_sepConj, arm64_logic_ptsTo]
  have hEq : (s.writeRange off (Val.encodeLE w (envGet env valVar))).toBytes =
      s.toBytes.take off ++ Val.encodeLE w (envGet env valVar) ++ s.toBytes.drop (off + w.bytes) := by
    rw [s.toBytes_writeRange off _ (by omega)]
    unfold spliceBytes
    rw [hLen]
  rw [← hEq]
  exact hCont

/-- Step `Op.call` against a `V4CallSpec.ofShallowSummaryAt` callee directly over
    `Shallow.interp st ∗ F`, exposing `outs` and `fresh` and updating `interp` via `st.applyCall`. -/
theorem wpOps_call_shallow_erased {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sym : SymId} {ccId : CallConvId} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp}
    {S : CallSummary Arm64.RegWidth} {st : MemState} {σ : List Slice} {F : SepProp}
    (hCall : envCtx.calls sym ccId (V4CallSpec.ofShallowSummaryAt ccId S st σ))
    (hInst : InstOk st S σ)
    (hPre : S.pre (envGetList env argVars) (sliceExtents st.origins σ) (σ.map st.readSlice))
    (hCont : ∀ (rets : List Val) (outs : List Bytes) (fresh : List (Origin × Bytes)),
      S.post (envGetList env argVars) (sliceExtents st.origins σ) (σ.map st.readSlice) rets outs fresh →
      (interp (st.applyCall S.params σ outs S.consumed fresh) ∗ F) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (rets.reverse ++ env) k) :
    (interp st ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.call sym ccId argVars :: rest) env k := by
  let spec := V4CallSpec.ofShallowSummaryAt ccId S st σ
  refine Entails.trans (Q := spec.pre (envGetList env argVars) ∗ F) ?_ ?_
  · dsimp only [spec, V4CallSpec.ofShallowSummaryAt]
    exact sepConj_mono_left F (pure_sepConj_intro_left ⟨hInst, hPre⟩ (Entails.refl _))
  · wp_erased_call hCall with F
    · exact Entails.refl _
    · intro rets
      dsimp only [spec, V4CallSpec.ofShallowSummaryAt]
      rw [sepExists_sepConj_left]
      refine sepExists_elim fun outs => ?_
      rw [sepExists_sepConj_left]
      refine sepExists_elim fun fresh => ?_
      rw [sepConj_assoc]
      exact pure_sepConj_elim_left fun hPost => hCont rets outs fresh hPost

/-! ## 4. Ergonomic `MemState` Constructors & Concrete `FlatFallback` Bridges -/

/-- Build a 1-origin mutable `MemState` from `(base, bs)`. -/
@[expose] def MemState.ofSingleMut (base : BitVec 64) (bs : Bytes) : MemState where
  origins := [some ⟨.mut, ⟨base, bs.length⟩⟩]
  bytes := fun | 0 => bs | _ => []

/-- Build a 1-origin immutable `MemState` from `(base, dq, bs)`. -/
@[expose] def MemState.ofSingleImmut (base : BitVec 64) (dq : Dfrac) (bs : Bytes) : MemState where
  origins := [some ⟨.immut dq, ⟨base, bs.length⟩⟩]
  bytes := fun | 0 => bs | _ => []

/-- Build a 2-origin `(mut, immut)` `MemState` for destination + read-only source buffers. -/
@[expose] def MemState.ofMutImmut (dst : BitVec 64) (dstBs : Bytes)
    (src : BitVec 64) (dq : Dfrac) (srcBs : Bytes) : MemState where
  origins := [some ⟨.mut, ⟨dst, dstBs.length⟩⟩, some ⟨.immut dq, ⟨src, srcBs.length⟩⟩]
  bytes := fun | 0 => dstBs | 1 => srcBs | _ => []

/-- Build a 2-origin `(immut, immut)` `MemState` for read-only two-buffer comparisons. -/
@[expose] def MemState.ofTwoImmut (a : BitVec 64) (dq1 : Dfrac) (bs1 : Bytes)
    (b : BitVec 64) (dq2 : Dfrac) (bs2 : Bytes) : MemState where
  origins := [some ⟨.immut dq1, ⟨a, bs1.length⟩⟩, some ⟨.immut dq2, ⟨b, bs2.length⟩⟩]
  bytes := fun | 0 => bs1 | 1 => bs2 | _ => []

theorem MemState.wellSized_ofSingleMut (base : BitVec 64) (bs : Bytes) :
    (MemState.ofSingleMut base bs).WellSized := by
  intro i o ho
  cases i with
  | zero => simp [MemState.ofSingleMut] at ho; subst ho; rfl
  | succ _ => simp [MemState.ofSingleMut] at ho

theorem MemState.wellSized_ofSingleImmut (base : BitVec 64) (dq : Dfrac) (bs : Bytes) :
    (MemState.ofSingleImmut base dq bs).WellSized := by
  intro i o ho
  cases i with
  | zero => simp [MemState.ofSingleImmut] at ho; subst ho; rfl
  | succ _ => simp [MemState.ofSingleImmut] at ho

theorem MemState.wellSized_ofMutImmut (dst : BitVec 64) (dstBs : Bytes)
    (src : BitVec 64) (dq : Dfrac) (srcBs : Bytes) :
    (MemState.ofMutImmut dst dstBs src dq srcBs).WellSized := by
  intro i o ho
  cases i with
  | zero => simp [MemState.ofMutImmut] at ho; subst ho; rfl
  | succ i' =>
    cases i' with
    | zero => simp [MemState.ofMutImmut] at ho; subst ho; rfl
    | succ _ => simp [MemState.ofMutImmut] at ho

theorem MemState.wellSized_ofTwoImmut (a : BitVec 64) (dq1 : Dfrac) (bs1 : Bytes)
    (b : BitVec 64) (dq2 : Dfrac) (bs2 : Bytes) :
    (MemState.ofTwoImmut a dq1 bs1 b dq2 bs2).WellSized := by
  intro i o ho
  cases i with
  | zero => simp [MemState.ofTwoImmut] at ho; subst ho; rfl
  | succ i' =>
    cases i' with
    | zero => simp [MemState.ofTwoImmut] at ho; subst ho; rfl
    | succ _ => simp [MemState.ofTwoImmut] at ho

theorem interp_ofSingleMut (base : BitVec 64) (bs : Bytes) :
    interp (L := AtomSep.IPM.instIpmLogicAtomSep) (MemState.ofSingleMut base bs) =
      ptsTo base .full bs := by
  simp only [interp, interpFrom, MemState.ofSingleMut, Kind.dq,
    ipm_atomsep_sepConj, ipm_atomsep_emp, ipm_atomsep_ptsTo, sepConj_emp]

theorem interp_ofSingleImmut (base : BitVec 64) (dq : Dfrac) (bs : Bytes) :
    interp (L := AtomSep.IPM.instIpmLogicAtomSep) (MemState.ofSingleImmut base dq bs) =
      ptsTo base dq bs := by
  simp only [interp, interpFrom, MemState.ofSingleImmut, Kind.dq,
    ipm_atomsep_sepConj, ipm_atomsep_emp, ipm_atomsep_ptsTo, sepConj_emp]

theorem interp_ofMutImmut (dst : BitVec 64) (dstBs : Bytes)
    (src : BitVec 64) (dq : Dfrac) (srcBs : Bytes) :
    interp (L := AtomSep.IPM.instIpmLogicAtomSep) (MemState.ofMutImmut dst dstBs src dq srcBs) =
      (ptsTo dst .full dstBs ∗ ptsTo src dq srcBs) := by
  simp only [interp, interpFrom, MemState.ofMutImmut, Kind.dq,
    ipm_atomsep_sepConj, ipm_atomsep_emp, ipm_atomsep_ptsTo, sepConj_emp]

theorem interp_ofTwoImmut (a : BitVec 64) (dq1 : Dfrac) (bs1 : Bytes)
    (b : BitVec 64) (dq2 : Dfrac) (bs2 : Bytes) :
    interp (L := AtomSep.IPM.instIpmLogicAtomSep) (MemState.ofTwoImmut a dq1 bs1 b dq2 bs2) =
      (ptsTo a dq1 bs1 ∗ ptsTo b dq2 bs2) := by
  simp only [interp, interpFrom, MemState.ofTwoImmut, Kind.dq,
    ipm_atomsep_sepConj, ipm_atomsep_emp, ipm_atomsep_ptsTo, sepConj_emp]

/-- Concrete `SepProp` specialization of `FlatFallback.interp_origin_to_flat` (scoped raw slab
    extraction from `Origins` while keeping all other origins framed by `rfl`). -/
theorem interp_origin_to_flat_sep {st : MemState} {oid : OriginId} {o : Origin}
    (ho : st.origins[oid]? = some (some o)) (hmut : o.kind = .mut)
    (hws : st.WellSized) (hnw : o.ext.NoWrap) :
    interp (L := AtomSep.IPM.instIpmLogicAtomSep) st ⊢
      ((FlatSlab.ofBytes o.ext.base (st.bytes oid) (by rw [hws oid o ho]; exact hnw)).interp
        (L := AtomSep.IPM.instIpmLogicAtomSep) ∗ interp (L := AtomSep.IPM.instIpmLogicAtomSep) (st.free oid)) := by
  rw [interp_free_eq (L := AtomSep.IPM.instIpmLogicAtomSep) ho]
  simp only [FlatSlab.interp, FlatSlab.ofBytes_toBytes,
    ipm_atomsep_sepConj, ipm_atomsep_ptsTo, hmut, Kind.dq]
  exact Entails.refl _

/-- Concrete `SepProp` specialization of `FlatFallback.interp_flat_to_origin_wand`. -/
theorem interp_flat_to_origin_sep {st : MemState} {oid : OriginId} {o : Origin}
    (ho : st.origins[oid]? = some (some o)) (hmut : o.kind = .mut)
    (s' : FlatSlab) (hbase : s'.base = o.ext.base) :
    (s'.interp (L := AtomSep.IPM.instIpmLogicAtomSep) ∗
        interp (L := AtomSep.IPM.instIpmLogicAtomSep) (st.free oid)) ⊢
      interp (L := AtomSep.IPM.instIpmLogicAtomSep) (st.writeOrigin oid s'.toBytes) := by
  rw [interp_writeOrigin_eq (L := AtomSep.IPM.instIpmLogicAtomSep) ho s'.toBytes]
  simp only [FlatSlab.interp, ipm_atomsep_sepConj, ipm_atomsep_ptsTo, hmut, Kind.dq, hbase]
  exact Entails.refl _

/-! ## 5. Composable `UninitBuf` & `FdTable` `ShallowState`s + Linux `SyscallTransition`s -/

/-- Uninitialized writable byte range `[base, base + len)` carried as a composable `ShallowState`
    alongside `Origins` (compensating for `Origins.Kind` lacking `.uninit`). -/
structure UninitBuf where
  base : BitVec 64
  len : Nat
  deriving Repr, Inhabited

/-- Separation-logic interpretation of `UninitBuf` as `ptsToUninit u.base u.len`. -/
@[expose] def uninitBufState : ShallowState UninitBuf SepProp where
  interpState := fun u => ptsToUninit u.base u.len

/-- Composable `ShallowState` for `FlatSlab` (enabling `WorldState FlatSlab` with `RegionLiftTerm`). -/
@[expose] def flatSlabState : ShallowState FlatSlab SepProp where
  interpState := fun s => s.interp (L := AtomSep.IPM.instIpmLogicAtomSep)

/-- Remaining unread bytes of an `FdStream` starting at `s.pos`. -/
@[expose] def fdStreamRemaining (s : FdStream) : Bytes :=
  s.buf.drop s.pos

/-- Canonical open `FdStream` for standard input (`fd = 0`) holding unread bytes `rem`. -/
@[expose] def stdinFdStream (rem : Bytes) : FdStream where
  pos := 0
  buf := rem
  closed := false
  readable := true
  writable := false

/-- Canonical open `FdStream` for standard output (`fd = 1`) holding written bytes `outBytes`. -/
@[expose] def stdoutFdStream (outBytes : Bytes) : FdStream where
  pos := outBytes.length
  buf := outBytes
  closed := false
  readable := false
  writable := true

/-- Initial `FdTable` containing only standard input (`fd = 0`). -/
@[expose] def mkStdinFdTable (rem : Bytes) : FdTable :=
  FdTable.openFd (fun _ => none) 0#32 (stdinFdStream rem)

/-- Initial `FdTable` containing only standard output (`fd = 1`). -/
@[expose] def mkStdoutFdTable (outBytes : Bytes) : FdTable :=
  FdTable.openFd (fun _ => none) 1#32 (stdoutFdStream outBytes)

/-- `ShallowState` interpreting fd 0 of a functional `FdTable` as `effErased ∗ stdinStream`. -/
@[expose] def stdinFdState : ShallowState FdTable SepProp where
  interpState := fun tbl =>
    effErased ∗ stdinStream ((tbl 0#32).map fdStreamRemaining |>.getD [])

/-- `ShallowState` interpreting fd 1 of a functional `FdTable` as `effErased ∗ stdoutStream`. -/
@[expose] def stdoutFdState : ShallowState FdTable SepProp where
  interpState := fun tbl =>
    effErased ∗ stdoutStream ((tbl 1#32).map FdStream.buf |>.getD [])

/-- Erased-mode `EffStep` witness for non-exiting syscalls. -/
theorem effStep_erased_any :
    EffStep (fun _ => True) (fun _ => True) id
      (effectsIgnored ∗ ctTraceIgnored ∗ syscallTraceIgnored ∗ emp ∗ memCreditsUnbounded)
      (effectsIgnored ∗ ctTraceIgnored ∗ syscallTraceIgnored ∗ emp ∗ memCreditsUnbounded) :=
  EffStep.ofChannels .ignored .ignored .ignored .any .unbounded

/-- Shallow `SyscallTransition` for Linux `SYS_read` (`nr = 63`) on fd `0` (`stdinFdState`)
    reading into `UninitBuf` and allocating the newly initialized chunk as a fresh `.mut` origin
    in `w.mem` while advancing `UninitBuf` to the remaining uninitialized tail. -/
@[expose] def sysReadStdinTransition :
    SyscallTransition (FdTable × UninitBuf) Arm64.RegWidth where
  nr := 63#64
  pre := fun args w =>
    match args with
    | [fd, buf, cnt, _, _, _] =>
        fd.as64.truncate 32 = 0#32 ∧
        buf.as64 = w.user.2.base ∧
        cnt.as64.toNat = w.user.2.len ∧
        (cnt.as64 = 0#64 → buf.as64.toNat ≤ USER_VA_LIMIT) ∧
        ∃ s, w.user.1 0#32 = some s ∧ s.closed = false ∧ s.readable = true
    | _ => False
  step := fun args w =>
    match args with
    | [_, buf, cnt, _, _, _] =>
        let n := min cnt.as64.toNat MAX_RW_COUNT
        let (tbl', chunk) := w.user.1.readFd 0#32 n
        let (mem', _) := w.mem.alloc ⟨.mut, ⟨buf.as64, chunk.length⟩⟩ chunk
        let u' : UninitBuf :=
          ⟨buf.as64 + BitVec.ofNat 64 chunk.length, w.user.2.len - chunk.length⟩
        (.int .w64 (BitVec.ofNat 64 chunk.length), ⟨mem', (tbl', u')⟩, [])
    | _ => (.int .w64 0#64, w, [])

/-- Kernel-checked soundness of `sysReadStdinTransition` against `arm64V4Arch.wpSyscall .erased`. -/
theorem sysReadStdinTransition_sound (tp : BitVec 64) :
    sysReadStdinTransition.Sound arm64V4Arch .erased { tlsBase := tp }
      (ShallowState.prod (L := AtomSep.IPM.instIpmLogicAtomSep) stdinFdState uninitBufState) := by
  intro onExit args w k hPre
  rcases args with _ | ⟨fd, args1⟩; · cases hPre
  rcases args1 with _ | ⟨buf, args2⟩; · cases hPre
  rcases args2 with _ | ⟨cnt, args3⟩; · cases hPre
  rcases args3 with _ | ⟨a3, args4⟩; · cases hPre
  rcases args4 with _ | ⟨a4, args5⟩; · cases hPre
  rcases args5 with _ | ⟨a5, args6⟩; · cases hPre
  cases args6 with
  | cons _ _ => cases hPre
  | nil =>
    rcases hPre with ⟨hfd, hbuf, hcnt, hzero, s, hs0, hclosed, hread⟩
    simp only [sysReadStdinTransition, arm64_logic_entails, arm64_logic_sepConj, arm64_logic_sepImp]
    refine arm64V4Arch_wpSyscall_of_reachesEffAt (sc := .read) rfl rfl ?_
    intro onExit' _hSub pc rb' dq' tr hAlign hMatch
    have hNr : rb'.x8 = SYS_READ := hMatch.1
    have hX0 : rb'.x0 = fd.as64 := hMatch.2.1 _ rfl
    have hX1 : rb'.x1 = buf.as64 := hMatch.2.2.1 _ rfl
    have hX2 : rb'.x2 = cnt.as64 := hMatch.2.2.2.1 _ rfl
    let n := min cnt.as64.toNat MAX_RW_COUNT
    let rem := fdStreamRemaining s
    let chunk := rem.take n
    have hReadFd : w.user.1.readFd 0#32 n =
        (w.user.1.setFd 0#32 (some { s with pos := s.pos + min n (s.buf.length - s.pos) }),
          chunk) := by
      simp only [FdTable.readFd, FdStream.readChunk, hs0, hclosed, hread, Option.map_some,
        Option.getD_some, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
        chunk, rem, fdStreamRemaining]
      have hTake : (s.buf.drop s.pos).take (min n (s.buf.length - s.pos)) =
          (s.buf.drop s.pos).take n := by
        rw [List.take_eq_take_iff]
        simp only [List.length_drop]
        omega
      rw [hTake]
    have hRemEq : ((w.user.1 0#32).map fdStreamRemaining).getD [] = rem := by simp [hs0, rem]
    have hRemAfter :
        (((w.user.1.readFd 0#32 n).1 0#32).map fdStreamRemaining).getD [] = rem.drop n := by
      rw [hReadFd]
      simp only [setFd_eq, Option.map_some, Option.getD_some, fdStreamRemaining, rem, List.drop_drop]
      by_cases hle : n ≤ s.buf.length - s.pos
      · rw [Nat.min_eq_left hle]
      · rw [Nat.min_eq_right (by omega), List.drop_eq_nil_of_le (by omega),
          List.drop_eq_nil_of_le (by omega)]
    have hChunkEq : (w.user.1.readFd 0#32 n).2 = chunk := by rw [hReadFd]
    let wand : SepProp :=
      interpWorld (L := arm64V4Arch.logic)
        (ShallowState.prod (L := AtomSep.IPM.instIpmLogicAtomSep) stdinFdState uninitBufState)
        ⟨(w.mem.alloc ⟨.mut, ⟨buf.as64, (w.user.1.readFd 0#32 n).2.length⟩⟩
            (w.user.1.readFd 0#32 n).2).1,
          ((w.user.1.readFd 0#32 n).1,
            ⟨buf.as64 + BitVec.ofNat 64 (w.user.1.readFd 0#32 n).2.length,
              w.user.2.len - (w.user.1.readFd 0#32 n).2.length⟩)⟩ -∗
      k (.int .w64 (BitVec.ofNat 64 (w.user.1.readFd 0#32 n).2.length))
    refine ⟨BitVec.ofNat 64 chunk.length, tr, ?_⟩
    have hStep := ReachesEff.step_sys_read_stdin_clamped_eff (onExit := onExit')
      (pc := pc) (rb := rb') (rem := rem) hAlign hNr (by rw [hX0]; exact hfd)
      effStep_erased_any trivial (by rw [hX1, hX2]; exact hzero)
    have hFramed := ReachesEff.frame
      (effErased ∗ tpidrOwn dq' tp ∗ interp (L := AtomSep.IPM.instIpmLogicAtomSep) w.mem ∗ wand) hStep
    have hUninitEq : ptsToUninit rb'.x1 rb'.x2.toNat = ptsToUninit w.user.2.base w.user.2.len := by
      rw [hX1, hX2, hbuf, hcnt]
    have hPtsChunk : ptsTo rb'.x1 .full (rem.take (min rb'.x2.toNat MAX_RW_COUNT)) =
        ptsTo buf.as64 .full chunk := by
      rw [hX1, hX2]
    have hUninitAfter :
        ptsToUninit (rb'.x1 + BitVec.ofNat 64 (rem.take (min rb'.x2.toNat MAX_RW_COUNT)).length)
          (rb'.x2.toNat - (rem.take (min rb'.x2.toNat MAX_RW_COUNT)).length) =
        ptsToUninit (buf.as64 + BitVec.ofNat 64 chunk.length) (w.user.2.len - chunk.length) := by
      dsimp only [chunk, n]; rw [hX1, hX2, hcnt]
    have hStdinAfter : stdinStream (rem.drop (min rb'.x2.toNat MAX_RW_COUNT)) =
        stdinStream (rem.drop n) := by
      rw [hX2]
    have hRegAfter :
        regsOwn { rb' with x0 := BitVec.ofNat 64 (rem.take (min rb'.x2.toNat MAX_RW_COUNT)).length } =
        regsOwn { rb' with x0 := BitVec.ofNat 64 chunk.length } := by
      rw [hX2]
    have hPreW : interpWorld (L := arm64V4Arch.logic)
          (ShallowState.prod (L := AtomSep.IPM.instIpmLogicAtomSep) stdinFdState uninitBufState) w =
        (interp (L := AtomSep.IPM.instIpmLogicAtomSep) w.mem ∗
          ((effErased ∗ stdinStream rem) ∗ ptsToUninit w.user.2.base w.user.2.len)) := by
      simp only [interpWorld, ShallowState.prod, stdinFdState, uninitBufState,
        arm64_logic_sepConj, ipm_atomsep_sepConj, hRemEq]
      rfl
    refine ReachesEff.conseq ?_ hFramed (fun pc' => ?_)
    · dsimp only [arm64SyscallSite, arm64SyscallLeakRes]
      rw [hUninitEq]
      refine Entails.trans (Q := ((interp (L := AtomSep.IPM.instIpmLogicAtomSep) w.mem ∗
            ((effErased ∗ stdinStream rem) ∗ ptsToUninit w.user.2.base w.user.2.len)) ∗ wand) ∗
          (codeAt pc (leBytes32 svc0InstrWord) ∗ (emp ∗ regsOwn rb' ∗ tpidrOwn dq' tp)))
        (by rw [hPreW]; sep_perm) ?_
      refine Entails.trans (Q := (effErased ∗ effErased) ∗
          (codeAt pc (leBytes32 svc0InstrWord) ∗ regsOwn rb' ∗ tpidrOwn dq' tp ∗
            interp (L := AtomSep.IPM.instIpmLogicAtomSep) w.mem ∗
            stdinStream rem ∗ ptsToUninit w.user.2.base w.user.2.len ∗ wand))
        (by rw [emp_sepConj, ← pers_dup effErased]; sep_perm) ?_
      exact Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ effErased_to_channels))
        (by sep_perm)
    · simp only [arm64DitInv, arm64SyscallLeakRes, emp_sepConj]
      have hAllocEq : interp (L := AtomSep.IPM.instIpmLogicAtomSep)
            (w.mem.alloc ⟨.mut, ⟨buf.as64, chunk.length⟩⟩ chunk).1 =
          (interp (L := AtomSep.IPM.instIpmLogicAtomSep) w.mem ∗ ptsTo buf.as64 .full chunk) :=
        interp_alloc_eq (L := AtomSep.IPM.instIpmLogicAtomSep) w.mem ⟨.mut, ⟨buf.as64, chunk.length⟩⟩ chunk
      have hWandUnfold : wand =
          (((interp (L := AtomSep.IPM.instIpmLogicAtomSep) w.mem ∗ ptsTo buf.as64 .full chunk) ∗
            ((effErased ∗ stdinStream (rem.drop n)) ∗
              ptsToUninit (buf.as64 + BitVec.ofNat 64 chunk.length) (w.user.2.len - chunk.length))) -∗
            k (.int .w64 (BitVec.ofNat 64 chunk.length))) := by
        dsimp only [wand, interpWorld, ShallowState.prod, stdinFdState, uninitBufState]
        simp only [arm64_logic_sepConj, ipm_atomsep_sepConj, hChunkEq, hRemAfter]
        rw [show interp (L := arm64V4Arch.logic) _ = _ from hAllocEq]
      rw [hPtsChunk, hUninitAfter, hStdinAfter, hRegAfter]
      refine Entails.trans (Q := ⌜pc' = pc + 4#64⌝ ∗
          ((effectsIgnored ∗ ctTraceIgnored ∗ syscallTraceIgnored ∗ memCreditsUnbounded) ∗
            (tpidrOwn dq' tp ∗ regsOwn { rb' with x0 := BitVec.ofNat 64 chunk.length } ∗
              (wand ∗
                ((interp (L := AtomSep.IPM.instIpmLogicAtomSep) w.mem ∗ ptsTo buf.as64 .full chunk) ∗
                  ((effErased ∗ stdinStream (rem.drop n)) ∗
                    ptsToUninit (buf.as64 + BitVec.ofNat 64 chunk.length) (w.user.2.len - chunk.length)))))))
        (by sep_perm) ?_
      refine sepConj_mono_right _ (Entails.trans (sepConj_elim_right _ _) ?_)
      refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
      rw [hWandUnfold]
      exact sepImp_elim (Entails.refl _)

/-- Shallow `SyscallTransition` for Linux `SYS_write` (`nr = 64`) on fd `1` (`stdoutFdState`)
    reading slice `s` from `w.mem` (`Origins`) and appending `chunk := (w.mem.readSlice s).take n`
    to fd `1` via `FdTable.writeFd`. -/
@[expose] def sysWriteStdoutTransition (s : Slice) :
    SyscallTransition FdTable Arm64.RegWidth where
  nr := 64#64
  pre := fun args w =>
    match args with
    | [fd, buf, cnt, _, _, _] =>
        fd.as64.truncate 32 = 1#32 ∧
        cnt.as64.toNat = s.len ∧
        w.mem.WellSized ∧
        Resolves w.mem.origins buf.as64 s.len s ∧
        (s.len = 0 → buf.as64.toNat ≤ USER_VA_LIMIT) ∧
        ∃ st1, w.user 1#32 = some st1 ∧ st1.closed = false ∧ st1.writable = true ∧
          st1.pos = st1.buf.length
    | _ => False
  step := fun args w =>
    match args with
    | [_, _, cnt, _, _, _] =>
        let n := min cnt.as64.toNat MAX_RW_COUNT
        let chunk := (w.mem.readSlice s).take n
        let (tbl', written) := w.user.writeFd 1#32 chunk
        (.int .w64 (BitVec.ofNat 64 written), ⟨w.mem, tbl'⟩, [])
    | _ => (.int .w64 0#64, w, [])

/-- Kernel-checked soundness of `sysWriteStdoutTransition` against `arm64V4Arch.wpSyscall .erased`. -/
theorem sysWriteStdoutTransition_sound (s : Slice) (tp : BitVec 64) :
    (sysWriteStdoutTransition s).Sound arm64V4Arch .erased { tlsBase := tp } stdoutFdState := by
  intro onExit args w k hPre
  rcases args with _ | ⟨fd, args1⟩; · cases hPre
  rcases args1 with _ | ⟨buf, args2⟩; · cases hPre
  rcases args2 with _ | ⟨cnt, args3⟩; · cases hPre
  rcases args3 with _ | ⟨a3, args4⟩; · cases hPre
  rcases args4 with _ | ⟨a4, args5⟩; · cases hPre
  rcases args5 with _ | ⟨a5, args6⟩; · cases hPre
  cases args6 with
  | cons _ _ => cases hPre
  | nil =>
    rcases hPre with ⟨hfd, hcnt, hws, hres, hzero, st1, hst1, hclosed, hwrite, hpos⟩
    have ⟨_, o, ho, _, hbound, _⟩ := hres
    simp only [sysWriteStdoutTransition, arm64_logic_entails, arm64_logic_sepConj, arm64_logic_sepImp]
    refine arm64V4Arch_wpSyscall_of_reachesEffAt (sc := .write) rfl rfl ?_
    intro onExit' _hSub pc rb' dq' tr hAlign hMatch
    have hNr : rb'.x8 = SYS_WRITE := hMatch.1
    have hX0 : rb'.x0 = fd.as64 := hMatch.2.1 _ rfl
    have hX1 : rb'.x1 = buf.as64 := hMatch.2.2.1 _ rfl
    have hX2 : rb'.x2 = cnt.as64 := hMatch.2.2.2.1 _ rfl
    let bs := w.mem.readSlice s
    have hbsLen : bs.length = s.len := by
      unfold bs MemState.readSlice
      have hblen := hws s.origin o ho
      simp only [List.length_take, List.length_drop, hblen]; omega
    let n := min cnt.as64.toNat MAX_RW_COUNT
    let chunk := bs.take n
    have hChunkLen : chunk.length = n := by
      simp only [chunk, List.length_take, hbsLen, n]; omega
    have hWriteFd : w.user.writeFd 1#32 chunk =
        (w.user.setFd 1#32 (some { st1 with pos := st1.buf.length + chunk.length, buf := st1.buf ++ chunk }),
          chunk.length) := by
      simp only [FdTable.writeFd, FdStream.writeChunk, hst1, hclosed, hwrite, Option.map_some,
        Option.getD_some, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
        hpos, Nat.sub_self, List.replicate_zero, List.take_length, List.append_nil,
        List.drop_eq_nil_of_le (Nat.le_add_right _ _)]
    have hOutBefore : ((w.user 1#32).map FdStream.buf).getD [] = st1.buf := by simp [hst1]
    have hOutAfter : (((w.user.writeFd 1#32 chunk).1 1#32).map FdStream.buf).getD [] =
        st1.buf ++ chunk := by rw [hWriteFd]; simp [setFd_eq]
    have hWrittenEq : (w.user.writeFd 1#32 chunk).2 = n := by rw [hWriteFd, hChunkLen]
    let wand : SepProp :=
      interpWorld (L := arm64V4Arch.logic) stdoutFdState
        ⟨w.mem, (w.user.writeFd 1#32 chunk).1⟩ -∗
      k (.int .w64 (BitVec.ofNat 64 (w.user.writeFd 1#32 chunk).2))
    refine ⟨BitVec.ofNat 64 n, tr, ?_⟩
    have hStep := ReachesEff.step_sys_write_stdout_clamped_eff (onExit := onExit')
      (pc := pc) (rb := rb') (dq := o.kind.dq) (bs := bs) (outBytes := st1.buf)
      hAlign hNr (by rw [hX0]; exact hfd) (by rw [hX2, hcnt, hbsLen])
      effStep_erased_any trivial
      (fun hNil => by rw [hX1]; exact hzero (by rw [← hbsLen, hNil]; rfl))
    have hFocus : interp (L := AtomSep.IPM.instIpmLogicAtomSep) w.mem ⊢
        (ptsTo buf.as64 o.kind.dq bs ∗
          (ptsTo buf.as64 o.kind.dq bs -∗ interp (L := AtomSep.IPM.instIpmLogicAtomSep) w.mem)) :=
      interp_focus_read (L := AtomSep.IPM.instIpmLogicAtomSep) ho hres hws
    have hFramed := ReachesEff.frame
      (effErased ∗ tpidrOwn dq' tp ∗
        (ptsTo buf.as64 o.kind.dq bs -∗ interp (L := AtomSep.IPM.instIpmLogicAtomSep) w.mem) ∗
        wand) hStep
    have hPtsBuf : ptsTo rb'.x1 o.kind.dq bs = ptsTo buf.as64 o.kind.dq bs := by rw [hX1]
    have hMinEq : min bs.length MAX_RW_COUNT = n := by dsimp only [n]; rw [hbsLen, hcnt]
    have hPreW : interpWorld (L := arm64V4Arch.logic) stdoutFdState w =
        (interp (L := AtomSep.IPM.instIpmLogicAtomSep) w.mem ∗ (effErased ∗ stdoutStream st1.buf)) := by
      simp only [interpWorld, stdoutFdState, arm64_logic_sepConj, hOutBefore]
      rfl
    refine ReachesEff.conseq ?_ hFramed (fun pc' => ?_)
    · dsimp only [arm64SyscallSite, arm64SyscallLeakRes]
      rw [hPtsBuf]
      refine Entails.trans (Q := ((interp (L := AtomSep.IPM.instIpmLogicAtomSep) w.mem ∗
            (effErased ∗ stdoutStream st1.buf)) ∗ wand) ∗
          (codeAt pc (leBytes32 svc0InstrWord) ∗ (emp ∗ regsOwn rb' ∗ tpidrOwn dq' tp)))
        (by rw [hPreW]; sep_perm) ?_
      refine Entails.trans (Q := (effErased ∗ effErased) ∗
          interp (L := AtomSep.IPM.instIpmLogicAtomSep) w.mem ∗
          (codeAt pc (leBytes32 svc0InstrWord) ∗ regsOwn rb' ∗ tpidrOwn dq' tp ∗
            stdoutStream st1.buf ∗ wand))
        (by rw [emp_sepConj, ← pers_dup effErased]; sep_perm) ?_
      exact Entails.trans (sepConj_mono (sepConj_mono_left _ effErased_to_channels)
          (sepConj_mono_left _ hFocus)) (by sep_perm)
    · simp only [arm64DitInv, arm64SyscallLeakRes, emp_sepConj]
      have hWandUnfold : wand =
          ((interp (L := AtomSep.IPM.instIpmLogicAtomSep) w.mem ∗
            (effErased ∗ stdoutStream (st1.buf ++ chunk))) -∗
            k (.int .w64 (BitVec.ofNat 64 n))) := by
        dsimp only [wand, interpWorld, stdoutFdState]
        simp only [arm64_logic_sepConj, hOutAfter, hWrittenEq]
        rfl
      rw [hPtsBuf, hMinEq]
      refine Entails.trans (Q := ⌜pc' = pc + 4#64⌝ ∗
          ((effectsIgnored ∗ ctTraceIgnored ∗ syscallTraceIgnored ∗ memCreditsUnbounded) ∗
            (tpidrOwn dq' tp ∗ regsOwn { rb' with x0 := BitVec.ofNat 64 n } ∗
              (wand ∗
                (((ptsTo buf.as64 o.kind.dq bs -∗ interp (L := AtomSep.IPM.instIpmLogicAtomSep) w.mem) ∗
                  ptsTo buf.as64 o.kind.dq bs) ∗
                (effErased ∗ stdoutStream (st1.buf ++ chunk)))))))
        (by sep_perm) ?_
      refine sepConj_mono_right _ (Entails.trans (sepConj_elim_right _ _) ?_)
      refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
      rw [hWandUnfold]
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ (sepImp_elim (Entails.refl _))))
        (sepImp_elim (Entails.refl _))

/-! ## Section 6: Argument-Aware RegionLiftTerm Bridges & Convenience Lemmas -/

/-- `args`-aware variant of `abiCallOk_of_regionLiftTerm_noTpidr_noAllocas`: `pre` receives both
    the outer entry `args` (referenced by `callSpec.post args`) and the region's `args'`,
    allowing `pre args args' w` to equate `args' = args`. -/
theorem abiCallOk_of_regionLiftTerm_noTpidr_noAllocas_args {U : Type}
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {fn : V4Fn} {stSpec : ShallowState U SepProp} {rv : RegionView}
    {pre : List Val → List Val → WorldState U → Prop} {exitPost : List Val → RegionPost U}
    {callSpec : V4CallSpec SepProp}
    (hAlloc : fn.allocas = [])
    (hEntry : rv.entry = fn.entry) (hExits : rv.exits = [])
    (hLower : Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx cc stackNeed flavor fn)
    (hPre : ∀ args, callSpec.pre args ⊢
      ∃ₛ w : WorldState U, ⌜pre args args w⌝ ∗ interpWorld stSpec w)
    (hLift : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
        (callSpec.post args) (callSpec.post args)
        (fun out _ => onExit out) stSpec rv (pre args) (exitPost args)) :
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed callSpec) flavor := by
  refine abiCallOk_of_abiLowerSoundTermNoTpidr_noAllocas hAlloc hLower fun args ab => ?_
  refine Entails.trans (hPre args) (sepExists_elim fun w => pure_sepConj_elim_left fun hPreW => ?_)
  refine Entails.trans (Entails.of_eq (sepConj_emp _).symm)
    (wpFnTerm_of_regionLiftTerm hEntry hExits (hLift args ab) hPreW)

/-- `args`-aware variant of `abiCallOk_of_regionLiftTerm_noTpidrWith` (for functions with
    non-empty `fn.allocas` and an `abPred` alignment/non-wrap predicate). -/
theorem abiCallOk_of_regionLiftTerm_noTpidrWith_args {U : Type}
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop}
    {fn : V4Fn} {stSpec : ShallowState U SepProp} {rv : RegionView}
    {pre : (AllocaId → BitVec 64) → List Val → List Val → WorldState U → Prop}
    {exitPost : (AllocaId → BitVec 64) → List Val → RegionPost U}
    {callSpec : V4CallSpec SepProp}
    (hEntry : rv.entry = fn.entry) (hExits : rv.exits = [])
    (hLower : Arm64AbiLowerSoundTermNoTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fn)
    (hPre : ∀ args ab, abPred ab → (callSpec.pre args ∗ allocaRes fn.allocas ab) ⊢
      ∃ₛ w : WorldState U, ⌜pre ab args args w⌝ ∗ interpWorld stSpec w)
    (hLift : ∀ (args : List Val) (ab : AllocaId → BitVec 64), abPred ab →
      RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
        (fun rets => |==> (allocaRes fn.allocas ab ∗ callSpec.post args rets))
        (fun rets => |==> (allocaRes fn.allocas ab ∗ callSpec.post args rets))
        (fun out _ => onExit out) stSpec rv (pre ab args) (exitPost ab args)) :
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed callSpec) flavor := by
  refine abiCallOk_of_abiLowerSoundTermNoTpidrWith hLower fun args ab hAb => ?_
  refine Entails.trans (hPre args ab hAb) (sepExists_elim fun w => pure_sepConj_elim_left fun hPreW => ?_)
  refine Entails.trans (Entails.of_eq (sepConj_emp _).symm)
    (wpFnTerm_of_regionLiftTerm hEntry hExits (hLift args ab hAb) hPreW)

/-- `interpWorld` on `ShallowState.unit` using `arm64V4Arch.logic` directly. -/
theorem interpWorld_unit_arm64 (w : WorldState Unit) :
    interpWorld (L := arm64V4Arch.logic) (ShallowState.unit (L := arm64V4Arch.logic)) w =
      interp (L := AtomSep.IPM.instIpmLogicAtomSep) w.mem := by
  dsimp only [interpWorld, ShallowState.unit, arm64_logic_sepConj, arm64_logic_emp]
  rw [sepConj_emp]
  rfl

/-- Extract `addr.toNat + bs.length ≤ 2 ^ 64` (`Extent.NoWrap`) from any `ptsTo` assertion. -/
theorem ptsTo_noWrap {addr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} :
    ptsTo addr dq bs ⊢ ⌜addr.toNat + bs.length ≤ 2 ^ 64⌝ ∗ ptsTo addr dq bs := by
  by_cases hne : bs = []
  · subst hne
    exact pure_sepConj_intro_left (by have := addr.isLt; simp; omega) (Entails.refl _)
  · refine Entails.trans (AtomSep.assert_pure_left (ptsTo_va_bound hne)) ?_
    refine pure_sepConj_elim_left fun hVa => pure_sepConj_intro_left ?_ (Entails.refl _)
    have hLim : USER_VA_LIMIT ≤ 2 ^ 64 := by decide
    omega

end

end VerifiedLibraries.Musl.Proofs
