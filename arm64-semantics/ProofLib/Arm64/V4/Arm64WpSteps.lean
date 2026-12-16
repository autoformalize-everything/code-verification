/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
public import ProofLib.Arm64.V4.Arm64V4Arch
public import ProofLib.Arm64.V4.Arm64ErasedBridges
public import ProofLib.Core.V4.WP.Refinement
import ProofLib.Core.V4.WP.Algebra
import ProofLib.Sep.Tactics

/-!
# AArch64 Erased-Mode V4 WP Stepping Lemmas & Pure-Step Tactics (`ProofLib.Arm64.V4.Arm64WpSteps`)

- **Layer / Role**: Untrusted AArch64 ProofLib V4 proof-ergonomics layer (`Role::Proof`, `0` TCB).
- **Purpose**: Provides O(N) erased-mode (`LeakModel.erased`) stepping rules for `arm64V4Arch`
  over `wpBlockTerm`, `wpOps`, and `wpTerm`, plus syntactically guarded pure-op stepping tactics
  (`wp_pure_step`, `wp_pure_steps`) that evaluate each `Op.pure` into a shallow canonical `Val`
  before consing onto `env` so long straight-line blocks avoid quadratic term blowup.
-/

set_option autoImplicit false

namespace ProofLib.Arm64.V4

open _root_.Arm64 AtomSep AtomSep.IPM ProofLib.V4

public section

/-! ## 1. Basic-Block, Empty-List, & Read-Ownership Helpers -/

section

variable {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
  {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}

/-- Unfold one basic block of `wpBlockTerm` in `.erased` mode. -/
theorem wpBlockTerm_step_erased {fn : V4Fn} {post tailPost : List Val → SepProp}
    {blkId : BlockId} {args : List Val} {blk : V4Block} {P : SepProp}
    (hBlk : fn.blocks[blkId]? = some blk)
    (hBody : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit blk.ops args.reverse fun env' =>
      wpTerm arm64V4Arch .erased envCtx blkId
        (wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit)
        post tailPost blk.term env') :
    P ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit blkId args := by
  have hStep : P ⊢ wpBlockStep arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit
      (wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit) blkId args := by
    change P ⊢ match fn.blocks[blkId]? with
      | none => ⌜False⌝
      | some b => emp ∗ wpOps arm64V4Arch .erased envCtx cfg ab onExit b.ops args.reverse fun env' =>
          wpTerm arm64V4Arch .erased envCtx blkId
            (wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit)
            post tailPost b.term env'
    rw [hBlk]; exact Entails.trans hBody (Entails.of_eq (emp_sepConj _).symm)
  exact Entails.trans hStep
    (wpBlockTerm_unfold arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit blkId args)

/-- Close `wpOps []` directly into its continuation. -/
theorem wpOps_nil_erased {env : List Val} {k : List Val → SepProp} {P : SepProp}
    (h : P ⊢ k env) : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit [] env k := h

/-- Evaluate a leading prefix of `Op.pure` operations in one structural pass. -/
@[expose] def evalPurePrefix (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tlsBase : BitVec 64) : List Op → List Val → List Val × List Op
  | Op.pure pop argVars :: rest, env =>
      evalPurePrefix symAddr ab tlsBase rest
        (evalCorePureOp symAddr ab tlsBase pop (envGetList env argVars) :: env)
  | ops, env => (env, ops)

/-- Readable byte-slice ownership at `addr` with an existential `Dfrac`, dual to `wpWritable`. -/
@[expose] def wpReadable (addr : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  ∃ₛ dq : Dfrac, ptsTo addr dq bs

/-- Pack any `ptsTo addr dq bs` (`.full`, `.discarded`, or fractional) into `wpReadable`. -/
theorem wpReadable_of_ptsTo (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    ptsTo addr dq bs ⊢ wpReadable addr bs :=
  sepExists_intro (fun dq' => ptsTo addr dq' bs) dq

/-- Direct `Arm64AbiLowerSoundTermTpidr → AbiCallOk` bridge when the persistent context `ctx`
    already supplies `tpidrOwn .discarded tp`, delegating to `Bridges`. -/
theorem abiCallOk_of_abiLowerSoundTermTpidr_ctx
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    [SepPersistent ctx] {tp : BitVec 64} (hTp : ctx ⊢ tpidrOwn .discarded tp)
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {fn : V4Fn} {spec : V4CallSpec SepProp}
    (hLower : Arm64AbiLowerSoundTermTpidr onExit entry ctx envCtx cc stackNeed flavor fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      (spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun out _ => onExit out) args) :
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed spec) flavor :=
  Bridges.abiCallOk_of_abiLowerSoundTermTpidr_ctx hTp hLower hWp

/-- Direct `Arm64AbiLowerSoundTermTpidrWith → AbiCallOk` bridge when `tpidrOwn .discarded tp` is
    passed existentially in `pre`, delegating to `Bridges`. -/
theorem abiCallOk_of_abiLowerSoundTermTpidrWith_tpidrPre
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    [SepPersistent ctx] {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat}
    {flavor : AbiFlavor} {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    {spec : V4CallSpec SepProp}
    (hLower : Arm64AbiLowerSoundTermTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fn)
    (hWp : ∀ (tp : BitVec 64) (args : List Val) (ab : AllocaId → BitVec 64),
      abPred ab →
      (spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun out _ => onExit out) args) :
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpecTpidrPre cc stackNeed spec) flavor :=
  Bridges.abiCallOk_of_abiLowerSoundTermTpidrWith_tpidrPre hLower hWp

/-- Lift `wpFnTerm` + `Arm64AbiLowerSoundTermTpidrWithEnv` into `AbiCallOk` with existential
    `tpidrOwn .discarded tp` in `pre`. -/
theorem abiCallOk_of_abiLowerSoundTermTpidrWithEnv_tpidrPre
    {onExit : AsmCore.Process.ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    [SepPersistent ctx] {envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn} {spec : V4CallSpec SepProp}
    (hLower : Arm64AbiLowerSoundTermTpidrWithEnv onExit entry ctx envCtx cc stackNeed flavor abPred fn)
    (hWp : ∀ (tp : BitVec 64) (args : List Val) (ab : AllocaId → BitVec 64),
      abPred ab →
      (spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased (envCtx ab) { tlsBase := tp } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> spec.post args rets)
          (fun out _ => onExit out) args) :
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpecTpidrPre cc stackNeed spec) flavor := by
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  dsimp only [V4CallSpec.toAbiSpecTpidrPre] at hcap ⊢
  refine Reaches.mono_pre
    (P' := ∃ₛ tp : BitVec 64,
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre (readCallConvArgs cc rb)) ∗
      tpidrOwn .discarded tp)
    ?_ (Reaches.exists_left fun tp => ?_)
  · refine Entails.trans
      (Q := (∃ₛ tp : BitVec 64, tpidrOwn .discarded tp) ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre (readCallConvArgs cc rb)))
      (by sep_perm) ?_
    refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _)) ?_
    exact sepExists_mono fun tp => by sep_perm
  · obtain ⟨ab, hAb, hReach⟩ := hLower tp rb cap (spec.post (readCallConvArgs cc rb))
      (spec.post (readCallConvArgs cc rb)) hsp hcap
    have hCurried : spec.pre (readCallConvArgs cc rb) ⊢
        (allocaRes fn.allocas ab -∗
          wpFnTerm arm64V4Arch .erased (envCtx ab) { tlsBase := tp } fn ab
            (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post (readCallConvArgs cc rb) rets))
            (fun rets => |==> spec.post (readCallConvArgs cc rb) rets)
            (fun out _ => onExit out) (readCallConvArgs cc rb)) :=
      sepImp_intro (hWp tp (readCallConvArgs cc rb) ab hAb)
    refine Reaches.conseq ?_ (fun pc' => ?_) hReach
    · exact sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ hCurried)))
    · refine Entails.trans (sepConj_elim_left _ _) ?_
      refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
      exact sepOr_elim (Entails.refl _) (Entails.refl _)

end

/-! ## 2. Cons-List `wpOps` Stepping (Pure, Load, Store, Call, & Raw ISA Islands) -/

section

variable {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
  {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
  {rest : List Op} {env : List Val} {k : List Val → SepProp} {P : SepProp}

/-- Step a single `Op.pure` under `wpOps` in `.erased` mode. -/
theorem wpOps_cons_pure_erased {op : CorePureOp} {argVars : List VarId}
    (h : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (evalCorePureOp envCtx.symAddr ab cfg.tlsBase op (envGetList env argVars) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.pure op argVars :: rest) env k :=
  Entails.trans h (Entails.of_eq
    (wpOp_pure_erased_eq arm64V4Arch envCtx cfg ab onExit op argVars env
      (fun env' => wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env' k)).symm)

/-- Step a single `Op.pure` after evaluating it to `v`, avoiding nested `evalCorePureOp` thunks. -/
theorem wpOps_cons_pure_val_erased {op : CorePureOp} {argVars : List VarId} {v : Val}
    (hv : evalCorePureOp envCtx.symAddr ab cfg.tlsBase op (envGetList env argVars) = v)
    (h : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (v :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.pure op argVars :: rest) env k :=
  wpOps_cons_pure_erased (hv ▸ h)

/-- O(1) erased-mode step for `Op.pure (.const w v)`. -/
theorem wpOps_cons_const_erased {w : W} {v : BitVec w.bits} {argVars : List VarId}
    (h : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int w v :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.pure (.const w v) argVars :: rest) env k := h

/-- O(1) erased-mode step for `Op.pure (.const128 v)`. -/
theorem wpOps_cons_const128_erased {v : BitVec 128} {argVars : List VarId}
    (h : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.v128 v :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.pure (.const128 v) argVars :: rest) env k := h

/-- O(1) erased-mode step for `Op.pure (.constBool b)`. -/
theorem wpOps_cons_constBool_erased {b : Bool} {argVars : List VarId}
    (h : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.bool b :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.pure (.constBool b) argVars :: rest) env k := h

/-- O(1) erased-mode step for `Op.pure (.symAddr sym addend)`. -/
theorem wpOps_cons_symAddr_erased {sym : SymId} {addend : Int} {argVars : List VarId}
    (h : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.int .w64 (envCtx.symAddr sym + BitVec.ofInt 64 addend) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit
      (Op.pure (.symAddr sym addend) argVars :: rest) env k := h

/-- O(1) erased-mode step for `Op.pure (.allocaAddr slot off)`. -/
theorem wpOps_cons_allocaAddr_erased {slot : AllocaId} {off : Int} {argVars : List VarId}
    (h : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.int .w64 (ab slot + BitVec.ofInt 64 off) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit
      (Op.pure (.allocaAddr slot off) argVars :: rest) env k := h

/-- O(1) erased-mode step for `Op.pure .tlsBase`. -/
theorem wpOps_cons_tlsBase_erased {argVars : List VarId}
    (h : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w64 cfg.tlsBase :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.pure .tlsBase argVars :: rest) env k := h

/-- Collapse an entire leading prefix of `Op.pure` operations under `wpOps` in one step. -/
theorem wpOps_skipPure_erased {ops : List Op}
    (h : let res := evalPurePrefix envCtx.symAddr ab cfg.tlsBase ops env
         P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit res.2 res.1 k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit ops env k := by
  induction ops generalizing env with
  | nil => exact h
  | cons op rest ih =>
    cases op with | pure _ _ => exact wpOps_cons_pure_erased (ih h) | _ => exact h

/-- Step `Op.load` from a `ptsTo` slice of arbitrary permission `dq` (`.full`, `.discarded`, or
    fractional) in `.erased` mode. -/
theorem wpOps_cons_load_erased {w : MemW} {addrVar : VarId} {addr : BitVec 64} {dq : Dfrac}
    {bs : List (BitVec 8)} (hAddr : (envGet env addrVar).as64 = addr) (hLen : bs.length = w.bytes)
    (hRest : (P ∗ ptsTo addr dq bs) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (Val.decodeLE w bs :: env) k) :
    (ptsTo addr dq bs ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.load w addrVar :: rest) env k := by
  have hIntro : (emp ∗ (ptsTo (envGet env addrVar).as64 dq bs ∗ P)) ⊢
      wpOp arm64V4Arch .erased envCtx cfg ab onExit (.load w addrVar) env
        (fun env' => wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env' k) :=
    wpOp_load_intro arm64V4Arch .erased envCtx cfg ab onExit w addrVar env
      (fun env' => wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env' k) dq bs hLen (P := P)
      (by rw [hAddr]; exact hRest)
  rw [hAddr, emp_sepConj] at hIntro; exact hIntro

/-- Step `Op.load` with a pre-evaluated decoded value `v` (`Val.decodeLE w bs = v`). -/
theorem wpOps_cons_load_val_erased {w : MemW} {addrVar : VarId} {addr : BitVec 64} {dq : Dfrac}
    {bs : List (BitVec 8)} {v : Val}
    (hAddr : (envGet env addrVar).as64 = addr) (hLen : bs.length = w.bytes)
    (hVal : Val.decodeLE w bs = v)
    (hRest : (P ∗ ptsTo addr dq bs) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (v :: env) k) :
    (ptsTo addr dq bs ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.load w addrVar :: rest) env k :=
  wpOps_cons_load_erased hAddr hLen (hVal ▸ hRest)

/-- Specialization of `wpOps_cons_load_erased` for exclusive `.full` ownership. -/
theorem wpOps_cons_load_full_erased {w : MemW} {addrVar : VarId} {addr : BitVec 64}
    {bs : List (BitVec 8)} (hAddr : (envGet env addrVar).as64 = addr) (hLen : bs.length = w.bytes)
    (hRest : (P ∗ ptsTo addr .full bs) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (Val.decodeLE w bs :: env) k) :
    (ptsTo addr .full bs ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.load w addrVar :: rest) env k :=
  wpOps_cons_load_erased hAddr hLen hRest

/-- Specialization of `wpOps_cons_load_erased` for persistent `.discarded` ownership. -/
theorem wpOps_cons_load_discarded_erased {w : MemW} {addrVar : VarId} {addr : BitVec 64}
    {bs : List (BitVec 8)} (hAddr : (envGet env addrVar).as64 = addr) (hLen : bs.length = w.bytes)
    (hRest : (P ∗ ptsTo addr .discarded bs) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (Val.decodeLE w bs :: env) k) :
    (ptsTo addr .discarded bs ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.load w addrVar :: rest) env k :=
  wpOps_cons_load_erased hAddr hLen hRest

/-- Step `Op.load` from an abstract `wpReadable addr bs` slice without fixing its `Dfrac`. -/
theorem wpOps_cons_load_readable_erased {w : MemW} {addrVar : VarId} {addr : BitVec 64}
    {bs : List (BitVec 8)} (hAddr : (envGet env addrVar).as64 = addr) (hLen : bs.length = w.bytes)
    (hRest : (P ∗ wpReadable addr bs) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (Val.decodeLE w bs :: env) k) :
    (wpReadable addr bs ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.load w addrVar :: rest) env k :=
  Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _)) (sepExists_elim fun dq =>
    wpOps_cons_load_erased hAddr hLen
      (Entails.trans (sepConj_mono (Entails.refl P) (wpReadable_of_ptsTo addr dq bs)) hRest))

/-- Step a single atomic load `Op.loadAtm` from a `ptsTo` slice in `.erased` mode. -/
theorem wpOps_cons_loadAtm_erased {w : MemW} {ord : AtomOrd} {addrVar : VarId} {addr : BitVec 64}
    {dq : Dfrac} {bs : List (BitVec 8)}
    (hAddr : (envGet env addrVar).as64 = addr) (hLen : bs.length = w.bytes)
    (hRest : (P ∗ ptsTo addr dq bs) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (Val.decodeLE w bs :: env) k) :
    (ptsTo addr dq bs ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.loadAtm w ord addrVar :: rest) env k := by
  refine Entails.trans ?_ (Entails.of_eq
    (wpOp_loadAtm_erased_eq arm64V4Arch envCtx cfg ab onExit w ord addrVar env
      (fun env' => wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env' k)).symm)
  rw [hAddr]
  refine Entails.trans ?_ (sepExists_intro _ dq)
  refine Entails.trans ?_ (sepExists_intro _ bs)
  exact pure_sepConj_intro_left hLen (sepConj_mono (Entails.refl _) (sepImp_intro hRest))

/-- Step `Op.store` into an initialized `ptsTo addr .full oldBs` in `.erased` mode. -/
theorem wpOps_cons_store_full_erased {w : MemW} {addrVar valVar : VarId} {addr : BitVec 64}
    {oldBs : List (BitVec 8)} (hAddr : (envGet env addrVar).as64 = addr) (hLen : oldBs.length = w.bytes)
    (hRest : (P ∗ ptsTo addr .full (Val.encodeLE w (envGet env valVar))) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (ptsTo addr .full oldBs ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.store w addrVar valVar :: rest) env k := by
  have hIntro : (emp ∗ (ptsTo (envGet env addrVar).as64 .full oldBs ∗ P)) ⊢
      wpOp arm64V4Arch .erased envCtx cfg ab onExit (.store w addrVar valVar) env
        (fun env' => wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env' k) :=
    wpOp_store_intro_full arm64V4Arch .erased envCtx cfg ab onExit w addrVar valVar env
      (fun env' => wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env' k) oldBs hLen (P := P)
      (by rw [hAddr]; exact hRest)
  rw [hAddr, emp_sepConj] at hIntro; exact hIntro

/-- Step `Op.store` into uninitialized `ptsToUninit addr w.bytes` in `.erased` mode. -/
theorem wpOps_cons_store_uninit_erased {w : MemW} {addrVar valVar : VarId} {addr : BitVec 64}
    (hAddr : (envGet env addrVar).as64 = addr)
    (hRest : (P ∗ ptsTo addr .full (Val.encodeLE w (envGet env valVar))) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (ptsToUninit addr w.bytes ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.store w addrVar valVar :: rest) env k := by
  have hIntro : (emp ∗ (ptsToUninit (envGet env addrVar).as64 w.bytes ∗ P)) ⊢
      wpOp arm64V4Arch .erased envCtx cfg ab onExit (.store w addrVar valVar) env
        (fun env' => wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env' k) :=
    wpOp_store_intro_uninit arm64V4Arch .erased envCtx cfg ab onExit w addrVar valVar env
      (fun env' => wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env' k) (P := P)
      (by rw [hAddr]; exact hRest)
  rw [hAddr, emp_sepConj] at hIntro; exact hIntro

/-- General basic-update (`|==>`) step for `Op.store` in `.erased` mode, enabling ghost merging
    of overlapping initialized and uninitialized ranges into `wpWritable` before storing. -/
theorem wpOps_cons_store_bupd_erased {w : MemW} {addrVar valVar : VarId} {addr : BitVec 64}
    (hAddr : (envGet env addrVar).as64 = addr)
    (hBupd : P ⊢ |==> (wpWritable AtomSep.IPM.instIpmLogicAtomSep addr w.bytes ∗
      (ptsTo addr .full (Val.encodeLE w (envGet env valVar)) -∗
        wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k))) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.store w addrVar valVar :: rest) env k := by
  refine Entails.trans (by rw [hAddr]; exact hBupd) (Entails.of_eq
    (wpOp_store_erased_eq arm64V4Arch envCtx cfg ab onExit w addrVar valVar env
      (fun env' => wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env' k)).symm)

/-- Framed `|==>` store step into uninitialized ownership. -/
theorem wpOps_cons_store_bupd_uninit_erased {w : MemW} {addrVar valVar : VarId} {F : SepProp}
    {addr : BitVec 64} (hAddr : (envGet env addrVar).as64 = addr)
    (hBupd : P ⊢ |==> (ptsToUninit addr w.bytes ∗ F))
    (hRest : (F ∗ ptsTo addr .full (Val.encodeLE w (envGet env valVar))) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.store w addrVar valVar :: rest) env k :=
  wpOps_cons_store_bupd_erased hAddr
    (Entails.trans hBupd (bupd_mono (sepConj_mono (sepOr_intro_left _ _) (sepImp_intro hRest))))

/-- Step a single direct `Op.call` in `.erased` mode using `envCtx.calls`. -/
theorem wpOps_cons_call_erased {sym : SymId} {cc : CallConvId} {argVars : List VarId}
    {spec : V4CallSpec SepProp} (hCall : envCtx.calls sym cc spec)
    (hRest : ∀ retVals : List Val, (P ∗ spec.post (envGetList env argVars) retVals) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (retVals.reverse ++ env) k) :
    (spec.pre (envGetList env argVars) ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.call sym cc argVars :: rest) env k :=
  wpOp_call_intro arm64V4Arch .erased envCtx cfg ab onExit sym cc argVars env
    (fun env' => wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env' k) spec hCall hRest

/-- Step a single indirect `Op.callInd` in `.erased` mode using `envCtx.callsInd`. -/
theorem wpOps_cons_callInd_erased {targetVar : VarId} {cc : CallConvId} {argVars : List VarId}
    {tgt : BitVec 64} {spec : V4CallSpec SepProp}
    (hTgt : (envGet env targetVar).as64 = tgt) (hCall : envCtx.callsInd tgt cc spec)
    (hRest : ∀ retVals : List Val, (P ∗ spec.post (envGetList env argVars) retVals) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (retVals.reverse ++ env) k) :
    (spec.pre (envGetList env argVars) ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.callInd targetVar cc argVars :: rest) env k := by
  refine Entails.trans ?_ (Entails.of_eq
    (wpOp_callInd_erased_eq arm64V4Arch envCtx cfg ab onExit targetVar cc argVars env
      (fun env' => wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env' k)).symm)
  rw [hTgt]
  refine Entails.trans ?_ (sepExists_intro _ spec)
  exact pure_sepConj_intro_left hCall
    (sepConj_mono (Entails.refl _) (sepForall_intro fun r => sepImp_intro (hRest r)))

/-- Generic erased-mode step for any `Op.isaRaw id argVars` registered in `arm64RawTable`. -/
theorem wpOps_cons_isaRaw_erased {id : RawId} {eff : RawEffect} {timing : RawTiming}
    {retTys : List Ty} {argVars : List VarId}
    (hTab : arm64RawTable id = some (eff, timing, retTys))
    (hRest : ∀ outs : List Val,
      arm64RawRel cfg id (envGetList env argVars) outs → outs.length = retTys.length →
      P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (outs.reverse ++ env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.isaRaw id argVars :: rest) env k := by
  refine Entails.trans ?_ (Entails.of_eq
    (wpOp_isaRaw_erased_eq arm64V4Arch envCtx cfg ab onExit id eff timing retTys argVars env
      (fun env' => wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env' k)
      (by rw [arm64V4Arch_rawTable]; exact hTab)).symm)
  refine sepForall_intro fun outs => sepImp_intro
    (Entails.trans (Entails.of_eq (sepConj_comm _ _)) (pure_sepConj_elim_left fun ⟨hRel, hLen⟩ => ?_))
  rw [arm64V4Arch_rawRel] at hRel; exact hRest outs hRel hLen

/-- Deterministic single-output specialization of `wpOps_cons_isaRaw_erased`. -/
theorem wpOps_cons_isaRaw_det1_erased {id : RawId} {eff : RawEffect} {timing : RawTiming}
    {retTy : Ty} {argVars : List VarId} {outVal : Val}
    (hTab : arm64RawTable id = some (eff, timing, [retTy]))
    (hDet : ∀ outs : List Val, arm64RawRel cfg id (envGetList env argVars) outs → outs = [outVal])
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (outVal :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.isaRaw id argVars :: rest) env k :=
  wpOps_cons_isaRaw_erased hTab fun outs hRel _ => by rw [hDet outs hRel]; exact hRest

/-- Deterministic 4-output specialization of `wpOps_cons_isaRaw_erased` (e.g. `FCMP` / `FCCMP`). -/
theorem wpOps_cons_isaRaw_det4_erased {id : RawId} {eff : RawEffect} {timing : RawTiming}
    {t1 t2 t3 t4 : Ty} {argVars : List VarId} {o1 o2 o3 o4 : Val}
    (hTab : arm64RawTable id = some (eff, timing, [t1, t2, t3, t4]))
    (hDet : ∀ outs : List Val, arm64RawRel cfg id (envGetList env argVars) outs →
      outs = [o1, o2, o3, o4])
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (o4 :: o3 :: o2 :: o1 :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.isaRaw id argVars :: rest) env k :=
  wpOps_cons_isaRaw_erased hTab fun outs hRel _ => by rw [hDet outs hRel]; exact hRest

/-- Step `Op.isaRaw 10 [v1, v2]` (`UMULH`) in `.erased` mode. -/
theorem wpOps_cons_umulh_erased {v1 v2 : VarId} {vn vm : BitVec 64}
    (hIns : envGetList env [v1, v2] = [.int .w64 vn, .int .w64 vm])
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.int .w64 (((vn.zeroExtend 128 * vm.zeroExtend 128) >>> 64).truncate 64) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.isaRaw 10 [v1, v2] :: rest) env k :=
  wpOps_cons_isaRaw_det1_erased (id := 10) (eff := .pureDet) (timing := .ditSafe) (retTy := .int .w64)
    rfl (fun outs h => by rw [hIns] at h; rcases (arm64RawRel_umulh cfg _ outs).mp h with ⟨_, _, ⟨⟩, hO⟩; exact hO) hRest

/-- Step `Op.isaRaw 9 [v1, v2]` (`SMULH`) in `.erased` mode. -/
theorem wpOps_cons_smulh_erased {v1 v2 : VarId} {vn vm : BitVec 64}
    (hIns : envGetList env [v1, v2] = [.int .w64 vn, .int .w64 vm])
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.int .w64 (((vn.signExtend 128 * vm.signExtend 128) >>> 64).truncate 64) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.isaRaw 9 [v1, v2] :: rest) env k :=
  wpOps_cons_isaRaw_det1_erased (id := 9) (eff := .pureDet) (timing := .ditSafe) (retTy := .int .w64)
    rfl (fun outs h => by rw [hIns] at h; rcases (arm64RawRel_smulh cfg _ outs).mp h with ⟨_, _, ⟨⟩, hO⟩; exact hO) hRest

/-- Step `Op.isaRaw 7 [v1, v2]` (`FDIV Dd, Dn, Dm`) in `.erased` mode. -/
theorem wpOps_cons_fdivF64_erased {v1 v2 : VarId} {vn vm : BitVec 128}
    (hIns : envGetList env [v1, v2] = [.v128 vn, .v128 vm])
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.v128 ((evalFp2Op64 0b0001#4 (vn.truncate 64) (vm.truncate 64)).zeroExtend 128) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.isaRaw 7 [v1, v2] :: rest) env k :=
  wpOps_cons_isaRaw_det1_erased (id := 7) (eff := .pureDet) (timing := .varTime) (retTy := .v128)
    rfl (fun outs h => by rw [hIns] at h; rcases (arm64RawRel_fdivF64 cfg _ outs).mp h with ⟨_, _, ⟨⟩, hO⟩; exact hO) hRest

/-- Step `Op.isaRaw 8 [v]` (`FSQRT Dd, Dn`) in `.erased` mode. -/
theorem wpOps_cons_fsqrtF64_erased {v : VarId} {vn : BitVec 128}
    (hIns : envGetList env [v] = [.v128 vn])
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.v128 ((evalFp1Op64 0b000011#6 (vn.truncate 64)).zeroExtend 128) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.isaRaw 8 [v] :: rest) env k :=
  wpOps_cons_isaRaw_det1_erased (id := 8) (eff := .pureDet) (timing := .varTime) (retTy := .v128)
    rfl (fun outs h => by rw [hIns] at h; rcases (arm64RawRel_fsqrtF64 cfg _ outs).mp h with ⟨_, ⟨⟩, hO⟩; exact hO) hRest

/-- Step `Op.isaRaw 0x121 [v1, v2]` (`FMUL Dd, Dn, Dm`) in `.erased` mode. -/
theorem wpOps_cons_fmulF64_erased {v1 v2 : VarId} {vn vm : BitVec 128}
    (hIns : envGetList env [v1, v2] = [.v128 vn, .v128 vm])
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.v128 ((evalFp2Op64 0b0000#4 (vn.truncate 64) (vm.truncate 64)).zeroExtend 128) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.isaRaw 0x121 [v1, v2] :: rest) env k :=
  wpOps_cons_isaRaw_det1_erased (id := 0x121) (eff := .pureDet) (timing := .varTime) (retTy := .v128)
    rfl (fun outs h => by rw [hIns] at h; rcases (arm64RawRel_fmulF64 cfg _ outs).mp h with ⟨_, _, ⟨⟩, hO⟩; exact hO) hRest

/-- Step `Op.isaRaw 0x119 [v]` (`FNEG Dd, Dn`) in `.erased` mode. -/
theorem wpOps_cons_fnegF64_erased {v : VarId} {vn : BitVec 128}
    (hIns : envGetList env [v] = [.v128 vn])
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.v128 ((evalFp1Op64 0b000010#6 (vn.truncate 64)).zeroExtend 128) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.isaRaw 0x119 [v] :: rest) env k :=
  wpOps_cons_isaRaw_det1_erased (id := 0x119) (eff := .pureDet) (timing := .varTime) (retTy := .v128)
    rfl (fun outs h => by rw [hIns] at h; rcases (arm64RawRel_fnegF64 cfg _ outs).mp h with ⟨_, ⟨⟩, hO⟩; exact hO) hRest

/-- Step `Op.isaRaw 0x11f [v]` (`UCVTF Dd, Xn`) in `.erased` mode. -/
theorem wpOps_cons_ucvtfF64U64_erased {v : VarId} {x : BitVec 64}
    (hIns : envGetList env [v] = [.int .w64 x])
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.v128 ((evalIntToFp64_64 true x).zeroExtend 128) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.isaRaw 0x11f [v] :: rest) env k :=
  wpOps_cons_isaRaw_det1_erased (id := 0x11f) (eff := .pureDet) (timing := .varTime) (retTy := .v128)
    rfl (fun outs h => by rw [hIns] at h; rcases (arm64RawRel_ucvtfF64U64 cfg _ outs).mp h with ⟨_, ⟨⟩, hO⟩; exact hO) hRest

/-- Step `Op.isaRaw 0x110 [v]` (`FMOV Wd, Sn`) in `.erased` mode. -/
theorem wpOps_cons_fmovWFromS_erased {v : VarId} {vn : BitVec 128}
    (hIns : envGetList env [v] = [.v128 vn])
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.int .w64 ((vn.truncate 32).zeroExtend 64) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.isaRaw 0x110 [v] :: rest) env k :=
  wpOps_cons_isaRaw_det1_erased (id := 0x110) (eff := .pureDet) (timing := .varTime) (retTy := .int .w64)
    rfl (fun outs h => by
      have hS := (arm64RawRel_of_ge_0x100 cfg (by decide) _ outs).mp h; rw [hIns] at hS
      rcases (arm64RawSimdRel_fmovWFromS_iff _ outs).mp hS with ⟨_, ⟨⟩, hO⟩; exact hO) hRest

/-- Step `Op.isaRaw 0x111 [v]` (`FMOV Xd, Dn`) in `.erased` mode. -/
theorem wpOps_cons_fmovXFromD_erased {v : VarId} {vn : BitVec 128}
    (hIns : envGetList env [v] = [.v128 vn])
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.int .w64 (vn.truncate 64) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.isaRaw 0x111 [v] :: rest) env k :=
  wpOps_cons_isaRaw_det1_erased (id := 0x111) (eff := .pureDet) (timing := .varTime) (retTy := .int .w64)
    rfl (fun outs h => by
      have hS := (arm64RawRel_of_ge_0x100 cfg (by decide) _ outs).mp h; rw [hIns] at hS
      rcases (arm64RawSimdRel_fmovXFromD_iff _ outs).mp hS with ⟨_, ⟨⟩, hO⟩; exact hO) hRest

/-- Step `Op.isaRaw 0x102 [v]` (`scalarToV128 .w32`) in `.erased` mode. -/
theorem wpOps_cons_scalar32ToV128_erased {v : VarId} {x : BitVec 32}
    (hIns : envGetList env [v] = [.int .w32 x])
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.v128 (x.zeroExtend 128) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.isaRaw 0x102 [v] :: rest) env k :=
  wpOps_cons_isaRaw_det1_erased (id := 0x102) (eff := .pureDet) (timing := .ditSafe) (retTy := .v128)
    rfl (fun outs h => by
      have hS := (arm64RawRel_of_ge_0x100 cfg (by decide) _ outs).mp h; rw [hIns] at hS
      rcases (arm64RawSimdRel_scalarToV128_iff .w32 _ outs).mp hS with ⟨_, ⟨⟩, hO⟩; exact hO) hRest

/-- Step `Op.isaRaw 0x103 [v]` (`scalarToV128 .w64`) in `.erased` mode. -/
theorem wpOps_cons_scalar64ToV128_erased {v : VarId} {x : BitVec 64}
    (hIns : envGetList env [v] = [.int .w64 x])
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.v128 (x.zeroExtend 128) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.isaRaw 0x103 [v] :: rest) env k :=
  wpOps_cons_isaRaw_det1_erased (id := 0x103) (eff := .pureDet) (timing := .ditSafe) (retTy := .v128)
    rfl (fun outs h => by
      have hS := (arm64RawRel_of_ge_0x100 cfg (by decide) _ outs).mp h; rw [hIns] at hS
      rcases (arm64RawSimdRel_scalarToV128_iff .w64 _ outs).mp hS with ⟨_, ⟨⟩, hO⟩; exact hO) hRest

/-- Step `Op.isaRaw 0x127 []` (`FMOV Sd/Dd, wzr/xzr`) in `.erased` mode. -/
theorem wpOps_cons_fmovZero_erased
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.v128 0#128 :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit
      (Op.isaRaw SimdRawKey.fmovZero.toRawId [] :: rest) env k :=
  wpOps_cons_isaRaw_det1_erased (eff := .pureDet) (timing := .varTime) (retTy := .v128)
    rfl (fun outs h => ((arm64RawRel_fmovZero cfg [] outs).mp h).2) hRest

/-- Step `Op.isaRaw 0x128 [v]` (`FMOV Vd.D[1], xzr`) in `.erased` mode. -/
theorem wpOps_cons_fmovVD1Zero_erased {v : VarId} {vd : BitVec 128}
    (hIns : envGetList env [v] = [.v128 vd])
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.v128 (0#64 ++ vd.truncate 64) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit
      (Op.isaRaw SimdRawKey.fmovVD1Zero.toRawId [v] :: rest) env k :=
  wpOps_cons_isaRaw_det1_erased (eff := .pureDet) (timing := .varTime) (retTy := .v128)
    rfl (fun outs h => by rw [hIns] at h; rcases (arm64RawRel_fmovVD1Zero cfg _ outs).mp h with ⟨_, ⟨⟩, hO⟩; exact hO) hRest

/-- Step `Op.isaRaw (fmovImm isF64 imm8) []` (`FMOV Sd/Dd, #imm8`) in `.erased` mode. -/
theorem wpOps_cons_fmovImm_erased (isF64 : Bool) (imm8 : BitVec 8)
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.v128 (if isF64 then (vfpExpandImm64 imm8).zeroExtend 128
              else (vfpExpandImm32 imm8).zeroExtend 128) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit
      (Op.isaRaw (SimdRawKey.fmovImm isF64 imm8).toRawId [] :: rest) env k :=
  wpOps_cons_isaRaw_det1_erased (eff := .pureDet) (timing := .varTime) (retTy := .v128)
    (by simp [arm64RawTable_of_ge_0x100 (SimdRawKey.toRawId_ge_0x100 _), arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId])
    (fun outs h => ((arm64RawRel_fmovImm cfg isF64 imm8 [] outs).mp h).2) hRest

/-- Step `Op.isaRaw 0x129 [v]` (`FABS Sd, Sn`) in `.erased` mode. -/
theorem wpOps_cons_fabsF32_erased {v : VarId} {vn : BitVec 128}
    (hIns : envGetList env [v] = [.v128 vn])
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.v128 ((evalFp1Op32 0b000001#6 (vn.truncate 32)).zeroExtend 128) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit
      (Op.isaRaw SimdRawKey.fabsF32.toRawId [v] :: rest) env k :=
  wpOps_cons_isaRaw_det1_erased (eff := .pureDet) (timing := .varTime) (retTy := .v128)
    rfl (fun outs h => by rw [hIns] at h; rcases (arm64RawRel_fabsF32 cfg _ outs).mp h with ⟨_, ⟨⟩, hO⟩; exact hO) hRest

/-- Step `Op.isaRaw 0x12a [v]` (`FABS Dd, Dn`) in `.erased` mode. -/
theorem wpOps_cons_fabsF64_erased {v : VarId} {vn : BitVec 128}
    (hIns : envGetList env [v] = [.v128 vn])
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.v128 ((evalFp1Op64 0b000001#6 (vn.truncate 64)).zeroExtend 128) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit
      (Op.isaRaw SimdRawKey.fabsF64.toRawId [v] :: rest) env k :=
  wpOps_cons_isaRaw_det1_erased (eff := .pureDet) (timing := .varTime) (retTy := .v128)
    rfl (fun outs h => by rw [hIns] at h; rcases (arm64RawRel_fabsF64 cfg _ outs).mp h with ⟨_, ⟨⟩, hO⟩; exact hO) hRest

/-- Step `Op.isaRaw 0x122 [v]` (`FNEG Sd, Sn`) in `.erased` mode. -/
theorem wpOps_cons_fnegF32_erased {v : VarId} {vn : BitVec 128}
    (hIns : envGetList env [v] = [.v128 vn])
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.v128 ((evalFp1Op32 0b000010#6 (vn.truncate 32)).zeroExtend 128) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.isaRaw 0x122 [v] :: rest) env k :=
  wpOps_cons_isaRaw_det1_erased (id := 0x122) (eff := .pureDet) (timing := .varTime) (retTy := .v128)
    rfl (fun outs h => by rw [hIns] at h; rcases (arm64RawRel_fnegF32 cfg _ outs).mp h with ⟨_, ⟨⟩, hO⟩; exact hO) hRest

/-- Step `Op.isaRaw 0x12b [v]` (`FSQRT Sd, Sn`) in `.erased` mode. -/
theorem wpOps_cons_fsqrtF32_erased {v : VarId} {vn : BitVec 128}
    (hIns : envGetList env [v] = [.v128 vn])
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.v128 ((evalFp1Op32 0b000011#6 (vn.truncate 32)).zeroExtend 128) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit
      (Op.isaRaw SimdRawKey.fsqrtF32.toRawId [v] :: rest) env k :=
  wpOps_cons_isaRaw_det1_erased (eff := .pureDet) (timing := .varTime) (retTy := .v128)
    rfl (fun outs h => by rw [hIns] at h; rcases (arm64RawRel_fsqrtF32 cfg _ outs).mp h with ⟨_, ⟨⟩, hO⟩; exact hO) hRest

/-- Step `Op.isaRaw 0x12c [v]` (`FCVT Dd, Sn`) in `.erased` mode. -/
theorem wpOps_cons_fcvt32To64_erased {v : VarId} {vn : BitVec 128}
    (hIns : envGetList env [v] = [.v128 vn])
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.v128 ((evalFpCvt32To64 (vn.truncate 32)).zeroExtend 128) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit
      (Op.isaRaw SimdRawKey.fcvt32To64.toRawId [v] :: rest) env k :=
  wpOps_cons_isaRaw_det1_erased (eff := .pureDet) (timing := .varTime) (retTy := .v128)
    rfl (fun outs h => by rw [hIns] at h; rcases (arm64RawRel_fcvt32To64 cfg _ outs).mp h with ⟨_, ⟨⟩, hO⟩; exact hO) hRest

/-- Step `Op.isaRaw 0x12d [v]` (`FCVT Sd, Dn`) in `.erased` mode. -/
theorem wpOps_cons_fcvt64To32_erased {v : VarId} {vn : BitVec 128}
    (hIns : envGetList env [v] = [.v128 vn])
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.v128 ((evalFpCvt64To32 (vn.truncate 64)).zeroExtend 128) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit
      (Op.isaRaw SimdRawKey.fcvt64To32.toRawId [v] :: rest) env k :=
  wpOps_cons_isaRaw_det1_erased (eff := .pureDet) (timing := .varTime) (retTy := .v128)
    rfl (fun outs h => by rw [hIns] at h; rcases (arm64RawRel_fcvt64To32 cfg _ outs).mp h with ⟨_, ⟨⟩, hO⟩; exact hO) hRest

/-- Step `Op.isaRaw 0x120 [v1, v2]` (`FMUL Sd, Sn, Sm`) in `.erased` mode. -/
theorem wpOps_cons_fmulF32_erased {v1 v2 : VarId} {vn vm : BitVec 128}
    (hIns : envGetList env [v1, v2] = [.v128 vn, .v128 vm])
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.v128 ((evalFp2Op32 0b0000#4 (vn.truncate 32) (vm.truncate 32)).zeroExtend 128) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.isaRaw 0x120 [v1, v2] :: rest) env k :=
  wpOps_cons_isaRaw_det1_erased (id := 0x120) (eff := .pureDet) (timing := .varTime) (retTy := .v128)
    rfl (fun outs h => by rw [hIns] at h; rcases (arm64RawRel_fmulF32 cfg _ outs).mp h with ⟨_, _, ⟨⟩, hO⟩; exact hO) hRest

/-- Step `Op.isaRaw 0x123 [v1, v2]` (`FADD Dd, Dn, Dm`) in `.erased` mode. -/
theorem wpOps_cons_faddF64_erased {v1 v2 : VarId} {vn vm : BitVec 128}
    (hIns : envGetList env [v1, v2] = [.v128 vn, .v128 vm])
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.v128 ((evalFp2Op64 0b0010#4 (vn.truncate 64) (vm.truncate 64)).zeroExtend 128) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.isaRaw 0x123 [v1, v2] :: rest) env k :=
  wpOps_cons_isaRaw_det1_erased (id := 0x123) (eff := .pureDet) (timing := .varTime) (retTy := .v128)
    rfl (fun outs h => by rw [hIns] at h; rcases (arm64RawRel_faddF64 cfg _ outs).mp h with ⟨_, _, ⟨⟩, hO⟩; exact hO) hRest

/-- Step `Op.isaRaw 0x124 [v1, v2]` (`FSUB Dd, Dn, Dm`) in `.erased` mode. -/
theorem wpOps_cons_fsubF64_erased {v1 v2 : VarId} {vn vm : BitVec 128}
    (hIns : envGetList env [v1, v2] = [.v128 vn, .v128 vm])
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.v128 ((evalFp2Op64 0b0011#4 (vn.truncate 64) (vm.truncate 64)).zeroExtend 128) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.isaRaw 0x124 [v1, v2] :: rest) env k :=
  wpOps_cons_isaRaw_det1_erased (id := 0x124) (eff := .pureDet) (timing := .varTime) (retTy := .v128)
    rfl (fun outs h => by rw [hIns] at h; rcases (arm64RawRel_fsubF64 cfg _ outs).mp h with ⟨_, _, ⟨⟩, hO⟩; exact hO) hRest

/-- Step `Op.isaRaw (fp2Op isF64 opcode) [v1, v2]` (`FDIV`/`FADD`/`FSUB`/`FMAX`/`FMIN`/`FMAXNM`/
    `FMINNM`/`FNMUL`, F32/F64) in `.erased` mode. -/
theorem wpOps_cons_fp2Op_erased (isF64 : Bool) (opcode : BitVec 4)
    (hv : fp2OpValid opcode = true) {v1 v2 : VarId} {vn vm : BitVec 128}
    (hIns : envGetList env [v1, v2] = [.v128 vn, .v128 vm])
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.v128 (if isF64 then (evalFp2Op64 opcode (vn.truncate 64) (vm.truncate 64)).zeroExtend 128
              else (evalFp2Op32 opcode (vn.truncate 32) (vm.truncate 32)).zeroExtend 128) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit
      (Op.isaRaw (SimdRawKey.fp2Op isF64 opcode).toRawId [v1, v2] :: rest) env k :=
  wpOps_cons_isaRaw_det1_erased (eff := .pureDet) (timing := .varTime) (retTy := .v128)
    (by simp [arm64RawTable_of_ge_0x100 (SimdRawKey.toRawId_ge_0x100 _), arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, hv])
    (fun outs h => by rw [hIns] at h; rcases (arm64RawRel_fp2Op cfg isF64 opcode hv _ outs).mp h with ⟨_, _, ⟨⟩, hO⟩; exact hO) hRest

/-- Step `Op.isaRaw (fp3Op isF64 o1 o0) [v1, v2, v3]` (`FMADD`/`FMSUB`/`FNMADD`/`FNMSUB`,
    F32/F64) in `.erased` mode. -/
theorem wpOps_cons_fp3Op_erased (isF64 o1 o0 : Bool) {v1 v2 v3 : VarId} {vn vm va : BitVec 128}
    (hIns : envGetList env [v1, v2, v3] = [.v128 vn, .v128 vm, .v128 va])
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.v128 (if isF64 then (evalFp3Op64 o1 o0 (vn.truncate 64) (vm.truncate 64) (va.truncate 64)).zeroExtend 128
              else (evalFp3Op32 o1 o0 (vn.truncate 32) (vm.truncate 32) (va.truncate 32)).zeroExtend 128) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit
      (Op.isaRaw (SimdRawKey.fp3Op isF64 o1 o0).toRawId [v1, v2, v3] :: rest) env k :=
  wpOps_cons_isaRaw_det1_erased (eff := .pureDet) (timing := .varTime) (retTy := .v128)
    (by simp [arm64RawTable_of_ge_0x100 (SimdRawKey.toRawId_ge_0x100 _), arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId])
    (fun outs h => by rw [hIns] at h; rcases (arm64RawRel_fp3Op cfg isF64 o1 o0 _ outs).mp h with ⟨_, _, _, ⟨⟩, hO⟩; exact hO) hRest

/-- Step `Op.isaRaw 0x1ac [v1, v2]` (`FABD Sd, Sn, Sm`) in `.erased` mode. -/
theorem wpOps_cons_fabdF32_erased {v1 v2 : VarId} {vn vm : BitVec 128}
    (hIns : envGetList env [v1, v2] = [.v128 vn, .v128 vm])
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.v128 ((fpAbs32 (fpSub32 (vn.truncate 32) (vm.truncate 32))).zeroExtend 128) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit
      (Op.isaRaw SimdRawKey.fabdF32.toRawId [v1, v2] :: rest) env k :=
  wpOps_cons_isaRaw_det1_erased (eff := .pureDet) (timing := .varTime) (retTy := .v128)
    rfl (fun outs h => by rw [hIns] at h; rcases (arm64RawRel_fabdF32 cfg _ outs).mp h with ⟨_, _, ⟨⟩, hO⟩; exact hO) hRest

/-- Step `Op.isaRaw 0x1ad [v1, v2]` (`FABD Dd, Dn, Dm`) in `.erased` mode. -/
theorem wpOps_cons_fabdF64_erased {v1 v2 : VarId} {vn vm : BitVec 128}
    (hIns : envGetList env [v1, v2] = [.v128 vn, .v128 vm])
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.v128 ((fpAbs64 (fpSub64 (vn.truncate 64) (vm.truncate 64))).zeroExtend 128) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit
      (Op.isaRaw SimdRawKey.fabdF64.toRawId [v1, v2] :: rest) env k :=
  wpOps_cons_isaRaw_det1_erased (eff := .pureDet) (timing := .varTime) (retTy := .v128)
    rfl (fun outs h => by rw [hIns] at h; rcases (arm64RawRel_fabdF64 cfg _ outs).mp h with ⟨_, _, ⟨⟩, hO⟩; exact hO) hRest

/-- Step `Op.isaRaw (frintF32 opc3) [v]` (`FRINT{N,P,M,Z,A,X,I} Sd, Sn`) in `.erased` mode. -/
theorem wpOps_cons_frintF32_erased (opc3 : BitVec 3) (hv : frintF64Valid opc3 = true)
    {v : VarId} {vn : BitVec 128}
    (hIns : envGetList env [v] = [.v128 vn])
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.v128 ((evalFp1Op32 (0b001000#6 ||| opc3.zeroExtend 6) (vn.truncate 32)).zeroExtend 128) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit
      (Op.isaRaw (SimdRawKey.frintF32 opc3).toRawId [v] :: rest) env k :=
  wpOps_cons_isaRaw_det1_erased (eff := .pureDet) (timing := .varTime) (retTy := .v128)
    (by simp [arm64RawTable_of_ge_0x100 (SimdRawKey.toRawId_ge_0x100 _), arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, hv])
    (fun outs h => by rw [hIns] at h; rcases (arm64RawRel_frintF32 cfg opc3 hv _ outs).mp h with ⟨_, ⟨⟩, hO⟩; exact hO) hRest

/-- Step `Op.isaRaw (frintF64 opc3) [v]` (`FRINT{N,P,M,Z,A,X,I} Dd, Dn`) in `.erased` mode. -/
theorem wpOps_cons_frintF64_erased (opc3 : BitVec 3) (hv : frintF64Valid opc3 = true)
    {v : VarId} {vn : BitVec 128}
    (hIns : envGetList env [v] = [.v128 vn])
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.v128 ((evalFp1Op64 (0b001000#6 ||| opc3.zeroExtend 6) (vn.truncate 64)).zeroExtend 128) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit
      (Op.isaRaw (SimdRawKey.frintF64 opc3).toRawId [v] :: rest) env k :=
  wpOps_cons_isaRaw_det1_erased (eff := .pureDet) (timing := .varTime) (retTy := .v128)
    (by simp [arm64RawTable_of_ge_0x100 (SimdRawKey.toRawId_ge_0x100 _), arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, hv])
    (fun outs h => by rw [hIns] at h; rcases (arm64RawRel_frintF64 cfg opc3 hv _ outs).mp h with ⟨_, ⟨⟩, hO⟩; exact hO) hRest

/-- Step `Op.isaRaw (fcmpF32 false signalNaN) [v1, v2]` (`FCMP`/`FCMPE Sn, Sm`) in `.erased` mode. -/
theorem wpOps_cons_fcmpF32_reg_erased (signalNaN : Bool) {v1 v2 : VarId} {vn vm : BitVec 128}
    (hIns : envGetList env [v1, v2] = [.v128 vn, .v128 vm])
    (hRest : let ps := evalFpCmp32 signalNaN (vn.truncate 32) (vm.truncate 32)
      P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
        (.bool ps.v :: .bool ps.c :: .bool ps.z :: .bool ps.n :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit
      (Op.isaRaw (SimdRawKey.fcmpF32 false signalNaN).toRawId [v1, v2] :: rest) env k :=
  wpOps_cons_isaRaw_det4_erased (eff := .pureDet) (timing := .varTime)
    (t1 := .bool) (t2 := .bool) (t3 := .bool) (t4 := .bool)
    (by simp [arm64RawTable_of_ge_0x100 (SimdRawKey.toRawId_ge_0x100 _), arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId])
    (fun outs h => by rw [hIns] at h; rcases (arm64RawRel_fcmpF32_reg cfg signalNaN _ outs).mp h with ⟨_, _, ⟨⟩, hO⟩; exact hO) hRest

/-- Step `Op.isaRaw (fcmpF32 true signalNaN) [v]` (`FCMP`/`FCMPE Sn, #0.0`) in `.erased` mode. -/
theorem wpOps_cons_fcmpF32_zero_erased (signalNaN : Bool) {v : VarId} {vn : BitVec 128}
    (hIns : envGetList env [v] = [.v128 vn])
    (hRest : let ps := evalFpCmp32 signalNaN (vn.truncate 32) 0#32
      P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
        (.bool ps.v :: .bool ps.c :: .bool ps.z :: .bool ps.n :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit
      (Op.isaRaw (SimdRawKey.fcmpF32 true signalNaN).toRawId [v] :: rest) env k :=
  wpOps_cons_isaRaw_det4_erased (eff := .pureDet) (timing := .varTime)
    (t1 := .bool) (t2 := .bool) (t3 := .bool) (t4 := .bool)
    (by simp [arm64RawTable_of_ge_0x100 (SimdRawKey.toRawId_ge_0x100 _), arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId])
    (fun outs h => by rw [hIns] at h; rcases (arm64RawRel_fcmpF32_zero cfg signalNaN _ outs).mp h with ⟨_, ⟨⟩, hO⟩; exact hO) hRest

/-- Step `Op.isaRaw (fcmpF64 false signalNaN) [v1, v2]` (`FCMP`/`FCMPE Dn, Dm`) in `.erased` mode. -/
theorem wpOps_cons_fcmpF64_reg_erased (signalNaN : Bool) {v1 v2 : VarId} {vn vm : BitVec 128}
    (hIns : envGetList env [v1, v2] = [.v128 vn, .v128 vm])
    (hRest : let ps := evalFpCmp64 signalNaN (vn.truncate 64) (vm.truncate 64)
      P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
        (.bool ps.v :: .bool ps.c :: .bool ps.z :: .bool ps.n :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit
      (Op.isaRaw (SimdRawKey.fcmpF64 false signalNaN).toRawId [v1, v2] :: rest) env k :=
  wpOps_cons_isaRaw_det4_erased (eff := .pureDet) (timing := .varTime)
    (t1 := .bool) (t2 := .bool) (t3 := .bool) (t4 := .bool)
    (by simp [arm64RawTable_of_ge_0x100 (SimdRawKey.toRawId_ge_0x100 _), arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId])
    (fun outs h => by rw [hIns] at h; rcases (arm64RawRel_fcmpF64_reg cfg signalNaN _ outs).mp h with ⟨_, _, ⟨⟩, hO⟩; exact hO) hRest

/-- Step `Op.isaRaw (fcmpF64 true signalNaN) [v]` (`FCMP`/`FCMPE Dn, #0.0`) in `.erased` mode. -/
theorem wpOps_cons_fcmpF64_zero_erased (signalNaN : Bool) {v : VarId} {vn : BitVec 128}
    (hIns : envGetList env [v] = [.v128 vn])
    (hRest : let ps := evalFpCmp64 signalNaN (vn.truncate 64) 0#64
      P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
        (.bool ps.v :: .bool ps.c :: .bool ps.z :: .bool ps.n :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit
      (Op.isaRaw (SimdRawKey.fcmpF64 true signalNaN).toRawId [v] :: rest) env k :=
  wpOps_cons_isaRaw_det4_erased (eff := .pureDet) (timing := .varTime)
    (t1 := .bool) (t2 := .bool) (t3 := .bool) (t4 := .bool)
    (by simp [arm64RawTable_of_ge_0x100 (SimdRawKey.toRawId_ge_0x100 _), arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId])
    (fun outs h => by rw [hIns] at h; rcases (arm64RawRel_fcmpF64_zero cfg signalNaN _ outs).mp h with ⟨_, ⟨⟩, hO⟩; exact hO) hRest

/-- Step `Op.isaRaw (fccmp isF64 cond signalNaN nzcv) [v1, v2, n, z, c, v]` (`FCCMP`/`FCCMPE`,
    F32/F64) in `.erased` mode. -/
theorem wpOps_cons_fccmp_erased (isF64 : Bool) (cond : BitVec 4) (signalNaN : Bool)
    (nzcv : BitVec 4) {v1 v2 vN vZ vC vV : VarId} {vn vm : BitVec 128} {fn fz fc fv : Bool}
    (hIns : envGetList env [v1, v2, vN, vZ, vC, vV] =
      [.v128 vn, .v128 vm, .bool fn, .bool fz, .bool fc, .bool fv])
    (hRest :
      let curPs : PState := { n := fn, z := fz, c := fc, v := fv }
      let ps :=
        if ConditionHolds (CondCode.ofBits cond) curPs then
          if isF64 then evalFpCmp64 signalNaN (vn.truncate 64) (vm.truncate 64)
          else evalFpCmp32 signalNaN (vn.truncate 32) (vm.truncate 32)
        else PState.ofBits4 nzcv
      P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
        (.bool ps.v :: .bool ps.c :: .bool ps.z :: .bool ps.n :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit
      (Op.isaRaw (SimdRawKey.fccmp isF64 cond signalNaN nzcv).toRawId [v1, v2, vN, vZ, vC, vV] :: rest) env k :=
  wpOps_cons_isaRaw_det4_erased (eff := .pureDet) (timing := .varTime)
    (t1 := .bool) (t2 := .bool) (t3 := .bool) (t4 := .bool)
    (by simp [arm64RawTable_of_ge_0x100 (SimdRawKey.toRawId_ge_0x100 _), arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId])
    (fun outs h => by
      rw [hIns] at h
      rcases (arm64RawRel_fccmp cfg isF64 cond signalNaN nzcv _ outs).mp h with
        ⟨_, _, _, _, _, _, ⟨⟩, hO⟩
      exact hO) hRest

/-- Step `Op.isaRaw 0x12e [v]` (`SCVTF Sd, Wn`) in `.erased` mode. -/
theorem wpOps_cons_scvtfF32S32_erased {v : VarId} {x : BitVec 64}
    (hIns : envGetList env [v] = [.int .w64 x])
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.v128 ((evalIntToFp32_32 false (x.truncate 32)).zeroExtend 128) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit
      (Op.isaRaw SimdRawKey.scvtfF32S32.toRawId [v] :: rest) env k :=
  wpOps_cons_isaRaw_det1_erased (eff := .pureDet) (timing := .varTime) (retTy := .v128)
    rfl (fun outs h => by rw [hIns] at h; rcases (arm64RawRel_scvtfF32S32 cfg _ outs).mp h with ⟨_, ⟨⟩, hO⟩; exact hO) hRest

/-- Step `Op.isaRaw 0x12f [v]` (`SCVTF Sd, Xn`) in `.erased` mode. -/
theorem wpOps_cons_scvtfF32S64_erased {v : VarId} {x : BitVec 64}
    (hIns : envGetList env [v] = [.int .w64 x])
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.v128 ((evalIntToFp32_64 false x).zeroExtend 128) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit
      (Op.isaRaw SimdRawKey.scvtfF32S64.toRawId [v] :: rest) env k :=
  wpOps_cons_isaRaw_det1_erased (eff := .pureDet) (timing := .varTime) (retTy := .v128)
    rfl (fun outs h => by rw [hIns] at h; rcases (arm64RawRel_scvtfF32S64 cfg _ outs).mp h with ⟨_, ⟨⟩, hO⟩; exact hO) hRest

/-- Step `Op.isaRaw 0x125 [v]` (`SCVTF Dd, Wn`) in `.erased` mode. -/
theorem wpOps_cons_scvtfF64S32_erased {v : VarId} {x : BitVec 64}
    (hIns : envGetList env [v] = [.int .w64 x])
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.v128 ((evalIntToFp64_32 false (x.truncate 32)).zeroExtend 128) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.isaRaw 0x125 [v] :: rest) env k :=
  wpOps_cons_isaRaw_det1_erased (id := 0x125) (eff := .pureDet) (timing := .varTime) (retTy := .v128)
    rfl (fun outs h => by rw [hIns] at h; rcases (arm64RawRel_scvtfF64S32 cfg _ outs).mp h with ⟨_, ⟨⟩, hO⟩; exact hO) hRest

/-- Step `Op.isaRaw 0x126 [v]` (`SCVTF Dd, Xn`) in `.erased` mode. -/
theorem wpOps_cons_scvtfF64S64_erased {v : VarId} {x : BitVec 64}
    (hIns : envGetList env [v] = [.int .w64 x])
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.v128 ((evalIntToFp64_64 false x).zeroExtend 128) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.isaRaw 0x126 [v] :: rest) env k :=
  wpOps_cons_isaRaw_det1_erased (id := 0x126) (eff := .pureDet) (timing := .varTime) (retTy := .v128)
    rfl (fun outs h => by rw [hIns] at h; rcases (arm64RawRel_scvtfF64S64 cfg _ outs).mp h with ⟨_, ⟨⟩, hO⟩; exact hO) hRest

/-- Step `Op.isaRaw 0x11c [v]` (`UCVTF Sd, Wn`) in `.erased` mode. -/
theorem wpOps_cons_ucvtfF32U32_erased {v : VarId} {x : BitVec 64}
    (hIns : envGetList env [v] = [.int .w64 x])
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.v128 ((evalIntToFp32_32 true (x.truncate 32)).zeroExtend 128) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.isaRaw 0x11c [v] :: rest) env k :=
  wpOps_cons_isaRaw_det1_erased (id := 0x11c) (eff := .pureDet) (timing := .varTime) (retTy := .v128)
    rfl (fun outs h => by rw [hIns] at h; rcases (arm64RawRel_ucvtfF32U32 cfg _ outs).mp h with ⟨_, ⟨⟩, hO⟩; exact hO) hRest

/-- Step `Op.isaRaw 0x11d [v]` (`UCVTF Sd, Xn`) in `.erased` mode. -/
theorem wpOps_cons_ucvtfF32U64_erased {v : VarId} {x : BitVec 64}
    (hIns : envGetList env [v] = [.int .w64 x])
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.v128 ((evalIntToFp32_64 true x).zeroExtend 128) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.isaRaw 0x11d [v] :: rest) env k :=
  wpOps_cons_isaRaw_det1_erased (id := 0x11d) (eff := .pureDet) (timing := .varTime) (retTy := .v128)
    rfl (fun outs h => by rw [hIns] at h; rcases (arm64RawRel_ucvtfF32U64 cfg _ outs).mp h with ⟨_, ⟨⟩, hO⟩; exact hO) hRest

/-- Step `Op.isaRaw 0x11e [v]` (`UCVTF Dd, Wn`) in `.erased` mode. -/
theorem wpOps_cons_ucvtfF64U32_erased {v : VarId} {x : BitVec 64}
    (hIns : envGetList env [v] = [.int .w64 x])
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.v128 ((evalIntToFp64_32 true (x.truncate 32)).zeroExtend 128) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.isaRaw 0x11e [v] :: rest) env k :=
  wpOps_cons_isaRaw_det1_erased (id := 0x11e) (eff := .pureDet) (timing := .varTime) (retTy := .v128)
    rfl (fun outs h => by rw [hIns] at h; rcases (arm64RawRel_ucvtfF64U32 cfg _ outs).mp h with ⟨_, ⟨⟩, hO⟩; exact hO) hRest

/-- Step `Op.isaRaw (fcvtIntF32 sf unsigned rmode) [v]` (`FCVT{N,P,M,Z}{S,U} Wd/Xd, Sn`) in
    `.erased` mode. -/
theorem wpOps_cons_fcvtIntF32_erased (sf unsigned : Bool) (rmode : BitVec 2)
    {v : VarId} {vn : BitVec 128}
    (hIns : envGetList env [v] = [.v128 vn])
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.int .w64 (if sf then evalFpToInt64_32 unsigned rmode (vn.truncate 32)
                  else (evalFpToInt32_32 unsigned rmode (vn.truncate 32)).zeroExtend 64) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit
      (Op.isaRaw (SimdRawKey.fcvtIntF32 sf unsigned rmode).toRawId [v] :: rest) env k :=
  wpOps_cons_isaRaw_det1_erased (eff := .pureDet) (timing := .varTime) (retTy := .int .w64)
    (by simp [arm64RawTable_of_ge_0x100 (SimdRawKey.toRawId_ge_0x100 _), arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId])
    (fun outs h => by rw [hIns] at h; rcases (arm64RawRel_fcvtIntF32 cfg sf unsigned rmode _ outs).mp h with ⟨_, ⟨⟩, hO⟩; exact hO) hRest

/-- Step `Op.isaRaw (fcvtIntF64 sf unsigned rmode) [v]` (`FCVT{N,P,M,Z}{S,U} Wd/Xd, Dn`) in
    `.erased` mode. -/
theorem wpOps_cons_fcvtIntF64_erased (sf unsigned : Bool) (rmode : BitVec 2)
    {v : VarId} {vn : BitVec 128}
    (hIns : envGetList env [v] = [.v128 vn])
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.int .w64 (if sf then evalFpToInt64_64 unsigned rmode (vn.truncate 64)
                  else (evalFpToInt32_64 unsigned rmode (vn.truncate 64)).zeroExtend 64) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit
      (Op.isaRaw (SimdRawKey.fcvtIntF64 sf unsigned rmode).toRawId [v] :: rest) env k :=
  wpOps_cons_isaRaw_det1_erased (eff := .pureDet) (timing := .varTime) (retTy := .int .w64)
    (by simp [arm64RawTable_of_ge_0x100 (SimdRawKey.toRawId_ge_0x100 _), arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId])
    (fun outs h => by rw [hIns] at h; rcases (arm64RawRel_fcvtIntF64 cfg sf unsigned rmode _ outs).mp h with ⟨_, ⟨⟩, hO⟩; exact hO) hRest

/-- Step `Op.isaRaw (fcvta isF64 sf unsigned) [v]` (`FCVTA{S,U} Wd/Xd, Sn/Dn`) in `.erased` mode. -/
theorem wpOps_cons_fcvta_erased (isF64 sf unsigned : Bool) {v : VarId} {vn : BitVec 128}
    (hIns : envGetList env [v] = [.v128 vn])
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.int .w64
        (if isF64 then
           if sf then evalFpToIntRound64_64 unsigned .RNA 0 (vn.truncate 64)
           else (evalFpToIntRound32_64 unsigned .RNA 0 (vn.truncate 64)).zeroExtend 64
         else
           if sf then evalFpToIntRound64_32 unsigned .RNA 0 (vn.truncate 32)
           else (evalFpToIntRound32_32 unsigned .RNA 0 (vn.truncate 32)).zeroExtend 64) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit
      (Op.isaRaw (SimdRawKey.fcvta isF64 sf unsigned).toRawId [v] :: rest) env k :=
  wpOps_cons_isaRaw_det1_erased (eff := .pureDet) (timing := .varTime) (retTy := .int .w64)
    (by simp [arm64RawTable_of_ge_0x100 (SimdRawKey.toRawId_ge_0x100 _), arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId])
    (fun outs h => by rw [hIns] at h; rcases (arm64RawRel_fcvta cfg isF64 sf unsigned _ outs).mp h with ⟨_, ⟨⟩, hO⟩; exact hO) hRest

/-- Step `Op.isaRaw (fpFixedToF32 sf unsigned scale) [v]` (`SCVTF`/`UCVTF Sd, Wn/Xn, #fbits`) in
    `.erased` mode. -/
theorem wpOps_cons_fpFixedToF32_erased (sf unsigned : Bool) (scale : BitVec 6)
    (hv : fpFixedConvScaleValid sf scale = true) {v : VarId} {x : BitVec 64}
    (hIns : envGetList env [v] = [.int .w64 x])
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.v128 ((if sf then evalFixedToFp32_64 unsigned (64 - scale.toNat) x
               else evalFixedToFp32_32 unsigned (64 - scale.toNat) (x.truncate 32)).zeroExtend 128) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit
      (Op.isaRaw (SimdRawKey.fpFixedToF32 sf unsigned scale).toRawId [v] :: rest) env k :=
  wpOps_cons_isaRaw_det1_erased (eff := .pureDet) (timing := .varTime) (retTy := .v128)
    (by simp [arm64RawTable_of_ge_0x100 (SimdRawKey.toRawId_ge_0x100 _), arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, hv])
    (fun outs h => by rw [hIns] at h; rcases (arm64RawRel_fpFixedToF32 cfg sf unsigned scale hv _ outs).mp h with ⟨_, ⟨⟩, hO⟩; exact hO) hRest

/-- Step `Op.isaRaw (fpFixedToF64 sf unsigned scale) [v]` (`SCVTF`/`UCVTF Dd, Wn/Xn, #fbits`) in
    `.erased` mode. -/
theorem wpOps_cons_fpFixedToF64_erased (sf unsigned : Bool) (scale : BitVec 6)
    (hv : fpFixedConvScaleValid sf scale = true) {v : VarId} {x : BitVec 64}
    (hIns : envGetList env [v] = [.int .w64 x])
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.v128 ((if sf then evalFixedToFp64_64 unsigned (64 - scale.toNat) x
               else evalFixedToFp64_32 unsigned (64 - scale.toNat) (x.truncate 32)).zeroExtend 128) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit
      (Op.isaRaw (SimdRawKey.fpFixedToF64 sf unsigned scale).toRawId [v] :: rest) env k :=
  wpOps_cons_isaRaw_det1_erased (eff := .pureDet) (timing := .varTime) (retTy := .v128)
    (by simp [arm64RawTable_of_ge_0x100 (SimdRawKey.toRawId_ge_0x100 _), arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, hv])
    (fun outs h => by rw [hIns] at h; rcases (arm64RawRel_fpFixedToF64 cfg sf unsigned scale hv _ outs).mp h with ⟨_, ⟨⟩, hO⟩; exact hO) hRest

/-- Step `Op.isaRaw (fcvtzFixedF32 sf unsigned scale) [v]` (`FCVTZ{S,U} Wd/Xd, Sn, #fbits`) in
    `.erased` mode. -/
theorem wpOps_cons_fcvtzFixedF32_erased (sf unsigned : Bool) (scale : BitVec 6)
    (hv : fpFixedConvScaleValid sf scale = true) {v : VarId} {vn : BitVec 128}
    (hIns : envGetList env [v] = [.v128 vn])
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.int .w64
        (if sf then evalFpToIntRound64_32 unsigned .RTZ (64 - scale.toNat) (vn.truncate 32)
         else (evalFpToIntRound32_32 unsigned .RTZ (64 - scale.toNat) (vn.truncate 32)).zeroExtend 64) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit
      (Op.isaRaw (SimdRawKey.fcvtzFixedF32 sf unsigned scale).toRawId [v] :: rest) env k :=
  wpOps_cons_isaRaw_det1_erased (eff := .pureDet) (timing := .varTime) (retTy := .int .w64)
    (by simp [arm64RawTable_of_ge_0x100 (SimdRawKey.toRawId_ge_0x100 _), arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, hv])
    (fun outs h => by rw [hIns] at h; rcases (arm64RawRel_fcvtzFixedF32 cfg sf unsigned scale hv _ outs).mp h with ⟨_, ⟨⟩, hO⟩; exact hO) hRest

/-- Step `Op.isaRaw (fcvtzFixedF64 sf unsigned scale) [v]` (`FCVTZ{S,U} Wd/Xd, Dn, #fbits`) in
    `.erased` mode. -/
theorem wpOps_cons_fcvtzFixedF64_erased (sf unsigned : Bool) (scale : BitVec 6)
    (hv : fpFixedConvScaleValid sf scale = true) {v : VarId} {vn : BitVec 128}
    (hIns : envGetList env [v] = [.v128 vn])
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.int .w64
        (if sf then evalFpToIntRound64_64 unsigned .RTZ (64 - scale.toNat) (vn.truncate 64)
         else (evalFpToIntRound32_64 unsigned .RTZ (64 - scale.toNat) (vn.truncate 64)).zeroExtend 64) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit
      (Op.isaRaw (SimdRawKey.fcvtzFixedF64 sf unsigned scale).toRawId [v] :: rest) env k :=
  wpOps_cons_isaRaw_det1_erased (eff := .pureDet) (timing := .varTime) (retTy := .int .w64)
    (by simp [arm64RawTable_of_ge_0x100 (SimdRawKey.toRawId_ge_0x100 _), arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId, hv])
    (fun outs h => by rw [hIns] at h; rcases (arm64RawRel_fcvtzFixedF64 cfg sf unsigned scale hv _ outs).mp h with ⟨_, ⟨⟩, hO⟩; exact hO) hRest

/-- Step `Op.isaRaw (simdIntToFpScalar unsigned is64) [v]` (AdvSIMD scalar `SCVTF`/`UCVTF`
    `Sd, Sn` / `Dd, Dn`) in `.erased` mode. -/
theorem wpOps_cons_simdIntToFpScalar_erased (unsigned is64 : Bool) {v : VarId} {vn : BitVec 128}
    (hIns : envGetList env [v] = [.v128 vn])
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.v128 (if is64 then (evalIntToFp64_64 unsigned (vn.truncate 64)).zeroExtend 128
              else (evalIntToFp32_32 unsigned (vn.truncate 32)).zeroExtend 128) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit
      (Op.isaRaw (SimdRawKey.simdIntToFpScalar unsigned is64).toRawId [v] :: rest) env k :=
  wpOps_cons_isaRaw_det1_erased (eff := .pureDet) (timing := .varTime) (retTy := .v128)
    (by simp [arm64RawTable_of_ge_0x100 (SimdRawKey.toRawId_ge_0x100 _), arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId])
    (fun outs h => by rw [hIns] at h; rcases (arm64RawRel_simdIntToFpScalar cfg unsigned is64 _ outs).mp h with ⟨_, ⟨⟩, hO⟩; exact hO) hRest

/-- Step `Op.isaRaw (simdFpToIntScalar unsigned is64) [v]` (AdvSIMD scalar `FCVTZS`/`FCVTZU`
    `Sd, Sn` / `Dd, Dn`) in `.erased` mode. -/
theorem wpOps_cons_simdFpToIntScalar_erased (unsigned is64 : Bool) {v : VarId} {vn : BitVec 128}
    (hIns : envGetList env [v] = [.v128 vn])
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.v128 (if is64 then (evalFpToInt64_64 unsigned 0b11#2 (vn.truncate 64)).zeroExtend 128
              else (evalFpToInt32_32 unsigned 0b11#2 (vn.truncate 32)).zeroExtend 128) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit
      (Op.isaRaw (SimdRawKey.simdFpToIntScalar unsigned is64).toRawId [v] :: rest) env k :=
  wpOps_cons_isaRaw_det1_erased (eff := .pureDet) (timing := .varTime) (retTy := .v128)
    (by simp [arm64RawTable_of_ge_0x100 (SimdRawKey.toRawId_ge_0x100 _), arm64RawSimdTable, SimdRawKey.ofRawId?_toRawId])
    (fun outs h => by rw [hIns] at h; rcases (arm64RawRel_simdFpToIntScalar cfg unsigned is64 _ outs).mp h with ⟨_, ⟨⟩, hO⟩; exact hO) hRest

end

/-! ## 3. Terminator Stepping (`wpTerm` in `.erased` Mode) -/

section

variable {envCtx : Arm64EnvCtx} {bid : BlockId} {jump : BlockId → List Val → SepProp}
  {post tailPost : List Val → SepProp} {env : List Val} {P : SepProp}

/-- Close `wpTerm` on `Term.ret`. -/
theorem wpTerm_ret_erased {retVars : List VarId} (h : P ⊢ post (envGetList env retVars)) :
    P ⊢ wpTerm arm64V4Arch .erased envCtx bid jump post tailPost (Term.ret retVars) env := h

/-- Close `wpTerm` on `Term.br`. -/
theorem wpTerm_br_erased {tgt : BlockId} {argVars : List VarId}
    (h : P ⊢ jump tgt (envGetList env argVars)) :
    P ⊢ wpTerm arm64V4Arch .erased envCtx bid jump post tailPost (Term.br tgt argVars) env := h

/-- Close `wpTerm` on `Term.condBr` in `.erased` mode. -/
theorem wpTerm_condBr_erased {cVar : VarId} {tId : BlockId} {tArgs : List VarId}
    {fId : BlockId} {fArgs : List VarId}
    (h : P ⊢ if (envGet env cVar).asBool then jump tId (envGetList env tArgs)
             else jump fId (envGetList env fArgs)) :
    P ⊢ wpTerm arm64V4Arch .erased envCtx bid jump post tailPost
      (Term.condBr cVar tId tArgs fId fArgs) env :=
  Entails.trans h (Entails.of_eq
    (wpTerm_condBr_erased_eq arm64V4Arch envCtx bid jump post tailPost cVar tId tArgs fId fArgs env).symm)

/-- Close `wpTerm` on `Term.condBr` along the taken (`true`) branch. -/
theorem wpTerm_condBr_true_erased {cVar : VarId} {tId : BlockId} {tArgs : List VarId}
    {fId : BlockId} {fArgs : List VarId}
    (hCond : (envGet env cVar).asBool = true) (h : P ⊢ jump tId (envGetList env tArgs)) :
    P ⊢ wpTerm arm64V4Arch .erased envCtx bid jump post tailPost
      (Term.condBr cVar tId tArgs fId fArgs) env :=
  wpTerm_condBr_erased (by rw [hCond]; exact h)

/-- Close `wpTerm` on `Term.condBr` along the fallthrough (`false`) branch. -/
theorem wpTerm_condBr_false_erased {cVar : VarId} {tId : BlockId} {tArgs : List VarId}
    {fId : BlockId} {fArgs : List VarId}
    (hCond : (envGet env cVar).asBool = false) (h : P ⊢ jump fId (envGetList env fArgs)) :
    P ⊢ wpTerm arm64V4Arch .erased envCtx bid jump post tailPost
      (Term.condBr cVar tId tArgs fId fArgs) env :=
  wpTerm_condBr_erased (by rw [hCond]; exact h)

/-- Close `wpTerm` on direct `Term.tailCall` in `.erased` mode. -/
theorem wpTerm_tailCall_erased {sym : SymId} {cc : CallConvId} {argVars : List VarId}
    {spec : V4CallSpec SepProp} (hCall : envCtx.calls sym cc spec)
    (hTail : ∀ retVals : List Val, (P ∗ spec.post (envGetList env argVars) retVals) ⊢ tailPost retVals) :
    (spec.pre (envGetList env argVars) ∗ P) ⊢
      wpTerm arm64V4Arch .erased envCtx bid jump post tailPost (Term.tailCall sym cc argVars) env := by
  change (spec.pre (envGetList env argVars) ∗ P) ⊢
    ∃ₛ s : V4CallSpec SepProp, ⌜envCtx.calls sym cc s⌝ ∗ s.pre (envGetList env argVars) ∗
      (∀ₛ retVals : List Val, s.post (envGetList env argVars) retVals -∗ tailPost retVals)
  refine Entails.trans ?_ (sepExists_intro _ spec)
  exact pure_sepConj_intro_left hCall
    (sepConj_mono (Entails.refl _) (sepForall_intro fun r => sepImp_intro (hTail r)))

/-- Close `wpTerm` on indirect `Term.tailCallInd` in `.erased` mode. -/
theorem wpTerm_tailCallInd_erased {targetVar : VarId} {cc : CallConvId} {argVars : List VarId}
    {tgt : BitVec 64} {spec : V4CallSpec SepProp}
    (hTgt : (envGet env targetVar).as64 = tgt) (hCall : envCtx.callsInd tgt cc spec)
    (hTail : ∀ retVals : List Val, (P ∗ spec.post (envGetList env argVars) retVals) ⊢ tailPost retVals) :
    (spec.pre (envGetList env argVars) ∗ P) ⊢
      wpTerm arm64V4Arch .erased envCtx bid jump post tailPost
        (Term.tailCallInd targetVar cc argVars) env := by
  refine Entails.trans ?_ (Entails.of_eq
    (wpTerm_tailCallInd_erased_eq arm64V4Arch envCtx bid jump post tailPost targetVar cc argVars env).symm)
  rw [hTgt]
  refine Entails.trans ?_ (sepExists_intro _ spec)
  exact pure_sepConj_intro_left hCall
    (sepConj_mono (Entails.refl _) (sepForall_intro fun r => sepImp_intro (hTail r)))

/-- Close `wpTerm` on `Term.switch` in `.erased` mode, stripping the erased leakage conjunct. -/
theorem wpTerm_switch_erased {scrut : VarId} {arms : List (BlockId × List VarId)}
    {defTgt : Option (BlockId × List VarId)}
    (h : P ⊢ match arms[(envGet env scrut).asNat]? with
      | some (tgt, argVars) => jump tgt (envGetList env argVars)
      | none => match defTgt with | some (tgt, argVars) => jump tgt (envGetList env argVars) | none => ⌜False⌝) :
    P ⊢ wpTerm arm64V4Arch .erased envCtx bid jump post tailPost (Term.switch scrut arms defTgt) env := by
  cases hArm : arms[(envGet env scrut).asNat]? with
  | some arm =>
    exact Entails.trans (by simpa only [hArm] using h) (Entails.of_eq
      (wpTerm_switch_arm_erased_eq arm64V4Arch envCtx bid jump post tailPost scrut arms defTgt env
        arm.1 arm.2 hArm).symm)
  | none =>
    cases defTgt with
    | some defArm =>
      exact Entails.trans (by simpa only [hArm] using h) (Entails.of_eq
        (wpTerm_switch_default_erased_eq arm64V4Arch envCtx bid jump post tailPost scrut arms
          defArm.1 defArm.2 env hArm).symm)
    | none =>
      change P ⊢ match arms[(envGet env scrut).asNat]? with
        | some (tgt, args) => emp ∗ jump tgt (envGetList env args) | none => ⌜False⌝
      rw [hArm]; simpa only [hArm] using h

/-- Close `wpTerm` on a resolved `Term.switch` arm in `.erased` mode. -/
theorem wpTerm_switch_arm_erased {scrut : VarId} {arms : List (BlockId × List VarId)}
    {defTgt : Option (BlockId × List VarId)} {tgt : BlockId} {armArgs : List VarId}
    (hArm : arms[(envGet env scrut).asNat]? = some (tgt, armArgs))
    (h : P ⊢ jump tgt (envGetList env armArgs)) :
    P ⊢ wpTerm arm64V4Arch .erased envCtx bid jump post tailPost (Term.switch scrut arms defTgt) env :=
  Entails.trans h (Entails.of_eq
    (wpTerm_switch_arm_erased_eq arm64V4Arch envCtx bid jump post tailPost scrut arms defTgt env
      tgt armArgs hArm).symm)

/-- Close `wpTerm` on the `Term.switch` default arm in `.erased` mode. -/
theorem wpTerm_switch_default_erased {scrut : VarId} {arms : List (BlockId × List VarId)}
    {defBlk : BlockId} {defArgs : List VarId}
    (hNone : arms[(envGet env scrut).asNat]? = none) (h : P ⊢ jump defBlk (envGetList env defArgs)) :
    P ⊢ wpTerm arm64V4Arch .erased envCtx bid jump post tailPost
      (Term.switch scrut arms (some (defBlk, defArgs))) env :=
  Entails.trans h (Entails.of_eq
    (wpTerm_switch_default_erased_eq arm64V4Arch envCtx bid jump post tailPost scrut arms
      defBlk defArgs env hNone).symm)

/-- Close `wpTerm` on `Term.unreachable` from a pure contradiction `hFalse : False`. -/
theorem wpTerm_unreachable_erased (hFalse : False) :
    P ⊢ wpTerm arm64V4Arch .erased envCtx bid jump post tailPost Term.unreachable env :=
  False.elim hFalse

/-- Close `wpTerm` on `Term.unreachable` from separation-logic `⌜False⌝`. -/
theorem wpTerm_unreachable_of_pure_false_erased :
    ⌜False⌝ ⊢ wpTerm arm64V4Arch .erased envCtx bid jump post tailPost Term.unreachable env :=
  Entails.refl _

end

/-! ## 4. Syntactically Guarded O(N) Pure-Step Tactics (`wp_pure_step`, `wp_pure_steps`) -/

/-- Step one erased-mode `arm64V4Arch` `Op.pure` under `wpOps`, syntactically dispatching on the
    `CorePureOp` head and evaluating the resulting `Val` before consing onto `env`. -/
syntax (name := wpPureStepTac) "wp_pure_step" : tactic

/-- Step all consecutive leading erased-mode `arm64V4Arch` `Op.pure` ops under `wpOps` in O(N)
    time without unfolding the tail or continuation. -/
syntax (name := wpPureStepsTac) "wp_pure_steps" : tactic

/-- Definitional `Val.asInt .w8` projection for O(1) pure-step evaluation. -/
theorem val_asInt_w8_rfl (v : BitVec 8) : Val.asInt .w8 (.int .w8 v) = v := rfl
/-- Definitional `Val.asInt .w16` projection for O(1) pure-step evaluation. -/
theorem val_asInt_w16_rfl (v : BitVec 16) : Val.asInt .w16 (.int .w16 v) = v := rfl
/-- Definitional `Val.asInt .w32` projection for O(1) pure-step evaluation. -/
theorem val_asInt_w32_rfl (v : BitVec 32) : Val.asInt .w32 (.int .w32 v) = v := rfl
/-- Definitional `Val.asInt .w64` projection for O(1) pure-step evaluation. -/
theorem val_asInt_w64_rfl (v : BitVec 64) : Val.asInt .w64 (.int .w64 v) = v := rfl

end

public meta section

open Lean Meta Elab Tactic

private def matchApp? (e : Expr) (fn : Name) (arity : Nat) : Option (Array Expr) :=
  let rec go (cur : Expr) (acc : List Expr) : Expr × List Expr :=
    match cur with | .mdata _ b => go b acc | .app f a => go f (a :: acc) | _ => (cur, acc)
  let (head, args) := go e []
  if head.isConstOf fn && args.length == arity then some args.toArray else none

private partial def evalNatLit? (e : Expr) (fuel : Nat := 32) : Option Nat :=
  if fuel == 0 then none
  else match e.consumeMData with
  | e =>
    if let some n := e.rawNatLit? then some n
    else if e.isConstOf ``Nat.zero then some 0
    else if let some a := matchApp? e ``Nat.succ 1 then (evalNatLit? a[0]! (fuel - 1)).map (· + 1)
    else if let some a := matchApp? e ``OfNat.ofNat 3 then evalNatLit? a[1]! (fuel - 1)
    else none

private partial def lookupEnvLit? (env : Expr) (idx : Nat) : Option Expr :=
  match matchApp? env ``List.cons 3 with
  | some a => match idx with | 0 => some a[1]! | n + 1 => lookupEnvLit? a[2]! n
  | none => none

private partial def collectArgVals? (env argVars : Expr) : Option (List Expr) :=
  let argVars := argVars.consumeMData
  if (matchApp? argVars ``List.nil 1).isSome then some []
  else match matchApp? argVars ``List.cons 3 with
  | some a => do
      let v ← lookupEnvLit? env (← evalNatLit? a[1]!)
      pure (v :: (← collectArgVals? env a[2]!))
  | none => none

private def pureEvalSimpDecls : Array Name := #[
  ``ProofLib.V4.evalCorePureOp, ``ProofLib.V4.argAt, ``List.getD, ``Option.getD,
  ``ProofLib.V4.Val.asInt, ``ProofLib.V4.Val.as64, ``ProofLib.V4.Val.as128,
  ``ProofLib.V4.Val.asBool, ``ProofLib.V4.Val.ty, ``ProofLib.V4.W.bits,
  ``ProofLib.V4.evalBinOp, ``ProofLib.V4.evalUnOp, ``ProofLib.V4.evalCmpPred,
  ``ProofLib.V4.evalOvfPred, ``ProofLib.V4.evalAdc, ``ProofLib.V4.evalAdcCarry,
  ``ProofLib.V4.evalAdcOvf, ``ProofLib.V4.evalSbb, ``ProofLib.V4.evalSbbBorrow,
  ``ProofLib.V4.evalSbbOvf]

private def pureEvalSimpThms : Array Name := #[
  ``List.getElem?_cons_zero, ``List.getElem?_cons_succ, ``List.getElem?_nil,
  ``val_asInt_w8_rfl, ``val_asInt_w16_rfl, ``val_asInt_w32_rfl, ``val_asInt_w64_rfl]

private def reducePureValO1 (symAddr ab tlsBase pop : Expr) (argVals : List Expr) : MetaM Expr := do
  let rec go (rem : List Expr) (fvs ps : Array Expr) (acc : List Expr) : MetaM Expr := do
    match rem with
    | [] =>
      let argsList := acc.reverse.foldr
        (fun x xs => mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``ProofLib.V4.Val) x xs)
        (mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``ProofLib.V4.Val))
      let mut thms : SimpTheorems := {}
      for d in pureEvalSimpDecls do thms ← thms.addDeclToUnfold d
      for t in pureEvalSimpThms do thms ← thms.addConst t
      let ctx ← Simp.mkContext
        (config := { zeta := false, beta := true, eta := false, ground := false, decide := true })
        (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
      let (red, _) ← dsimp (mkApp5 (mkConst ``ProofLib.V4.evalCorePureOp) symAddr ab tlsBase pop argsList) ctx
      pure (red.replaceFVars fvs ps)
    | v :: vs =>
      if let some a := matchApp? v ``ProofLib.V4.Val.int 2 then
        withLocalDeclD `v_p (mkApp (mkConst ``BitVec) (mkApp (mkConst ``ProofLib.V4.W.bits) a[0]!)) fun fv =>
          go vs (fvs.push fv) (ps.push a[1]!) (mkApp2 (mkConst ``ProofLib.V4.Val.int) a[0]! fv :: acc)
      else if let some a := matchApp? v ``ProofLib.V4.Val.bool 1 then
        withLocalDeclD `v_b (mkConst ``Bool) fun fv =>
          go vs (fvs.push fv) (ps.push a[0]!) (mkApp (mkConst ``ProofLib.V4.Val.bool) fv :: acc)
      else if let some a := matchApp? v ``ProofLib.V4.Val.v128 1 then
        withLocalDeclD `v_q (mkApp (mkConst ``BitVec) (mkRawNatLit 128)) fun fv =>
          go vs (fvs.push fv) (ps.push a[0]!) (mkApp (mkConst ``ProofLib.V4.Val.v128) fv :: acc)
      else
        withLocalDeclD `v_r (mkConst ``ProofLib.V4.Val) fun fv =>
          go vs (fvs.push fv) (ps.push v) (fv :: acc)
  go argVals #[] #[] []

private def parseArm64ErasedWpOps? (goalType : Expr) :
    Option (Expr × Expr × Expr × Expr × Expr × Expr × Expr × Expr) := do
  let entArgs ← matchApp? goalType ``AtomSep.Entails 2
  let wpArgs ← matchApp? entArgs[1]! ``ProofLib.V4.wpOps 10
  guard (wpArgs[1]!.consumeMData.isConstOf ``ProofLib.Arm64.V4.arm64V4Arch)
  guard (wpArgs[2]!.consumeMData.isConstOf ``ProofLib.V4.LeakModel.erased)
  pure (entArgs[0]!, wpArgs[3]!, wpArgs[4]!, wpArgs[5]!, wpArgs[6]!, wpArgs[7]!, wpArgs[8]!, wpArgs[9]!)

private def stepOnePure? (mvarId : MVarId) : MetaM (Option MVarId) := mvarId.withContext do
  let some (P, envCtx, cfg, ab, onExit, ops, env, k) :=
    parseArm64ErasedWpOps? (← instantiateMVars (← mvarId.getType)) | return none
  let some consArgs := matchApp? ops ``List.cons 3 | return none
  let some pureArgs := matchApp? consArgs[1]! ``ProofLib.V4.Op.pure 2 | return none
  let (rest, pop, argVars) := (consArgs[2]!, pureArgs[0]!.consumeMData, pureArgs[1]!)
  let baseArgs : Array Expr := #[envCtx, cfg, ab, onExit, rest, env, k, P]
  let applyFast (thmName : Name) (newVal : Expr) (extraArgs : Array Expr) : MetaM MVarId := do
    let newEnv := mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``ProofLib.V4.Val) newVal env
    let newRhs := mkAppN (mkConst ``ProofLib.V4.wpOps)
      #[mkConst ``AtomSep.SepProp, mkConst ``ProofLib.Arm64.V4.arm64V4Arch,
        mkConst ``ProofLib.V4.LeakModel.erased, envCtx, cfg, ab, onExit, rest, newEnv, k]
    let g ← mkFreshExprSyntheticOpaqueMVar (mkApp2 (mkConst ``AtomSep.Entails) P newRhs) (← mvarId.getTag)
    mvarId.assign (mkAppN (mkConst thmName) ((baseArgs ++ extraArgs).push g))
    return g.mvarId!
  if let some a := matchApp? pop ``ProofLib.V4.CorePureOp.const 2 then
    return some (← applyFast ``wpOps_cons_const_erased
      (mkApp2 (mkConst ``ProofLib.V4.Val.int) a[0]! a[1]!) #[a[0]!, a[1]!, argVars])
  if let some a := matchApp? pop ``ProofLib.V4.CorePureOp.const128 1 then
    return some (← applyFast ``wpOps_cons_const128_erased
      (mkApp (mkConst ``ProofLib.V4.Val.v128) a[0]!) #[a[0]!, argVars])
  if let some a := matchApp? pop ``ProofLib.V4.CorePureOp.constBool 1 then
    return some (← applyFast ``wpOps_cons_constBool_erased
      (mkApp (mkConst ``ProofLib.V4.Val.bool) a[0]!) #[a[0]!, argVars])
  if let some a := matchApp? pop ``ProofLib.V4.CorePureOp.symAddr 2 then
    let sumExpr ← mkAdd (mkApp2 (mkConst ``Arm64EnvCtx.symAddr) envCtx a[0]!)
      (mkApp2 (mkConst ``BitVec.ofInt) (mkRawNatLit 64) a[1]!)
    return some (← applyFast ``wpOps_cons_symAddr_erased
      (mkApp2 (mkConst ``ProofLib.V4.Val.int) (mkConst ``ProofLib.V4.W.w64) sumExpr) #[a[0]!, a[1]!, argVars])
  if let some a := matchApp? pop ``ProofLib.V4.CorePureOp.allocaAddr 2 then
    let sumExpr ← mkAdd (mkApp ab a[0]!) (mkApp2 (mkConst ``BitVec.ofInt) (mkRawNatLit 64) a[1]!)
    return some (← applyFast ``wpOps_cons_allocaAddr_erased
      (mkApp2 (mkConst ``ProofLib.V4.Val.int) (mkConst ``ProofLib.V4.W.w64) sumExpr) #[a[0]!, a[1]!, argVars])
  if pop.isConstOf ``ProofLib.V4.CorePureOp.tlsBase then
    return some (← applyFast ``wpOps_cons_tlsBase_erased
      (mkApp2 (mkConst ``ProofLib.V4.Val.int) (mkConst ``ProofLib.V4.W.w64)
        (mkApp (mkConst ``Arm64CallCfg.tlsBase) cfg)) #[argVars])
  let (symAddrFn, tlsBaseVal) := (mkApp (mkConst ``Arm64EnvCtx.symAddr) envCtx, mkApp (mkConst ``Arm64CallCfg.tlsBase) cfg)
  let rawVal := mkApp5 (mkConst ``ProofLib.V4.evalCorePureOp) symAddrFn ab tlsBaseVal pop
    (mkApp2 (mkConst ``ProofLib.V4.envGetList) env argVars)
  if let some argVals := collectArgVals? env argVars then
    let redVal ← reducePureValO1 symAddrFn ab tlsBaseVal pop argVals
    if ← isDefEq rawVal redVal then
      let hv := mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) (mkConst ``ProofLib.V4.Val) redVal
      return some (← applyFast ``wpOps_cons_pure_val_erased redVal #[pop, argVars, redVal, hv])
  return some (← applyFast ``wpOps_cons_pure_erased rawVal #[pop, argVars])

@[tactic wpPureStepTac]
public def elabWpPureStep : Tactic := fun _ => do
  let some next ← stepOnePure? (← getMainGoal)
    | throwError "wp_pure_step: goal is not `P ⊢ wpOps arm64V4Arch .erased ... (Op.pure _ _ :: _) _ _`"
  replaceMainGoal [next]

@[tactic wpPureStepsTac]
public def elabWpPureSteps : Tactic := fun _ => do
  let mut cur ← getMainGoal
  if (parseArm64ErasedWpOps? (← cur.withContext do instantiateMVars (← cur.getType))).isNone then
    throwError "wp_pure_steps: goal is not `P ⊢ wpOps arm64V4Arch .erased ...`"
  while true do
    let some next ← stepOnePure? cur | break
    cur := next
  replaceMainGoal [cur]

end

end ProofLib.Arm64.V4
