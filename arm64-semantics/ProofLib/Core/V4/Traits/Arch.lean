/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.V4.WP.Refinement
public import ProofLib.Core.V4.WP.Algebra

/-!
# ProofLib V4 Plain-Structure Architecture Traits & Policies (`ProofLib.Core.V4.Traits.Arch`)

- **Layer / Role**: ISA-agnostic verification core (`prooflib-core`, `Role::Proof`, zero target-ISA
  imports).
- **Design**: Plain structures (zero typeclass search) layered cleanly on top of the frozen
  `v4.0.0` contracts (`CallConvTable`, `IsaIslandSpec`, `SyscallContract`, `V4Arch`):
  1. `ArchWpLaws A`: optional architecture WP laws (fail-closed `RawTiming.varTime` in `.traced`,
     `wpSyscall` framing, and `rawRel` output typing).
  2. `SyscallWhitelistSpec A`: links `SyscallContract A.Loc` to `A.wpSyscall` (unlisted syscalls
     fail closed; exiting syscalls route to `onExit` independently of the return continuation `k`).
  3. `RodataCtx A`: persistent read-only data context (`□ (ptsTo addr .discarded bs)`) enabling
     L2 `.rodata` load constant-folding in `.erased` and leakage-preserving folding in `.traced`.
  4. `IsaBackendTraits`: unified per-ISA capability bundle combining `V4Arch`, `ArchWpLaws`,
     `CallConvTable`, `IsaIslandSpec`, and `SyscallWhitelistSpec`.
  5. `Op.isDceSafe`: `LeakModel`-aware DCE eligibility predicate with kernel-checked soundness.
-/

set_option autoImplicit false

public section

namespace ProofLib.V4

open AtomSep
open AtomSep.IPM

/-! ## 1. Architecture WP Laws (`ArchWpLaws`) -/

/-- Plain law bundle extending a frozen `V4Arch` with fail-closed `.varTime`, `wpSyscall`
    framing, and pure-island output typing. -/
structure ArchWpLaws {Prop_ : Type} (A : V4Arch Prop_) where
  /-- In `.traced` mode, unmodeled variable-time pure islands fail closed to `⌜False⌝`. -/
  varTime_failClosed : ∀ id : RawId,
    A.logic.Entails (A.emitLeak .traced (.rawVarTime id)) (A.logic.pure False)
  /-- `A.wpSyscall` satisfies the standard separation-logic left frame rule. -/
  wpSyscall_frame : ∀ (R : Prop_) (lm : LeakModel) (cfg : A.CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (nr : BitVec 64) (args : List Val) (k : Val → Prop_),
    A.logic.Entails
      (A.logic.sepConj R (A.wpSyscall lm cfg onExit nr args k))
      (A.wpSyscall lm cfg onExit nr args (fun r => A.logic.sepConj R (k r)))
  /-- Every pure-island output tuple respects the static `retTys` registered in `A.rawTable`. -/
  rawRel_typed : ∀ (cfg : A.CallCfg) (id : RawId) (ins outs : List Val)
    (eff : RawEffect) (timing : RawTiming) (retTys : List Ty),
    A.rawTable id = some (eff, timing, retTys) →
    A.rawRel cfg id ins outs →
    outs.map Val.ty = retTys

namespace ArchWpLaws

/-- Fail-closed `.varTime` rule lifted directly from `ArchWpLaws`. -/
theorem isaRaw_varTime_failClosed {Prop_ : Type} {A : V4Arch Prop_} (laws : ArchWpLaws A)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (id : RawId) (eff : RawEffect) (retTys : List Ty) (args : List VarId)
    (env : List Val) (k : List Val → Prop_)
    (hTab : A.rawTable id = some (eff, .varTime, retTys)) :
    A.logic.Entails
      (wpOp A .traced envCtx cfg ab onExit (.isaRaw id args) env k)
      (A.logic.pure False) :=
  wpOp_isaRaw_varTime_failClosed A envCtx cfg ab onExit id eff retTys args env k hTab
    (laws.varTime_failClosed id)

/-- Unconditional `wpOp` framing from `ArchWpLaws`. -/
theorem wpOp_frame {Prop_ : Type} {A : V4Arch Prop_} (laws : ArchWpLaws A) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (R : Prop_) (op : Op) (env : List Val) (k : List Val → Prop_) :
    A.logic.Entails
      (A.logic.sepConj R (wpOp A lm envCtx cfg ab onExit op env k))
      (wpOp A lm envCtx cfg ab onExit op env (fun env' => A.logic.sepConj R (k env'))) :=
  wpOp_frame_l A lm envCtx cfg ab onExit
    (fun R' nr args k' => laws.wpSyscall_frame R' lm cfg onExit nr args k') R op env k

/-- Unconditional `wpOps` framing from `ArchWpLaws`. -/
theorem wpOps_frame {Prop_ : Type} {A : V4Arch Prop_} (laws : ArchWpLaws A) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (R : Prop_) (ops : List Op) (env : List Val) (k : List Val → Prop_) :
    A.logic.Entails
      (A.logic.sepConj R (wpOps A lm envCtx cfg ab onExit ops env k))
      (wpOps A lm envCtx cfg ab onExit ops env (fun env' => A.logic.sepConj R (k env'))) :=
  wpOps_frame_l A lm envCtx cfg ab onExit
    (fun R' nr args k' => laws.wpSyscall_frame R' lm cfg onExit nr args k') R ops env k

/-- Unconditional `wpFn` framing from `ArchWpLaws`. -/
theorem wpFn_frame {Prop_ : Type} {A : V4Arch Prop_} (laws : ArchWpLaws A) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (R : Prop_) (entryArgs : List Val) :
    A.logic.Entails
      (A.logic.sepConj R (wpFn A lm envCtx cfg fn ab post tailPost onExit entryArgs))
      (wpFn A lm envCtx cfg fn ab
        (fun vs => A.logic.sepConj R (post vs))
        (fun vs => A.logic.sepConj R (tailPost vs))
        onExit entryArgs) :=
  wpFn_frame_l A lm envCtx cfg fn ab post tailPost onExit
    (fun R' nr args k' => laws.wpSyscall_frame R' lm cfg onExit nr args k') R entryArgs

end ArchWpLaws

/-! ## 2. Whitelisted Syscall Specification (`SyscallWhitelistSpec`) -/

/-- Bridges the 5-part `SyscallContract A.Loc` to `A.wpSyscall` operational behavior:
    unlisted syscalls fail closed, exiting syscalls discharge via `onExit` independently of `k`,
    and returning syscalls supply a `w64` result to `k`. -/
structure SyscallWhitelistSpec {Prop_ : Type} (A : V4Arch Prop_) where
  /-- Five-part ISA syscall contract. -/
  contract : SyscallContract A.Loc
  /-- Non-whitelisted syscall numbers (`clone`, `vfork`, `execve`, `rt_sigreturn`, `arch_prctl`, ...)
      fail closed to `⌜False⌝`. -/
  unlisted_failClosed : ∀ lm cfg onExit nr args k,
    contract.whitelist nr = none →
    A.logic.Entails (A.wpSyscall lm cfg onExit nr args k) (A.logic.pure False)
  /-- Exiting syscalls (`exit`, `exitGroup`) ignore the return continuation `k` and discharge via
      `onExit`. -/
  exiting_indep_k : ∀ lm cfg onExit nr sid args k1 k2,
    contract.whitelist nr = some sid →
    sid.isExiting = true →
    A.wpSyscall lm cfg onExit nr args k1 = A.wpSyscall lm cfg onExit nr args k2
  /-- Returning whitelisted syscalls always pass a 64-bit integer value (`.int .w64`) to `k`. -/
  returning_w64 : ∀ lm cfg onExit nr sid args k,
    contract.whitelist nr = some sid →
    sid.isExiting = false →
    A.logic.Entails
      (A.wpSyscall lm cfg onExit nr args (fun r => A.logic.sepImp (A.logic.pure (r.ty = .int .w64)) (k r)))
      (A.wpSyscall lm cfg onExit nr args k)

namespace SyscallWhitelistSpec

/-- `Op.syscall` on any non-whitelisted syscall number fails closed to `⌜False⌝`. -/
theorem wpOp_unlisted_failClosed {Prop_ : Type} {A : V4Arch Prop_}
    (spec : SyscallWhitelistSpec A) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (nr : VarId) (args : List VarId) (env : List Val) (k : List Val → Prop_)
    (hNone : spec.contract.whitelist (envGet env nr).as64 = none) :
    A.logic.Entails
      (wpOp A lm envCtx cfg ab onExit (.syscall nr args) env k)
      (A.logic.pure False) := by
  letI : IpmLogic Prop_ := A.logic
  simp only [wpOp]
  exact A.logic.entails_trans (IpmLogic.sepConj_elim_right _ _)
    (spec.unlisted_failClosed lm cfg onExit _ _ _ hNone)

/-- `Op.syscall` on an exiting whitelisted syscall is invariant to any change in continuation `k`. -/
theorem wpOp_exiting_indep_k {Prop_ : Type} {A : V4Arch Prop_}
    (spec : SyscallWhitelistSpec A) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (nr : VarId) (args : List VarId) (env : List Val) (k1 k2 : List Val → Prop_)
    (sid : SyscallId)
    (hSome : spec.contract.whitelist (envGet env nr).as64 = some sid)
    (hExit : sid.isExiting = true) :
    wpOp A lm envCtx cfg ab onExit (.syscall nr args) env k1 =
      wpOp A lm envCtx cfg ab onExit (.syscall nr args) env k2 := by
  simp only [wpOp]
  rw [spec.exiting_indep_k lm cfg onExit _ sid _ _ _ hSome hExit]

end SyscallWhitelistSpec

/-! ## 3. Persistent `.rodata` Context Trait (`RodataCtx`) -/

/-- Persistent read-only data context (`□ (ptsTo addr .discarded bs)`) enabling `.rodata` load
    constant-folding under `FnRefines`'s persistent context `□ctx`. -/
structure RodataCtx {Prop_ : Type} (A : V4Arch Prop_) where
  /-- Static read-only byte slice lookup keyed by virtual address. -/
  lookup : BitVec 64 → Option (List (BitVec 8))
  /-- Persistent separation-logic context holding discarded ownership of all `.rodata` slices. -/
  ctx : Prop_
  /-- `ctx` is persistent so it may be duplicated across every block and load site. -/
  ctx_pers : A.logic.Persistent ctx
  /-- Every registered `.rodata` slice is backed by persistent `.discarded` byte ownership. -/
  lookup_ptsTo : ∀ a bs, lookup a = some bs → A.logic.Entails ctx (A.logic.ptsTo a .discarded bs)

namespace RodataCtx

/-- Under `□ ro.ctx`, an `Op.load` from a known `.rodata` slice folds directly to `Val.decodeLE w bs`
    while preserving the exact `A.emitLeak lm (.memRead a w)` obligation (`emp` in `.erased`,
    explicit `.memRead` in `.traced`). -/
theorem wpOp_load_fold {Prop_ : Type} {A : V4Arch Prop_} (ro : RodataCtx A) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (w : MemW) (addr : VarId) (env : List Val) (k : List Val → Prop_)
    (bs : List (BitVec 8))
    (hLookup : ro.lookup (envGet env addr).as64 = some bs)
    (hLen : bs.length = w.bytes) :
    A.logic.Entails
      (A.logic.sepConj (A.logic.pers ro.ctx)
        (A.logic.sepConj (A.emitLeak lm (.memRead (envGet env addr).as64 w))
          (k (Val.decodeLE w bs :: env))))
      (wpOp A lm envCtx cfg ab onExit (.load w addr) env k) := by
  let L := A.logic
  letI : IpmLogic Prop_ := L
  have hPts : L.Entails (L.pers ro.ctx) (L.ptsTo (envGet env addr).as64 .discarded bs) :=
    L.entails_trans (L.pers_elim ro.ctx) (ro.lookup_ptsTo _ bs hLookup)
  have hStep : L.Entails
      (L.sepConj (L.pers ro.ctx)
        (L.sepConj (A.emitLeak lm (.memRead (envGet env addr).as64 w))
          (k (Val.decodeLE w bs :: env))))
      (L.sepConj (A.emitLeak lm (.memRead (envGet env addr).as64 w))
        (L.sepConj (L.ptsTo (envGet env addr).as64 .discarded bs)
          (k (Val.decodeLE w bs :: env)))) := by
    rw [← L.sepConj_assoc, L.sepConj_comm (L.pers ro.ctx) (A.emitLeak lm _), L.sepConj_assoc]
    exact IpmLogic.sepConj_mono_right _ (IpmLogic.sepConj_mono_left _ hPts)
  refine L.entails_trans hStep ?_
  exact wpOp_load_intro A lm envCtx cfg ab onExit w addr env k .discarded bs hLen
    (L.sepConj_elim_left _ _)

/-- Zero-overhead `.erased` specialization of `.rodata` load folding. -/
theorem wpOp_load_fold_erased {Prop_ : Type} {A : V4Arch Prop_} (ro : RodataCtx A)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (w : MemW) (addr : VarId) (env : List Val) (k : List Val → Prop_)
    (bs : List (BitVec 8))
    (hLookup : ro.lookup (envGet env addr).as64 = some bs)
    (hLen : bs.length = w.bytes) :
    A.logic.Entails
      (A.logic.sepConj (A.logic.pers ro.ctx) (k (Val.decodeLE w bs :: env)))
      (wpOp A .erased envCtx cfg ab onExit (.load w addr) env k) := by
  have h := ro.wpOp_load_fold .erased envCtx cfg ab onExit w addr env k bs hLookup hLen
  rwa [A.emitLeak_erased, A.logic.emp_sepConj] at h

end RodataCtx

/-! ## 4. Unified Per-ISA Backend Trait Bundle (`IsaBackendTraits`) -/

/-- Unified plain-structure capability bundle tying together an ISA's frozen V4 contracts
    (`V4Arch`, `ArchWpLaws`, `CallConvTable`, `IsaIslandSpec`, and `SyscallWhitelistSpec`). -/
structure IsaBackendTraits (Prop_ Insn State : Type) where
  /-- Core WP architecture carrier. -/
  arch : V4Arch Prop_
  /-- Operational WP laws (`varTime_failClosed`, `wpSyscall_frame`, `rawRel_typed`). -/
  wpLaws : ArchWpLaws arch
  /-- Calling-convention table for this ISA. -/
  ccTable : CallConvTable arch.Loc
  /-- Every registered calling convention is well-formed. -/
  ccTable_wf : ccTable.wf
  /-- Certified pure-island classifier and single-step soundness proof. -/
  islands : IsaIslandSpec Insn State arch.CallCfg arch.Loc arch.DivW
  /-- `arch.rawTable` matches `islands.table`. -/
  rawTable_eq : arch.rawTable = islands.table
  /-- `arch.rawRel` matches `islands.rawRel`. -/
  rawRel_eq : arch.rawRel = islands.rawRel
  /-- Whitelisted Linux syscall specification linked to `arch.wpSyscall`. -/
  syscalls : SyscallWhitelistSpec arch

namespace IsaBackendTraits

/-- Static function well-formedness predicate specialized to backend `B`. -/
@[expose] def fnWf {Prop_ Insn State : Type} (B : IsaBackendTraits Prop_ Insn State)
    (fn : V4Fn) : Bool :=
  V4Fn.wf B.arch.rawTable B.ccTable.sigOf fn

/-- Every `.ditSafe` pure island in backend `B` emits zero WP leakage and satisfies
    `AsmCore.ctTrace? effs = some effs`. -/
theorem ditSafe_island_zero_leak {Prop_ Insn State : Type} (B : IsaBackendTraits Prop_ Insn State)
    (lm : LeakModel) (envCtx : B.arch.EnvCtx) (cfg : B.arch.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect B.arch.DivW) → Prop)
    (id : RawId) (eff : RawEffect) (retTys : List Ty) (args : List VarId)
    (env : List Val) (k : List Val → Prop_)
    (hTab : B.islands.table id = some (eff, .ditSafe, retTys)) :
    wpOp B.arch lm envCtx cfg ab onExit (.isaRaw id args) env k =
      B.arch.logic.sepForallT fun outs : List Val =>
        B.arch.logic.sepImp
          (B.arch.logic.pure
            (B.arch.rawRel cfg id (envGetList env args) outs ∧ outs.length = retTys.length))
          (k (outs.reverse ++ env)) := by
  have hArch : B.arch.rawTable id = some (eff, .ditSafe, retTys) := by
    rw [B.rawTable_eq]; exact hTab
  simp only [wpOp, hArch, B.arch.logic.emp_sepConj]

/-- Every `.varTime` pure island in backend `B` fails closed in `.traced` mode. -/
theorem varTime_island_failClosed {Prop_ Insn State : Type} (B : IsaBackendTraits Prop_ Insn State)
    (envCtx : B.arch.EnvCtx) (cfg : B.arch.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect B.arch.DivW) → Prop)
    (id : RawId) (eff : RawEffect) (retTys : List Ty) (args : List VarId)
    (env : List Val) (k : List Val → Prop_)
    (hTab : B.islands.table id = some (eff, .varTime, retTys)) :
    B.arch.logic.Entails
      (wpOp B.arch .traced envCtx cfg ab onExit (.isaRaw id args) env k)
      (B.arch.logic.pure False) := by
  have hArch : B.arch.rawTable id = some (eff, .varTime, retTys) := by
    rw [B.rawTable_eq]; exact hTab
  exact B.wpLaws.isaRaw_varTime_failClosed envCtx cfg ab onExit id eff retTys args env k hArch

end IsaBackendTraits

/-! ## 5. Leakage-Aware Dead-Code Elimination Policy (`Op.isDceSafe`) -/

/-- Decidable policy characterizing whether an unused `Op` may be dead-code-eliminated under
    leakage mode `lm`.
    - In `.traced` mode: non-division pure ops and `Op.undef` are DCE-safe; integer division
      (`.udiv`/`.sdiv`/`.urem`/`.srem`), memory ops, calls, syscalls, assertions, and `isaRaw`
      are never silently dropped.
    - In `.erased` mode: all `Op.pure` (including division) and `Op.undef` are DCE-safe. -/
@[expose] def Op.isDceSafe (lm : LeakModel) : Op → Bool
  | .pure pop _ =>
      match lm with
      | .erased => true
      | .traced => !pop.isDiv
  | .undef _ => true
  | _ => false

/-- Kernel-checked soundness of `Op.isDceSafe`: eliminating any single DCE-safe op whose pushed
    value is ignored by `k1` refines `wpOp ... op env k1` directly to `k2 env`. -/
theorem wpOp_dce_of_isDceSafe {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (op : Op) (env : List Val) (k1 k2 : List Val → Prop_)
    (hSafe : op.isDceSafe lm = true)
    (hDead : ∀ v, A.logic.Entails (k1 (v :: env)) (k2 env)) :
    A.logic.Entails (wpOp A lm envCtx cfg ab onExit op env k1) (k2 env) := by
  cases op with
  | pure pop args =>
      cases lm with
      | erased =>
          exact wpOp_pure_erased_dce A envCtx cfg ab onExit pop args env k1 k2 hDead
      | traced =>
          simp only [Op.isDceSafe, Bool.not_eq_true'] at hSafe
          exact wpOp_pure_nonDiv_dce A .traced envCtx cfg ab onExit pop args env k1 k2 hSafe hDead
  | undef ty =>
      exact wpOp_undef_dce A lm envCtx cfg ab onExit ty env k1 k2 (fun v _ => hDead v)
  | _ => simp [Op.isDceSafe] at hSafe

end ProofLib.V4
