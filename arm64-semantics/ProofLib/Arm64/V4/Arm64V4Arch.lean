/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.V4.Core.IR
public import ProofLib.Core.V4.Core.CallConv
public import ProofLib.Core.V4.WP.Refinement
public import ProofLib.Arm64.V4.Arm64Loc
public import ProofLib.Arm64.V4.Arm64CallConv
public import ProofLib.Arm64.V4.Arm64Raw
public import ProofLib.Arm64.V4.Arm64Syscall
public import ProofLib.IPM.Arm64
public import ProofLib.Effects.Hoare
public import ProofLib.Logic.Core
public import Arm64.Trusted.Linux.Effects

/-!
# Concrete AArch64 `V4Arch` Architecture Carrier (`ProofLib.Arm64.V4.Arm64V4Arch`)

- **Layer / Role**: Untrusted AArch64 ProofLib V4 backend (`Role::Proof`, `0` TCB edits).
- **Purpose**: Instantiates the ISA-neutral `ProofLib.V4.V4Arch AtomSep.SepProp` carrier for
  AArch64 over `AtomSep.IPM.instIpmLogicAtomSep`, `AtomSep.ExecAtEff`,
  `AtomSep.Effects.WpAtEff`, and `ProofLib.Effects` (`ctTraceOwn`, `ditOwn`, `memCredits`,
  `memCreditsUnbounded`, `syscallTraceOwn`, `effectsIgnored`, `ctTraceIgnored`,
  `syscallTraceIgnored`, `exclFuel`).
- **Dual-mode CT & Memory Leakage**:
  - In `LeakModel.erased`, `arm64EmitLeak` and `arm64DitInv` collapse definitionally to `emp`
    (zero trace / `ditOwn` overhead on functional proofs).
  - In `LeakModel.traced`, `.rawVarTime _` fails closed (`⌜False⌝`), memory loads/stores require
    `memCredits w.bytes ∗ ditOwn .discarded true`, and all other CT-trackable events require the
    persistent `ditOwn .discarded true` witness.
-/

set_option autoImplicit false

open _root_.Arm64

namespace ProofLib.Arm64.V4

open ProofLib.V4
open AtomSep
open AtomSep.IPM

public section

/-! ## 1. Static Symbol & Call Environment (`Arm64EnvCtx`) -/

/-- Static symbol, call-specification, and calling-convention environment for AArch64 V4 WP. -/
structure Arm64EnvCtx where
  /-- Maps each interned `SymId` to its resolved virtual address. -/
  symAddr : SymId → BitVec 64
  /-- Direct symbol call specifications indexed by `(sym, cc)`. -/
  calls : SymId → CallConvId → V4CallSpec AtomSep.SepProp → Prop
  /-- Indirect function-pointer call specifications indexed by `(targetAddr, cc)`. -/
  callsInd : BitVec 64 → CallConvId → V4CallSpec AtomSep.SepProp → Prop
  /-- Calling-convention table (defaults to `arm64DefaultCallConvTable`). -/
  callConvs : CallConvTable Arm64Loc := arm64DefaultCallConvTable

/-! ## 2. Orthogonal Effect Channel Bundles -/

/-- Erased-mode effect channel bundle ignoring raw, CT, and syscall traces with unbounded memory
    credits. -/
@[expose] def arm64ErasedEffects : AtomSep.SepProp :=
  AtomSep.effectsIgnored ∗ AtomSep.ctTraceIgnored ∗ AtomSep.syscallTraceIgnored ∗
    AtomSep.memCreditsUnbounded

/-- Traced-mode effect channel bundle owning constant-time trace `ct`, persistent `PSTATE.DIT = 1`,
    finite memory credits `mc`, and syscall trace `st`. -/
@[expose] def arm64TracedEffects (ct : List _root_.Arm64.Effect)
    (st : List AsmCore.SyscallEvent) (mc : Nat) : AtomSep.SepProp :=
  AtomSep.ctTraceOwn ct ∗ AtomSep.ditOwn .discarded true ∗ AtomSep.memCredits mc ∗
    AtomSep.syscallTraceOwn st

/-- Traced-mode effect channel bundle with unbounded memory credits (minting any `memCredits k`
    on demand). -/
@[expose] def arm64TracedEffectsUnbounded (ct : List _root_.Arm64.Effect)
    (st : List AsmCore.SyscallEvent) : AtomSep.SepProp :=
  AtomSep.ctTraceOwn ct ∗ AtomSep.ditOwn .discarded true ∗ AtomSep.memCreditsUnbounded ∗
    AtomSep.syscallTraceOwn st

/-! ## 3. Leakage Event Projection & `V4Arch` Hooks (`arm64LeakToEffects?`, `arm64EmitLeak`, `arm64DitInv`) -/

/-- Project a V4 integer width to AArch64's division-width tag `RegWidth`. -/
@[expose] def arm64DivWidth : W → RegWidth
  | .w64 => .W64
  | .w8 | .w16 | .w32 => .W32

/-- Flatten a V4 runtime value into 64-bit little-endian words for `.nonDit` leakage records. -/
@[expose] def arm64ValToWord64s : Val → List (BitVec 64)
  | .int _ v => [v.zeroExtend 64]
  | .v128 v => [v.truncate 64, (v >>> 64).truncate 64]
  | .bool b => [if b then 1#64 else 0#64]

/-- Map every CT-trackable V4 `LeakEvent` to its AArch64 `_root_.Arm64.Effect` list (`none` for
    fail-closed `.rawVarTime _`). -/
@[expose] def arm64LeakToEffects? : LeakEvent → Option (List _root_.Arm64.Effect)
  | .blockEntry blk => some [.pc (BitVec.ofNat 64 blk)]
  | .branch blk taken => some [.pc (BitVec.ofNat 64 blk), .pc (if taken then 1#64 else 0#64)]
  | .switchArm blk idx => some [.pc (BitVec.ofNat 64 blk), .pc (BitVec.ofNat 64 idx)]
  | .memRead addr w => some [.memRead addr w.bytes]
  | .memWrite addr w => some [.memWrite addr w.bytes]
  | .divOp w signed lhs rhs => some [.divOp (arm64DivWidth w) signed lhs rhs]
  | .indTarget addr => some [.pc addr]
  | .rawInputs _ ins => some [.nonDit (ins.flatMap arm64ValToWord64s)]
  | .rawVarTime _ => none
  | .syscallObs nr args => some [.svcObs nr args]

/-- `arm64LeakToEffects? ev` succeeds iff `ev` is CT-trackable (`ev.preservesCT`). -/
theorem arm64LeakToEffects?_isSome_iff_preservesCT (ev : LeakEvent) :
    (arm64LeakToEffects? ev).isSome ↔ ev.preservesCT := by
  cases ev <;> simp [arm64LeakToEffects?, LeakEvent.preservesCT, LeakEvent.isVarTime]

/-- Separation-logic resource obligation emitted for one V4 leakage event `ev` under `lm`.
    Collapses definitionally to `emp` in `.erased` mode and fails closed (`⌜False⌝`) on
    `.rawVarTime _` in `.traced` mode. -/
@[expose] def arm64EmitLeak (lm : LeakModel) (ev : LeakEvent) : AtomSep.SepProp :=
  match lm, ev with
  | .erased, _ => AtomSep.emp
  | .traced, .rawVarTime _ => AtomSep.pure False
  | .traced, .memRead _ w => AtomSep.memCredits w.bytes ∗ AtomSep.ditOwn .discarded true
  | .traced, .memWrite _ w => AtomSep.memCredits w.bytes ∗ AtomSep.ditOwn .discarded true
  | .traced, _ => AtomSep.ditOwn .discarded true

/-- Hardware `FEAT_DIT` invariant active in `.traced` mode and collapsed to `emp` in `.erased`
    mode. -/
@[expose] def arm64DitInv (lm : LeakModel) : AtomSep.SepProp :=
  match lm with
  | .erased => AtomSep.emp
  | .traced => AtomSep.ditOwn .discarded true

/-- `arm64DitInv` is persistent in every leakage mode. -/
theorem arm64DitInv_pers (lm : LeakModel) :
    AtomSep.IPM.instIpmLogicAtomSep.Persistent (arm64DitInv lm) := by
  cases lm with
  | erased =>
      exact AtomSep.IPM.instIpmLogicAtomSep.persistent_of_pers_eq AtomSep.emp
        AtomSep.IPM.instIpmLogicAtomSep.pers_emp
  | traced =>
      exact AtomSep.sepPersistent_ditOwn_discarded true

/-! ## 4. Whitelisted Linux Syscall WP (`arm64WpSyscall`) -/

/-- Architectural Linux AArch64 syscall register agreement: `x8` holds the syscall number `nr`
    and for each argument index `i ∈ {0..5}` present in `args`, register `x_i` agrees with
    `args[i]`. Absent trailing argument registers are unconstrained. -/
@[expose] def arm64SyscallRegsMatch (nr : BitVec 64) (args : List Val)
    (rb : AtomSep.MachineRegs) : Prop :=
  rb.x8 = nr ∧
  (∀ v, args[0]? = some v → rb.x0 = v.as64) ∧
  (∀ v, args[1]? = some v → rb.x1 = v.as64) ∧
  (∀ v, args[2]? = some v → rb.x2 = v.as64) ∧
  (∀ v, args[3]? = some v → rb.x3 = v.as64) ∧
  (∀ v, args[4]? = some v → rb.x4 = v.as64) ∧
  (∀ v, args[5]? = some v → rb.x5 = v.as64)

theorem arm64SyscallRegsMatch_x8 {nr : BitVec 64} {args : List Val} {rb : AtomSep.MachineRegs}
    (h : arm64SyscallRegsMatch nr args rb) : rb.x8 = nr := h.1

theorem arm64SyscallRegsMatch_x0 {nr : BitVec 64} {args : List Val} {rb : AtomSep.MachineRegs}
    {v : Val} (h : arm64SyscallRegsMatch nr args rb) (hv : args[0]? = some v) :
    rb.x0 = v.as64 := h.2.1 v hv

theorem arm64SyscallRegsMatch_x1 {nr : BitVec 64} {args : List Val} {rb : AtomSep.MachineRegs}
    {v : Val} (h : arm64SyscallRegsMatch nr args rb) (hv : args[1]? = some v) :
    rb.x1 = v.as64 := h.2.2.1 v hv

theorem arm64SyscallRegsMatch_x2 {nr : BitVec 64} {args : List Val} {rb : AtomSep.MachineRegs}
    {v : Val} (h : arm64SyscallRegsMatch nr args rb) (hv : args[2]? = some v) :
    rb.x2 = v.as64 := h.2.2.2.1 v hv

theorem arm64SyscallRegsMatch_x3 {nr : BitVec 64} {args : List Val} {rb : AtomSep.MachineRegs}
    {v : Val} (h : arm64SyscallRegsMatch nr args rb) (hv : args[3]? = some v) :
    rb.x3 = v.as64 := h.2.2.2.2.1 v hv

theorem arm64SyscallRegsMatch_x4 {nr : BitVec 64} {args : List Val} {rb : AtomSep.MachineRegs}
    {v : Val} (h : arm64SyscallRegsMatch nr args rb) (hv : args[4]? = some v) :
    rb.x4 = v.as64 := h.2.2.2.2.2.1 v hv

theorem arm64SyscallRegsMatch_x5 {nr : BitVec 64} {args : List Val} {rb : AtomSep.MachineRegs}
    {v : Val} (h : arm64SyscallRegsMatch nr args rb) (hv : args[5]? = some v) :
    rb.x5 = v.as64 := h.2.2.2.2.2.2 v hv

/-- Machine-level resource bundle consumed at an AArch64 `SVC #0` call site `pc`. -/
@[expose] def arm64SyscallSite (pc : BitVec 64) (rb : AtomSep.MachineRegs)
    (dq : AtomSep.Dfrac) (tlsBase : BitVec 64) : AtomSep.SepProp :=
  AtomSep.codeAt pc (leBytes32 AtomSep.svc0InstrWord) ∗
  AtomSep.regsOwn rb ∗
  AtomSep.tpidrOwn dq tlsBase

/-- Per-syscall constant-time trace resource threaded through `arm64WpSyscall`.
    Collapses definitionally to `emp` in `LeakModel.erased` mode and owns the running
    constant-time effect trace `ctTraceOwn tr` together with `ctTrace? tr = some tr` in
    `LeakModel.traced` mode. -/
@[expose] def arm64SyscallLeakRes (lm : LeakModel) (tr : List (AsmCore.Effect RegWidth)) :
    AtomSep.SepProp :=
  match lm with
  | .erased => AtomSep.emp
  | .traced => AtomSep.ctTraceOwn tr ∗ ⌜AsmCore.ctTrace? tr = some tr⌝

@[simp] theorem arm64SyscallLeakRes_erased (tr : List (AsmCore.Effect RegWidth)) :
    arm64SyscallLeakRes .erased tr = AtomSep.emp := rfl

@[simp] theorem arm64SyscallLeakRes_traced (tr : List (AsmCore.Effect RegWidth)) :
    arm64SyscallLeakRes .traced tr =
      (AtomSep.ctTraceOwn tr ∗ ⌜AsmCore.ctTrace? tr = some tr⌝) := rfl

/-- Weakest precondition for a whitelisted AArch64 Linux syscall (`SVC #0`):
    - disallowed syscalls (`arm64SyscallContract.whitelist nr = none`) fail closed (`⌜False⌝`);
    - exiting syscalls (`exit`, `exit_group`) discharge `ExecAtEff onExit pc` at any aligned
      `SVC #0` site with `rb` matching `(nr, args)`, `tpidrOwn dq cfg.tlsBase`, and
      `arm64SyscallLeakRes lm tr`;
    - returning syscalls discharge `WpAtEff onExit' pc` advancing to `pc + 4#64`, preserving
      `arm64DitInv lm`, `tpidrOwn dq cfg.tlsBase`, and all non-`x0` registers in `rb`, threading
      `arm64SyscallLeakRes lm tr'`, and passing the 64-bit return register (`x0`) to `k`. -/
@[expose] def arm64WpSyscall (lm : LeakModel) (cfg : Arm64CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (nr : BitVec 64) (args : List Val) (k : Val → AtomSep.SepProp) : AtomSep.SepProp :=
  match arm64SyscallContract.whitelist nr with
  | none => AtomSep.pure False
  | some sc =>
      ∀ₛ pc : BitVec 64, ∀ₛ rb : AtomSep.MachineRegs, ∀ₛ dq : AtomSep.Dfrac,
        ∀ₛ tr : List (AsmCore.Effect RegWidth),
        ⌜pc.toNat % 4 = 0 ∧ arm64SyscallRegsMatch nr args rb⌝ -∗
        (arm64SyscallSite pc rb dq cfg.tlsBase ∗ arm64SyscallLeakRes lm tr) -∗
        if sc.isExiting then
          AtomSep.ExecAtEff onExit pc
        else
          ∀ₛ onExit' : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop,
            ⌜∀ o tr, onExit o tr → onExit' o tr⌝ -∗
            AtomSep.Effects.WpAtEff onExit' pc (fun pc' =>
              ⌜pc' = pc + 4#64⌝ ∗
              arm64DitInv lm ∗
              AtomSep.tpidrOwn dq cfg.tlsBase ∗
              ∃ₛ r : BitVec 64, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
                arm64SyscallLeakRes lm tr' ∗
                AtomSep.regsOwn { rb with x0 := r } ∗
                k (.int .w64 r))

/-- Monotonicity of `arm64WpSyscall` in both the process-exit predicate and return continuation. -/
theorem arm64WpSyscall_mono (lm : LeakModel) (cfg : Arm64CallCfg)
    (onExit1 onExit2 : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (nr : BitVec 64) (args : List Val) (k1 k2 : Val → AtomSep.SepProp)
    (hExit : ∀ o tr, onExit1 o tr → onExit2 o tr)
    (hk : ∀ v, AtomSep.Entails (k1 v) (k2 v)) :
    AtomSep.Entails
      (arm64WpSyscall lm cfg onExit1 nr args k1)
      (arm64WpSyscall lm cfg onExit2 nr args k2) := by
  unfold arm64WpSyscall
  cases hwl : arm64SyscallContract.whitelist nr with
  | none =>
      exact AtomSep.Entails.refl _
  | some sc =>
      refine AtomSep.sepForall_intro fun pc => ?_
      refine AtomSep.Entails.trans (AtomSep.sepForall_elim _ pc) ?_
      refine AtomSep.sepForall_intro fun rb => ?_
      refine AtomSep.Entails.trans (AtomSep.sepForall_elim _ rb) ?_
      refine AtomSep.sepForall_intro fun dq => ?_
      refine AtomSep.Entails.trans (AtomSep.sepForall_elim _ dq) ?_
      refine AtomSep.sepForall_intro fun tr => ?_
      refine AtomSep.Entails.trans (AtomSep.sepForall_elim _ tr) ?_
      refine AtomSep.sepImp_mono (AtomSep.Entails.refl _) ?_
      refine AtomSep.sepImp_mono (AtomSep.Entails.refl _) ?_
      cases hEx : sc.isExiting with
      | true =>
          simp only [↓reduceIte]
          exact AtomSep.ExecAtEff.mono hExit pc
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine AtomSep.sepForall_intro fun onExit' => ?_
          refine AtomSep.Entails.trans (AtomSep.sepForall_elim _ onExit') ?_
          refine AtomSep.sepImp_intro ?_
          rw [AtomSep.sepConj_comm]
          refine AtomSep.pure_sepConj_elim_left fun hSub => ?_
          refine AtomSep.Entails.trans
            (AtomSep.pure_sepConj_intro_left (fun o tr h => hSub o tr (hExit o tr h))
              (AtomSep.Entails.refl _)) ?_
          rw [AtomSep.sepConj_comm]
          refine AtomSep.Entails.trans (AtomSep.sepImp_elim (AtomSep.Entails.refl _)) ?_
          refine AtomSep.Effects.wpAtEff_mono fun pc' => ?_
          refine AtomSep.sepConj_mono_right _ ?_
          refine AtomSep.sepConj_mono_right _ ?_
          refine AtomSep.sepConj_mono_right _ ?_
          refine AtomSep.sepExists_elim fun r => ?_
          refine AtomSep.Entails.trans ?_
            (AtomSep.sepExists_intro
              (fun r' => ∃ₛ tr' : List (AsmCore.Effect RegWidth),
                arm64SyscallLeakRes lm tr' ∗
                AtomSep.regsOwn { rb with x0 := r' } ∗
                k2 (.int .w64 r')) r)
          refine AtomSep.sepExists_elim fun tr' => ?_
          refine AtomSep.Entails.trans ?_
            (AtomSep.sepExists_intro
              (fun tr'' => arm64SyscallLeakRes lm tr'' ∗
                AtomSep.regsOwn { rb with x0 := r } ∗
                k2 (.int .w64 r)) tr')
          refine AtomSep.sepConj_mono_right _ ?_
          exact AtomSep.sepConj_mono_right _ (hk (.int .w64 r))

/-- Machine-level resource bundle consumed at a `tpidr`-free AArch64 `SVC #0` call site `pc`. -/
@[expose] def arm64SyscallSiteNoTpidr (pc : BitVec 64) (rb : AtomSep.MachineRegs) : AtomSep.SepProp :=
  AtomSep.codeAt pc (leBytes32 AtomSep.svc0InstrWord) ∗
  AtomSep.regsOwn rb

/-- Weakest precondition for a whitelisted AArch64 Linux syscall (`SVC #0`) with ZERO `tpidrOwn`
    obligations (sound for `NoTpidr` lowering, where `tpidrOwn .full` may live in the caller frame):
    - disallowed syscalls (`arm64SyscallContract.whitelist nr = none`) fail closed (`⌜False⌝`);
    - exiting syscalls (`exit`, `exit_group`) discharge `ExecAtEff onExit pc` at any aligned
      `SVC #0` site with `rb` matching `(nr, args)` and `arm64SyscallLeakRes lm tr`;
    - returning syscalls discharge `WpAtEff onExit' pc` advancing to `pc + 4#64`, preserving
      `arm64DitInv lm` and all non-`x0` registers in `rb`, threading `arm64SyscallLeakRes lm tr'`,
      and passing the 64-bit return register (`x0`) to `k`. -/
@[expose] def arm64WpSyscallNoTpidr (lm : LeakModel) (_cfg : Arm64CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (nr : BitVec 64) (args : List Val) (k : Val → AtomSep.SepProp) : AtomSep.SepProp :=
  match arm64SyscallContract.whitelist nr with
  | none => AtomSep.pure False
  | some sc =>
      ∀ₛ pc : BitVec 64, ∀ₛ rb : AtomSep.MachineRegs,
        ∀ₛ tr : List (AsmCore.Effect RegWidth),
        ⌜pc.toNat % 4 = 0 ∧ arm64SyscallRegsMatch nr args rb⌝ -∗
        (arm64SyscallSiteNoTpidr pc rb ∗ arm64SyscallLeakRes lm tr) -∗
        if sc.isExiting then
          AtomSep.ExecAtEff onExit pc
        else
          ∀ₛ onExit' : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop,
            ⌜∀ o tr, onExit o tr → onExit' o tr⌝ -∗
            AtomSep.Effects.WpAtEff onExit' pc (fun pc' =>
              ⌜pc' = pc + 4#64⌝ ∗
              arm64DitInv lm ∗
              ∃ₛ r : BitVec 64, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
                arm64SyscallLeakRes lm tr' ∗
                AtomSep.regsOwn { rb with x0 := r } ∗
                k (.int .w64 r))

/-- Monotonicity of `arm64WpSyscallNoTpidr` in both the process-exit predicate and return
    continuation. -/
theorem arm64WpSyscallNoTpidr_mono (lm : LeakModel) (cfg : Arm64CallCfg)
    (onExit1 onExit2 : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (nr : BitVec 64) (args : List Val) (k1 k2 : Val → AtomSep.SepProp)
    (hExit : ∀ o tr, onExit1 o tr → onExit2 o tr)
    (hk : ∀ v, AtomSep.Entails (k1 v) (k2 v)) :
    AtomSep.Entails
      (arm64WpSyscallNoTpidr lm cfg onExit1 nr args k1)
      (arm64WpSyscallNoTpidr lm cfg onExit2 nr args k2) := by
  unfold arm64WpSyscallNoTpidr
  cases hwl : arm64SyscallContract.whitelist nr with
  | none =>
      exact AtomSep.Entails.refl _
  | some sc =>
      refine AtomSep.sepForall_intro fun pc => ?_
      refine AtomSep.Entails.trans (AtomSep.sepForall_elim _ pc) ?_
      refine AtomSep.sepForall_intro fun rb => ?_
      refine AtomSep.Entails.trans (AtomSep.sepForall_elim _ rb) ?_
      refine AtomSep.sepForall_intro fun tr => ?_
      refine AtomSep.Entails.trans (AtomSep.sepForall_elim _ tr) ?_
      refine AtomSep.sepImp_mono (AtomSep.Entails.refl _) ?_
      refine AtomSep.sepImp_mono (AtomSep.Entails.refl _) ?_
      cases hEx : sc.isExiting with
      | true =>
          simp only [↓reduceIte]
          exact AtomSep.ExecAtEff.mono hExit pc
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine AtomSep.sepForall_intro fun onExit' => ?_
          refine AtomSep.Entails.trans (AtomSep.sepForall_elim _ onExit') ?_
          refine AtomSep.sepImp_intro ?_
          rw [AtomSep.sepConj_comm]
          refine AtomSep.pure_sepConj_elim_left fun hSub => ?_
          refine AtomSep.Entails.trans
            (AtomSep.pure_sepConj_intro_left (fun o tr h => hSub o tr (hExit o tr h))
              (AtomSep.Entails.refl _)) ?_
          rw [AtomSep.sepConj_comm]
          refine AtomSep.Entails.trans (AtomSep.sepImp_elim (AtomSep.Entails.refl _)) ?_
          refine AtomSep.Effects.wpAtEff_mono fun pc' => ?_
          refine AtomSep.sepConj_mono_right _ ?_
          refine AtomSep.sepConj_mono_right _ ?_
          refine AtomSep.sepExists_elim fun r => ?_
          refine AtomSep.Entails.trans ?_
            (AtomSep.sepExists_intro
              (fun r' => ∃ₛ tr' : List (AsmCore.Effect RegWidth),
                arm64SyscallLeakRes lm tr' ∗
                AtomSep.regsOwn { rb with x0 := r' } ∗
                k2 (.int .w64 r')) r)
          refine AtomSep.sepExists_elim fun tr' => ?_
          refine AtomSep.Entails.trans ?_
            (AtomSep.sepExists_intro
              (fun tr'' => arm64SyscallLeakRes lm tr'' ∗
                AtomSep.regsOwn { rb with x0 := r } ∗
                k2 (.int .w64 r)) tr')
          refine AtomSep.sepConj_mono_right _ ?_
          exact AtomSep.sepConj_mono_right _ (hk (.int .w64 r))

/-- Weaken `arm64WpSyscallNoTpidr` to `arm64WpSyscall` by framing `tpidrOwn dq cfg.tlsBase`. -/
theorem arm64WpSyscallNoTpidr_to_wpSyscall (lm : LeakModel) (cfg : Arm64CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (nr : BitVec 64) (args : List Val) (k : Val → AtomSep.SepProp) :
    AtomSep.Entails
      (arm64WpSyscallNoTpidr lm cfg onExit nr args k)
      (arm64WpSyscall lm cfg onExit nr args k) := by
  unfold arm64WpSyscallNoTpidr arm64WpSyscall
  cases hwl : arm64SyscallContract.whitelist nr with
  | none =>
      exact AtomSep.Entails.refl _
  | some sc =>
      refine AtomSep.sepForall_intro fun pc => ?_
      refine AtomSep.Entails.trans (AtomSep.sepForall_elim _ pc) ?_
      refine AtomSep.sepForall_intro fun rb => ?_
      refine AtomSep.Entails.trans (AtomSep.sepForall_elim _ rb) ?_
      refine AtomSep.sepForall_intro fun dq => ?_
      refine AtomSep.sepForall_intro fun tr => ?_
      refine AtomSep.Entails.trans (AtomSep.sepForall_elim _ tr) ?_
      refine AtomSep.sepImp_mono (AtomSep.Entails.refl _) ?_
      have hSiteSplit :
          (arm64SyscallSite pc rb dq cfg.tlsBase ∗ arm64SyscallLeakRes lm tr) =
            ((arm64SyscallSiteNoTpidr pc rb ∗ arm64SyscallLeakRes lm tr) ∗
              AtomSep.tpidrOwn dq cfg.tlsBase) := by
        dsimp only [arm64SyscallSite, arm64SyscallSiteNoTpidr]
        calc ((AtomSep.codeAt pc (leBytes32 AtomSep.svc0InstrWord) ∗
                (AtomSep.regsOwn rb ∗ AtomSep.tpidrOwn dq cfg.tlsBase)) ∗
                arm64SyscallLeakRes lm tr)
            = ((AtomSep.codeAt pc (leBytes32 AtomSep.svc0InstrWord) ∗ AtomSep.regsOwn rb) ∗
                (AtomSep.tpidrOwn dq cfg.tlsBase ∗ arm64SyscallLeakRes lm tr)) := by
                rw [AtomSep.sepConj_assoc, AtomSep.sepConj_assoc, AtomSep.sepConj_assoc]
          _ = ((AtomSep.codeAt pc (leBytes32 AtomSep.svc0InstrWord) ∗ AtomSep.regsOwn rb) ∗
                (arm64SyscallLeakRes lm tr ∗ AtomSep.tpidrOwn dq cfg.tlsBase)) := by
                rw [AtomSep.sepConj_comm (AtomSep.tpidrOwn dq cfg.tlsBase)]
          _ = (((AtomSep.codeAt pc (leBytes32 AtomSep.svc0InstrWord) ∗ AtomSep.regsOwn rb) ∗
                arm64SyscallLeakRes lm tr) ∗ AtomSep.tpidrOwn dq cfg.tlsBase) := by
                rw [← AtomSep.sepConj_assoc]
      cases hEx : sc.isExiting with
      | true =>
          simp only [↓reduceIte]
          refine AtomSep.sepImp_intro ?_
          rw [hSiteSplit, ← AtomSep.sepConj_assoc]
          refine AtomSep.Entails.trans (AtomSep.sepConj_elim_left _ _) ?_
          exact AtomSep.sepImp_elim (AtomSep.Entails.refl _)
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine AtomSep.sepImp_intro ?_
          rw [hSiteSplit, ← AtomSep.sepConj_assoc]
          refine AtomSep.Entails.trans
            (AtomSep.sepConj_mono_left _ (AtomSep.sepImp_elim (AtomSep.Entails.refl _))) ?_
          refine AtomSep.sepForall_intro fun onExit' => ?_
          refine AtomSep.Entails.trans
            (AtomSep.sepConj_mono_left _ (AtomSep.sepForall_elim _ onExit')) ?_
          refine AtomSep.sepImp_intro ?_
          refine AtomSep.Entails.trans
            (AtomSep.Entails.of_eq (by
              rw [AtomSep.sepConj_assoc, AtomSep.sepConj_comm (AtomSep.tpidrOwn dq cfg.tlsBase),
                ← AtomSep.sepConj_assoc])) ?_
          refine AtomSep.Entails.trans
            (AtomSep.sepConj_mono_left _ (AtomSep.sepImp_elim (AtomSep.Entails.refl _))) ?_
          refine AtomSep.Entails.trans
            (AtomSep.Effects.wpAtEff_frame (AtomSep.tpidrOwn dq cfg.tlsBase)) ?_
          refine AtomSep.Effects.wpAtEff_mono fun pc' => ?_
          refine AtomSep.Entails.of_eq ?_
          rw [AtomSep.sepConj_assoc, AtomSep.sepConj_assoc,
            AtomSep.sepConj_comm _ (AtomSep.tpidrOwn dq cfg.tlsBase)]

/-! ## 5. Concrete AArch64 `V4Arch` Instances (`arm64V4Arch`, `arm64V4ArchNoTpidr`) -/

/-- Concrete AArch64 instantiation of `ProofLib.V4.V4Arch AtomSep.SepProp`. -/
@[expose] def arm64V4Arch : V4Arch AtomSep.SepProp where
  logic := AtomSep.IPM.instIpmLogicAtomSep
  DivW := RegWidth
  EnvCtx := Arm64EnvCtx
  CallCfg := Arm64CallCfg
  Loc := Arm64Loc
  tlsBase := fun cfg => cfg.tlsBase
  symAddr := fun ctx sym => ctx.symAddr sym
  hasCall := fun ctx sym cc spec => ctx.calls sym cc spec
  hasCallInd := fun ctx addr cc spec => ctx.callsInd addr cc spec
  rawTable := arm64IslandSpec.table
  rawRel := arm64IslandSpec.rawRel
  emitLeak := arm64EmitLeak
  emitLeak_erased := fun _ => rfl
  ditInv := arm64DitInv
  ditInv_erased := rfl
  ditInv_pers := arm64DitInv_pers
  exclFuel := AtomSep.exclFuel
  wpSyscall := arm64WpSyscall
  wpSyscall_mono := arm64WpSyscall_mono

/-- Concrete AArch64 `V4Arch` instance whose `wpSyscall` is `arm64WpSyscallNoTpidr` (zero
    `tpidrOwn` obligations on `SVC #0` sites), for `NoTpidr` lowering of atoms executing `SVC #0`. -/
@[expose] def arm64V4ArchNoTpidr : V4Arch AtomSep.SepProp :=
  { arm64V4Arch with
    wpSyscall := arm64WpSyscallNoTpidr
    wpSyscall_mono := arm64WpSyscallNoTpidr_mono }

/-- Parameterized AArch64 `V4Arch` selecting `arm64WpSyscallNoTpidr` when `svcNoTpidr = true` and
    `arm64WpSyscall` when `svcNoTpidr = false`, with every other field definitionally identical to
    `arm64V4Arch`. -/
@[expose] def arm64V4ArchOpt (svcNoTpidr : Bool) : V4Arch AtomSep.SepProp where
  logic := AtomSep.IPM.instIpmLogicAtomSep
  DivW := RegWidth
  EnvCtx := Arm64EnvCtx
  CallCfg := Arm64CallCfg
  Loc := Arm64Loc
  tlsBase := fun cfg => cfg.tlsBase
  symAddr := fun ctx sym => ctx.symAddr sym
  hasCall := fun ctx sym cc spec => ctx.calls sym cc spec
  hasCallInd := fun ctx addr cc spec => ctx.callsInd addr cc spec
  rawTable := arm64IslandSpec.table
  rawRel := arm64IslandSpec.rawRel
  emitLeak := arm64EmitLeak
  emitLeak_erased := fun _ => rfl
  ditInv := arm64DitInv
  ditInv_erased := rfl
  ditInv_pers := arm64DitInv_pers
  exclFuel := AtomSep.exclFuel
  wpSyscall := if svcNoTpidr then arm64WpSyscallNoTpidr else arm64WpSyscall
  wpSyscall_mono := by
    cases svcNoTpidr
    · exact arm64WpSyscall_mono
    · exact arm64WpSyscallNoTpidr_mono

@[simp] theorem arm64V4ArchOpt_false : arm64V4ArchOpt false = arm64V4Arch := rfl

@[simp] theorem arm64V4ArchOpt_true : arm64V4ArchOpt true = arm64V4ArchNoTpidr := rfl

/-! ## 6. Soundness & Ergonomics Lemmas -/

theorem arm64V4Arch_logic_eq :
    arm64V4Arch.logic = AtomSep.IPM.instIpmLogicAtomSep := rfl

@[simp] theorem arm64V4Arch_logic_emp :
    arm64V4Arch.logic.emp = AtomSep.emp := rfl

@[simp] theorem arm64V4Arch_logic_pure (φ : Prop) :
    arm64V4Arch.logic.pure φ = AtomSep.pure φ := rfl

@[simp] theorem arm64V4Arch_logic_sepConj (P Q : AtomSep.SepProp) :
    arm64V4Arch.logic.sepConj P Q = AtomSep.sepConj P Q := rfl

@[simp] theorem arm64V4Arch_logic_sepImp (P Q : AtomSep.SepProp) :
    arm64V4Arch.logic.sepImp P Q = AtomSep.sepImp P Q := rfl

@[simp] theorem arm64V4Arch_logic_sepExistsT {α : Type} (Φ : α → AtomSep.SepProp) :
    arm64V4Arch.logic.sepExistsT Φ = AtomSep.sepExists Φ := rfl

@[simp] theorem arm64V4Arch_logic_sepForallT {α : Type} (Φ : α → AtomSep.SepProp) :
    arm64V4Arch.logic.sepForallT Φ = AtomSep.sepForall Φ := rfl

@[simp] theorem arm64V4Arch_logic_bupd (P : AtomSep.SepProp) :
    arm64V4Arch.logic.bupd P = AtomSep.bupd P := rfl

@[simp] theorem arm64V4Arch_logic_sepOr (P Q : AtomSep.SepProp) :
    arm64V4Arch.logic.sepOr P Q = AtomSep.sepOr P Q := rfl

@[simp] theorem arm64V4Arch_logic_ptsTo (a : BitVec 64) (dq : AtomSep.Dfrac)
    (bs : List (BitVec 8)) :
    arm64V4Arch.logic.ptsTo a dq bs = AtomSep.ptsTo a dq bs := rfl

@[simp] theorem arm64V4Arch_logic_ptsToUninit (a : BitVec 64) (n : Nat) :
    arm64V4Arch.logic.ptsToUninit a n = AtomSep.ptsToUninit a n := rfl

@[simp] theorem arm64V4Arch_logic_entails (P Q : AtomSep.SepProp) :
    arm64V4Arch.logic.Entails P Q = AtomSep.Entails P Q := rfl

theorem arm64V4ArchNoTpidr_logic_eq :
    arm64V4ArchNoTpidr.logic = AtomSep.IPM.instIpmLogicAtomSep := rfl

@[simp] theorem arm64V4ArchNoTpidr_logic_emp :
    arm64V4ArchNoTpidr.logic.emp = AtomSep.emp := rfl

@[simp] theorem arm64V4ArchNoTpidr_logic_pure (φ : Prop) :
    arm64V4ArchNoTpidr.logic.pure φ = AtomSep.pure φ := rfl

@[simp] theorem arm64V4ArchNoTpidr_logic_sepConj (P Q : AtomSep.SepProp) :
    arm64V4ArchNoTpidr.logic.sepConj P Q = AtomSep.sepConj P Q := rfl

@[simp] theorem arm64V4ArchNoTpidr_logic_sepImp (P Q : AtomSep.SepProp) :
    arm64V4ArchNoTpidr.logic.sepImp P Q = AtomSep.sepImp P Q := rfl

@[simp] theorem arm64V4ArchNoTpidr_logic_sepExistsT {α : Type} (Φ : α → AtomSep.SepProp) :
    arm64V4ArchNoTpidr.logic.sepExistsT Φ = AtomSep.sepExists Φ := rfl

@[simp] theorem arm64V4ArchNoTpidr_logic_sepForallT {α : Type} (Φ : α → AtomSep.SepProp) :
    arm64V4ArchNoTpidr.logic.sepForallT Φ = AtomSep.sepForall Φ := rfl

@[simp] theorem arm64V4ArchNoTpidr_logic_bupd (P : AtomSep.SepProp) :
    arm64V4ArchNoTpidr.logic.bupd P = AtomSep.bupd P := rfl

@[simp] theorem arm64V4ArchNoTpidr_logic_sepOr (P Q : AtomSep.SepProp) :
    arm64V4ArchNoTpidr.logic.sepOr P Q = AtomSep.sepOr P Q := rfl

@[simp] theorem arm64V4ArchNoTpidr_logic_ptsTo (a : BitVec 64) (dq : AtomSep.Dfrac)
    (bs : List (BitVec 8)) :
    arm64V4ArchNoTpidr.logic.ptsTo a dq bs = AtomSep.ptsTo a dq bs := rfl

@[simp] theorem arm64V4ArchNoTpidr_logic_ptsToUninit (a : BitVec 64) (n : Nat) :
    arm64V4ArchNoTpidr.logic.ptsToUninit a n = AtomSep.ptsToUninit a n := rfl

@[simp] theorem arm64V4ArchNoTpidr_logic_entails (P Q : AtomSep.SepProp) :
    arm64V4ArchNoTpidr.logic.Entails P Q = AtomSep.Entails P Q := rfl

@[simp] theorem arm64V4ArchNoTpidr_rawTable : arm64V4ArchNoTpidr.rawTable = arm64RawTable :=
  arm64IslandSpec_table

@[simp] theorem arm64V4ArchNoTpidr_rawRel : arm64V4ArchNoTpidr.rawRel = arm64RawRel :=
  arm64IslandSpec_rawRel

@[simp] theorem arm64V4ArchNoTpidr_exclFuel (k : Nat) :
    arm64V4ArchNoTpidr.exclFuel k = AtomSep.exclFuel k := rfl

@[simp] theorem arm64V4ArchNoTpidr_emitLeak_erased (ev : LeakEvent) :
    arm64V4ArchNoTpidr.emitLeak .erased ev = AtomSep.emp := rfl

@[simp] theorem arm64V4ArchNoTpidr_ditInv_erased :
    arm64V4ArchNoTpidr.ditInv .erased = AtomSep.emp := rfl

@[simp] theorem arm64V4ArchNoTpidr_ditInv_traced :
    arm64V4ArchNoTpidr.ditInv .traced = AtomSep.ditOwn .discarded true := rfl

@[simp] theorem arm64V4ArchOpt_emitLeak_erased (svcNoTpidr : Bool) (ev : LeakEvent) :
    (arm64V4ArchOpt svcNoTpidr).emitLeak .erased ev = AtomSep.emp := rfl

theorem wpTerm_arm64V4ArchOpt_eq (svcNoTpidr : Bool) (lm : LeakModel) (envCtx : Arm64EnvCtx)
    (bid : BlockId) (jump : BlockId → List Val → AtomSep.SepProp)
    (post tailPost : List Val → AtomSep.SepProp) (term : Term) (env : List Val) :
    wpTerm (arm64V4ArchOpt svcNoTpidr) lm envCtx bid jump post tailPost term env =
      wpTerm arm64V4Arch lm envCtx bid jump post tailPost term env := by
  cases term <;> rfl

theorem wpOp_arm64V4ArchOpt_to_arm64V4Arch (svcNoTpidr : Bool) (lm : LeakModel)
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (op : Op) (env : List Val) (k : List Val → AtomSep.SepProp) :
    wpOp (arm64V4ArchOpt svcNoTpidr) lm envCtx cfg ab onExit op env k ⊢
      wpOp arm64V4Arch lm envCtx cfg ab onExit op env k := by
  cases op with
  | syscall nr args =>
      dsimp only [wpOp, arm64V4ArchOpt, arm64V4Arch]
      cases svcNoTpidr with
      | false => exact AtomSep.Entails.refl _
      | true =>
          simp only [↓reduceIte]
          exact AtomSep.sepConj_mono_right _
            (arm64WpSyscallNoTpidr_to_wpSyscall lm cfg onExit _ _ _)
  | _ => exact AtomSep.Entails.refl _

theorem wpOps_arm64V4ArchOpt_to_arm64V4Arch (svcNoTpidr : Bool) (lm : LeakModel)
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (ops : List Op) (env : List Val) (k : List Val → AtomSep.SepProp) :
    wpOps (arm64V4ArchOpt svcNoTpidr) lm envCtx cfg ab onExit ops env k ⊢
      wpOps arm64V4Arch lm envCtx cfg ab onExit ops env k := by
  induction ops generalizing env with
  | nil => exact AtomSep.Entails.refl _
  | cons op rest ih =>
      dsimp only [wpOps]
      refine AtomSep.Entails.trans
        (wpOp_arm64V4ArchOpt_to_arm64V4Arch svcNoTpidr lm envCtx cfg ab onExit op env _) ?_
      exact wpOp_mono arm64V4Arch lm envCtx cfg ab (fun _ _ h => h) op env ih

@[simp] theorem arm64V4Arch_rawTable : arm64V4Arch.rawTable = arm64RawTable :=
  arm64IslandSpec_table

@[simp] theorem arm64V4Arch_rawRel : arm64V4Arch.rawRel = arm64RawRel :=
  arm64IslandSpec_rawRel

@[simp] theorem arm64V4Arch_exclFuel (k : Nat) :
    arm64V4Arch.exclFuel k = AtomSep.exclFuel k := rfl

@[simp] theorem arm64V4Arch_emitLeak_erased (ev : LeakEvent) :
    arm64V4Arch.emitLeak .erased ev = AtomSep.emp := rfl

@[simp] theorem arm64V4Arch_ditInv_erased :
    arm64V4Arch.ditInv .erased = AtomSep.emp := rfl

@[simp] theorem arm64V4Arch_ditInv_traced :
    arm64V4Arch.ditInv .traced = AtomSep.ditOwn .discarded true := rfl

@[simp] theorem arm64V4Arch_emitLeak_traced_rawVarTime (id : RawId) :
    arm64V4Arch.emitLeak .traced (.rawVarTime id) = AtomSep.pure False := rfl

@[simp] theorem arm64V4Arch_emitLeak_traced_memRead (addr : BitVec 64) (w : MemW) :
    arm64V4Arch.emitLeak .traced (.memRead addr w) =
      (AtomSep.memCredits w.bytes ∗ AtomSep.ditOwn .discarded true) := rfl

@[simp] theorem arm64V4Arch_emitLeak_traced_memWrite (addr : BitVec 64) (w : MemW) :
    arm64V4Arch.emitLeak .traced (.memWrite addr w) =
      (AtomSep.memCredits w.bytes ∗ AtomSep.ditOwn .discarded true) := rfl

/-- Any syscall outside `arm64SyscallContract.whitelist` fails closed (`⌜False⌝`). -/
theorem arm64V4Arch_wpSyscall_disallowed (lm : LeakModel) (cfg : Arm64CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (nr : BitVec 64) (args : List Val) (k : Val → AtomSep.SepProp)
    (hNone : arm64SyscallContract.whitelist nr = none) :
    arm64V4Arch.wpSyscall lm cfg onExit nr args k = AtomSep.pure False := by
  change arm64WpSyscall lm cfg onExit nr args k = AtomSep.pure False
  unfold arm64WpSyscall
  rw [hNone]

/-- Bridge a concrete `SVC #0` `ExecAtEff` derivation into `arm64V4Arch.wpSyscall` for exiting
    syscalls (`exit`, `exit_group`). -/
theorem arm64V4Arch_wpSyscall_of_execAtEff {lm : LeakModel} {cfg : Arm64CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {nr : BitVec 64} {sc : SyscallId} {args : List Val} {k : Val → AtomSep.SepProp}
    {P : AtomSep.SepProp}
    (hWl : arm64SyscallContract.whitelist nr = some sc)
    (hExit : sc.isExiting = true)
    (hExec : ∀ (pc : BitVec 64) (rb : AtomSep.MachineRegs) (dq : AtomSep.Dfrac)
      (tr : List (AsmCore.Effect RegWidth)),
      pc.toNat % 4 = 0 → arm64SyscallRegsMatch nr args rb →
      (P ∗ arm64SyscallSite pc rb dq cfg.tlsBase ∗ arm64SyscallLeakRes lm tr) ⊢
        AtomSep.ExecAtEff onExit pc) :
    P ⊢ arm64V4Arch.wpSyscall lm cfg onExit nr args k := by
  change P ⊢ arm64WpSyscall lm cfg onExit nr args k
  unfold arm64WpSyscall
  simp only [hWl, hExit, ↓reduceIte]
  refine AtomSep.sepForall_intro fun pc => AtomSep.sepForall_intro fun rb =>
    AtomSep.sepForall_intro fun dq => AtomSep.sepForall_intro fun tr => ?_
  refine AtomSep.sepImp_intro ?_
  rw [AtomSep.sepConj_comm]
  refine AtomSep.pure_sepConj_elim_left fun ⟨hAlign, hMatch⟩ => ?_
  refine AtomSep.sepImp_intro ?_
  exact hExec pc rb dq tr hAlign hMatch

/-- Bridge a concrete `SVC #0` `ReachesEffAt` derivation into `arm64V4Arch.wpSyscall` for
    non-exiting whitelisted syscalls. -/
theorem arm64V4Arch_wpSyscall_of_reachesEffAt {lm : LeakModel} {cfg : Arm64CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {nr : BitVec 64} {sc : SyscallId} {args : List Val} {k : Val → AtomSep.SepProp}
    {P : AtomSep.SepProp}
    (hWl : arm64SyscallContract.whitelist nr = some sc)
    (hNonExit : sc.isExiting = false)
    (hReach : ∀ (onExit' : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop),
      (∀ o tr, onExit o tr → onExit' o tr) →
      ∀ (pc : BitVec 64) (rb : AtomSep.MachineRegs) (dq : AtomSep.Dfrac)
        (tr : List (AsmCore.Effect RegWidth)),
        pc.toNat % 4 = 0 → arm64SyscallRegsMatch nr args rb →
        ∃ (retVal : BitVec 64) (tr' : List (AsmCore.Effect RegWidth)),
          AtomSep.Effects.ReachesEffAt onExit' pc
            (P ∗ arm64SyscallSite pc rb dq cfg.tlsBase ∗ arm64SyscallLeakRes lm tr)
            (pc + 4#64)
            (arm64DitInv lm ∗ AtomSep.tpidrOwn dq cfg.tlsBase ∗
              arm64SyscallLeakRes lm tr' ∗
              AtomSep.regsOwn { rb with x0 := retVal } ∗ k (.int .w64 retVal))) :
    P ⊢ arm64V4Arch.wpSyscall lm cfg onExit nr args k := by
  change P ⊢ arm64WpSyscall lm cfg onExit nr args k
  unfold arm64WpSyscall
  simp only [hWl, hNonExit, Bool.false_eq_true, ↓reduceIte]
  refine AtomSep.sepForall_intro fun pc => AtomSep.sepForall_intro fun rb =>
    AtomSep.sepForall_intro fun dq => AtomSep.sepForall_intro fun tr => ?_
  refine AtomSep.sepImp_intro ?_
  rw [AtomSep.sepConj_comm]
  refine AtomSep.pure_sepConj_elim_left fun ⟨hAlign, hMatch⟩ => ?_
  refine AtomSep.sepImp_intro ?_
  refine AtomSep.sepForall_intro fun onExit' => ?_
  refine AtomSep.sepImp_intro ?_
  rw [AtomSep.sepConj_comm]
  refine AtomSep.pure_sepConj_elim_left fun hSub => ?_
  rcases hReach onExit' hSub pc rb dq tr hAlign hMatch with ⟨retVal, tr', hStep⟩
  have hWp := AtomSep.Effects.wpAtEff_of_reachesEff hStep
  refine AtomSep.Entails.trans hWp (AtomSep.Effects.wpAtEff_mono fun pc' => ?_)
  refine AtomSep.sepConj_mono_right _ ?_
  refine AtomSep.sepConj_mono_right _ ?_
  refine AtomSep.sepConj_mono_right _ ?_
  refine AtomSep.Entails.trans ?_
    (AtomSep.sepExists_intro
      (fun r => ∃ₛ tr'' : List (AsmCore.Effect RegWidth),
        arm64SyscallLeakRes lm tr'' ∗
        AtomSep.regsOwn { rb with x0 := r } ∗
        k (.int .w64 r)) retVal)
  exact AtomSep.sepExists_intro
    (fun tr'' => arm64SyscallLeakRes lm tr'' ∗
      AtomSep.regsOwn { rb with x0 := retVal } ∗
      k (.int .w64 retVal)) tr'

/-- Specialize `arm64V4Arch.wpSyscall` to a concrete `SVC #0` site for exiting syscalls. -/
theorem arm64V4Arch_wpSyscall_elim_execAtEff {lm : LeakModel} {cfg : Arm64CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {nr : BitVec 64} {sc : SyscallId} {args : List Val} {k : Val → AtomSep.SepProp}
    {pc : BitVec 64} {rb : AtomSep.MachineRegs} {dq : AtomSep.Dfrac}
    {tr : List (AsmCore.Effect RegWidth)}
    (hWl : arm64SyscallContract.whitelist nr = some sc)
    (hExit : sc.isExiting = true)
    (hAlign : pc.toNat % 4 = 0)
    (hMatch : arm64SyscallRegsMatch nr args rb) :
    (arm64V4Arch.wpSyscall lm cfg onExit nr args k ∗
      arm64SyscallSite pc rb dq cfg.tlsBase ∗ arm64SyscallLeakRes lm tr) ⊢
      AtomSep.ExecAtEff onExit pc := by
  change (arm64WpSyscall lm cfg onExit nr args k ∗
      (arm64SyscallSite pc rb dq cfg.tlsBase ∗ arm64SyscallLeakRes lm tr)) ⊢
    AtomSep.ExecAtEff onExit pc
  unfold arm64WpSyscall
  simp only [hWl, hExit, ↓reduceIte]
  refine AtomSep.Entails.trans
    (AtomSep.sepConj_mono_left _
      (AtomSep.Entails.trans (AtomSep.sepForall_elim _ pc)
        (AtomSep.Entails.trans (AtomSep.sepForall_elim _ rb)
          (AtomSep.Entails.trans (AtomSep.sepForall_elim _ dq)
            (AtomSep.sepForall_elim _ tr))))) ?_
  refine AtomSep.sepImp_elim ?_
  have hPure :
      (⌜pc.toNat % 4 = 0 ∧ arm64SyscallRegsMatch nr args rb⌝ -∗
        (arm64SyscallSite pc rb dq cfg.tlsBase ∗ arm64SyscallLeakRes lm tr) -∗
          AtomSep.ExecAtEff onExit pc) ⊢
      ((arm64SyscallSite pc rb dq cfg.tlsBase ∗ arm64SyscallLeakRes lm tr) -∗
        AtomSep.ExecAtEff onExit pc) := by
    have h1 := AtomSep.pure_sepConj_intro_left
      (φ := pc.toNat % 4 = 0 ∧ arm64SyscallRegsMatch nr args rb)
      (P := ⌜pc.toNat % 4 = 0 ∧ arm64SyscallRegsMatch nr args rb⌝ -∗
        (arm64SyscallSite pc rb dq cfg.tlsBase ∗ arm64SyscallLeakRes lm tr) -∗
          AtomSep.ExecAtEff onExit pc)
      ⟨hAlign, hMatch⟩ (AtomSep.Entails.refl _)
    refine AtomSep.Entails.trans h1 ?_
    rw [AtomSep.sepConj_comm]
    exact AtomSep.sepImp_elim (AtomSep.Entails.refl _)
  exact hPure

/-- Specialize `arm64V4Arch.wpSyscall` to a concrete `SVC #0` site for non-exiting syscalls. -/
theorem arm64V4Arch_wpSyscall_elim_wpAtEff {lm : LeakModel} {cfg : Arm64CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {nr : BitVec 64} {sc : SyscallId} {args : List Val} {k : Val → AtomSep.SepProp}
    {pc : BitVec 64} {rb : AtomSep.MachineRegs} {dq : AtomSep.Dfrac}
    {tr : List (AsmCore.Effect RegWidth)}
    (hWl : arm64SyscallContract.whitelist nr = some sc)
    (hNonExit : sc.isExiting = false)
    (hAlign : pc.toNat % 4 = 0)
    (hMatch : arm64SyscallRegsMatch nr args rb) :
    (arm64V4Arch.wpSyscall lm cfg onExit nr args k ∗
      arm64SyscallSite pc rb dq cfg.tlsBase ∗ arm64SyscallLeakRes lm tr) ⊢
      AtomSep.Effects.WpAtEff onExit pc (fun pc' =>
        ⌜pc' = pc + 4#64⌝ ∗
        arm64DitInv lm ∗
        AtomSep.tpidrOwn dq cfg.tlsBase ∗
        ∃ₛ r : BitVec 64, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
          arm64SyscallLeakRes lm tr' ∗
          AtomSep.regsOwn { rb with x0 := r } ∗
          k (.int .w64 r)) := by
  change (arm64WpSyscall lm cfg onExit nr args k ∗
      (arm64SyscallSite pc rb dq cfg.tlsBase ∗ arm64SyscallLeakRes lm tr)) ⊢ _
  unfold arm64WpSyscall
  simp only [hWl, hNonExit, Bool.false_eq_true, ↓reduceIte]
  refine AtomSep.Entails.trans
    (AtomSep.sepConj_mono_left _
      (AtomSep.Entails.trans (AtomSep.sepForall_elim _ pc)
        (AtomSep.Entails.trans (AtomSep.sepForall_elim _ rb)
          (AtomSep.Entails.trans (AtomSep.sepForall_elim _ dq)
            (AtomSep.sepForall_elim _ tr))))) ?_
  have hStep :
      ((⌜pc.toNat % 4 = 0 ∧ arm64SyscallRegsMatch nr args rb⌝ -∗
        (arm64SyscallSite pc rb dq cfg.tlsBase ∗ arm64SyscallLeakRes lm tr) -∗
        ∀ₛ onExit' : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop,
          ⌜∀ o tr, onExit o tr → onExit' o tr⌝ -∗
          AtomSep.Effects.WpAtEff onExit' pc (fun pc' =>
            ⌜pc' = pc + 4#64⌝ ∗ arm64DitInv lm ∗ AtomSep.tpidrOwn dq cfg.tlsBase ∗
            ∃ₛ r : BitVec 64, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
              arm64SyscallLeakRes lm tr' ∗ AtomSep.regsOwn { rb with x0 := r } ∗
              k (.int .w64 r))) ∗
        (arm64SyscallSite pc rb dq cfg.tlsBase ∗ arm64SyscallLeakRes lm tr)) ⊢
      (∀ₛ onExit' : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop,
        ⌜∀ o tr, onExit o tr → onExit' o tr⌝ -∗
        AtomSep.Effects.WpAtEff onExit' pc (fun pc' =>
          ⌜pc' = pc + 4#64⌝ ∗ arm64DitInv lm ∗ AtomSep.tpidrOwn dq cfg.tlsBase ∗
          ∃ₛ r : BitVec 64, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
            arm64SyscallLeakRes lm tr' ∗ AtomSep.regsOwn { rb with x0 := r } ∗
            k (.int .w64 r))) := by
    refine AtomSep.sepImp_elim ?_
    refine AtomSep.Entails.trans
      (AtomSep.pure_sepConj_intro_left
        (φ := pc.toNat % 4 = 0 ∧ arm64SyscallRegsMatch nr args rb)
        ⟨hAlign, hMatch⟩ (AtomSep.Entails.refl _)) ?_
    rw [AtomSep.sepConj_comm]
    exact AtomSep.sepImp_elim (AtomSep.Entails.refl _)
  refine AtomSep.Entails.trans hStep ?_
  refine AtomSep.Entails.trans (AtomSep.sepForall_elim _ onExit) ?_
  refine AtomSep.Entails.trans
    (AtomSep.pure_sepConj_intro_left
      (φ := ∀ o tr, onExit o tr → onExit o tr)
      (fun _ _ h => h) (AtomSep.Entails.refl _)) ?_
  rw [AtomSep.sepConj_comm]
  exact AtomSep.sepImp_elim (AtomSep.Entails.refl _)

/-- Any syscall outside `arm64SyscallContract.whitelist` fails closed (`⌜False⌝`) under
    `arm64V4ArchNoTpidr`. -/
theorem arm64V4ArchNoTpidr_wpSyscall_disallowed (lm : LeakModel) (cfg : Arm64CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (nr : BitVec 64) (args : List Val) (k : Val → AtomSep.SepProp)
    (hNone : arm64SyscallContract.whitelist nr = none) :
    arm64V4ArchNoTpidr.wpSyscall lm cfg onExit nr args k = AtomSep.pure False := by
  change arm64WpSyscallNoTpidr lm cfg onExit nr args k = AtomSep.pure False
  unfold arm64WpSyscallNoTpidr
  rw [hNone]

/-- Bridge a concrete `tpidr`-free `SVC #0` `ExecAtEff` derivation into
    `arm64V4ArchNoTpidr.wpSyscall` for exiting syscalls (`exit`, `exit_group`). -/
theorem arm64V4ArchNoTpidr_wpSyscall_of_execAtEff {lm : LeakModel} {cfg : Arm64CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {nr : BitVec 64} {sc : SyscallId} {args : List Val} {k : Val → AtomSep.SepProp}
    {P : AtomSep.SepProp}
    (hWl : arm64SyscallContract.whitelist nr = some sc)
    (hExit : sc.isExiting = true)
    (hExec : ∀ (pc : BitVec 64) (rb : AtomSep.MachineRegs)
      (tr : List (AsmCore.Effect RegWidth)),
      pc.toNat % 4 = 0 → arm64SyscallRegsMatch nr args rb →
      (P ∗ arm64SyscallSiteNoTpidr pc rb ∗ arm64SyscallLeakRes lm tr) ⊢
        AtomSep.ExecAtEff onExit pc) :
    P ⊢ arm64V4ArchNoTpidr.wpSyscall lm cfg onExit nr args k := by
  change P ⊢ arm64WpSyscallNoTpidr lm cfg onExit nr args k
  unfold arm64WpSyscallNoTpidr
  simp only [hWl, hExit, ↓reduceIte]
  refine AtomSep.sepForall_intro fun pc => AtomSep.sepForall_intro fun rb =>
    AtomSep.sepForall_intro fun tr => ?_
  refine AtomSep.sepImp_intro ?_
  rw [AtomSep.sepConj_comm]
  refine AtomSep.pure_sepConj_elim_left fun ⟨hAlign, hMatch⟩ => ?_
  refine AtomSep.sepImp_intro ?_
  exact hExec pc rb tr hAlign hMatch

/-- Bridge a concrete `tpidr`-free `SVC #0` `ReachesEffAt` derivation into
    `arm64V4ArchNoTpidr.wpSyscall` for non-exiting whitelisted syscalls. -/
theorem arm64V4ArchNoTpidr_wpSyscall_of_reachesEffAt {lm : LeakModel} {cfg : Arm64CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {nr : BitVec 64} {sc : SyscallId} {args : List Val} {k : Val → AtomSep.SepProp}
    {P : AtomSep.SepProp}
    (hWl : arm64SyscallContract.whitelist nr = some sc)
    (hNonExit : sc.isExiting = false)
    (hReach : ∀ (onExit' : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop),
      (∀ o tr, onExit o tr → onExit' o tr) →
      ∀ (pc : BitVec 64) (rb : AtomSep.MachineRegs)
        (tr : List (AsmCore.Effect RegWidth)),
        pc.toNat % 4 = 0 → arm64SyscallRegsMatch nr args rb →
        ∃ (retVal : BitVec 64) (tr' : List (AsmCore.Effect RegWidth)),
          AtomSep.Effects.ReachesEffAt onExit' pc
            (P ∗ arm64SyscallSiteNoTpidr pc rb ∗ arm64SyscallLeakRes lm tr)
            (pc + 4#64)
            (arm64DitInv lm ∗
              arm64SyscallLeakRes lm tr' ∗
              AtomSep.regsOwn { rb with x0 := retVal } ∗ k (.int .w64 retVal))) :
    P ⊢ arm64V4ArchNoTpidr.wpSyscall lm cfg onExit nr args k := by
  change P ⊢ arm64WpSyscallNoTpidr lm cfg onExit nr args k
  unfold arm64WpSyscallNoTpidr
  simp only [hWl, hNonExit, Bool.false_eq_true, ↓reduceIte]
  refine AtomSep.sepForall_intro fun pc => AtomSep.sepForall_intro fun rb =>
    AtomSep.sepForall_intro fun tr => ?_
  refine AtomSep.sepImp_intro ?_
  rw [AtomSep.sepConj_comm]
  refine AtomSep.pure_sepConj_elim_left fun ⟨hAlign, hMatch⟩ => ?_
  refine AtomSep.sepImp_intro ?_
  refine AtomSep.sepForall_intro fun onExit' => ?_
  refine AtomSep.sepImp_intro ?_
  rw [AtomSep.sepConj_comm]
  refine AtomSep.pure_sepConj_elim_left fun hSub => ?_
  rcases hReach onExit' hSub pc rb tr hAlign hMatch with ⟨retVal, tr', hStep⟩
  have hWp := AtomSep.Effects.wpAtEff_of_reachesEff hStep
  refine AtomSep.Entails.trans hWp (AtomSep.Effects.wpAtEff_mono fun pc' => ?_)
  refine AtomSep.sepConj_mono_right _ ?_
  refine AtomSep.sepConj_mono_right _ ?_
  refine AtomSep.Entails.trans ?_
    (AtomSep.sepExists_intro
      (fun r => ∃ₛ tr'' : List (AsmCore.Effect RegWidth),
        arm64SyscallLeakRes lm tr'' ∗
        AtomSep.regsOwn { rb with x0 := r } ∗
        k (.int .w64 r)) retVal)
  exact AtomSep.sepExists_intro
    (fun tr'' => arm64SyscallLeakRes lm tr'' ∗
      AtomSep.regsOwn { rb with x0 := retVal } ∗
      k (.int .w64 retVal)) tr'

/-- Specialize `arm64V4ArchNoTpidr.wpSyscall` to a concrete `SVC #0` site for exiting syscalls. -/
theorem arm64V4ArchNoTpidr_wpSyscall_elim_execAtEff {lm : LeakModel} {cfg : Arm64CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {nr : BitVec 64} {sc : SyscallId} {args : List Val} {k : Val → AtomSep.SepProp}
    {pc : BitVec 64} {rb : AtomSep.MachineRegs}
    {tr : List (AsmCore.Effect RegWidth)}
    (hWl : arm64SyscallContract.whitelist nr = some sc)
    (hExit : sc.isExiting = true)
    (hAlign : pc.toNat % 4 = 0)
    (hMatch : arm64SyscallRegsMatch nr args rb) :
    (arm64V4ArchNoTpidr.wpSyscall lm cfg onExit nr args k ∗
      arm64SyscallSiteNoTpidr pc rb ∗ arm64SyscallLeakRes lm tr) ⊢
      AtomSep.ExecAtEff onExit pc := by
  change (arm64WpSyscallNoTpidr lm cfg onExit nr args k ∗
      (arm64SyscallSiteNoTpidr pc rb ∗ arm64SyscallLeakRes lm tr)) ⊢
    AtomSep.ExecAtEff onExit pc
  unfold arm64WpSyscallNoTpidr
  simp only [hWl, hExit, ↓reduceIte]
  refine AtomSep.Entails.trans
    (AtomSep.sepConj_mono_left _
      (AtomSep.Entails.trans (AtomSep.sepForall_elim _ pc)
        (AtomSep.Entails.trans (AtomSep.sepForall_elim _ rb)
          (AtomSep.sepForall_elim _ tr)))) ?_
  refine AtomSep.sepImp_elim ?_
  have hPure :
      (⌜pc.toNat % 4 = 0 ∧ arm64SyscallRegsMatch nr args rb⌝ -∗
        (arm64SyscallSiteNoTpidr pc rb ∗ arm64SyscallLeakRes lm tr) -∗
          AtomSep.ExecAtEff onExit pc) ⊢
      ((arm64SyscallSiteNoTpidr pc rb ∗ arm64SyscallLeakRes lm tr) -∗
        AtomSep.ExecAtEff onExit pc) := by
    have h1 := AtomSep.pure_sepConj_intro_left
      (φ := pc.toNat % 4 = 0 ∧ arm64SyscallRegsMatch nr args rb)
      (P := ⌜pc.toNat % 4 = 0 ∧ arm64SyscallRegsMatch nr args rb⌝ -∗
        (arm64SyscallSiteNoTpidr pc rb ∗ arm64SyscallLeakRes lm tr) -∗
          AtomSep.ExecAtEff onExit pc)
      ⟨hAlign, hMatch⟩ (AtomSep.Entails.refl _)
    refine AtomSep.Entails.trans h1 ?_
    rw [AtomSep.sepConj_comm]
    exact AtomSep.sepImp_elim (AtomSep.Entails.refl _)
  exact hPure

/-- Specialize `arm64V4ArchNoTpidr.wpSyscall` to a concrete `SVC #0` site for non-exiting syscalls. -/
theorem arm64V4ArchNoTpidr_wpSyscall_elim_wpAtEff {lm : LeakModel} {cfg : Arm64CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {nr : BitVec 64} {sc : SyscallId} {args : List Val} {k : Val → AtomSep.SepProp}
    {pc : BitVec 64} {rb : AtomSep.MachineRegs}
    {tr : List (AsmCore.Effect RegWidth)}
    (hWl : arm64SyscallContract.whitelist nr = some sc)
    (hNonExit : sc.isExiting = false)
    (hAlign : pc.toNat % 4 = 0)
    (hMatch : arm64SyscallRegsMatch nr args rb) :
    (arm64V4ArchNoTpidr.wpSyscall lm cfg onExit nr args k ∗
      arm64SyscallSiteNoTpidr pc rb ∗ arm64SyscallLeakRes lm tr) ⊢
      AtomSep.Effects.WpAtEff onExit pc (fun pc' =>
        ⌜pc' = pc + 4#64⌝ ∗
        arm64DitInv lm ∗
        ∃ₛ r : BitVec 64, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
          arm64SyscallLeakRes lm tr' ∗
          AtomSep.regsOwn { rb with x0 := r } ∗
          k (.int .w64 r)) := by
  change (arm64WpSyscallNoTpidr lm cfg onExit nr args k ∗
      (arm64SyscallSiteNoTpidr pc rb ∗ arm64SyscallLeakRes lm tr)) ⊢ _
  unfold arm64WpSyscallNoTpidr
  simp only [hWl, hNonExit, Bool.false_eq_true, ↓reduceIte]
  refine AtomSep.Entails.trans
    (AtomSep.sepConj_mono_left _
      (AtomSep.Entails.trans (AtomSep.sepForall_elim _ pc)
        (AtomSep.Entails.trans (AtomSep.sepForall_elim _ rb)
          (AtomSep.sepForall_elim _ tr)))) ?_
  have hStep :
      ((⌜pc.toNat % 4 = 0 ∧ arm64SyscallRegsMatch nr args rb⌝ -∗
        (arm64SyscallSiteNoTpidr pc rb ∗ arm64SyscallLeakRes lm tr) -∗
        ∀ₛ onExit' : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop,
          ⌜∀ o tr, onExit o tr → onExit' o tr⌝ -∗
          AtomSep.Effects.WpAtEff onExit' pc (fun pc' =>
            ⌜pc' = pc + 4#64⌝ ∗ arm64DitInv lm ∗
            ∃ₛ r : BitVec 64, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
              arm64SyscallLeakRes lm tr' ∗ AtomSep.regsOwn { rb with x0 := r } ∗
              k (.int .w64 r))) ∗
        (arm64SyscallSiteNoTpidr pc rb ∗ arm64SyscallLeakRes lm tr)) ⊢
      (∀ₛ onExit' : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop,
        ⌜∀ o tr, onExit o tr → onExit' o tr⌝ -∗
        AtomSep.Effects.WpAtEff onExit' pc (fun pc' =>
          ⌜pc' = pc + 4#64⌝ ∗ arm64DitInv lm ∗
          ∃ₛ r : BitVec 64, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
            arm64SyscallLeakRes lm tr' ∗ AtomSep.regsOwn { rb with x0 := r } ∗
            k (.int .w64 r))) := by
    refine AtomSep.sepImp_elim ?_
    refine AtomSep.Entails.trans
      (AtomSep.pure_sepConj_intro_left
        (φ := pc.toNat % 4 = 0 ∧ arm64SyscallRegsMatch nr args rb)
        ⟨hAlign, hMatch⟩ (AtomSep.Entails.refl _)) ?_
    rw [AtomSep.sepConj_comm]
    exact AtomSep.sepImp_elim (AtomSep.Entails.refl _)
  refine AtomSep.Entails.trans hStep ?_
  refine AtomSep.Entails.trans (AtomSep.sepForall_elim _ onExit) ?_
  refine AtomSep.Entails.trans
    (AtomSep.pure_sepConj_intro_left
      (φ := ∀ o tr, onExit o tr → onExit o tr)
      (fun _ _ h => h) (AtomSep.Entails.refl _)) ?_
  rw [AtomSep.sepConj_comm]
  exact AtomSep.sepImp_elim (AtomSep.Entails.refl _)

/-- Unbounded traced effects mint any CT-preserving `arm64EmitLeak .traced ev` while preserving
    `arm64TracedEffectsUnbounded ct st` intact. -/
theorem arm64TracedEffectsUnbounded_mint_emitLeak (ct : List _root_.Arm64.Effect)
    (st : List AsmCore.SyscallEvent) (ev : LeakEvent) (hCt : ev.preservesCT) :
    arm64TracedEffectsUnbounded ct st ⊢
      (arm64TracedEffectsUnbounded ct st ∗ arm64EmitLeak .traced ev) := by
  have hDitDup :
      AtomSep.ditOwn .discarded true =
        (AtomSep.ditOwn .discarded true ∗ AtomSep.ditOwn .discarded true) :=
    AtomSep.pers_dup (AtomSep.ditOwn .discarded true)
  have hComm3 : ∀ (A B C : AtomSep.SepProp), (A ∗ B ∗ C) = (B ∗ A ∗ C) := fun A B C => by
    rw [← AtomSep.sepConj_assoc A B C, AtomSep.sepConj_comm A B, AtomSep.sepConj_assoc]
  cases ev with
  | rawVarTime _ =>
      simp [LeakEvent.preservesCT, LeakEvent.isVarTime] at hCt
  | memRead _ w =>
      dsimp only [arm64TracedEffectsUnbounded, arm64EmitLeak]
      refine AtomSep.Entails.of_eq ?_
      conv => lhs; rw [hDitDup, AtomSep.memCreditsUnbounded_split w.bytes]
      simp only [AtomSep.sepConj_assoc]
      rw [hComm3 (AtomSep.ditOwn .discarded true) AtomSep.memCreditsUnbounded _]
      rw [hComm3 (AtomSep.ditOwn .discarded true) (AtomSep.memCredits w.bytes) _]
      rw [AtomSep.sepConj_comm (AtomSep.ditOwn .discarded true) (AtomSep.syscallTraceOwn st)]
      rw [hComm3 (AtomSep.memCredits w.bytes) (AtomSep.syscallTraceOwn st) _]
  | memWrite _ w =>
      dsimp only [arm64TracedEffectsUnbounded, arm64EmitLeak]
      refine AtomSep.Entails.of_eq ?_
      conv => lhs; rw [hDitDup, AtomSep.memCreditsUnbounded_split w.bytes]
      simp only [AtomSep.sepConj_assoc]
      rw [hComm3 (AtomSep.ditOwn .discarded true) AtomSep.memCreditsUnbounded _]
      rw [hComm3 (AtomSep.ditOwn .discarded true) (AtomSep.memCredits w.bytes) _]
      rw [AtomSep.sepConj_comm (AtomSep.ditOwn .discarded true) (AtomSep.syscallTraceOwn st)]
      rw [hComm3 (AtomSep.memCredits w.bytes) (AtomSep.syscallTraceOwn st) _]
  | _ =>
      dsimp only [arm64TracedEffectsUnbounded, arm64EmitLeak]
      refine AtomSep.Entails.of_eq ?_
      conv => lhs; rw [hDitDup]
      simp only [AtomSep.sepConj_assoc]
      rw [hComm3 (AtomSep.ditOwn .discarded true) AtomSep.memCreditsUnbounded _]
      rw [AtomSep.sepConj_comm (AtomSep.ditOwn .discarded true) (AtomSep.syscallTraceOwn st)]

/-- Split `w.bytes` memory credits and a persistent `ditOwn .discarded true` copy out of
    `arm64TracedEffects ct st (w.bytes + rest)` to satisfy `arm64EmitLeak .traced (.memRead addr w)`. -/
theorem arm64TracedEffects_split_memRead (ct : List _root_.Arm64.Effect)
    (st : List AsmCore.SyscallEvent) (addr : BitVec 64) (w : MemW) (rest : Nat) :
    arm64TracedEffects ct st (w.bytes + rest) ⊢
      (arm64EmitLeak .traced (.memRead addr w) ∗ arm64TracedEffects ct st rest) := by
  have hDitDup :
      AtomSep.ditOwn .discarded true =
        (AtomSep.ditOwn .discarded true ∗ AtomSep.ditOwn .discarded true) :=
    AtomSep.pers_dup (AtomSep.ditOwn .discarded true)
  have hComm3 : ∀ (A B C : AtomSep.SepProp), (A ∗ B ∗ C) = (B ∗ A ∗ C) := fun A B C => by
    rw [← AtomSep.sepConj_assoc A B C, AtomSep.sepConj_comm A B, AtomSep.sepConj_assoc]
  dsimp only [arm64TracedEffects, arm64EmitLeak]
  refine AtomSep.Entails.of_eq ?_
  conv => lhs; rw [hDitDup, AtomSep.memCredits_add w.bytes rest]
  simp only [AtomSep.sepConj_assoc]
  rw [hComm3 (AtomSep.ditOwn .discarded true) (AtomSep.memCredits w.bytes) _]
  rw [hComm3 (AtomSep.ditOwn .discarded true) (AtomSep.memCredits w.bytes) _]
  rw [hComm3 (AtomSep.ctTraceOwn ct) (AtomSep.memCredits w.bytes) _]
  rw [hComm3 (AtomSep.ctTraceOwn ct) (AtomSep.ditOwn .discarded true) _]

/-- Split `w.bytes` memory credits and a persistent `ditOwn .discarded true` copy out of
    `arm64TracedEffects ct st (w.bytes + rest)` to satisfy `arm64EmitLeak .traced (.memWrite addr w)`. -/
theorem arm64TracedEffects_split_memWrite (ct : List _root_.Arm64.Effect)
    (st : List AsmCore.SyscallEvent) (addr : BitVec 64) (w : MemW) (rest : Nat) :
    arm64TracedEffects ct st (w.bytes + rest) ⊢
      (arm64EmitLeak .traced (.memWrite addr w) ∗ arm64TracedEffects ct st rest) :=
  arm64TracedEffects_split_memRead ct st addr w rest

end

end ProofLib.Arm64.V4
