/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.ABI.V2.Contract
public import ProofLib.Effects.Hoare
public import ProofLib.Effects.ABICore
public import ProofLib.Core.ObjUnit

/-!
# Compositional Traced Procedure Contracts (`ProofLib.Effects.ABI`)

- **Layer / Role**: Untrusted verification infrastructure (`ProofLib:Effects`, `Role::Proof`).
- **Purpose**: AArch64 specializations of `ProofLib.Effects.ABICore` over `WpAtEff`,
  `AtomSep.ABI.V2.CallSpec`, and orthogonal effect channels:
  1. `FnSpecEffAt`, `SymFnSpecEff`, and existential `CtFnSpecAt` backed by `arm64EffAbiArch`.
  2. `CallSpec` decorators (`withMemBound`, `withMemExact`, `withCt`, `withCtMemExact`,
     `withCtMemBound`).
  3. Direct AArch64 `BL` / `RET` call/return stepping rules over `FnSpecEffAt`.
-/

set_option autoImplicit false

public section

namespace AtomSep.Effects

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.IPM AtomSep.ABI.V2 AtomSep.ObjLink

/-- Canonical AArch64 `EffAbiArch` instance over `AtomSep.SepProp` and `Arm64.Effect`. -/
@[expose, reducible] def arm64EffAbiArch : EffAbiArch SepProp Effect where
  toEffHoareArch := arm64EffHoareArch
  Regs := MachineRegs
  CallSig := CallSig
  sp := fun rb => rb.sp
  retPc := fun rb => rb.x30
  entrySpOk := fun sig rb cap => rb.sp.toNat % 16 = 0 ∧ sig.stackNeed ≤ cap
  regsOwn := regsOwn
  StackBelow := StackBelow
  readArgs := fun sig rb => sig.readArgs rb
  readRets := fun sig rb => sig.readRets rb
  calleeSavedPreserved := fun sig rb rb' => CalleeSavedPreservedFor sig.flavor rb rb'

/-! ## 1. Persistent Traced Function Contracts (`FnSpecEffAt`, `SymFnSpecEff`, `CtFnSpecAt`) -/

/-- First-class persistent AAPCS64 traced procedure contract at address `entry`. -/
@[expose] def FnSpecEffAt (onExit : ProcessOutcome → List Effect → Prop) (entry : BitVec 64)
    (spec : CallSpec) : SepProp :=
  □ (∀ₛ (rb : MachineRegs) (cap : Nat),
    ⌜rb.sp.toNat % 16 = 0 ∧ spec.sig.stackNeed ≤ cap⌝ -∗
    regsOwn rb -∗
    StackBelow rb.sp cap -∗
    spec.pre (spec.sig.readArgs rb) -∗
    WpAtEff onExit entry (fun pc' =>
      ⌜pc' = rb.x30⌝ ∗
      ∃ₛ rb', ⌜CalleeSavedPreservedFor spec.sig.flavor rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp cap ∗
        spec.post (spec.sig.readArgs rb) (spec.sig.readRets rb')))

instance instSepPersistentFnSpecEffAt (onExit : ProcessOutcome → List Effect → Prop)
    (entry : BitVec 64) (spec : CallSpec) :
    SepPersistent (FnSpecEffAt onExit entry spec) :=
  fnSpecEffAtG_pers arm64EffAbiArch onExit entry spec

/-- Named symbol traced contract under `pl`. -/
@[expose] def SymFnSpecEff (onExit : ProcessOutcome → List Effect → Prop) (pl : LinkPlacement)
    (name : String) (spec : CallSpec) : SepProp :=
  ⌜pl.undefWeak name = false⌝ ∗ FnSpecEffAt onExit (pl.symAddr name) spec

instance instSepPersistentSymFnSpecEff (onExit : ProcessOutcome → List Effect → Prop)
    (pl : LinkPlacement) (name : String) (spec : CallSpec) :
    SepPersistent (SymFnSpecEff onExit pl name spec) :=
  symFnSpecEffG_pers arm64EffAbiArch onExit pl name spec

theorem SymFnSpecEff.fnSpecEffAt (onExit : ProcessOutcome → List Effect → Prop)
    (pl : LinkPlacement) (name : String) (spec : CallSpec) :
    SymFnSpecEff onExit pl name spec ⊢ FnSpecEffAt onExit (pl.symAddr name) spec :=
  SymFnSpecEffG.fnSpecEffAt arm64EffAbiArch onExit pl name spec

theorem SymFnSpecEff.of_atom {onExit : ProcessOutcome → List Effect → Prop} {pl : LinkPlacement}
    {id : AtomId} {name : String} {spec : CallSpec}
    (hsym : pl.symAddr name = pl.atomAddr id)
    (hnonweak : pl.undefWeak name = false) :
    FnSpecEffAt onExit (pl.atomAddr id) spec ⊢ SymFnSpecEff onExit pl name spec :=
  SymFnSpecEffG.of_atom (A := arm64EffAbiArch) hsym hnonweak

/-- Existential constant-time procedure contract: for every public parameter `pub : Pub`, there
    exists a single secret-independent projected CT trace delta `ctDelta : List Effect` satisfied
    by every secret parameter `sec : Sec` and every starting CT trace `ct0 : List Effect`. -/
@[expose] def CtFnSpecAt {Pub Sec : Type}
    (onExit : ProcessOutcome → List Effect → Prop) (entry : BitVec 64)
    (spec : Pub → Sec → List Effect → List Effect → CallSpec) : SepProp :=
  □ (∀ₛ pub : Pub, ∃ₛ ctDelta : List Effect,
    ∀ₛ (sec : Sec) (ct0 : List Effect),
      FnSpecEffAt onExit entry (spec pub sec ct0 ctDelta))

instance instSepPersistentCtFnSpecAt {Pub Sec : Type}
    (onExit : ProcessOutcome → List Effect → Prop) (entry : BitVec 64)
    (spec : Pub → Sec → List Effect → List Effect → CallSpec) :
    SepPersistent (CtFnSpecAt onExit entry spec) :=
  ctFnSpecAtG_pers arm64EffAbiArch onExit entry spec

/-- Introduce `FnSpecEffAt` from a `ReachesEff` proof over persistent context `ctx`. -/
theorem fnSpecEffAt_intro {onExit : ProcessOutcome → List Effect → Prop} {entry : BitVec 64}
    {ctx : SepProp} [hctx : SepPersistent ctx] {spec : CallSpec}
    (h : ∀ (rb : MachineRegs) (cap : Nat),
      rb.sp.toNat % 16 = 0 → spec.sig.stackNeed ≤ cap →
      ReachesEff onExit entry
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre (spec.sig.readArgs rb))
        (fun pc' =>
          ⌜pc' = rb.x30⌝ ∗
          ∃ₛ rb', ⌜CalleeSavedPreservedFor spec.sig.flavor rb rb'⌝ ∗
            regsOwn rb' ∗ StackBelow rb.sp cap ∗
            spec.post (spec.sig.readArgs rb) (spec.sig.readRets rb'))) :
    ctx ⊢ FnSpecEffAt onExit entry spec :=
  fnSpecEffAtG_intro (A := arm64EffAbiArch) hctx (fun rb cap hok => h rb cap hok.1 hok.2)

/-- Eliminate `FnSpecEffAt` into a concrete `ReachesEff` call judgment. -/
theorem fnSpecEffAt_elim {onExit : ProcessOutcome → List Effect → Prop} {entry : BitVec 64}
    {spec : CallSpec} (rb : MachineRegs) (cap : Nat)
    (hsp : rb.sp.toNat % 16 = 0) (hcap : spec.sig.stackNeed ≤ cap) :
    ReachesEff onExit entry
      (FnSpecEffAt onExit entry spec ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        spec.pre (spec.sig.readArgs rb))
      (fun pc' =>
        ⌜pc' = rb.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreservedFor spec.sig.flavor rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp cap ∗
          spec.post (spec.sig.readArgs rb) (spec.sig.readRets rb')) :=
  fnSpecEffAtG_elim (A := arm64EffAbiArch) rb cap ⟨hsp, hcap⟩

/-- Introduce `CtFnSpecAt` from a Lean proof whose `ctDelta` depends only on `pub : Pub`. -/
theorem ctFnSpecAt_intro {Pub Sec : Type}
    {onExit : ProcessOutcome → List Effect → Prop} {entry : BitVec 64}
    {ctx : SepProp} [hctx : SepPersistent ctx]
    {spec : Pub → Sec → List Effect → List Effect → CallSpec}
    (h : ∀ pub : Pub, ∃ ctDelta : List Effect, ∀ (sec : Sec) (ct0 : List Effect),
      ctx ⊢ FnSpecEffAt onExit entry (spec pub sec ct0 ctDelta)) :
    ctx ⊢ CtFnSpecAt onExit entry spec :=
  ctFnSpecAtG_intro (A := arm64EffAbiArch) hctx h

/-- Eliminate `CtFnSpecAt` at public argument `pub` to obtain an existentially quantified
    secret-independent trace delta `ctDelta` with `FnSpecEffAt` for all `sec` and `ct0`. -/
theorem ctFnSpecAt_elim {Pub Sec : Type}
    {onExit : ProcessOutcome → List Effect → Prop} {entry : BitVec 64}
    {spec : Pub → Sec → List Effect → List Effect → CallSpec}
    (pub : Pub) :
    CtFnSpecAt onExit entry spec ⊢
      ∃ₛ ctDelta : List Effect, ∀ₛ (sec : Sec) (ct0 : List Effect),
        FnSpecEffAt onExit entry (spec pub sec ct0 ctDelta) :=
  ctFnSpecAtG_elim (A := arm64EffAbiArch) pub

/-- Eliminate `CtFnSpecAt` at `(pub, sec, ct0)` into `∃ₛ ctDelta, FnSpecEffAt ...`. -/
theorem ctFnSpecAt_elim_at {Pub Sec : Type}
    {onExit : ProcessOutcome → List Effect → Prop} {entry : BitVec 64}
    {spec : Pub → Sec → List Effect → List Effect → CallSpec}
    (pub : Pub) (sec : Sec) (ct0 : List Effect) :
    CtFnSpecAt onExit entry spec ⊢
      ∃ₛ ctDelta : List Effect, FnSpecEffAt onExit entry (spec pub sec ct0 ctDelta) :=
  ctFnSpecAtG_elim_at (A := arm64EffAbiArch) pub sec ct0

/-! ## 2. Effect-Channel `CallSpec` Decorators -/

/-- Decorate a `CallSpec` with an upper memory-access credit bound `cost` (`memCredits cost` in
    precondition; spent receipt dropped in postcondition). -/
@[expose] def CallSpec.withMemBound (spec : CallSpec) (cost : Nat) : CallSpec :=
  { sig := spec.sig
    pre := fun args => spec.pre args ∗ memCredits cost
    post := spec.post }

/-- Decorate a `CallSpec` with an exact memory-access count `cost` (`memCredits cost` in
    precondition; `memSpent cost` receipt in postcondition). -/
@[expose] def CallSpec.withMemExact (spec : CallSpec) (cost : Nat) : CallSpec :=
  { sig := spec.sig
    pre := fun args => spec.pre args ∗ memCredits cost
    post := fun args rets => spec.post args rets ∗ memSpent cost }

/-- Decorate a `CallSpec` with constant-time trace advancement (`ctTraceOwn ct0 ∗ ditOwn dq dit`
    in precondition; `ctTraceOwn (ct0 ++ ctDelta) ∗ ditOwn dq dit` in postcondition). -/
@[expose] def CallSpec.withCt (spec : CallSpec) (ct0 ctDelta : List Effect)
    (dq : Dfrac := .discarded) (dit : Bool := true) : CallSpec :=
  { sig := spec.sig
    pre := fun args => spec.pre args ∗ ctTraceOwn ct0 ∗ ditOwn dq dit
    post := fun args rets => spec.post args rets ∗ ctTraceOwn (ct0 ++ ctDelta) ∗ ditOwn dq dit }

/-- Decorate a `CallSpec` with joint constant-time trace advancement and exact memory-access
    count `cost`. Places `CallSpec.withCt` outermost so `step_bl_fnSpecEffAt_ct` applies directly. -/
@[expose] def CallSpec.withCtMemExact (spec : CallSpec) (ct0 ctDelta : List Effect) (cost : Nat)
    (dq : Dfrac := .discarded) (dit : Bool := true) : CallSpec :=
  CallSpec.withCt (CallSpec.withMemExact spec cost) ct0 ctDelta dq dit

/-- Decorate a `CallSpec` with joint constant-time trace advancement and upper memory-access
    bound `cost`. Places `CallSpec.withCt` outermost so `step_bl_fnSpecEffAt_ct` applies directly. -/
@[expose] def CallSpec.withCtMemBound (spec : CallSpec) (ct0 ctDelta : List Effect) (cost : Nat)
    (dq : Dfrac := .discarded) (dit : Bool := true) : CallSpec :=
  CallSpec.withCt (CallSpec.withMemBound spec cost) ct0 ctDelta dq dit

/-! ## 3. Direct `BL` Call & `RET` Return Rules Over `FnSpecEffAt` -/

/-- Direct `BL` call rule in CT mode (`PSTATE.DIT = 1`): steps `BL offset` (appending `[.pc pc]`
    to `ctTraceOwn ct0`, writing `x30 := pc + 4`), threads `ctTraceOwn (ct0 ++ [.pc pc])` and
    `ditOwn dq true` into a `CallSpec.withCt` callee at `pc + offset`, and returns to `pc + 4#64`
    with `ctTraceOwn (ct0 ++ (.pc pc :: ctDelta))` and callee-saved registers preserved.
    Applies uniformly to `CallSpec.withCt`, `CallSpec.withCtMemExact`, and
    `CallSpec.withCtMemBound`. -/
theorem step_bl_fnSpecEffAt_ct {onExit : ProcessOutcome → List Effect → Prop}
    {pc offset : BitVec 64} {word : BitVec 32} {rb : MachineRegs} {cap : Nat}
    {dq : Dfrac} {ct0 ctDelta : List Effect} {spec : CallSpec}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.bl offset))
    (hsp : rb.sp.toNat % 16 = 0)
    (hcap : spec.sig.stackNeed ≤ cap) :
    let rbCall := rb.writeReg64 Reg.lr (pc + 4#64)
    ReachesEffAt onExit pc
      (codeAt pc (leBytes32 word) ∗
        FnSpecEffAt onExit (pc + offset)
          (CallSpec.withCt spec (ct0 ++ [.pc pc]) ctDelta dq true) ∗
        (effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn dq true) ∗
        regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre (spec.sig.readArgs rbCall))
      (pc + 4#64)
      ((effectsIgnored ∗ ctTraceOwn (ct0 ++ (.pc pc :: ctDelta)) ∗ ditOwn dq true) ∗
        ∃ₛ rb', ⌜CalleeSavedPreservedFor spec.sig.flavor rbCall rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp cap ∗
          spec.post (spec.sig.readArgs rbCall) (spec.sig.readRets rb')) := by
  intro rbCall
  exact step_call_fnSpecEffAt_ctG (A := arm64EffAbiArch)
    (step_pure_ct (onExit := onExit) (pc := pc) (nextPc := pc + offset)
      (word := word) (inst := .bl offset) (rb := rb) (rb' := rbCall) (dq := dq) (ct0 := ct0)
      halign hdec rfl rfl (fun _ => rfl))
    rfl rfl ⟨hsp, hcap⟩

/-- Direct `BL` call rule in memory-bound-only mode (zero `ditOwn`, zero CT trace overhead). -/
theorem step_bl_fnSpecEffAt_mem {onExit : ProcessOutcome → List Effect → Prop}
    {pc offset : BitVec 64} {word : BitVec 32} {rb : MachineRegs} {cap : Nat}
    {spec : CallSpec}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.bl offset))
    (hsp : rb.sp.toNat % 16 = 0)
    (hcap : spec.sig.stackNeed ≤ cap) :
    let rbCall := rb.writeReg64 Reg.lr (pc + 4#64)
    ReachesEffAt onExit pc
      (codeAt pc (leBytes32 word) ∗
        FnSpecEffAt onExit (pc + offset) spec ∗
        (effectsIgnored ∗ ctTraceIgnored) ∗
        regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre (spec.sig.readArgs rbCall))
      (pc + 4#64)
      ((effectsIgnored ∗ ctTraceIgnored) ∗
        ∃ₛ rb', ⌜CalleeSavedPreservedFor spec.sig.flavor rbCall rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp cap ∗
          spec.post (spec.sig.readArgs rbCall) (spec.sig.readRets rb')) := by
  intro rbCall
  exact step_call_fnSpecEffAt_memG (A := arm64EffAbiArch)
    (step_pure_mem (onExit := onExit) (pc := pc) (nextPc := pc + offset)
      (word := word) (inst := .bl offset) (rb := rb) (rb' := rbCall)
      halign hdec rfl rfl (fun _ => rfl))
    rfl rfl ⟨hsp, hcap⟩

/-- Direct `RET` return rule in CT mode (`PSTATE.DIT = 1`). -/
theorem step_ret_ct {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} {word : BitVec 32} {rn : Reg} {rb : MachineRegs}
    {dq : Dfrac} {ct0 : List Effect}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ret rn)) :
    ReachesEffAt onExit pc
      (codeAt pc (leBytes32 word) ∗ (effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn dq true) ∗ regsOwn rb)
      (rb.readReg64 rn)
      ((effectsIgnored ∗ ctTraceOwn (ct0 ++ [.pc pc]) ∗ ditOwn dq true) ∗ regsOwn rb) :=
  step_pure_ct halign hdec rfl rfl (fun _ => rfl)

/-- Direct `RET` return rule in memory-bound-only mode. -/
theorem step_ret_mem {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} {word : BitVec 32} {rn : Reg} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ret rn)) :
    ReachesEffAt onExit pc
      (codeAt pc (leBytes32 word) ∗ (effectsIgnored ∗ ctTraceIgnored) ∗ regsOwn rb)
      (rb.readReg64 rn)
      ((effectsIgnored ∗ ctTraceIgnored) ∗ regsOwn rb) :=
  step_pure_mem halign hdec rfl rfl (fun _ => rfl)

end AtomSep.Effects

end
