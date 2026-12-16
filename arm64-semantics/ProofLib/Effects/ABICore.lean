/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.ABI.V2.Generic
public import ProofLib.ABI.V2.CAbiArch
public import ProofLib.Object.TypesCore
public import ProofLib.Effects.HoareCore

/-!
# ISA-Agnostic Compositional Traced Procedure Contracts (`ProofLib.Effects.ABICore`)

- **Layer / Role**: Untrusted ISA-agnostic verification infrastructure (`ProofLib:Effects`,
  zero ISA-specific imports).
- **Purpose**: Extracts architecture-neutral traced procedure contracts and effect-channel
  `GenericCallSpec` decorators over `EffHoareArch`, `EffAbiArch`, and `CAbiArch`:
  1. `FnSpecEffAtG`, `SymFnSpecEffG`, and existential `CtFnSpecAtG` with persistence,
     introduction, and elimination laws.
  2. `GenericCallSpec` effect-channel decorators (`withMemBoundG`, `withMemExactG`, `withCtG`,
     `withCtMemExactG`, `withCtMemBoundG`) usable with both `EffAbiArch` and `CAbiArch`.
  3. `CAbiArch`-based `CtFnSpecAtCAbi` wrapper and generic call-instruction composition
     combinators (`step_call_fnSpecEffAt_ctG`, `step_call_fnSpecEffAt_memG`).
-/

set_option autoImplicit false

public section

namespace AtomSep.Effects

open AsmCore AsmCore.Process AtomSep AtomSep.IPM AtomSep.ABI.V2 AtomSep.ObjLink

/-! ## 1. Architecture-Neutral Traced Procedure ABI Descriptor (`EffAbiArch`) -/

/-- Architecture-neutral extension of `EffHoareArch Prop_ Eff` packaging register-file ownership,
    stack headroom, calling-convention argument/return projections, and callee-saved preservation
    so `FnSpecEffAtG`, `SymFnSpecEffG`, `CtFnSpecAtG`, and call composition are proved once. -/
structure EffAbiArch (Prop_ : Type) (Eff : Type) extends EffHoareArch Prop_ Eff where
  Regs : Type
  CallSig : Type
  sp : Regs → BitVec 64
  retPc : Regs → BitVec 64
  entrySpOk : CallSig → Regs → Nat → Prop
  regsOwn : Regs → Prop_
  StackBelow : BitVec 64 → Nat → Prop_
  readArgs : CallSig → Regs → List AbiVal
  readRets : CallSig → Regs → List AbiVal
  calleeSavedPreserved : CallSig → Regs → Regs → Prop

/-! ## 2. Persistent Traced Function Contracts (`FnSpecEffAtG`, `SymFnSpecEffG`, `CtFnSpecAtG`) -/

/-- Architecture-neutral persistent traced procedure contract at address `entry`. -/
@[expose] def FnSpecEffAtG {Prop_ Eff : Type} (A : EffAbiArch Prop_ Eff)
    (onExit : ProcessOutcome → List Eff → Prop) (entry : BitVec 64)
    (spec : GenericCallSpec A.CallSig Prop_) : Prop_ :=
  A.logic.pers
    (A.logic.sepForallT fun rb : A.Regs =>
      A.logic.sepForallT fun cap : Nat =>
        A.logic.sepImp (A.logic.pure (A.entrySpOk spec.sig rb cap))
          (A.logic.sepImp (A.regsOwn rb)
            (A.logic.sepImp (A.StackBelow (A.sp rb) cap)
              (A.logic.sepImp (spec.pre (A.readArgs spec.sig rb))
                (WpAtEffG A.toEffHoareArch onExit entry fun pc' =>
                  A.logic.sepConj (A.logic.pure (pc' = A.retPc rb))
                    (A.logic.sepExistsT fun rb' : A.Regs =>
                      A.logic.sepConj (A.logic.pure (A.calleeSavedPreserved spec.sig rb rb'))
                        (A.logic.sepConj (A.regsOwn rb')
                          (A.logic.sepConj (A.StackBelow (A.sp rb) cap)
                            (spec.post (A.readArgs spec.sig rb) (A.readRets spec.sig rb'))))))))))

theorem fnSpecEffAtG_pers {Prop_ Eff : Type} (A : EffAbiArch Prop_ Eff)
    (onExit : ProcessOutcome → List Eff → Prop) (entry : BitVec 64)
    (spec : GenericCallSpec A.CallSig Prop_) :
    A.logic.Persistent (FnSpecEffAtG A onExit entry spec) := by
  unfold FnSpecEffAtG
  exact A.logic.persistent_of_pers_eq _ (A.logic.pers_idem _)

instance instIsPersistentFnSpecEffAtG {Prop_ Eff : Type} (A : EffAbiArch Prop_ Eff)
    (onExit : ProcessOutcome → List Eff → Prop) (entry : BitVec 64)
    (spec : GenericCallSpec A.CallSig Prop_) :
    @IsPersistent Prop_ A.logic (FnSpecEffAtG A onExit entry spec) :=
  @IsPersistent.mk Prop_ A.logic (FnSpecEffAtG A onExit entry spec)
    (fnSpecEffAtG_pers A onExit entry spec)

/-- Architecture-neutral named symbol traced contract under placement `pl`. -/
@[expose] def SymFnSpecEffG {Prop_ Eff : Type} (A : EffAbiArch Prop_ Eff)
    (onExit : ProcessOutcome → List Eff → Prop) (pl : LinkPlacement)
    (name : String) (spec : GenericCallSpec A.CallSig Prop_) : Prop_ :=
  A.logic.sepConj (A.logic.pure (pl.undefWeak name = false))
    (FnSpecEffAtG A onExit (pl.symAddr name) spec)

theorem symFnSpecEffG_pers {Prop_ Eff : Type} (A : EffAbiArch Prop_ Eff)
    (onExit : ProcessOutcome → List Eff → Prop) (pl : LinkPlacement)
    (name : String) (spec : GenericCallSpec A.CallSig Prop_) :
    A.logic.Persistent (SymFnSpecEffG A onExit pl name spec) := by
  unfold SymFnSpecEffG
  exact A.logic.persistent_of_pers_eq _ (by
    rw [A.logic.pers_sepConj, A.logic.pers_pure,
      A.logic.pers_eq_self _ (fnSpecEffAtG_pers A onExit (pl.symAddr name) spec)])

instance instIsPersistentSymFnSpecEffG {Prop_ Eff : Type} (A : EffAbiArch Prop_ Eff)
    (onExit : ProcessOutcome → List Eff → Prop) (pl : LinkPlacement)
    (name : String) (spec : GenericCallSpec A.CallSig Prop_) :
    @IsPersistent Prop_ A.logic (SymFnSpecEffG A onExit pl name spec) :=
  @IsPersistent.mk Prop_ A.logic (SymFnSpecEffG A onExit pl name spec)
    (symFnSpecEffG_pers A onExit pl name spec)

theorem SymFnSpecEffG.fnSpecEffAt {Prop_ Eff : Type} (A : EffAbiArch Prop_ Eff)
    (onExit : ProcessOutcome → List Eff → Prop)
    (pl : LinkPlacement) (name : String) (spec : GenericCallSpec A.CallSig Prop_) :
    A.logic.Entails (SymFnSpecEffG A onExit pl name spec)
      (FnSpecEffAtG A onExit (pl.symAddr name) spec) := by
  letI : IpmLogic Prop_ := A.logic
  exact IpmLogic.sepConj_elim_right _ _

theorem SymFnSpecEffG.of_atom {Prop_ Eff : Type} {A : EffAbiArch Prop_ Eff}
    {onExit : ProcessOutcome → List Eff → Prop} {pl : LinkPlacement}
    {id : AtomId} {name : String} {spec : GenericCallSpec A.CallSig Prop_}
    (hsym : pl.symAddr name = pl.atomAddr id)
    (hnonweak : pl.undefWeak name = false) :
    A.logic.Entails (FnSpecEffAtG A onExit (pl.atomAddr id) spec)
      (SymFnSpecEffG A onExit pl name spec) := by
  unfold SymFnSpecEffG
  rw [hsym]
  exact A.logic.pure_sepConj_intro_left hnonweak (A.logic.entails_refl _)

/-- Existential constant-time procedure contract: for every public parameter `pub : Pub`, there
    exists a single secret-independent projected CT trace delta `ctDelta : List Eff` satisfied
    by every secret parameter `sec : Sec` and every starting CT trace `ct0 : List Eff`. -/
@[expose] def CtFnSpecAtG {Prop_ Eff Pub Sec : Type} (A : EffAbiArch Prop_ Eff)
    (onExit : ProcessOutcome → List Eff → Prop) (entry : BitVec 64)
    (spec : Pub → Sec → List Eff → List Eff → GenericCallSpec A.CallSig Prop_) : Prop_ :=
  A.logic.pers
    (A.logic.sepForallT fun pub : Pub =>
      A.logic.sepExistsT fun ctDelta : List Eff =>
        A.logic.sepForallT fun sec : Sec =>
          A.logic.sepForallT fun ct0 : List Eff =>
            FnSpecEffAtG A onExit entry (spec pub sec ct0 ctDelta))

theorem ctFnSpecAtG_pers {Prop_ Eff Pub Sec : Type} (A : EffAbiArch Prop_ Eff)
    (onExit : ProcessOutcome → List Eff → Prop) (entry : BitVec 64)
    (spec : Pub → Sec → List Eff → List Eff → GenericCallSpec A.CallSig Prop_) :
    A.logic.Persistent (CtFnSpecAtG A onExit entry spec) := by
  unfold CtFnSpecAtG
  exact A.logic.persistent_of_pers_eq _ (A.logic.pers_idem _)

instance instIsPersistentCtFnSpecAtG {Prop_ Eff Pub Sec : Type} (A : EffAbiArch Prop_ Eff)
    (onExit : ProcessOutcome → List Eff → Prop) (entry : BitVec 64)
    (spec : Pub → Sec → List Eff → List Eff → GenericCallSpec A.CallSig Prop_) :
    @IsPersistent Prop_ A.logic (CtFnSpecAtG A onExit entry spec) :=
  @IsPersistent.mk Prop_ A.logic (CtFnSpecAtG A onExit entry spec)
    (ctFnSpecAtG_pers A onExit entry spec)

/-- Introduce `FnSpecEffAtG` from a `ReachesEff` proof over persistent context `ctx`. -/
theorem fnSpecEffAtG_intro {Prop_ Eff : Type} {A : EffAbiArch Prop_ Eff}
    {onExit : ProcessOutcome → List Eff → Prop} {entry : BitVec 64}
    {ctx : Prop_} (hctx : A.logic.Persistent ctx) {spec : GenericCallSpec A.CallSig Prop_}
    (h : ∀ (rb : A.Regs) (cap : Nat),
      A.entrySpOk spec.sig rb cap →
      A.ReachesEff onExit entry
        (A.logic.sepConj ctx
          (A.logic.sepConj (A.regsOwn rb)
            (A.logic.sepConj (A.StackBelow (A.sp rb) cap) (spec.pre (A.readArgs spec.sig rb)))))
        (fun pc' =>
          A.logic.sepConj (A.logic.pure (pc' = A.retPc rb))
            (A.logic.sepExistsT fun rb' : A.Regs =>
              A.logic.sepConj (A.logic.pure (A.calleeSavedPreserved spec.sig rb rb'))
                (A.logic.sepConj (A.regsOwn rb')
                  (A.logic.sepConj (A.StackBelow (A.sp rb) cap)
                    (spec.post (A.readArgs spec.sig rb) (A.readRets spec.sig rb'))))))) :
    A.logic.Entails ctx (FnSpecEffAtG A onExit entry spec) := by
  unfold FnSpecEffAtG
  rw [← A.logic.pers_eq_self ctx hctx]
  refine A.logic.pers_mono ?_
  apply A.logic.sepForallT_intro; intro rb
  apply A.logic.sepForallT_intro; intro cap
  apply A.logic.sepImp_intro; rw [A.logic.sepConj_comm]
  refine A.logic.pure_sepConj_elim_left fun hok => ?_
  apply A.logic.sepImp_intro; apply A.logic.sepImp_intro; apply A.logic.sepImp_intro
  have hrearr :
      A.logic.sepConj
        (A.logic.sepConj (A.logic.sepConj ctx (A.regsOwn rb)) (A.StackBelow (A.sp rb) cap))
        (spec.pre (A.readArgs spec.sig rb)) =
      A.logic.sepConj ctx
        (A.logic.sepConj (A.regsOwn rb)
          (A.logic.sepConj (A.StackBelow (A.sp rb) cap) (spec.pre (A.readArgs spec.sig rb)))) := by
    simp only [A.logic.sepConj_assoc]
  rw [hrearr]
  exact wpAtEffG_of_reachesEffG (A := A.toEffHoareArch) (h rb cap hok)

/-- Eliminate `FnSpecEffAtG` into a concrete `ReachesEff` call judgment. -/
theorem fnSpecEffAtG_elim {Prop_ Eff : Type} {A : EffAbiArch Prop_ Eff}
    {onExit : ProcessOutcome → List Eff → Prop} {entry : BitVec 64}
    {spec : GenericCallSpec A.CallSig Prop_} (rb : A.Regs) (cap : Nat)
    (hok : A.entrySpOk spec.sig rb cap) :
    A.ReachesEff onExit entry
      (A.logic.sepConj (FnSpecEffAtG A onExit entry spec)
        (A.logic.sepConj (A.regsOwn rb)
          (A.logic.sepConj (A.StackBelow (A.sp rb) cap) (spec.pre (A.readArgs spec.sig rb)))))
      (fun pc' =>
        A.logic.sepConj (A.logic.pure (pc' = A.retPc rb))
          (A.logic.sepExistsT fun rb' : A.Regs =>
            A.logic.sepConj (A.logic.pure (A.calleeSavedPreserved spec.sig rb rb'))
              (A.logic.sepConj (A.regsOwn rb')
                (A.logic.sepConj (A.StackBelow (A.sp rb) cap)
                  (spec.post (A.readArgs spec.sig rb) (A.readRets spec.sig rb')))))) := by
  refine reachesEffG_of_wpAtEffG (A := A.toEffHoareArch) ?_
  unfold FnSpecEffAtG
  have h1 :
      A.logic.Entails
        (A.logic.pers
          (A.logic.sepForallT fun rb : A.Regs =>
            A.logic.sepForallT fun cap : Nat =>
              A.logic.sepImp (A.logic.pure (A.entrySpOk spec.sig rb cap))
                (A.logic.sepImp (A.regsOwn rb)
                  (A.logic.sepImp (A.StackBelow (A.sp rb) cap)
                    (A.logic.sepImp (spec.pre (A.readArgs spec.sig rb))
                      (WpAtEffG A.toEffHoareArch onExit entry fun pc' =>
                        A.logic.sepConj (A.logic.pure (pc' = A.retPc rb))
                          (A.logic.sepExistsT fun rb' : A.Regs =>
                            A.logic.sepConj (A.logic.pure (A.calleeSavedPreserved spec.sig rb rb'))
                              (A.logic.sepConj (A.regsOwn rb')
                                (A.logic.sepConj (A.StackBelow (A.sp rb) cap)
                                  (spec.post (A.readArgs spec.sig rb) (A.readRets spec.sig rb')))))))))))
        (A.logic.sepImp (A.regsOwn rb)
          (A.logic.sepImp (A.StackBelow (A.sp rb) cap)
            (A.logic.sepImp (spec.pre (A.readArgs spec.sig rb))
              (WpAtEffG A.toEffHoareArch onExit entry fun pc' =>
                A.logic.sepConj (A.logic.pure (pc' = A.retPc rb))
                  (A.logic.sepExistsT fun rb' : A.Regs =>
                    A.logic.sepConj (A.logic.pure (A.calleeSavedPreserved spec.sig rb rb'))
                      (A.logic.sepConj (A.regsOwn rb')
                        (A.logic.sepConj (A.StackBelow (A.sp rb) cap)
                          (spec.post (A.readArgs spec.sig rb) (A.readRets spec.sig rb'))))))))) := by
    refine A.logic.entails_trans (A.logic.pers_elim _)
      (A.logic.entails_trans (A.logic.sepForallT_elim _ rb)
        (A.logic.entails_trans (A.logic.sepForallT_elim _ cap) ?_))
    exact A.logic.entails_trans
      (by rw [A.logic.sepConj_comm]; exact A.logic.pure_sepConj_intro_left hok (A.logic.entails_refl _))
      (A.logic.sepImp_elim (A.logic.entails_refl _))
  have h2 := A.logic.sepImp_elim (A.logic.sepImp_elim (A.logic.sepImp_elim h1))
  have hrearr :
      A.logic.sepConj
        (A.logic.sepConj
          (A.logic.sepConj (FnSpecEffAtG A onExit entry spec) (A.regsOwn rb))
          (A.StackBelow (A.sp rb) cap))
        (spec.pre (A.readArgs spec.sig rb)) =
      A.logic.sepConj (FnSpecEffAtG A onExit entry spec)
        (A.logic.sepConj (A.regsOwn rb)
          (A.logic.sepConj (A.StackBelow (A.sp rb) cap) (spec.pre (A.readArgs spec.sig rb)))) := by
    simp only [A.logic.sepConj_assoc]
  unfold FnSpecEffAtG at hrearr
  rw [← hrearr]
  exact h2

/-- Introduce `CtFnSpecAtG` from a Lean proof whose `ctDelta` depends only on `pub : Pub`. -/
theorem ctFnSpecAtG_intro {Prop_ Eff Pub Sec : Type} {A : EffAbiArch Prop_ Eff}
    {onExit : ProcessOutcome → List Eff → Prop} {entry : BitVec 64}
    {ctx : Prop_} (hctx : A.logic.Persistent ctx)
    {spec : Pub → Sec → List Eff → List Eff → GenericCallSpec A.CallSig Prop_}
    (h : ∀ pub : Pub, ∃ ctDelta : List Eff, ∀ (sec : Sec) (ct0 : List Eff),
      A.logic.Entails ctx (FnSpecEffAtG A onExit entry (spec pub sec ct0 ctDelta))) :
    A.logic.Entails ctx (CtFnSpecAtG A onExit entry spec) := by
  unfold CtFnSpecAtG
  rw [← A.logic.pers_eq_self ctx hctx]
  refine A.logic.pers_mono ?_
  apply A.logic.sepForallT_intro; intro pub
  obtain ⟨ctDelta, hspec⟩ := h pub
  refine A.logic.entails_trans ?_ (A.logic.sepExistsT_intro _ ctDelta)
  apply A.logic.sepForallT_intro; intro sec
  apply A.logic.sepForallT_intro; intro ct0
  exact hspec sec ct0

/-- Eliminate `CtFnSpecAtG` at public argument `pub` to obtain an existentially quantified
    secret-independent trace delta `ctDelta` with `FnSpecEffAtG` for all `sec` and `ct0`. -/
theorem ctFnSpecAtG_elim {Prop_ Eff Pub Sec : Type} {A : EffAbiArch Prop_ Eff}
    {onExit : ProcessOutcome → List Eff → Prop} {entry : BitVec 64}
    {spec : Pub → Sec → List Eff → List Eff → GenericCallSpec A.CallSig Prop_}
    (pub : Pub) :
    A.logic.Entails (CtFnSpecAtG A onExit entry spec)
      (A.logic.sepExistsT fun ctDelta : List Eff =>
        A.logic.sepForallT fun sec : Sec =>
          A.logic.sepForallT fun ct0 : List Eff =>
            FnSpecEffAtG A onExit entry (spec pub sec ct0 ctDelta)) := by
  unfold CtFnSpecAtG
  exact A.logic.entails_trans (A.logic.pers_elim _) (A.logic.sepForallT_elim _ pub)

/-- Eliminate `CtFnSpecAtG` at `(pub, sec, ct0)` into `∃ₛ ctDelta, FnSpecEffAtG ...`. -/
theorem ctFnSpecAtG_elim_at {Prop_ Eff Pub Sec : Type} {A : EffAbiArch Prop_ Eff}
    {onExit : ProcessOutcome → List Eff → Prop} {entry : BitVec 64}
    {spec : Pub → Sec → List Eff → List Eff → GenericCallSpec A.CallSig Prop_}
    (pub : Pub) (sec : Sec) (ct0 : List Eff) :
    A.logic.Entails (CtFnSpecAtG A onExit entry spec)
      (A.logic.sepExistsT fun ctDelta : List Eff =>
        FnSpecEffAtG A onExit entry (spec pub sec ct0 ctDelta)) := by
  refine A.logic.entails_trans (ctFnSpecAtG_elim pub) (A.logic.sepExistsT_elim fun ctDelta => ?_)
  refine A.logic.entails_trans
    (A.logic.entails_trans (A.logic.sepForallT_elim _ sec) (A.logic.sepForallT_elim _ ct0)) ?_
  exact A.logic.sepExistsT_intro (fun d => FnSpecEffAtG A onExit entry (spec pub sec ct0 d)) ctDelta

/-! ## 3. Effect-Channel `GenericCallSpec` Decorators & `CAbiArch` Existential CT Contracts -/

/-- Decorate a `GenericCallSpec` with an upper memory-access credit bound `cost` (`A.memCredits cost`
    in precondition; spent receipt dropped in postcondition). -/
@[expose] def withMemBoundG {Prop_ Eff Sig : Type} (A : EffHoareArch Prop_ Eff)
    (spec : GenericCallSpec Sig Prop_) (cost : Nat) : GenericCallSpec Sig Prop_ :=
  { sig := spec.sig
    pre := fun args => A.logic.sepConj (spec.pre args) (A.memCredits cost)
    post := spec.post }

/-- Decorate a `GenericCallSpec` with an exact memory-access count `cost` (`A.memCredits cost` in
    precondition; `A.memSpent cost` receipt in postcondition). -/
@[expose] def withMemExactG {Prop_ Eff Sig : Type} (A : EffHoareArch Prop_ Eff)
    (spec : GenericCallSpec Sig Prop_) (cost : Nat) : GenericCallSpec Sig Prop_ :=
  { sig := spec.sig
    pre := fun args => A.logic.sepConj (spec.pre args) (A.memCredits cost)
    post := fun args rets => A.logic.sepConj (spec.post args rets) (A.memSpent cost) }

/-- Decorate a `GenericCallSpec` with constant-time trace advancement (`ctTraceOwn ct0 ∗ ditOwn dq dit`
    in precondition; `ctTraceOwn (ct0 ++ ctDelta) ∗ ditOwn dq dit` in postcondition). -/
@[expose] def withCtG {Prop_ Eff Sig : Type} (A : EffHoareArch Prop_ Eff)
    (spec : GenericCallSpec Sig Prop_) (ct0 ctDelta : List Eff)
    (dq : Dfrac := .discarded) (dit : Bool := true) : GenericCallSpec Sig Prop_ :=
  { sig := spec.sig
    pre := fun args =>
      A.logic.sepConj (spec.pre args) (A.logic.sepConj (A.ctTraceOwn ct0) (A.ditOwn dq dit))
    post := fun args rets =>
      A.logic.sepConj (spec.post args rets)
        (A.logic.sepConj (A.ctTraceOwn (ct0 ++ ctDelta)) (A.ditOwn dq dit)) }

/-- Decorate a `GenericCallSpec` with joint constant-time trace advancement and exact memory-access
    count `cost`. -/
@[expose] def withCtMemExactG {Prop_ Eff Sig : Type} (A : EffHoareArch Prop_ Eff)
    (spec : GenericCallSpec Sig Prop_) (ct0 ctDelta : List Eff) (cost : Nat)
    (dq : Dfrac := .discarded) (dit : Bool := true) : GenericCallSpec Sig Prop_ :=
  withCtG A (withMemExactG A spec cost) ct0 ctDelta dq dit

/-- Decorate a `GenericCallSpec` with joint constant-time trace advancement and upper memory-access
    bound `cost`. -/
@[expose] def withCtMemBoundG {Prop_ Eff Sig : Type} (A : EffHoareArch Prop_ Eff)
    (spec : GenericCallSpec Sig Prop_) (ct0 ctDelta : List Eff) (cost : Nat)
    (dq : Dfrac := .discarded) (dit : Bool := true) : GenericCallSpec Sig Prop_ :=
  withCtG A (withMemBoundG A spec cost) ct0 ctDelta dq dit

/-- Existential constant-time procedure contract over any `CAbiArch Prop_` whose `FnSpecAt`
    tracks effect channels in its `EnvCtx`. -/
@[expose] def CtFnSpecAtCAbi {Prop_ Eff Pub Sec : Type} (C : CAbiArch Prop_)
    (envCtx : C.EnvCtx) (entry : BitVec 64)
    (spec : Pub → Sec → List Eff → List Eff → GenericCallSpec C.CallSig Prop_) : Prop_ :=
  C.logic.pers
    (C.logic.sepForallT fun pub : Pub =>
      C.logic.sepExistsT fun ctDelta : List Eff =>
        C.logic.sepForallT fun sec : Sec =>
          C.logic.sepForallT fun ct0 : List Eff =>
            C.FnSpecAt envCtx entry (spec pub sec ct0 ctDelta))

instance instIsPersistentCtFnSpecAtCAbi {Prop_ Eff Pub Sec : Type} (C : CAbiArch Prop_)
    (envCtx : C.EnvCtx) (entry : BitVec 64)
    (spec : Pub → Sec → List Eff → List Eff → GenericCallSpec C.CallSig Prop_) :
    @IsPersistent Prop_ C.logic (CtFnSpecAtCAbi C envCtx entry spec) :=
  @IsPersistent.mk Prop_ C.logic _ (C.logic.persistent_of_pers_eq _ (C.logic.pers_idem _))

theorem ctFnSpecAtCAbi_intro {Prop_ Eff Pub Sec : Type} {C : CAbiArch Prop_}
    {envCtx : C.EnvCtx} {entry : BitVec 64} {ctx : Prop_} (hctx : C.logic.Persistent ctx)
    {spec : Pub → Sec → List Eff → List Eff → GenericCallSpec C.CallSig Prop_}
    (h : ∀ pub : Pub, ∃ ctDelta : List Eff, ∀ (sec : Sec) (ct0 : List Eff),
      C.logic.Entails ctx (C.FnSpecAt envCtx entry (spec pub sec ct0 ctDelta))) :
    C.logic.Entails ctx (CtFnSpecAtCAbi C envCtx entry spec) := by
  unfold CtFnSpecAtCAbi
  rw [← C.logic.pers_eq_self ctx hctx]
  refine C.logic.pers_mono ?_
  apply C.logic.sepForallT_intro; intro pub
  obtain ⟨ctDelta, hspec⟩ := h pub
  refine C.logic.entails_trans ?_ (C.logic.sepExistsT_intro _ ctDelta)
  apply C.logic.sepForallT_intro; intro sec
  apply C.logic.sepForallT_intro; intro ct0
  exact hspec sec ct0

theorem ctFnSpecAtCAbi_elim {Prop_ Eff Pub Sec : Type} {C : CAbiArch Prop_}
    {envCtx : C.EnvCtx} {entry : BitVec 64}
    {spec : Pub → Sec → List Eff → List Eff → GenericCallSpec C.CallSig Prop_}
    (pub : Pub) :
    C.logic.Entails (CtFnSpecAtCAbi C envCtx entry spec)
      (C.logic.sepExistsT fun ctDelta : List Eff =>
        C.logic.sepForallT fun sec : Sec =>
          C.logic.sepForallT fun ct0 : List Eff =>
            C.FnSpecAt envCtx entry (spec pub sec ct0 ctDelta)) := by
  unfold CtFnSpecAtCAbi
  exact C.logic.entails_trans (C.logic.pers_elim _) (C.logic.sepForallT_elim _ pub)

/-! ## 4. Generic Call Composition Combinators Over `FnSpecEffAtG` -/

/-- Compose a CT-mode call-instruction step from `pc` to `target` (emitting `callEv` and setting
    `rbCall` with `A.retPc rbCall = retAddr`) with a `withCtG` callee contract at `target`. -/
theorem step_call_fnSpecEffAt_ctG {Prop_ Eff : Type} {A : EffAbiArch Prop_ Eff}
    {onExit : ProcessOutcome → List Eff → Prop}
    {pc target retAddr : BitVec 64} {codeP : Prop_}
    {rb rbCall : A.Regs} {cap : Nat} {dq : Dfrac} {callEv : Eff}
    {ct0 ctDelta : List Eff} {spec : GenericCallSpec A.CallSig Prop_}
    (hcallStep :
      ReachesEffAtG A.toEffHoareArch onExit pc
        (A.logic.sepConj codeP
          (A.logic.sepConj
            (A.logic.sepConj A.effectsIgnored
              (A.logic.sepConj (A.ctTraceOwn ct0) (A.ditOwn dq true)))
            (A.regsOwn rb)))
        target
        (A.logic.sepConj
          (A.logic.sepConj A.effectsIgnored
            (A.logic.sepConj (A.ctTraceOwn (ct0 ++ [callEv])) (A.ditOwn dq true)))
          (A.regsOwn rbCall)))
    (hspEq : A.sp rbCall = A.sp rb)
    (hretEq : A.retPc rbCall = retAddr)
    (hok : A.entrySpOk spec.sig rbCall cap) :
    ReachesEffAtG A.toEffHoareArch onExit pc
      (A.logic.sepConj codeP
        (A.logic.sepConj
          (FnSpecEffAtG A onExit target
            (withCtG A.toEffHoareArch spec (ct0 ++ [callEv]) ctDelta dq true))
          (A.logic.sepConj
            (A.logic.sepConj A.effectsIgnored
              (A.logic.sepConj (A.ctTraceOwn ct0) (A.ditOwn dq true)))
            (A.logic.sepConj (A.regsOwn rb)
              (A.logic.sepConj (A.StackBelow (A.sp rb) cap)
                (spec.pre (A.readArgs spec.sig rbCall)))))))
      retAddr
      (A.logic.sepConj
        (A.logic.sepConj A.effectsIgnored
          (A.logic.sepConj (A.ctTraceOwn (ct0 ++ (callEv :: ctDelta))) (A.ditOwn dq true)))
        (A.logic.sepExistsT fun rb' : A.Regs =>
          A.logic.sepConj (A.logic.pure (A.calleeSavedPreserved spec.sig rbCall rb'))
            (A.logic.sepConj (A.regsOwn rb')
              (A.logic.sepConj (A.StackBelow (A.sp rb) cap)
                (spec.post (A.readArgs spec.sig rbCall) (A.readRets spec.sig rb')))))) := by
  letI : IpmLogic Prop_ := A.logic
  letI : Std.Associative A.logic.sepConj := ⟨A.logic.sepConj_assoc⟩
  letI : Std.Commutative A.logic.sepConj := ⟨A.logic.sepConj_comm⟩
  let cspec := withCtG A.toEffHoareArch spec (ct0 ++ [callEv]) ctDelta dq true
  let F := A.logic.sepConj (FnSpecEffAtG A onExit target cspec)
    (A.logic.sepConj (A.StackBelow (A.sp rb) cap) (spec.pre (A.readArgs spec.sig rbCall)))
  have h1 := ReachesEffAtG.frame F hcallStep
  have hcall := fnSpecEffAtG_elim (A := A) (onExit := onExit) (entry := target) (spec := cspec)
    rbCall cap hok
  have h2 := reachesEffG_frame (A := A.toEffHoareArch) A.effectsIgnored hcall
  refine reachesEffG_bind_at (A := A.toEffHoareArch)
    (ReachesEffAtG.conseq (IpmLogic.entails_of_eq (by dsimp only [F]; ac_rfl)) h1 (A.logic.entails_refl _)) ?_
  refine reachesEffG_conseq (A := A.toEffHoareArch) ?_ h2 fun pc' => ?_
  · refine IpmLogic.entails_of_eq ?_
    dsimp only [F, cspec, withCtG]
    rw [hspEq]
    ac_rfl
  · have hctAssoc : (ct0 ++ [callEv]) ++ ctDelta = ct0 ++ (callEv :: ctDelta) := by
      simp [List.append_assoc]
    dsimp only [cspec, withCtG]
    rw [hretEq, hspEq, hctAssoc]
    rw [A.logic.sepConj_comm (A.logic.sepConj (A.logic.pure (pc' = retAddr)) _) A.effectsIgnored]
    rw [← A.logic.sepConj_assoc,
      A.logic.sepConj_comm A.effectsIgnored (A.logic.pure (pc' = retAddr)),
      A.logic.sepConj_assoc]
    refine IpmLogic.sepConj_mono_right _ ?_
    rw [A.logic.sepConj_comm A.effectsIgnored, A.logic.sepExistsT_sepConj_left]
    refine A.logic.sepExistsT_elim fun rb' => ?_
    refine A.logic.entails_trans ?_
      (IpmLogic.sepConj_mono_right _ (A.logic.sepExistsT_intro _ rb'))
    exact IpmLogic.entails_of_eq (by ac_rfl)

/-- Compose a memory-bound-only call-instruction step from `pc` to `target` with a `FnSpecEffAtG`
    callee contract at `target`. -/
theorem step_call_fnSpecEffAt_memG {Prop_ Eff : Type} {A : EffAbiArch Prop_ Eff}
    {onExit : ProcessOutcome → List Eff → Prop}
    {pc target retAddr : BitVec 64} {codeP effCtx : Prop_}
    {rb rbCall : A.Regs} {cap : Nat} {spec : GenericCallSpec A.CallSig Prop_}
    (hcallStep :
      ReachesEffAtG A.toEffHoareArch onExit pc
        (A.logic.sepConj codeP (A.logic.sepConj effCtx (A.regsOwn rb)))
        target
        (A.logic.sepConj effCtx (A.regsOwn rbCall)))
    (hspEq : A.sp rbCall = A.sp rb)
    (hretEq : A.retPc rbCall = retAddr)
    (hok : A.entrySpOk spec.sig rbCall cap) :
    ReachesEffAtG A.toEffHoareArch onExit pc
      (A.logic.sepConj codeP
        (A.logic.sepConj (FnSpecEffAtG A onExit target spec)
          (A.logic.sepConj effCtx
            (A.logic.sepConj (A.regsOwn rb)
              (A.logic.sepConj (A.StackBelow (A.sp rb) cap)
                (spec.pre (A.readArgs spec.sig rbCall)))))))
      retAddr
      (A.logic.sepConj effCtx
        (A.logic.sepExistsT fun rb' : A.Regs =>
          A.logic.sepConj (A.logic.pure (A.calleeSavedPreserved spec.sig rbCall rb'))
            (A.logic.sepConj (A.regsOwn rb')
              (A.logic.sepConj (A.StackBelow (A.sp rb) cap)
                (spec.post (A.readArgs spec.sig rbCall) (A.readRets spec.sig rb')))))) := by
  letI : IpmLogic Prop_ := A.logic
  letI : Std.Associative A.logic.sepConj := ⟨A.logic.sepConj_assoc⟩
  letI : Std.Commutative A.logic.sepConj := ⟨A.logic.sepConj_comm⟩
  let F := A.logic.sepConj (FnSpecEffAtG A onExit target spec)
    (A.logic.sepConj (A.StackBelow (A.sp rb) cap) (spec.pre (A.readArgs spec.sig rbCall)))
  have h1 := ReachesEffAtG.frame F hcallStep
  have hcall := fnSpecEffAtG_elim (A := A) (onExit := onExit) (entry := target) (spec := spec)
    rbCall cap hok
  have h2 := reachesEffG_frame (A := A.toEffHoareArch) effCtx hcall
  refine reachesEffG_bind_at (A := A.toEffHoareArch)
    (ReachesEffAtG.conseq (IpmLogic.entails_of_eq (by dsimp only [F]; ac_rfl)) h1 (A.logic.entails_refl _)) ?_
  refine reachesEffG_conseq (A := A.toEffHoareArch)
    (IpmLogic.entails_of_eq (by dsimp only [F]; rw [hspEq]; ac_rfl)) h2 fun pc' => ?_
  exact IpmLogic.entails_of_eq (by rw [hretEq, hspEq]; ac_rfl)

end AtomSep.Effects

end
