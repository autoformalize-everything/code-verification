/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.ABI.V2.Generic
public import ProofLib.ABI.V2.CAbiArch
public import ProofLib.IPM.Core
public import ProofLib.Object.TypesCore
public import ProofLib.Object.RelocCore
public import ProofLib.Object.PlacementTransportCore
import ProofLib.Logic.SepPropCore

/-!
# Architecture-Neutral First-Class Function Contracts, Veneers, & GOT Bundles (`ProofLib.ABI.V2.FnSpecAtCore`)

- **Layer / Role**: Untrusted verification infrastructure (`Role::Proof`, zero ISA-specific imports).
- **Design**:
  - `FnAbiModel Prop_` and `FnSpecAtG` factor out the ISA-neutral persistent function-contract
    builder together with its monotonicity (`fnSpecAtG_mono`), ramified consequence
    (`fnSpecAtG_conseq`), and resource-framing (`fnSpecAtG_frame`) theorems over any
    `[IpmLogic Prop_]`.
  - `SymFnSpecCore` and `SymFnSpecG` lift symbol-addressed persistent contracts (`pl.undefWeak name = false`)
    over both raw function-contract predicates and `(A : CAbiArch Prop_)`, providing extraction,
    atom binding, placement transport, consequence, and framing combinators.
  - `AtomVeneersLoadedG` and `GotSlotsLoadedWithG` / `GotSlotsLoadedG` generalize linker
    range-extension veneer absorption and GOT-slot persistence bundles over `CodeAtomFor RK`,
    `LinkPlacement`, and `[IpmLogic Prop_]`.
-/

set_option autoImplicit false

public section

namespace AtomSep.ABI.V2

open AtomSep AtomSep.IPM AtomSep.ObjLink

/-! ## 1. Architecture-Neutral Machine-ABI Contract Builder (`FnAbiModel` & `FnSpecAtG`) -/

/-- Minimal machine-level calling-convention semantics needed to construct a persistent
    `FnSpecAtG` assertion and prove its monotonicity, ramified consequence, and framing laws
    in any `[IpmLogic Prop_]`. -/
structure FnAbiModel (Prop_ : Type) [L : IpmLogic Prop_] where
  EnvCtx : Type
  Regs : Type
  Sig : Type
  Flavor : Type
  regsOwn : Regs → Prop_
  stackOwn : Regs → Nat → Prop_
  wpAt : EnvCtx → BitVec 64 → (BitVec 64 → Prop_) → Prop_
  wpAt_mono : ∀ {envCtx : EnvCtx} {pc : BitVec 64} {Q1 Q2 : BitVec 64 → Prop_},
    (∀ pc', L.Entails (Q1 pc') (Q2 pc')) →
    L.Entails (wpAt envCtx pc Q1) (wpAt envCtx pc Q2)
  wpAt_frame : ∀ {envCtx : EnvCtx} {pc : BitVec 64} {Q : BitVec 64 → Prop_} (R : Prop_),
    L.Entails (L.sepConj (wpAt envCtx pc Q) R)
      (wpAt envCtx pc (fun pc' => L.sepConj (Q pc') R))
  sigStackNeed : Sig → Nat
  sigFlavor : Sig → Flavor
  sigReadArgs : Sig → Regs → List AbiVal
  sigReadRets : Sig → Regs → List AbiVal
  stackAligned : Regs → Prop
  retAddr : Regs → BitVec 64
  calleeSaved : Flavor → Regs → Regs → Prop

/-- Architecture-neutral persistent function specification at address `entry` over any
    `FnAbiModel Prop_`. -/
@[expose, reducible] def FnSpecAtG {Prop_ : Type} [L : IpmLogic Prop_]
    (M : FnAbiModel Prop_) (envCtx : M.EnvCtx) (entry : BitVec 64)
    (spec : GenericCallSpec M.Sig Prop_) : Prop_ :=
  L.pers (L.sepForallT fun rb : M.Regs => L.sepForallT fun cap : Nat =>
    L.sepImp (L.pure (M.stackAligned rb ∧ M.sigStackNeed spec.sig ≤ cap))
      (L.sepImp (M.regsOwn rb)
        (L.sepImp (M.stackOwn rb cap)
          (L.sepImp (spec.pre (M.sigReadArgs spec.sig rb))
            (M.wpAt envCtx entry fun pc' =>
              L.sepConj (L.pure (pc' = M.retAddr rb))
                (L.sepExistsT fun rb' : M.Regs =>
                  L.sepConj (L.pure (M.calleeSaved (M.sigFlavor spec.sig) rb rb'))
                    (L.sepConj (M.regsOwn rb')
                      (L.sepConj (M.stackOwn rb cap)
                        (spec.post (M.sigReadArgs spec.sig rb)
                          (M.sigReadRets spec.sig rb'))))))))))

/-- `FnSpecAtG` is always persistent in `L`. -/
theorem fnSpecAtG_persistent {Prop_ : Type} [L : IpmLogic Prop_]
    (M : FnAbiModel Prop_) (envCtx : M.EnvCtx) (entry : BitVec 64)
    (spec : GenericCallSpec M.Sig Prop_) :
    L.Persistent (FnSpecAtG M envCtx entry spec) :=
  L.persistent_of_pers_eq _ (L.pers_idem _)

instance instIsPersistentFnSpecAtG {Prop_ : Type} [L : IpmLogic Prop_]
    (M : FnAbiModel Prop_) (envCtx : M.EnvCtx) (entry : BitVec 64)
    (spec : GenericCallSpec M.Sig Prop_) :
    IsPersistent (L := L) (FnSpecAtG M envCtx entry spec) :=
  ⟨fnSpecAtG_persistent M envCtx entry spec⟩

/-- Direct monotonicity / consequence on `FnSpecAtG` (strengthen precondition, weaken postcondition,
    or relax `stackNeed`). -/
theorem fnSpecAtG_mono {Prop_ : Type} [L : IpmLogic Prop_]
    (M : FnAbiModel Prop_) {envCtx : M.EnvCtx} {entry : BitVec 64}
    {spec1 spec2 : GenericCallSpec M.Sig Prop_}
    (hpre : ∀ args, L.Entails (spec2.pre args) (spec1.pre args))
    (hpost : ∀ args rets, L.Entails (spec1.post args rets) (spec2.post args rets))
    (hstack : M.sigStackNeed spec1.sig ≤ M.sigStackNeed spec2.sig)
    (hreadArgs : ∀ rb, M.sigReadArgs spec1.sig rb = M.sigReadArgs spec2.sig rb)
    (hreadRets : ∀ rb', M.sigReadRets spec1.sig rb' = M.sigReadRets spec2.sig rb')
    (hflav : M.sigFlavor spec1.sig = M.sigFlavor spec2.sig) :
    L.Entails (FnSpecAtG M envCtx entry spec1) (FnSpecAtG M envCtx entry spec2) := by
  unfold FnSpecAtG
  refine L.pers_mono ?_
  apply L.sepForallT_intro; intro rb
  apply L.sepForallT_intro; intro cap
  refine L.entails_trans (L.sepForallT_elim _ rb) (L.entails_trans (L.sepForallT_elim _ cap) ?_)
  refine IpmLogic.sepImp_mono
    (L.pure_elim fun ⟨hsp, hcap⟩ => L.pure_intro ⟨hsp, Nat.le_trans hstack hcap⟩) ?_
  refine IpmLogic.sepImp_mono (L.entails_refl _) ?_
  refine IpmLogic.sepImp_mono (L.entails_refl _) ?_
  refine IpmLogic.sepImp_mono (by rw [hreadArgs rb]; exact hpre _) ?_
  refine M.wpAt_mono fun pc' => IpmLogic.sepConj_mono_right _ (sepExistsT_monoG fun rb' => ?_)
  rw [hflav, hreadArgs rb, hreadRets rb']
  exact IpmLogic.sepConj_mono_right _ (IpmLogic.sepConj_mono_right _
    (IpmLogic.sepConj_mono_right _ (hpost _ _)))

/-- Ramified consequence on `FnSpecAtG`: strengthens `pre`, weakens `post`, relaxes `stackNeed`,
    and threads arbitrary `args`-dependent pure facts or spatial frames from `spec2.pre` into
    `spec2.post`. -/
theorem fnSpecAtG_conseq {Prop_ : Type} [L : IpmLogic Prop_]
    (M : FnAbiModel Prop_) {envCtx : M.EnvCtx} {entry : BitVec 64}
    {spec1 spec2 : GenericCallSpec M.Sig Prop_}
    (hpre : ∀ args, L.Entails (spec2.pre args)
      (L.sepConj (spec1.pre args)
        (L.sepForallT fun rets : List AbiVal =>
          L.sepImp (spec1.post args rets) (spec2.post args rets))))
    (hstack : M.sigStackNeed spec1.sig ≤ M.sigStackNeed spec2.sig)
    (hreadArgs : ∀ rb, M.sigReadArgs spec1.sig rb = M.sigReadArgs spec2.sig rb)
    (hreadRets : ∀ rb', M.sigReadRets spec1.sig rb' = M.sigReadRets spec2.sig rb')
    (hflav : M.sigFlavor spec1.sig = M.sigFlavor spec2.sig) :
    L.Entails (FnSpecAtG M envCtx entry spec1) (FnSpecAtG M envCtx entry spec2) := by
  unfold FnSpecAtG
  refine L.pers_mono ?_
  apply L.sepForallT_intro; intro rb
  apply L.sepForallT_intro; intro cap
  refine L.entails_trans (L.sepForallT_elim _ rb) (L.entails_trans (L.sepForallT_elim _ cap) ?_)
  refine IpmLogic.sepImp_mono
    (L.pure_elim fun ⟨hsp, hcap⟩ => L.pure_intro ⟨hsp, Nat.le_trans hstack hcap⟩) ?_
  refine IpmLogic.sepImp_mono (L.entails_refl _) ?_
  refine IpmLogic.sepImp_mono (L.entails_refl _) ?_
  apply L.sepImp_intro
  refine L.entails_trans (IpmLogic.sepConj_mono_right _ (hpre (M.sigReadArgs spec2.sig rb))) ?_
  rw [← L.sepConj_assoc]
  refine L.entails_trans
    (IpmLogic.sepConj_mono_left _ (by rw [← hreadArgs rb]; exact IpmLogic.sepImp_mp _ _)) ?_
  refine L.entails_trans (M.wpAt_frame _) (M.wpAt_mono fun pc' => ?_)
  rw [L.sepConj_assoc]
  refine IpmLogic.sepConj_mono_right _ ?_
  rw [L.sepExistsT_sepConj_left]
  refine sepExistsT_monoG fun rb' => ?_
  rw [hflav, hreadArgs rb, hreadRets rb']
  have hrearr :
      L.sepConj
        (L.sepConj (L.pure (M.calleeSaved (M.sigFlavor spec2.sig) rb rb'))
          (L.sepConj (M.regsOwn rb')
            (L.sepConj (M.stackOwn rb cap)
              (spec1.post (M.sigReadArgs spec2.sig rb) (M.sigReadRets spec2.sig rb')))))
        (L.sepForallT fun rets =>
          L.sepImp (spec1.post (M.sigReadArgs spec2.sig rb) rets)
            (spec2.post (M.sigReadArgs spec2.sig rb) rets)) =
      L.sepConj (L.pure (M.calleeSaved (M.sigFlavor spec2.sig) rb rb'))
        (L.sepConj (M.regsOwn rb')
          (L.sepConj (M.stackOwn rb cap)
            (L.sepConj
              (spec1.post (M.sigReadArgs spec2.sig rb) (M.sigReadRets spec2.sig rb'))
              (L.sepForallT fun rets =>
                L.sepImp (spec1.post (M.sigReadArgs spec2.sig rb) rets)
                  (spec2.post (M.sigReadArgs spec2.sig rb) rets))))) := by
    simp only [L.sepConj_assoc]
  rw [hrearr]
  refine IpmLogic.sepConj_mono_right _ (IpmLogic.sepConj_mono_right _
    (IpmLogic.sepConj_mono_right _ ?_))
  refine L.entails_trans
    (IpmLogic.sepConj_mono_right _ (L.sepForallT_elim _ (M.sigReadRets spec2.sig rb'))) ?_
  exact IpmLogic.sepImp_mp_symm _ _

/-- Frame an invariant resource `R` onto both `pre` and `post` of a `GenericCallSpec`. -/
@[expose, reducible] def GenericCallSpec.frameG {Sig Prop_ : Type} [L : IpmLogic Prop_]
    (s : GenericCallSpec Sig Prop_) (R : Prop_) : GenericCallSpec Sig Prop_ where
  sig  := s.sig
  pre  := fun args => L.sepConj (s.pre args) R
  post := fun args rets => L.sepConj (s.post args rets) R

/-- Frame an invariant resource `R` directly into a `GenericCallSpec`'s precondition and
    postcondition on `FnSpecAtG`. -/
theorem fnSpecAtG_frame {Prop_ : Type} [L : IpmLogic Prop_]
    (M : FnAbiModel Prop_) {envCtx : M.EnvCtx} {entry : BitVec 64}
    (spec : GenericCallSpec M.Sig Prop_) (R : Prop_) :
    L.Entails (FnSpecAtG M envCtx entry spec)
      (FnSpecAtG M envCtx entry (spec.frameG R)) := by
  unfold FnSpecAtG GenericCallSpec.frameG
  refine L.pers_mono ?_
  apply L.sepForallT_intro; intro rb
  apply L.sepForallT_intro; intro cap
  refine L.entails_trans (L.sepForallT_elim _ rb) (L.entails_trans (L.sepForallT_elim _ cap) ?_)
  refine IpmLogic.sepImp_mono (L.entails_refl _) ?_
  refine IpmLogic.sepImp_mono (L.entails_refl _) ?_
  refine IpmLogic.sepImp_mono (L.entails_refl _) ?_
  apply L.sepImp_intro
  rw [← L.sepConj_assoc]
  refine L.entails_trans (IpmLogic.sepConj_mono_left _ (IpmLogic.sepImp_mp _ _)) ?_
  refine L.entails_trans (M.wpAt_frame R) (M.wpAt_mono fun pc' => ?_)
  rw [L.sepConj_assoc]
  refine IpmLogic.sepConj_mono_right _ ?_
  rw [L.sepExistsT_sepConj_left]
  refine sepExistsT_monoG fun rb' => ?_
  simp only [L.sepConj_assoc]
  exact L.entails_refl _

/-! ## 2. Named Symbol Contracts (`SymFnSpecCore` & `SymFnSpecG`) -/

/-- Named symbol contract parameterized by any address-indexed function-contract predicate
    `fnSpecAt : BitVec 64 → Spec → Prop_`. -/
@[expose, reducible] def SymFnSpecCore {Prop_ Spec : Type} [L : IpmLogic Prop_]
    (fnSpecAt : BitVec 64 → Spec → Prop_) (pl : LinkPlacement)
    (name : String) (spec : Spec) : Prop_ :=
  L.sepConj (L.pure (pl.undefWeak name = false)) (fnSpecAt (pl.symAddr name) spec)

theorem symFnSpecCore_persistent {Prop_ Spec : Type} [L : IpmLogic Prop_]
    {fnSpecAt : BitVec 64 → Spec → Prop_} {pl : LinkPlacement} {name : String} {spec : Spec}
    (hpers : L.Persistent (fnSpecAt (pl.symAddr name) spec)) :
    L.Persistent (SymFnSpecCore fnSpecAt pl name spec) :=
  L.persistent_of_pers_eq _ (by
    unfold SymFnSpecCore
    rw [L.pers_sepConj, L.pers_pure, L.pers_eq_self _ hpers])

/-- Extract the underlying address-indexed contract from `SymFnSpecCore`. -/
theorem SymFnSpecCore.fnSpecAt {Prop_ Spec : Type} [L : IpmLogic Prop_]
    (fnSpecAt : BitVec 64 → Spec → Prop_) (pl : LinkPlacement)
    (name : String) (spec : Spec) :
    L.Entails (SymFnSpecCore fnSpecAt pl name spec) (fnSpecAt (pl.symAddr name) spec) :=
  IpmLogic.sepConj_elim_right _ _

/-- Extract the non-weak-symbol pure fact from `SymFnSpecCore`. -/
theorem SymFnSpecCore.undefWeak_false {Prop_ Spec : Type} [L : IpmLogic Prop_]
    (fnSpecAt : BitVec 64 → Spec → Prop_) (pl : LinkPlacement)
    (name : String) (spec : Spec) :
    L.Entails (SymFnSpecCore fnSpecAt pl name spec) (L.pure (pl.undefWeak name = false)) :=
  L.sepConj_elim_left _ _

/-- Bind a `fnSpecAt` at `pl.symAddr name` to `SymFnSpecCore` given `pl.undefWeak name = false`. -/
theorem SymFnSpecCore.of_fnSpecAt {Prop_ Spec : Type} [L : IpmLogic Prop_]
    {fnSpecAt : BitVec 64 → Spec → Prop_} {pl : LinkPlacement} {name : String} {spec : Spec}
    (hnonweak : pl.undefWeak name = false) :
    L.Entails (fnSpecAt (pl.symAddr name) spec) (SymFnSpecCore fnSpecAt pl name spec) :=
  L.pure_sepConj_intro_left hnonweak (L.entails_refl _)

/-- Bind an atom-addressed contract to a symbol name when `pl.symAddr name = pl.atomAddr id`. -/
theorem SymFnSpecCore.of_atom {Prop_ Spec : Type} [L : IpmLogic Prop_]
    {fnSpecAt : BitVec 64 → Spec → Prop_} {pl : LinkPlacement}
    {id : AtomId} {name : String} {spec : Spec}
    (hsym : pl.symAddr name = pl.atomAddr id)
    (hnonweak : pl.undefWeak name = false) :
    L.Entails (fnSpecAt (pl.atomAddr id) spec) (SymFnSpecCore fnSpecAt pl name spec) := by
  unfold SymFnSpecCore
  rw [hsym]
  exact L.pure_sepConj_intro_left hnonweak (L.entails_refl _)

/-- Lift a contract entailment across `SymFnSpecCore`. -/
theorem SymFnSpecCore.mono {Prop_ Spec : Type} [L : IpmLogic Prop_]
    {fnSpecAt : BitVec 64 → Spec → Prop_} {pl : LinkPlacement} {name : String}
    {spec1 spec2 : Spec}
    (h : L.Entails (fnSpecAt (pl.symAddr name) spec1) (fnSpecAt (pl.symAddr name) spec2)) :
    L.Entails (SymFnSpecCore fnSpecAt pl name spec1) (SymFnSpecCore fnSpecAt pl name spec2) :=
  IpmLogic.sepConj_mono_right _ h

/-- Transport `SymFnSpecCore` across placements / symbol names agreeing on address and non-weakness. -/
theorem SymFnSpecCore.transport {Prop_ Spec : Type} [L : IpmLogic Prop_]
    {fnSpecAt : BitVec 64 → Spec → Prop_} {pl1 pl2 : LinkPlacement}
    {name1 name2 : String} {spec : Spec}
    (haddr : pl1.symAddr name1 = pl2.symAddr name2)
    (hnonweak : pl1.undefWeak name1 = false → pl2.undefWeak name2 = false) :
    L.Entails (SymFnSpecCore fnSpecAt pl1 name1 spec)
      (SymFnSpecCore fnSpecAt pl2 name2 spec) := by
  unfold SymFnSpecCore
  refine L.pure_sepConj_elim_left fun hnw => ?_
  rw [haddr]
  exact L.pure_sepConj_intro_left (hnonweak hnw) (L.entails_refl _)

/-- Named symbol contract over any `(A : CAbiArch Prop_)`: symbol `name` is defined (non-weak)
    under `pl` and satisfies `spec`. -/
@[expose, reducible] def SymFnSpecG {Prop_ : Type} (A : CAbiArch Prop_)
    (envCtx : A.EnvCtx) (pl : LinkPlacement) (name : String)
    (spec : GenericCallSpec A.CallSig Prop_) : Prop_ :=
  @SymFnSpecCore Prop_ (GenericCallSpec A.CallSig Prop_) A.logic
    (A.FnSpecAt envCtx) pl name spec

instance instIsPersistentSymFnSpecG {Prop_ : Type} (A : CAbiArch Prop_)
    (envCtx : A.EnvCtx) (pl : LinkPlacement) (name : String)
    (spec : GenericCallSpec A.CallSig Prop_) :
    @IsPersistent Prop_ A.logic (SymFnSpecG A envCtx pl name spec) :=
  @IsPersistent.mk Prop_ A.logic (SymFnSpecG A envCtx pl name spec)
    (@symFnSpecCore_persistent Prop_ _ A.logic _ pl name spec
      (A.fnSpecAt_pers envCtx (pl.symAddr name) spec))

namespace SymFnSpecG

/-- Extract `A.FnSpecAt` from `SymFnSpecG`. -/
theorem fnSpecAt {Prop_ : Type} (A : CAbiArch Prop_)
    (envCtx : A.EnvCtx) (pl : LinkPlacement) (name : String)
    (spec : GenericCallSpec A.CallSig Prop_) :
    A.logic.Entails (SymFnSpecG A envCtx pl name spec)
      (A.FnSpecAt envCtx (pl.symAddr name) spec) :=
  @SymFnSpecCore.fnSpecAt Prop_ _ A.logic (A.FnSpecAt envCtx) pl name spec

/-- Bind an atom-addressed `A.FnSpecAt` to `SymFnSpecG`. -/
theorem of_atom {Prop_ : Type} (A : CAbiArch Prop_)
    {envCtx : A.EnvCtx} {pl : LinkPlacement}
    {id : AtomId} {name : String} {spec : GenericCallSpec A.CallSig Prop_}
    (hsym : pl.symAddr name = pl.atomAddr id)
    (hnonweak : pl.undefWeak name = false) :
    A.logic.Entails (A.FnSpecAt envCtx (pl.atomAddr id) spec)
      (SymFnSpecG A envCtx pl name spec) :=
  @SymFnSpecCore.of_atom Prop_ _ A.logic (A.FnSpecAt envCtx) pl id name spec hsym hnonweak

/-- Frame an invariant resource `R` onto `SymFnSpecG`. -/
theorem frame {Prop_ : Type} (A : CAbiArch Prop_)
    {envCtx : A.EnvCtx} {pl : LinkPlacement} {name : String}
    (spec : GenericCallSpec A.CallSig Prop_) (R : Prop_) :
    A.logic.Entails (SymFnSpecG A envCtx pl name spec)
      (SymFnSpecG A envCtx pl name (A.frame spec R)) := by
  letI : IpmLogic Prop_ := A.logic
  exact @SymFnSpecCore.mono Prop_ _ A.logic (A.FnSpecAt envCtx) pl name _ _
    (A.fnSpecAt_frame envCtx (pl.symAddr name) spec R)

/-- Monotonicity on `SymFnSpecG` for matching C ABI signatures. -/
theorem cSig_mono {Prop_ : Type} (A : CAbiArch Prop_)
    {envCtx : A.EnvCtx} {pl : LinkPlacement} {name : String}
    {nArgs nRets stack1 stack2 : Nat}
    {pre1 pre2 : List AbiVal → Prop_}
    {post1 post2 : List AbiVal → List AbiVal → Prop_}
    (hstack : stack1 ≤ stack2)
    (hpre : ∀ args, A.logic.Entails (pre2 args) (pre1 args))
    (hpost : ∀ args rets, A.logic.Entails (post1 args rets) (post2 args rets)) :
    A.logic.Entails
      (SymFnSpecG A envCtx pl name { sig := A.cSig nArgs nRets stack1, pre := pre1, post := post1 })
      (SymFnSpecG A envCtx pl name { sig := A.cSig nArgs nRets stack2, pre := pre2, post := post2 }) :=
  @SymFnSpecCore.mono Prop_ _ A.logic (A.FnSpecAt envCtx) pl name _ _
    (A.fnSpecAt_cSig_mono hstack hpre hpost)

/-- Ramified consequence on `SymFnSpecG` for matching C ABI signatures. -/
theorem cSig_conseq {Prop_ : Type} (A : CAbiArch Prop_)
    {envCtx : A.EnvCtx} {pl : LinkPlacement} {name : String}
    {nArgs nRets stack1 stack2 : Nat}
    {pre1 pre2 : List AbiVal → Prop_}
    {post1 post2 : List AbiVal → List AbiVal → Prop_}
    (hstack : stack1 ≤ stack2)
    (hpre : ∀ args, A.logic.Entails (pre2 args)
      (A.logic.sepConj (pre1 args)
        (A.logic.sepForallT fun rets => A.logic.sepImp (post1 args rets) (post2 args rets)))) :
    A.logic.Entails
      (SymFnSpecG A envCtx pl name { sig := A.cSig nArgs nRets stack1, pre := pre1, post := post1 })
      (SymFnSpecG A envCtx pl name { sig := A.cSig nArgs nRets stack2, pre := pre2, post := post2 }) :=
  @SymFnSpecCore.mono Prop_ _ A.logic (A.FnSpecAt envCtx) pl name _ _
    (A.fnSpecAt_cSig_conseq hstack hpre)

/-- Transport `SymFnSpecG` across placements / symbol names. -/
theorem transport {Prop_ : Type} (A : CAbiArch Prop_)
    {envCtx : A.EnvCtx} {pl1 pl2 : LinkPlacement} {name1 name2 : String}
    {spec : GenericCallSpec A.CallSig Prop_}
    (haddr : pl1.symAddr name1 = pl2.symAddr name2)
    (hnonweak : pl1.undefWeak name1 = false → pl2.undefWeak name2 = false) :
    A.logic.Entails (SymFnSpecG A envCtx pl1 name1 spec)
      (SymFnSpecG A envCtx pl2 name2 spec) :=
  @SymFnSpecCore.transport Prop_ _ A.logic (A.FnSpecAt envCtx) pl1 pl2 name1 name2 spec
    haddr hnonweak

end SymFnSpecG

/-! ## 3. Architecture-Neutral Veneer Absorption & GOT-Slot Bundles -/

/-- Persistent bundle asserting that every range-extension veneer referenced by `atom`'s
    call/jump relocations (classified by `isCallReloc`) under `pl` is `align`-byte aligned and
    satisfies `veneerLoaded`. Holds trivially from `L.emp` whenever `pl.veneerAt (arch.codeId atom) _ = none`. -/
@[expose, reducible] def AtomVeneersLoadedG {Prop_ RK : Type} [L : IpmLogic Prop_]
    (arch : RelocArch RK) (isCallReloc : RK → Prop) (align : Nat)
    (veneerLoaded : BitVec 64 → BitVec 64 → Prop_)
    (atom : arch.CodeAtom) (pl : LinkPlacement) : Prop_ :=
  L.pers (L.sepForallT fun r : arch.RelocSite => L.sepForallT fun v : BitVec 64 =>
    L.sepImp
      (L.pure (r ∈ arch.codeRelocs atom ∧ isCallReloc (arch.relKind r) ∧
        pl.veneerAt (arch.codeId atom) (arch.relOffset r) = some v))
      (L.sepConj (L.pure (v.toNat % align = 0))
        (veneerLoaded v (pl.resolveTarget (arch.relTarget r) (arch.relAddend r)))))

theorem atomVeneersLoadedG_persistent {Prop_ RK : Type} [L : IpmLogic Prop_]
    (arch : RelocArch RK) (isCallReloc : RK → Prop) (align : Nat)
    (veneerLoaded : BitVec 64 → BitVec 64 → Prop_)
    (atom : arch.CodeAtom) (pl : LinkPlacement) :
    L.Persistent (AtomVeneersLoadedG arch isCallReloc align veneerLoaded atom pl) :=
  L.persistent_of_pers_eq _ (L.pers_idem _)

instance instIsPersistentAtomVeneersLoadedG {Prop_ RK : Type} [L : IpmLogic Prop_]
    (arch : RelocArch RK) (isCallReloc : RK → Prop) (align : Nat)
    (veneerLoaded : BitVec 64 → BitVec 64 → Prop_)
    (atom : arch.CodeAtom) (pl : LinkPlacement) :
    IsPersistent (L := L) (AtomVeneersLoadedG arch isCallReloc align veneerLoaded atom pl) :=
  ⟨atomVeneersLoadedG_persistent arch isCallReloc align veneerLoaded atom pl⟩

/-- Zero-ceremony discharge of `AtomVeneersLoadedG` from per-relocation `veneerAt = none` facts. -/
theorem atomVeneersLoadedG_of_relocs {Prop_ RK : Type} [L : IpmLogic Prop_]
    {arch : RelocArch RK} {isCallReloc : RK → Prop} {align : Nat}
    {veneerLoaded : BitVec 64 → BitVec 64 → Prop_}
    {atom : arch.CodeAtom} {pl : LinkPlacement}
    (hno : ∀ r ∈ arch.codeRelocs atom, isCallReloc (arch.relKind r) →
      pl.veneerAt (arch.codeId atom) (arch.relOffset r) = none) :
    L.Entails L.emp (AtomVeneersLoadedG arch isCallReloc align veneerLoaded atom pl) := by
  unfold AtomVeneersLoadedG
  rw [← L.pers_emp]
  refine L.pers_mono ?_
  apply L.sepForallT_intro; intro r
  apply L.sepForallT_intro; intro v
  apply L.sepImp_intro; rw [L.emp_sepConj]
  exact L.pure_elim fun ⟨hmem, hkind, hv⟩ => by rw [hno r hmem hkind] at hv; cases hv

/-- Zero-ceremony discharge of `AtomVeneersLoadedG` for relocation-free atoms (`arch.codeRelocs atom = []`). -/
theorem atomVeneersLoadedG_of_noRelocs {Prop_ RK : Type} [L : IpmLogic Prop_]
    {arch : RelocArch RK} {isCallReloc : RK → Prop} {align : Nat}
    {veneerLoaded : BitVec 64 → BitVec 64 → Prop_}
    {atom : arch.CodeAtom} {pl : LinkPlacement}
    (hrel : arch.codeRelocs atom = []) :
    L.Entails L.emp (AtomVeneersLoadedG arch isCallReloc align veneerLoaded atom pl) :=
  atomVeneersLoadedG_of_relocs fun _ hmem _ => by rw [hrel] at hmem; cases hmem

/-- Zero-ceremony discharge of `AtomVeneersLoadedG` when no relocation in `arch.codeRelocs atom` satisfies
    `isCallReloc`. -/
theorem atomVeneersLoadedG_of_noCallRelocs {Prop_ RK : Type} [L : IpmLogic Prop_]
    {arch : RelocArch RK} {isCallReloc : RK → Prop} {align : Nat}
    {veneerLoaded : BitVec 64 → BitVec 64 → Prop_}
    {atom : arch.CodeAtom} {pl : LinkPlacement}
    (hnoCall : ∀ r ∈ arch.codeRelocs atom, ¬ isCallReloc (arch.relKind r)) :
    L.Entails L.emp (AtomVeneersLoadedG arch isCallReloc align veneerLoaded atom pl) :=
  atomVeneersLoadedG_of_relocs fun r hmem hkind => False.elim (hnoCall r hmem hkind)

/-- Zero-ceremony discharge of `AtomVeneersLoadedG` for any non-veneer placement (`veneerAt = none`). -/
theorem atomVeneersLoadedG_of_noVeneers {Prop_ RK : Type} [L : IpmLogic Prop_]
    {arch : RelocArch RK} {isCallReloc : RK → Prop} {align : Nat}
    {veneerLoaded : BitVec 64 → BitVec 64 → Prop_}
    {atom : arch.CodeAtom} {pl : LinkPlacement}
    (hno : ∀ off, pl.veneerAt (arch.codeId atom) off = none) :
    L.Entails L.emp (AtomVeneersLoadedG arch isCallReloc align veneerLoaded atom pl) :=
  atomVeneersLoadedG_of_relocs fun r _ _ => hno (arch.relOffset r)

/-- Extract the aligned `veneerLoaded` assertion for a specific relocation of `atom`. -/
theorem AtomVeneersLoadedG.get {Prop_ RK : Type} [L : IpmLogic Prop_]
    {arch : RelocArch RK} {isCallReloc : RK → Prop} {align : Nat}
    {veneerLoaded : BitVec 64 → BitVec 64 → Prop_}
    {atom : arch.CodeAtom} {pl : LinkPlacement}
    {r : arch.RelocSite} {v : BitVec 64}
    (hmem : r ∈ arch.codeRelocs atom) (hkind : isCallReloc (arch.relKind r))
    (hven : pl.veneerAt (arch.codeId atom) (arch.relOffset r) = some v) :
    L.Entails (AtomVeneersLoadedG arch isCallReloc align veneerLoaded atom pl)
      (L.sepConj (L.pure (v.toNat % align = 0))
        (veneerLoaded v (pl.resolveTarget (arch.relTarget r) (arch.relAddend r)))) := by
  unfold AtomVeneersLoadedG
  refine L.entails_trans (L.pers_elim _) ?_
  refine L.entails_trans (L.sepForallT_elim _ r) ?_
  refine L.entails_trans (L.sepForallT_elim _ v) ?_
  exact L.entails_trans
    (L.pure_sepConj_intro_left (And.intro hmem (And.intro hkind hven)) (L.entails_refl _))
    (IpmLogic.sepImp_mp_symm _ _)

/-- Transport any address-indexed contract `specAt` across
    `(pl.veneerAt (arch.codeId atom) (arch.relOffset r)).getD (pl.resolveTarget (arch.relTarget r) (arch.relAddend r))`
    (handling both direct calls and range-extension veneers uniformly) given a single-veneer transport rule. -/
theorem atomVeneersLoadedG_callTargetAddend {Prop_ RK : Type} [L : IpmLogic Prop_]
    {arch : RelocArch RK} {isCallReloc : RK → Prop} {align : Nat}
    {veneerLoaded : BitVec 64 → BitVec 64 → Prop_}
    {specAt : BitVec 64 → Prop_}
    {atom : arch.CodeAtom} {pl : LinkPlacement} {r : arch.RelocSite}
    (hmem : r ∈ arch.codeRelocs atom) (hkind : isCallReloc (arch.relKind r))
    (hvenTransport : ∀ v tgt,
      L.Entails
        (L.sepConj (L.pure (v.toNat % align = 0)) (L.sepConj (veneerLoaded v tgt) (specAt tgt)))
        (specAt v)) :
    L.Entails
      (L.sepConj (AtomVeneersLoadedG arch isCallReloc align veneerLoaded atom pl)
        (specAt (pl.resolveTarget (arch.relTarget r) (arch.relAddend r))))
      (specAt ((pl.veneerAt (arch.codeId atom) (arch.relOffset r)).getD
        (pl.resolveTarget (arch.relTarget r) (arch.relAddend r)))) := by
  cases hv : pl.veneerAt (arch.codeId atom) (arch.relOffset r) with
  | none =>
    simp only [Option.getD_none]
    exact IpmLogic.sepConj_elim_right _ _
  | some v =>
    simp only [Option.getD_some]
    refine L.entails_trans
      (IpmLogic.sepConj_mono_left _ (AtomVeneersLoadedG.get hmem hkind hv)) ?_
    rw [L.sepConj_assoc]
    exact hvenTransport v (pl.resolveTarget (arch.relTarget r) (arch.relAddend r))

/-- Persistent conjunction of GOT-slot assertions parameterized by `gotSlotFrozen`. -/
@[expose, reducible] def GotSlotsLoadedWithG {Prop_ : Type} [L : IpmLogic Prop_]
    (gotSlotFrozen : LinkPlacement → TargetRef → Prop_)
    (targets : List TargetRef) (pl : LinkPlacement) : Prop_ :=
  match targets with
  | [] => L.emp
  | t :: ts => L.sepConj (gotSlotFrozen pl t) (GotSlotsLoadedWithG gotSlotFrozen ts pl)

/-- Persistent conjunction of canonical `GotSlotFrozenG` assertions for all targets in `targets`. -/
@[expose, reducible] def GotSlotsLoadedG {Prop_ : Type} [L : IpmLogic Prop_]
    (targets : List TargetRef) (pl : LinkPlacement) : Prop_ :=
  GotSlotsLoadedWithG GotSlotFrozenG targets pl

theorem gotSlotsLoadedWithG_persistent {Prop_ : Type} [L : IpmLogic Prop_]
    {gotSlotFrozen : LinkPlacement → TargetRef → Prop_}
    (hpers : ∀ pl t, L.Persistent (gotSlotFrozen pl t))
    (targets : List TargetRef) (pl : LinkPlacement) :
    L.Persistent (GotSlotsLoadedWithG gotSlotFrozen targets pl) := by
  induction targets with
  | nil =>
    exact L.persistent_of_pers_eq L.emp L.pers_emp
  | cons t ts ih =>
    exact L.persistent_of_pers_eq _ (by
      show L.pers (L.sepConj (gotSlotFrozen pl t) (GotSlotsLoadedWithG gotSlotFrozen ts pl)) = _
      rw [L.pers_sepConj, L.pers_eq_self _ (hpers pl t), L.pers_eq_self _ ih])

instance instIsPersistentGotSlotsLoadedG {Prop_ : Type} [L : IpmLogic Prop_]
    (targets : List TargetRef) (pl : LinkPlacement) :
    IsPersistent (L := L) (GotSlotsLoadedG targets pl) :=
  ⟨gotSlotsLoadedWithG_persistent
    (fun pl t => L.ptsTo_discarded_pers (pl.gotSlot t) (AsmCore.Obj.bytesLE 8 (pl.targetBase t)))
    targets pl⟩

theorem GotSlotsLoadedWithG.get {Prop_ : Type} [L : IpmLogic Prop_]
    {gotSlotFrozen : LinkPlacement → TargetRef → Prop_}
    {targets : List TargetRef} {pl : LinkPlacement} {t : TargetRef}
    (ht : t ∈ targets) :
    L.Entails (GotSlotsLoadedWithG gotSlotFrozen targets pl) (gotSlotFrozen pl t) := by
  induction targets with
  | nil => cases ht
  | cons x xs ih =>
    cases ht with
    | head => exact L.sepConj_elim_left _ _
    | tail _ hmem => exact L.entails_trans (IpmLogic.sepConj_elim_right _ _) (ih hmem)

theorem GotSlotsLoadedG.get {Prop_ : Type} [L : IpmLogic Prop_]
    {targets : List TargetRef} {pl : LinkPlacement} {t : TargetRef}
    (ht : t ∈ targets) :
    L.Entails (GotSlotsLoadedG targets pl) (GotSlotFrozenG pl t) :=
  GotSlotsLoadedWithG.get ht

end AtomSep.ABI.V2
