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

/-!
# ProofLib V4 `L2` Raising Shared Infrastructure (`ProofLib.Core.V4.L2.Base`)

- **Layer / Role**: ISA-agnostic `L2` raising foundation (`prooflib-core`, `Role::Proof`,
  zero `Arm64` and zero target-ISA imports).
- **Exports**:
  - Variable mapping/remapping helpers (`opMapVars`, `termMapVars`, `opRemapVarsM`,
    `termRemapVarsM`, `opUsedVars`, `termUsedVars`) and `fnHasSyscall`.
  - Context-carrying block refinement (`of_block_equiv_ctx`, `of_block_equiv_ctx_gen`)
    threading persistent `□ ctx` through all non-syscall operations and terminators.
  - Relative De Bruijn symbolic fact table (`Fact`, `FactValid`, `Fact.stepOp`,
    `Fact.resolveAlias`, `Fact.resolvePureOp?`, `Fact.knownTy?`) with a single reusable
    `wpOp_stepFact_preserve` and `rewriteFnWithFacts_refines` combinator for in-place passes.
  - Environment filtering (`filterEnv`, `remapVar`, `envGet_filterEnv_of_remapVar`) for
    leakage-safe DCE and `RawTableConsistent` for pure-island metadata.
  - `wpWritable_split` and little-endian byte-encoding concatenation lemmas for store coalescing.
-/

set_option autoImplicit false

public section

namespace ProofLib.V4.L2

open AtomSep AtomSep.IPM ProofLib.V4

/-! ## 1. Variable Helpers & Syscall Detection -/

/-- Whether an `Op` is a Linux syscall (`Op.syscall`). -/
@[expose] def opHasSyscall : Op → Bool
  | .syscall _ _ => true
  | _ => false

/-- Whether a basic block contains any `Op.syscall`. -/
@[expose] def blockHasSyscall (blk : V4Block) : Bool :=
  blk.ops.any opHasSyscall

/-- Whether a `V4Fn` contains any `Op.syscall`. -/
@[expose] def fnHasSyscall (fn : V4Fn) : Bool :=
  fn.blocks.any blockHasSyscall

/-- Map all input `VarId`s read by an `Op`. -/
@[expose] def opMapVars (f : VarId → VarId) : Op → Op
  | .pure pop args => .pure pop (args.map f)
  | .undef ty => .undef ty
  | .assert cond => .assert (f cond)
  | .load w addr => .load w (f addr)
  | .store w addr val => .store w (f addr) (f val)
  | .loadAtm w ord addr => .loadAtm w ord (f addr)
  | .storeAtm w ord addr val => .storeAtm w ord (f addr) (f val)
  | .rmwAtm op w ord addr val => .rmwAtm op w ord (f addr) (f val)
  | .casAtm w os of addr exp des => .casAtm w os of (f addr) (f exp) (f des)
  | .storeExcl w ord addr val => .storeExcl w ord (f addr) (f val)
  | .call sym cc args => .call sym cc (args.map f)
  | .callInd tgt cc args => .callInd (f tgt) cc (args.map f)
  | .syscall nr args => .syscall (f nr) (args.map f)
  | .isaRaw id args => .isaRaw id (args.map f)

/-- Map all input `VarId`s read by a `Term`. -/
@[expose] def termMapVars (f : VarId → VarId) : Term → Term
  | .br tgt args => .br tgt (args.map f)
  | .condBr cond tBlk tArgs eBlk eArgs =>
      .condBr (f cond) tBlk (tArgs.map f) eBlk (eArgs.map f)
  | .switch scrut arms defTgt =>
      .switch (f scrut)
        (arms.map fun (tgt, args) => (tgt, args.map f))
        (defTgt.map fun (tgt, args) => (tgt, args.map f))
  | .ret vals => .ret (vals.map f)
  | .tailCall sym cc args => .tailCall sym cc (args.map f)
  | .tailCallInd tgt cc args => .tailCallInd (f tgt) cc (args.map f)
  | .unreachable => .unreachable

/-- Monadic variable remapping on an `Op` (fails with `none` if any read variable is dropped). -/
@[expose] def opRemapVarsM (f : VarId → Option VarId) : Op → Option Op
  | .pure pop args => (args.mapM f).map (.pure pop)
  | .undef ty => some (.undef ty)
  | .assert cond => (f cond).map .assert
  | .load w addr => (f addr).map (.load w)
  | .store w addr val => do
      let a ← f addr; let v ← f val; pure (.store w a v)
  | .loadAtm w ord addr => (f addr).map (.loadAtm w ord)
  | .storeAtm w ord addr val => do
      let a ← f addr; let v ← f val; pure (.storeAtm w ord a v)
  | .rmwAtm op w ord addr val => do
      let a ← f addr; let v ← f val; pure (.rmwAtm op w ord a v)
  | .casAtm w os of addr exp des => do
      let a ← f addr; let e ← f exp; let d ← f des; pure (.casAtm w os of a e d)
  | .storeExcl w ord addr val => do
      let a ← f addr; let v ← f val; pure (.storeExcl w ord a v)
  | .call sym cc args => (args.mapM f).map (.call sym cc)
  | .callInd tgt cc args => do
      let t ← f tgt; let as ← args.mapM f; pure (.callInd t cc as)
  | .syscall nr args => do
      let n ← f nr; let as ← args.mapM f; pure (.syscall n as)
  | .isaRaw id args => (args.mapM f).map (.isaRaw id)

/-- Monadic variable remapping on a `Term`. -/
@[expose] def termRemapVarsM (f : VarId → Option VarId) : Term → Option Term
  | .br tgt args => (args.mapM f).map (.br tgt)
  | .condBr cond tBlk tArgs eBlk eArgs => do
      let c ← f cond
      let ta ← tArgs.mapM f
      let ea ← eArgs.mapM f
      pure (.condBr c tBlk ta eBlk ea)
  | .switch scrut arms defTgt => do
      let s ← f scrut
      let arms' ← arms.mapM fun (tgt, args) => (args.mapM f).map (tgt, ·)
      let defTgt' ← match defTgt with
        | none => some none
        | some (tgt, args) => (args.mapM f).map fun args' => some (tgt, args')
      pure (.switch s arms' defTgt')
  | .ret vals => (vals.mapM f).map .ret
  | .tailCall sym cc args => (args.mapM f).map (.tailCall sym cc)
  | .tailCallInd tgt cc args => do
      let t ← f tgt; let as ← args.mapM f; pure (.tailCallInd t cc as)
  | .unreachable => some .unreachable

/-- Input variables read by an `Op`. -/
@[expose] def opUsedVars : Op → List VarId
  | .pure _ args => args
  | .undef _ => []
  | .assert cond => [cond]
  | .load _ addr => [addr]
  | .store _ addr val => [addr, val]
  | .loadAtm _ _ addr => [addr]
  | .storeAtm _ _ addr val => [addr, val]
  | .rmwAtm _ _ _ addr val => [addr, val]
  | .casAtm _ _ _ addr exp des => [addr, exp, des]
  | .storeExcl _ _ addr val => [addr, val]
  | .call _ _ args => args
  | .callInd tgt _ args => tgt :: args
  | .syscall nr args => nr :: args
  | .isaRaw _ args => args

/-- Input variables read by a `Term`. -/
@[expose] def termUsedVars : Term → List VarId
  | .br _ args => args
  | .condBr cond _ tArgs _ eArgs => cond :: (tArgs ++ eArgs)
  | .switch scrut arms defTgt =>
      scrut :: (arms.flatMap Prod.snd) ++ (match defTgt with | some (_, as) => as | none => [])
  | .ret vals => vals
  | .tailCall _ _ args => args
  | .tailCallInd tgt _ args => tgt :: args
  | .unreachable => []

theorem envGet_drop (env : List Val) (k r : Nat) :
    envGet (env.drop k) r = envGet env (r + k) := by
  simp only [envGet, List.getD, List.getElem?_drop, Nat.add_comm]

theorem envGet_append_left {vs env : List Val} {v : VarId} (h : v < vs.length) :
    envGet (vs ++ env) v = envGet vs v := by
  simp only [envGet, List.getD, List.getElem?_append_left h]

theorem envGet_append_right (vs env : List Val) (v : VarId) :
    envGet (vs ++ env) (v + vs.length) = envGet env v := by
  simp only [envGet, List.getD]
  rw [List.getElem?_append_right (Nat.le_add_left vs.length v)]
  simp [Nat.add_sub_cancel]

theorem envGetList_map {f : VarId → VarId} {env1 env2 : List Val} {vs : List VarId}
    (h : ∀ v, envGet env1 (f v) = envGet env2 v) :
    envGetList env1 (vs.map f) = envGetList env2 vs := by
  induction vs with
  | nil => rfl
  | cons v rest ih =>
      simp only [envGetList, List.map_cons, h v]
      exact congrArg (envGet env2 v :: ·) ih

theorem envGetList_map_mem {f : VarId → VarId} {env1 env2 : List Val} {vs : List VarId}
    (h : ∀ v ∈ vs, envGet env1 (f v) = envGet env2 v) :
    envGetList env1 (vs.map f) = envGetList env2 vs := by
  induction vs with
  | nil => rfl
  | cons v rest ih =>
      simp only [envGetList, List.map_cons]
      have hv := h v (List.mem_cons_self ..)
      have hr := ih fun u hu => h u (List.mem_cons_of_mem _ hu)
      rw [hv]
      exact congrArg (envGet env2 v :: ·) hr

theorem envGetList_of_mapM {f : VarId → Option VarId} {env1 env2 : List Val}
    {vs vs' : List VarId}
    (hmap : vs.mapM f = some vs')
    (hget : ∀ v v', f v = some v' → envGet env1 v' = envGet env2 v) :
    envGetList env1 vs' = envGetList env2 vs := by
  induction vs generalizing vs' with
  | nil =>
      simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hmap
      subst hmap; rfl
  | cons v rest ih =>
      simp only [List.mapM_cons, bind, Option.bind_eq_some_iff] at hmap
      rcases hmap with ⟨v', hv', rest', hrest', hEq⟩
      simp only [Option.pure_def, Option.some.injEq] at hEq
      subst hEq
      simp only [envGetList, List.map_cons, hget v v' hv']
      exact congrArg (envGet env2 v :: ·) (ih hrest')

/-! ## 2. Persistent Context Threading Through WP & `FnRefines` -/

/-- Framing law for `A.wpSyscall` with respect to a persistent context `ctx`. -/
@[expose] def SyscallPersFrame {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (ctx : Prop_) : Prop :=
  ∀ (cfg : A.CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (nr : BitVec 64) (args : List Val) (k : Val → Prop_),
    A.logic.Entails
      (A.logic.sepConj (A.logic.pers ctx) (A.wpSyscall lm cfg onExit nr args k))
      (A.wpSyscall lm cfg onExit nr args fun r => A.logic.sepConj (A.logic.pers ctx) (k r))

private theorem sepConj_sepExistsT_right {Prop_ α : Type} (L : AtomSep.IPM.IpmLogic Prop_)
    (P : Prop_) (Φ : α → Prop_) :
    L.sepConj P (L.sepExistsT Φ) = L.sepExistsT (fun x => L.sepConj P (Φ x)) := by
  rw [L.sepConj_comm, L.sepExistsT_sepConj_left]
  congr 1; funext x; exact L.sepConj_comm (Φ x) P

private theorem sepConj_sepForallT_right {Prop_ α : Type} (L : AtomSep.IPM.IpmLogic Prop_)
    (P : Prop_) (Φ : α → Prop_) :
    L.Entails (L.sepConj P (L.sepForallT Φ)) (L.sepForallT (fun x => L.sepConj P (Φ x))) := by
  letI : IpmLogic Prop_ := L
  exact L.sepForallT_intro fun x => IpmLogic.sepConj_mono_right P (L.sepForallT_elim Φ x)

private theorem sepConj_sepImp_frame_left {Prop_ : Type} (L : AtomSep.IPM.IpmLogic Prop_)
    (P A B : Prop_) :
    L.Entails (L.sepConj P (L.sepImp A B)) (L.sepImp A (L.sepConj P B)) := by
  letI : IpmLogic Prop_ := L
  refine L.sepImp_intro ?_
  rw [L.sepConj_assoc]
  exact IpmLogic.sepConj_mono_right P (IpmLogic.sepImp_mp A B)

private theorem sepConj_sepExistsT_mono {Prop_ α : Type} (L : AtomSep.IPM.IpmLogic Prop_)
    (P : Prop_) {Φ Ψ : α → Prop_} (h : ∀ x, L.Entails (L.sepConj P (Φ x)) (Ψ x)) :
    L.Entails (L.sepConj P (L.sepExistsT Φ)) (L.sepExistsT Ψ) := by
  rw [sepConj_sepExistsT_right]
  exact L.sepExistsT_elim fun x => L.entails_trans (h x) (L.sepExistsT_intro Ψ x)

private theorem sepConj_sepForallT_mono {Prop_ α : Type} (L : AtomSep.IPM.IpmLogic Prop_)
    (P : Prop_) {Φ Ψ : α → Prop_} (h : ∀ x, L.Entails (L.sepConj P (Φ x)) (Ψ x)) :
    L.Entails (L.sepConj P (L.sepForallT Φ)) (L.sepForallT Ψ) :=
  L.entails_trans (sepConj_sepForallT_right L P Φ)
    (L.sepForallT_intro fun x => L.entails_trans (L.sepForallT_elim _ x) (h x))

private theorem frame_sepConj_mid {Prop_ : Type} (L : AtomSep.IPM.IpmLogic Prop_)
    (P Q R S : Prop_) (h : L.Entails (L.sepConj P R) S) :
    L.Entails (L.sepConj P (L.sepConj Q R)) (L.sepConj Q S) := by
  letI : IpmLogic Prop_ := L
  rw [IpmLogic.sepConj_left_comm P Q R]
  exact IpmLogic.sepConj_mono_right Q h

/-- Thread an arbitrary framing resource `P` (such as `□ ctx`) inside `wpOp` for any non-syscall
    operation (or any operation when `hSys` holds). -/
theorem frame_wpOp {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (P : Prop_) (op : Op) (env : List Val) (k : List Val → Prop_)
    (hSys : opHasSyscall op = false ∨
      ∀ nr args k',
        A.logic.Entails (A.logic.sepConj P (A.wpSyscall lm cfg onExit nr args k'))
          (A.wpSyscall lm cfg onExit nr args fun r => A.logic.sepConj P (k' r))) :
    A.logic.Entails
      (A.logic.sepConj P (wpOp A lm envCtx cfg ab onExit op env k))
      (wpOp A lm envCtx cfg ab onExit op env fun env' => A.logic.sepConj P (k env')) := by
  let L := A.logic
  letI : IpmLogic Prop_ := L
  cases op with
  | pure pop args =>
      simp only [wpOp]
      cases pop with
      | bin bop w =>
          simp only
          split
          · exact frame_sepConj_mid L P _ _ _ (L.entails_refl _)
          · exact L.entails_refl _
      | _ => exact L.entails_refl _
  | undef ty =>
      simp only [wpOp]
      exact sepConj_sepForallT_mono L P fun v =>
        sepConj_sepImp_frame_left L P _ _
  | assert cond =>
      simp only [wpOp]
      exact frame_sepConj_mid L P _ _ _ (L.entails_refl _)
  | load w addr =>
      simp only [wpOp]
      refine frame_sepConj_mid L P _ _ _ ?_
      rw [L.sepOr_sepConj_right]
      refine L.sepOr_elim ?_ ?_
      · refine L.entails_trans ?_ (L.sepOr_intro_left _ _)
        refine sepConj_sepExistsT_mono L P fun dq => ?_
        refine sepConj_sepExistsT_mono L P fun bs => ?_
        refine frame_sepConj_mid L P _ _ _ ?_
        refine frame_sepConj_mid L P _ _ _ ?_
        exact sepConj_sepImp_frame_left L P _ _
      · refine L.entails_trans ?_ (L.sepOr_intro_right _ _)
        refine frame_sepConj_mid L P _ _ _ ?_
        refine sepConj_sepForallT_mono L P fun bs => ?_
        refine L.entails_trans (sepConj_sepImp_frame_left L P _ _) ?_
        exact IpmLogic.sepImp_mono (L.entails_refl _) (sepConj_sepImp_frame_left L P _ _)
  | store w addr val =>
      simp only [wpOp]
      refine frame_sepConj_mid L P _ _ _
        (L.entails_trans (IpmLogic.bupd_frame_l P _) (L.bupd_mono ?_))
      refine frame_sepConj_mid L P _ _ _ ?_
      exact sepConj_sepImp_frame_left L P _ _
  | loadAtm w ord addr =>
      simp only [wpOp]
      refine frame_sepConj_mid L P _ _ _ ?_
      refine sepConj_sepExistsT_mono L P fun dq => ?_
      refine sepConj_sepExistsT_mono L P fun bs => ?_
      refine frame_sepConj_mid L P _ _ _ ?_
      refine frame_sepConj_mid L P _ _ _ ?_
      exact sepConj_sepImp_frame_left L P _ _
  | storeAtm w ord addr val =>
      simp only [wpOp]
      refine frame_sepConj_mid L P _ _ _
        (L.entails_trans (IpmLogic.bupd_frame_l P _) (L.bupd_mono ?_))
      refine frame_sepConj_mid L P _ _ _ ?_
      exact sepConj_sepImp_frame_left L P _ _
  | rmwAtm rop w ord addr val =>
      simp only [wpOp]
      refine frame_sepConj_mid L P _ _ _ ?_
      refine frame_sepConj_mid L P _ _ _ ?_
      refine sepConj_sepExistsT_mono L P fun bs => ?_
      refine frame_sepConj_mid L P _ _ _ ?_
      refine frame_sepConj_mid L P _ _ _ ?_
      exact sepConj_sepImp_frame_left L P _ _
  | casAtm w os of addr exp des =>
      simp only [wpOp]
      refine frame_sepConj_mid L P _ _ _ ?_
      refine sepConj_sepExistsT_mono L P fun bs => ?_
      refine frame_sepConj_mid L P _ _ _ ?_
      refine frame_sepConj_mid L P _ _ _ ?_
      refine frame_sepConj_mid L P _ _ _ ?_
      exact sepConj_sepImp_frame_left L P _ _
  | storeExcl w ord addr val =>
      simp only [wpOp]
      refine sepConj_sepExistsT_mono L P fun fuel => ?_
      refine frame_sepConj_mid L P _ _ _ ?_
      refine frame_sepConj_mid L P _ _ _ ?_
      rw [L.sepOr_sepConj_right]
      refine L.sepOr_elim ?_ ?_
      · refine L.entails_trans ?_ (L.sepOr_intro_left _ _)
        refine frame_sepConj_mid L P _ _ _ ?_
        refine sepConj_sepForallT_mono L P fun succeeded => ?_
        cases succeeded
        · refine L.entails_trans (sepConj_sepImp_frame_left L P _ _) ?_
          refine IpmLogic.sepImp_mono (L.entails_refl _)
            (L.entails_trans (sepConj_sepImp_frame_left L P _ _) ?_)
          exact IpmLogic.sepImp_mono (L.entails_refl _) (sepConj_sepImp_frame_left L P _ _)
        · exact sepConj_sepImp_frame_left L P _ _
      · refine L.entails_trans ?_ (L.sepOr_intro_right _ _)
        refine sepConj_sepExistsT_mono L P fun oldBs => ?_
        refine frame_sepConj_mid L P _ _ _ ?_
        refine frame_sepConj_mid L P _ _ _ ?_
        refine sepConj_sepForallT_mono L P fun succeeded => ?_
        cases succeeded
        · refine L.entails_trans (sepConj_sepImp_frame_left L P _ _) ?_
          refine IpmLogic.sepImp_mono (L.entails_refl _)
            (L.entails_trans (sepConj_sepImp_frame_left L P _ _) ?_)
          exact IpmLogic.sepImp_mono (L.entails_refl _) (sepConj_sepImp_frame_left L P _ _)
        · exact sepConj_sepImp_frame_left L P _ _
  | call sym cc args =>
      simp only [wpOp]
      refine sepConj_sepExistsT_mono L P fun spec => ?_
      refine frame_sepConj_mid L P _ _ _ ?_
      refine frame_sepConj_mid L P _ _ _ ?_
      refine sepConj_sepForallT_mono L P fun retVals => ?_
      exact sepConj_sepImp_frame_left L P _ _
  | callInd tgt cc args =>
      simp only [wpOp]
      refine frame_sepConj_mid L P _ _ _ ?_
      refine sepConj_sepExistsT_mono L P fun spec => ?_
      refine frame_sepConj_mid L P _ _ _ ?_
      refine frame_sepConj_mid L P _ _ _ ?_
      refine sepConj_sepForallT_mono L P fun retVals => ?_
      exact sepConj_sepImp_frame_left L P _ _
  | syscall nr args =>
      simp only [wpOp]
      rcases hSys with hFalse | hFrame
      · simp [opHasSyscall] at hFalse
      · exact frame_sepConj_mid L P _ _ _ (hFrame _ _ _)
  | isaRaw id args =>
      simp only [wpOp]
      cases A.rawTable id with
      | none => exact IpmLogic.sepConj_elim_right P _
      | some entry =>
          rcases entry with ⟨_eff, timing, retTys⟩
          refine frame_sepConj_mid L P _ _ _ ?_
          refine sepConj_sepForallT_mono L P fun outs => ?_
          exact sepConj_sepImp_frame_left L P _ _

/-- Thread `P` through a list of operations `ops`. -/
theorem frame_wpOps {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (P : Prop_) (ops : List Op) (env : List Val) (k : List Val → Prop_)
    (hSys : ops.any opHasSyscall = false ∨
      ∀ nr args k',
        A.logic.Entails (A.logic.sepConj P (A.wpSyscall lm cfg onExit nr args k'))
          (A.wpSyscall lm cfg onExit nr args fun r => A.logic.sepConj P (k' r))) :
    A.logic.Entails
      (A.logic.sepConj P (wpOps A lm envCtx cfg ab onExit ops env k))
      (wpOps A lm envCtx cfg ab onExit ops env fun env' => A.logic.sepConj P (k env')) := by
  induction ops generalizing env with
  | nil => exact A.logic.entails_refl _
  | cons op rest ih =>
      simp only [wpOps]
      have hOp : opHasSyscall op = false ∨
          ∀ nr args k',
            A.logic.Entails (A.logic.sepConj P (A.wpSyscall lm cfg onExit nr args k'))
              (A.wpSyscall lm cfg onExit nr args fun r => A.logic.sepConj P (k' r)) := by
        rcases hSys with hNo | hFr
        · left; simp only [List.any_cons, Bool.or_eq_false_iff] at hNo; exact hNo.1
        · right; exact hFr
      have hRest : rest.any opHasSyscall = false ∨
          ∀ nr args k',
            A.logic.Entails (A.logic.sepConj P (A.wpSyscall lm cfg onExit nr args k'))
              (A.wpSyscall lm cfg onExit nr args fun r => A.logic.sepConj P (k' r)) := by
        rcases hSys with hNo | hFr
        · left; simp only [List.any_cons, Bool.or_eq_false_iff] at hNo; exact hNo.2
        · right; exact hFr
      refine A.logic.entails_trans (frame_wpOp A lm envCtx cfg ab onExit P op env _ hOp) ?_
      exact wpOp_mono A lm envCtx cfg ab (fun _ _ h => h) op env fun env' => ih env' hRest

/-- Thread `P` into the `jump` continuation of `wpTerm` (dropping `P` at non-jumping exits). -/
theorem frame_wpTerm_jump {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (blkId : BlockId) (P : Prop_)
    (jump : BlockId → List Val → Prop_) (post tailPost : List Val → Prop_)
    (t : Term) (env : List Val) :
    A.logic.Entails
      (A.logic.sepConj P (wpTerm A lm envCtx blkId jump post tailPost t env))
      (wpTerm A lm envCtx blkId (fun b vs => A.logic.sepConj P (jump b vs)) post tailPost t env) := by
  let L := A.logic
  letI : IpmLogic Prop_ := L
  cases t with
  | br tgt args => exact L.entails_refl _
  | condBr cond tBlk tArgs eBlk eArgs =>
      simp only [wpTerm]
      refine frame_sepConj_mid L P _ _ _ ?_
      split <;> exact L.entails_refl _
  | switch scrut arms defTgt =>
      simp only [wpTerm]
      cases arms[(envGet env scrut).asNat]? with
      | some p => exact frame_sepConj_mid L P _ _ _ (L.entails_refl _)
      | none =>
          cases defTgt with
          | some p => exact frame_sepConj_mid L P _ _ _ (L.entails_refl _)
          | none => exact IpmLogic.sepConj_elim_right P _
  | ret vals => exact IpmLogic.sepConj_elim_right P _
  | tailCall sym cc args => exact IpmLogic.sepConj_elim_right P _
  | tailCallInd tgt cc args => exact IpmLogic.sepConj_elim_right P _
  | unreachable => exact IpmLogic.sepConj_elim_right P _

/-- Context-carrying block-equivalence lift to `FnRefines` (threads `□ ctx` into every block,
    assuming either `fnHasSyscall fnHi = false` or `SyscallPersFrame A lm ctx`). -/
theorem of_block_equiv_ctx_gen {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (ctx : Prop_) (hPers : A.logic.Persistent ctx) {fnHi fnLo : V4Fn}
    (hSys : fnHasSyscall fnHi = false ∨ SyscallPersFrame A lm ctx)
    (hEntry : fnHi.entry = fnLo.entry)
    (hNone : ∀ (blkId : BlockId), fnHi.blocks[blkId]? = none → fnLo.blocks[blkId]? = none)
    (hSome : ∀ (blkId : BlockId) (bHi : V4Block), fnHi.blocks[blkId]? = some bHi →
      ∃ bLo : V4Block, fnLo.blocks[blkId]? = some bLo ∧
        ∀ (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
          (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
          (jump : BlockId → List Val → Prop_) (post tailPost : List Val → Prop_)
          (args : List Val),
          A.logic.Entails
            (A.logic.sepConj (A.logic.pers ctx)
              (wpOps A lm envCtx cfg ab onExit bHi.ops args.reverse fun env' =>
                wpTerm A lm envCtx blkId jump post tailPost bHi.term env'))
            (wpOps A lm envCtx cfg ab onExit bLo.ops args.reverse fun env' =>
              wpTerm A lm envCtx blkId jump post tailPost bLo.term env')) :
    FnRefines A lm ctx hPers fnHi fnLo := by
  let L := A.logic
  letI : IpmLogic Prop_ := L
  intro envCtx cfg ab post tailPost onExit entryArgs
  rw [wpFn, wpFn, hEntry]
  refine sepConj_sepForallT_mono L (L.pers ctx) fun fuel => ?_
  suffices hFuel : ∀ f blkId args,
      L.Entails
        (L.sepConj (L.pers ctx)
          (wpBlockFuel A lm envCtx cfg fnHi ab post tailPost onExit f blkId args))
        (wpBlockFuel A lm envCtx cfg fnLo ab post tailPost onExit f blkId args) by
    exact hFuel fuel fnLo.entry entryArgs
  intro f
  induction f with
  | zero =>
      intro blkId args
      exact IpmLogic.sepConj_elim_right _ _
  | succ f ih =>
      intro blkId args
      simp only [wpBlockFuel]
      cases hHi : fnHi.blocks[blkId]? with
      | none =>
          rw [hNone blkId hHi]
          exact IpmLogic.sepConj_elim_right _ _
      | some bHi =>
          obtain ⟨bLo, hLo, hBlk⟩ := hSome blkId bHi hHi
          rw [hLo]
          refine frame_sepConj_mid L (L.pers ctx) _ _ _ ?_
          have hDup : L.Entails
              (L.sepConj (L.pers ctx)
                (wpOps A lm envCtx cfg ab onExit bHi.ops args.reverse fun env' =>
                  wpTerm A lm envCtx blkId
                    (wpBlockFuel A lm envCtx cfg fnHi ab post tailPost onExit f)
                    post tailPost bHi.term env'))
              (L.sepConj (L.pers ctx)
                (L.sepConj (L.pers ctx)
                  (wpOps A lm envCtx cfg ab onExit bHi.ops args.reverse fun env' =>
                    wpTerm A lm envCtx blkId
                      (wpBlockFuel A lm envCtx cfg fnHi ab post tailPost onExit f)
                      post tailPost bHi.term env'))) := by
            rw [← L.sepConj_assoc, ← L.pers_dup_box ctx]
            exact L.entails_refl _
          have hBlkSys : bHi.ops.any opHasSyscall = false ∨
              ∀ nr args' k',
                L.Entails (L.sepConj (L.pers ctx) (A.wpSyscall lm cfg onExit nr args' k'))
                  (A.wpSyscall lm cfg onExit nr args' fun r => L.sepConj (L.pers ctx) (k' r)) := by
            rcases hSys with hNo | hFr
            · left
              have hMem : bHi ∈ fnHi.blocks := List.mem_of_getElem? hHi
              cases hb : bHi.ops.any opHasSyscall with
              | false => rfl
              | true =>
                  have hFnTrue : fnHasSyscall fnHi = true := by
                    simp only [fnHasSyscall, List.any_eq_true]
                    exact ⟨bHi, hMem, hb⟩
                  rw [hNo] at hFnTrue
                  cases hFnTrue
            · right; intro nr args' k'; exact hFr cfg onExit nr args' k'
          refine L.entails_trans hDup ?_
          refine L.entails_trans (IpmLogic.sepConj_mono_right (L.pers ctx) ?_)
            (hBlk envCtx cfg ab onExit
              (wpBlockFuel A lm envCtx cfg fnLo ab post tailPost onExit f) post tailPost args)
          refine L.entails_trans
            (frame_wpOps A lm envCtx cfg ab onExit (L.pers ctx) bHi.ops args.reverse _ hBlkSys) ?_
          exact wpOps_mono A lm envCtx cfg ab (fun _ _ h => h) bHi.ops args.reverse fun env' =>
            L.entails_trans
              (frame_wpTerm_jump A lm envCtx blkId (L.pers ctx) _ post tailPost bHi.term env')
              (wpTerm_mono A lm envCtx blkId (fun b vs => ih b vs)
                (fun _ => L.entails_refl _) (fun _ => L.entails_refl _) bHi.term env')

/-- Context-carrying block-equivalence lift when `fnHi` contains no `Op.syscall`. -/
theorem of_block_equiv_ctx {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (ctx : Prop_) (hPers : A.logic.Persistent ctx) {fnHi fnLo : V4Fn}
    (hNoSys : fnHasSyscall fnHi = false)
    (hEntry : fnHi.entry = fnLo.entry)
    (hNone : ∀ (blkId : BlockId), fnHi.blocks[blkId]? = none → fnLo.blocks[blkId]? = none)
    (hSome : ∀ (blkId : BlockId) (bHi : V4Block), fnHi.blocks[blkId]? = some bHi →
      ∃ bLo : V4Block, fnLo.blocks[blkId]? = some bLo ∧
        ∀ (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
          (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
          (jump : BlockId → List Val → Prop_) (post tailPost : List Val → Prop_)
          (args : List Val),
          A.logic.Entails
            (A.logic.sepConj (A.logic.pers ctx)
              (wpOps A lm envCtx cfg ab onExit bHi.ops args.reverse fun env' =>
                wpTerm A lm envCtx blkId jump post tailPost bHi.term env'))
            (wpOps A lm envCtx cfg ab onExit bLo.ops args.reverse fun env' =>
              wpTerm A lm envCtx blkId jump post tailPost bLo.term env')) :
    FnRefines A lm ctx hPers fnHi fnLo :=
  of_block_equiv_ctx_gen A lm ctx hPers (Or.inl hNoSys) hEntry hNone hSome

/-- Context-carrying block-equivalence lift to total-correctness `FnRefinesTerm` (threads `□ ctx`
    into every block, assuming either `fnHasSyscall fnHi = false` or `SyscallPersFrame A lm ctx`). -/
theorem of_block_equiv_ctx_gen_term {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (ctx : Prop_) (hPers : A.logic.Persistent ctx) {fnHi fnLo : V4Fn}
    (hSys : fnHasSyscall fnHi = false ∨ SyscallPersFrame A lm ctx)
    (hEntry : fnHi.entry = fnLo.entry)
    (hNone : ∀ (blkId : BlockId), fnHi.blocks[blkId]? = none → fnLo.blocks[blkId]? = none)
    (hSome : ∀ (blkId : BlockId) (bHi : V4Block), fnHi.blocks[blkId]? = some bHi →
      ∃ bLo : V4Block, fnLo.blocks[blkId]? = some bLo ∧
        ∀ (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
          (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
          (jump : BlockId → List Val → Prop_) (post tailPost : List Val → Prop_)
          (args : List Val),
          A.logic.Entails
            (A.logic.sepConj (A.logic.pers ctx)
              (wpOps A lm envCtx cfg ab onExit bHi.ops args.reverse fun env' =>
                wpTerm A lm envCtx blkId jump post tailPost bHi.term env'))
            (wpOps A lm envCtx cfg ab onExit bLo.ops args.reverse fun env' =>
              wpTerm A lm envCtx blkId jump post tailPost bLo.term env')) :
    FnRefinesTerm A lm ctx hPers fnHi fnLo := by
  let L := A.logic
  letI : IpmLogic Prop_ := L
  intro envCtx cfg ab post tailPost onExit entryArgs
  rw [wpFnTerm, wpFnTerm, hEntry]
  let Φ : BlockId → List Val → Prop_ := fun b vs =>
    L.sepImp (L.pers ctx) (wpBlockTerm A lm envCtx cfg fnLo ab post tailPost onExit b vs)
  have hInd : L.Entails
      (wpBlockTerm A lm envCtx cfg fnHi ab post tailPost onExit fnLo.entry entryArgs)
      (Φ fnLo.entry entryArgs) := by
    refine wpBlockTerm_ind A lm envCtx cfg fnHi ab post tailPost onExit Φ ?_ fnLo.entry entryArgs
    intro blkId args
    refine L.sepImp_intro ?_
    rw [L.sepConj_comm]
    refine L.entails_trans ?_
      (wpBlockTerm_unfold A lm envCtx cfg fnLo ab post tailPost onExit blkId args)
    simp only [wpBlockStep]
    cases hHi : fnHi.blocks[blkId]? with
    | none =>
        rw [hNone blkId hHi]
        exact IpmLogic.sepConj_elim_right _ _
    | some bHi =>
        obtain ⟨bLo, hLo, hBlk⟩ := hSome blkId bHi hHi
        rw [hLo]
        refine frame_sepConj_mid L (L.pers ctx) _ _ _ ?_
        have hDup : L.Entails
            (L.sepConj (L.pers ctx)
              (wpOps A lm envCtx cfg ab onExit bHi.ops args.reverse fun env' =>
                wpTerm A lm envCtx blkId Φ post tailPost bHi.term env'))
            (L.sepConj (L.pers ctx)
              (L.sepConj (L.pers ctx)
                (wpOps A lm envCtx cfg ab onExit bHi.ops args.reverse fun env' =>
                  wpTerm A lm envCtx blkId Φ post tailPost bHi.term env'))) := by
          rw [← L.sepConj_assoc, ← L.pers_dup_box ctx]
          exact L.entails_refl _
        have hBlkSys : bHi.ops.any opHasSyscall = false ∨
            ∀ nr args' k',
              L.Entails (L.sepConj (L.pers ctx) (A.wpSyscall lm cfg onExit nr args' k'))
                (A.wpSyscall lm cfg onExit nr args' fun r => L.sepConj (L.pers ctx) (k' r)) := by
          rcases hSys with hNo | hFr
          · left
            have hMem : bHi ∈ fnHi.blocks := List.mem_of_getElem? hHi
            cases hb : bHi.ops.any opHasSyscall with
            | false => rfl
            | true =>
                have hFnTrue : fnHasSyscall fnHi = true := by
                  simp only [fnHasSyscall, List.any_eq_true]
                  exact ⟨bHi, hMem, hb⟩
                rw [hNo] at hFnTrue
                cases hFnTrue
          · right; intro nr args' k'; exact hFr cfg onExit nr args' k'
        refine L.entails_trans hDup ?_
        refine L.entails_trans (IpmLogic.sepConj_mono_right (L.pers ctx) ?_)
          (hBlk envCtx cfg ab onExit
            (wpBlockTerm A lm envCtx cfg fnLo ab post tailPost onExit) post tailPost args)
        refine L.entails_trans
          (frame_wpOps A lm envCtx cfg ab onExit (L.pers ctx) bHi.ops args.reverse _ hBlkSys) ?_
        exact wpOps_mono A lm envCtx cfg ab (fun _ _ h => h) bHi.ops args.reverse fun env' =>
          L.entails_trans
            (frame_wpTerm_jump A lm envCtx blkId (L.pers ctx) Φ post tailPost bHi.term env')
            (wpTerm_mono A lm envCtx blkId (fun _ _ => IpmLogic.sepImp_mp_symm _ _)
              (fun _ => L.entails_refl _) (fun _ => L.entails_refl _) bHi.term env')
  exact L.entails_trans (IpmLogic.sepConj_mono_right _ hInd) (IpmLogic.sepImp_mp_symm _ _)

/-- Context-carrying block-equivalence lift to partial-correctness `FnRefinesPartial` (threads
    `□ ctx` into every block, assuming either `fnHasSyscall fnHi = false` or
    `SyscallPersFrame A lm ctx`). -/
theorem of_block_equiv_ctx_gen_partial {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (ctx : Prop_) (hPers : A.logic.Persistent ctx) {fnHi fnLo : V4Fn}
    (hSys : fnHasSyscall fnHi = false ∨ SyscallPersFrame A lm ctx)
    (hEntry : fnHi.entry = fnLo.entry)
    (hNone : ∀ (blkId : BlockId), fnHi.blocks[blkId]? = none → fnLo.blocks[blkId]? = none)
    (hSome : ∀ (blkId : BlockId) (bHi : V4Block), fnHi.blocks[blkId]? = some bHi →
      ∃ bLo : V4Block, fnLo.blocks[blkId]? = some bLo ∧
        ∀ (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
          (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
          (jump : BlockId → List Val → Prop_) (post tailPost : List Val → Prop_)
          (args : List Val),
          A.logic.Entails
            (A.logic.sepConj (A.logic.pers ctx)
              (wpOps A lm envCtx cfg ab onExit bHi.ops args.reverse fun env' =>
                wpTerm A lm envCtx blkId jump post tailPost bHi.term env'))
            (wpOps A lm envCtx cfg ab onExit bLo.ops args.reverse fun env' =>
              wpTerm A lm envCtx blkId jump post tailPost bLo.term env')) :
    FnRefinesPartial A lm ctx hPers fnHi fnLo := by
  let L := A.logic
  letI : IpmLogic Prop_ := L
  intro envCtx cfg ab post tailPost onExit entryArgs
  rw [wpFnPartial, wpFnPartial, hEntry]
  let I : BlockId → List Val → Prop_ := fun b vs =>
    L.sepConj (L.pers ctx) (wpBlockPartial A lm envCtx cfg fnHi ab post tailPost onExit b vs)
  refine wpBlockPartial_coind A lm envCtx cfg fnLo ab post tailPost onExit I ?_ fnLo.entry entryArgs
  intro blkId args
  have hDup : L.Entails (I blkId args)
      (L.sepConj (L.pers ctx)
        (L.sepConj (L.pers ctx)
          (wpBlockPartial A lm envCtx cfg fnHi ab post tailPost onExit blkId args))) := by
    dsimp only [I]
    rw [← L.sepConj_assoc, ← L.pers_dup_box ctx]
    exact L.entails_refl _
  refine L.entails_trans hDup ?_
  refine L.entails_trans
    (IpmLogic.sepConj_mono_right (L.pers ctx)
      (IpmLogic.sepConj_mono_right (L.pers ctx)
        (wpBlockPartial_unfold A lm envCtx cfg fnHi ab post tailPost onExit blkId args))) ?_
  simp only [wpBlockStep]
  cases hHi : fnHi.blocks[blkId]? with
  | none =>
      rw [hNone blkId hHi]
      exact L.entails_trans (IpmLogic.sepConj_elim_right _ _) (IpmLogic.sepConj_elim_right _ _)
  | some bHi =>
      obtain ⟨bLo, hLo, hBlk⟩ := hSome blkId bHi hHi
      rw [hLo]
      have hBlkSys : bHi.ops.any opHasSyscall = false ∨
          ∀ nr args' k',
            L.Entails (L.sepConj (L.pers ctx) (A.wpSyscall lm cfg onExit nr args' k'))
              (A.wpSyscall lm cfg onExit nr args' fun r => L.sepConj (L.pers ctx) (k' r)) := by
        rcases hSys with hNo | hFr
        · left
          have hMem : bHi ∈ fnHi.blocks := List.mem_of_getElem? hHi
          cases hb : bHi.ops.any opHasSyscall with
          | false => rfl
          | true =>
              have hFnTrue : fnHasSyscall fnHi = true := by
                simp only [fnHasSyscall, List.any_eq_true]
                exact ⟨bHi, hMem, hb⟩
              rw [hNo] at hFnTrue
              cases hFnTrue
        · right; intro nr args' k'; exact hFr cfg onExit nr args' k'
      refine L.entails_trans (IpmLogic.sepConj_mono_right (L.pers ctx)
        (frame_sepConj_mid L (L.pers ctx) _ _ _
          (L.entails_trans
            (frame_wpOps A lm envCtx cfg ab onExit (L.pers ctx) bHi.ops args.reverse _ hBlkSys)
            (wpOps_mono A lm envCtx cfg ab (fun _ _ h => h) bHi.ops args.reverse fun env' =>
              frame_wpTerm_jump A lm envCtx blkId (L.pers ctx)
                (wpBlockPartial A lm envCtx cfg fnHi ab post tailPost onExit)
                post tailPost bHi.term env')))) ?_
      exact frame_sepConj_mid L (L.pers ctx) _ _ _
        (hBlk envCtx cfg ab onExit I post tailPost args)

/-- Context-carrying block-equivalence lift to `FnRefinesTerm` when `fnHi` contains no
    `Op.syscall`. -/
theorem of_block_equiv_ctx_term {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (ctx : Prop_) (hPers : A.logic.Persistent ctx) {fnHi fnLo : V4Fn}
    (hNoSys : fnHasSyscall fnHi = false)
    (hEntry : fnHi.entry = fnLo.entry)
    (hNone : ∀ (blkId : BlockId), fnHi.blocks[blkId]? = none → fnLo.blocks[blkId]? = none)
    (hSome : ∀ (blkId : BlockId) (bHi : V4Block), fnHi.blocks[blkId]? = some bHi →
      ∃ bLo : V4Block, fnLo.blocks[blkId]? = some bLo ∧
        ∀ (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
          (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
          (jump : BlockId → List Val → Prop_) (post tailPost : List Val → Prop_)
          (args : List Val),
          A.logic.Entails
            (A.logic.sepConj (A.logic.pers ctx)
              (wpOps A lm envCtx cfg ab onExit bHi.ops args.reverse fun env' =>
                wpTerm A lm envCtx blkId jump post tailPost bHi.term env'))
            (wpOps A lm envCtx cfg ab onExit bLo.ops args.reverse fun env' =>
              wpTerm A lm envCtx blkId jump post tailPost bLo.term env')) :
    FnRefinesTerm A lm ctx hPers fnHi fnLo :=
  of_block_equiv_ctx_gen_term A lm ctx hPers (Or.inl hNoSys) hEntry hNone hSome

/-! ## 3. Relative De Bruijn Symbolic Fact Tracker (`Fact`, `FactValid`) -/

/-- Symbolic intra-block fact attached to one SSA stack slot, with variable indices interpreted
    relative to the tail strictly below that slot (`env.drop (slot + 1)`). -/
inductive Fact where
  | unknown
  | hasTy (ty : Ty)
  | pureOp (pop : CorePureOp) (relArgs : List VarId)
  | aliasOf (relVar : VarId)
  deriving Repr, Inhabited

@[expose] section
deriving instance DecidableEq for Fact
end

/-- Semantics of a single `Fact` for value `v` relative to older environment `tailEnv`. -/
@[expose] def FactHolds (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) (f : Fact) (v : Val) (tailEnv : List Val) : Prop :=
  match f with
  | .unknown => True
  | .hasTy ty => v.ty = ty
  | .pureOp pop relArgs =>
      v = evalCorePureOp symAddr ab tls pop (envGetList tailEnv relArgs)
  | .aliasOf relVar =>
      v = envGet tailEnv relVar

/-- De Bruijn-indexed prefix validity of `st : List Fact` against runtime environment `env`. -/
inductive FactValid (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) : List Fact → List Val → Prop where
  | nil (env : List Val) : FactValid symAddr ab tls [] env
  | cons {f : Fact} {st : List Fact} {v : Val} {env : List Val} :
      FactHolds symAddr ab tls f v env →
      FactValid symAddr ab tls st env →
      FactValid symAddr ab tls (f :: st) (v :: env)

theorem FactValid.lookup {symAddr ab tls} {st : List Fact} {env : List Val}
    (hv : FactValid symAddr ab tls st env) {i : VarId} {f : Fact} (h : st[i]? = some f) :
    FactHolds symAddr ab tls f (envGet env i) (env.drop (i + 1)) := by
  induction hv generalizing i with
  | nil _ => simp at h
  | cons hf hst ih =>
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at h
          subst h
          simpa [envGet, List.getD, List.drop] using hf
      | succ k =>
          simp only [List.getElem?_cons_succ] at h
          simpa [envGet, List.getD, List.drop] using ih h

/-- Follow `.aliasOf` links in `st` (strictly increasing indices, bounded by `fuel`). -/
@[expose] def Fact.resolveAliasAux (st : List Fact) : Nat → VarId → VarId
  | 0, v => v
  | fuel + 1, v =>
      match st[v]? with
      | some (.aliasOf relVar) => Fact.resolveAliasAux st fuel (relVar + (v + 1))
      | _ => v

/-- Resolve any `.aliasOf` chain for `v` in `st`. -/
@[expose] def Fact.resolveAlias (st : List Fact) (v : VarId) : VarId :=
  Fact.resolveAliasAux st st.length v

/-- Resolving aliases against an empty fact table is the identity. -/
theorem Fact.resolveAlias_nil (v : VarId) : Fact.resolveAlias [] v = v := rfl

/-- Zero-fuel alias resolution is the identity. -/
theorem Fact.resolveAliasAux_zero (st : List Fact) (v : VarId) :
    Fact.resolveAliasAux st 0 v = v := rfl

theorem FactValid.resolveAliasAux_eq {symAddr ab tls} {st : List Fact} {env : List Val}
    (hv : FactValid symAddr ab tls st env) (fuel : Nat) (v : VarId) :
    envGet env (Fact.resolveAliasAux st fuel v) = envGet env v := by
  induction fuel generalizing v with
  | zero => rfl
  | succ fuel ih =>
      simp only [Fact.resolveAliasAux]
      cases hst : st[v]? with
      | none => rfl
      | some f =>
          cases f with
          | aliasOf relVar =>
              have hHold := hv.lookup hst
              simp only [FactHolds, envGet_drop] at hHold
              rw [ih (relVar + (v + 1)), ← hHold]
          | _ => rfl

theorem FactValid.resolveAlias_eq {symAddr ab tls} {st : List Fact} {env : List Val}
    (hv : FactValid symAddr ab tls st env) (v : VarId) :
    envGet env (Fact.resolveAlias st v) = envGet env v :=
  hv.resolveAliasAux_eq st.length v

/-- Look up the defining `(CorePureOp, absolute args)` of `v` in `st` (after resolving aliases). -/
@[expose] def Fact.resolvePureOp? (st : List Fact) (v : VarId) : Option (CorePureOp × List VarId) :=
  let v' := Fact.resolveAlias st v
  match st[v']? with
  | some (.pureOp pop relArgs) => some (pop, relArgs.map (· + (v' + 1)))
  | _ => none

theorem FactValid.resolvePureOp_eq {symAddr ab tls} {st : List Fact} {env : List Val}
    (hv : FactValid symAddr ab tls st env) {v : VarId} {pop : CorePureOp} {args : List VarId}
    (h : Fact.resolvePureOp? st v = some (pop, args)) :
    envGet env v = evalCorePureOp symAddr ab tls pop (envGetList env args) := by
  unfold Fact.resolvePureOp? at h
  dsimp only at h
  cases hst : st[Fact.resolveAlias st v]? with
  | none => simp [hst] at h
  | some f =>
      rw [hst] at h
      cases f with
      | pureOp pop' relArgs =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have hHold := hv.lookup hst
          simp only [FactHolds] at hHold
          rw [← hv.resolveAlias_eq v, hHold]
          congr 1
          exact (envGetList_map (fun r => (envGet_drop env (Fact.resolveAlias st v + 1) r).symm)).symm
      | _ => simp at h

/-- Static runtime type guaranteed for `v` in `st` (after resolving aliases). -/
@[expose] def Fact.knownTy? (st : List Fact) (v : VarId) : Option Ty :=
  let v' := Fact.resolveAlias st v
  match st[v']? with
  | some (.hasTy ty) => some ty
  | some (.pureOp pop _) => some pop.sig.2
  | _ => none

theorem FactValid.knownTy_eq {symAddr ab tls} {st : List Fact} {env : List Val}
    (hv : FactValid symAddr ab tls st env) {v : VarId} {ty : Ty}
    (h : Fact.knownTy? st v = some ty) :
    (envGet env v).ty = ty := by
  unfold Fact.knownTy? at h
  dsimp only at h
  cases hst : st[Fact.resolveAlias st v]? with
  | none => simp [hst] at h
  | some f =>
      rw [hst] at h
      have hHold := hv.lookup hst
      rw [← hv.resolveAlias_eq v]
      cases f with
      | hasTy ty' =>
          simp only [Option.some.injEq] at h
          subst h; exact hHold
      | pureOp pop relArgs =>
          simp only [Option.some.injEq] at h
          subst h
          simp only [FactHolds] at hHold
          rw [hHold]
          exact evalCorePureOp_ty symAddr ab tls pop _
      | _ => simp at h

/-- Module-reducible check whether `v` has guaranteed runtime type `ty` in `st`. -/
@[expose] def Fact.isKnownTy (st : List Fact) (v : VarId) (ty : Ty) : Bool :=
  match Fact.knownTy? st v with
  | some ty' => ty' == ty
  | none => false

theorem w_beq_eq_true_iff (a b : W) : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> simp [BEq.beq]

theorem memW_beq_eq_true_iff (a b : MemW) : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> simp [BEq.beq]

theorem ty_beq_eq_true_iff (a b : Ty) : (a == b) = true ↔ a = b := by
  cases a with
  | int wa =>
      cases b with
      | int wb => cases wa <;> cases wb <;> simp [BEq.beq]
      | _ => simp [BEq.beq]
  | v128 => cases b <;> simp [BEq.beq]
  | bool => cases b <;> simp [BEq.beq]

theorem FactValid.isKnownTy_eq {symAddr ab tls} {st : List Fact} {env : List Val}
    (hv : FactValid symAddr ab tls st env) {v : VarId} {ty : Ty}
    (h : Fact.isKnownTy st v ty = true) :
    (envGet env v).ty = ty := by
  unfold Fact.isKnownTy at h
  cases hk : Fact.knownTy? st v with
  | none => simp [hk] at h
  | some ty' =>
      simp only [hk] at h
      have hEq : ty' = ty := (ty_beq_eq_true_iff ty' ty).mp h
      subst hEq
      exact hv.knownTy_eq hk

/-- Module-reducible width-checked cast between `BitVec w1.bits` and `BitVec w2.bits`. -/
@[expose] def castBv? : (w1 w2 : W) → BitVec w1.bits → Option (BitVec w2.bits)
  | .w8, .w8, v => some v
  | .w16, .w16, v => some v
  | .w32, .w32, v => some v
  | .w64, .w64, v => some v
  | _, _, _ => none

theorem castBv?_eq_some {w1 w2 : W} {v1 : BitVec w1.bits} {v2 : BitVec w2.bits}
    (h : castBv? w1 w2 v1 = some v2) :
    ∃ hw : w1 = w2, hw ▸ v1 = v2 := by
  cases w1 <;> cases w2 <;> simp [castBv?] at h
  all_goals exact ⟨rfl, h⟩

/-! ## 3b. Module-Reducible Structural Equality on `V4Fn` (for `decide +kernel`) -/

@[expose] def beqBinOp : BinOp → BinOp → Bool
  | .add, .add | .sub, .sub | .mul, .mul | .mulhU, .mulhU | .mulhS, .mulhS
  | .udiv, .udiv | .sdiv, .sdiv | .urem, .urem | .srem, .srem
  | .and, .and | .or, .or | .xor, .xor | .shl, .shl | .lshr, .lshr | .ashr, .ashr
  | .rol, .rol | .ror, .ror => true
  | _, _ => false

@[expose] def beqUnOp : UnOp → UnOp → Bool
  | .neg, .neg | .not, .not | .clz, .clz | .ctz, .ctz
  | .popcnt, .popcnt | .bswap, .bswap | .rbit, .rbit => true
  | _, _ => false

@[expose] def beqCmpPred : CmpPred → CmpPred → Bool
  | .eq, .eq | .ne, .ne | .ult, .ult | .ule, .ule | .ugt, .ugt | .uge, .uge
  | .slt, .slt | .sle, .sle | .sgt, .sgt | .sge, .sge => true
  | _, _ => false

@[expose] def beqOvfPred : OvfPred → OvfPred → Bool
  | .addU, .addU | .addS, .addS | .subU, .subU | .subS, .subS
  | .mulU, .mulU | .mulS, .mulS | .negS, .negS => true
  | _, _ => false

@[expose] def beqAtomOrd : AtomOrd → AtomOrd → Bool
  | .relaxed, .relaxed | .acquire, .acquire | .release, .release
  | .acqRel, .acqRel | .seqCst, .seqCst => true
  | _, _ => false

@[expose] def beqRmwOp : RmwOp → RmwOp → Bool
  | .xchg, .xchg | .add, .add | .sub, .sub | .and, .and | .or, .or | .xor, .xor
  | .umax, .umax | .umin, .umin | .smax, .smax | .smin, .smin => true
  | _, _ => false

@[expose] def beqCorePureOp (a b : CorePureOp) : Bool :=
  match a with
  | .const w1 v1 => match b with | .const w2 v2 => (match castBv? w1 w2 v1 with | some v1' => v1' == v2 | none => false) | _ => false
  | .const128 v1 => match b with | .const128 v2 => v1 == v2 | _ => false
  | .constBool b1 => match b with | .constBool b2 => b1 == b2 | _ => false
  | .symAddr s1 a1 => match b with | .symAddr s2 a2 => s1 == s2 && a1 == a2 | _ => false
  | .allocaAddr s1 o1 => match b with | .allocaAddr s2 o2 => s1 == s2 && o1 == o2 | _ => false
  | .tlsBase => match b with | .tlsBase => true | _ => false
  | .bin b1 w1 => match b with | .bin b2 w2 => beqBinOp b1 b2 && w1 == w2 | _ => false
  | .un u1 w1 => match b with | .un u2 w2 => beqUnOp u1 u2 && w1 == w2 | _ => false
  | .adc w1 => match b with | .adc w2 => w1 == w2 | _ => false
  | .adcCarry w1 => match b with | .adcCarry w2 => w1 == w2 | _ => false
  | .adcOvf w1 => match b with | .adcOvf w2 => w1 == w2 | _ => false
  | .sbb w1 => match b with | .sbb w2 => w1 == w2 | _ => false
  | .sbbBorrow w1 => match b with | .sbbBorrow w2 => w1 == w2 | _ => false
  | .sbbOvf w1 => match b with | .sbbOvf w2 => w1 == w2 | _ => false
  | .cmp p1 w1 => match b with | .cmp p2 w2 => beqCmpPred p1 p2 && w1 == w2 | _ => false
  | .ovf p1 w1 => match b with | .ovf p2 w2 => beqOvfPred p1 p2 && w1 == w2 | _ => false
  | .zext s1 d1 => match b with | .zext s2 d2 => s1 == s2 && d1 == d2 | _ => false
  | .sext s1 d1 => match b with | .sext s2 d2 => s1 == s2 && d1 == d2 | _ => false
  | .trunc s1 d1 => match b with | .trunc s2 d2 => s1 == s2 && d1 == d2 | _ => false
  | .insertBits w1 l1 n1 => match b with | .insertBits w2 l2 n2 => w1 == w2 && l1 == l2 && n1 == n2 | _ => false
  | .insertLane128 l1 n1 => match b with | .insertLane128 l2 n2 => l1 == l2 && n1 == n2 | _ => false
  | .parity8 => match b with | .parity8 => true | _ => false
  | .select t1 => match b with | .select t2 => t1 == t2 | _ => false
  | .boolNot => match b with | .boolNot => true | _ => false
  | .boolAnd => match b with | .boolAnd => true | _ => false
  | .boolOr => match b with | .boolOr => true | _ => false
  | .boolXor => match b with | .boolXor => true | _ => false

@[expose] def beqList {α : Type} (eq : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | x :: xs, y :: ys => eq x y && beqList eq xs ys
  | _, _ => false

@[expose] def beqOp (a b : Op) : Bool :=
  match a with
  | .pure p1 a1 => match b with | .pure p2 a2 => beqCorePureOp p1 p2 && a1 == a2 | _ => false
  | .undef t1 => match b with | .undef t2 => t1 == t2 | _ => false
  | .assert c1 => match b with | .assert c2 => c1 == c2 | _ => false
  | .load w1 a1 => match b with | .load w2 a2 => w1 == w2 && a1 == a2 | _ => false
  | .store w1 a1 v1 => match b with | .store w2 a2 v2 => w1 == w2 && a1 == a2 && v1 == v2 | _ => false
  | .loadAtm w1 o1 a1 => match b with | .loadAtm w2 o2 a2 => w1 == w2 && beqAtomOrd o1 o2 && a1 == a2 | _ => false
  | .storeAtm w1 o1 a1 v1 => match b with | .storeAtm w2 o2 a2 v2 => w1 == w2 && beqAtomOrd o1 o2 && a1 == a2 && v1 == v2 | _ => false
  | .rmwAtm r1 w1 o1 a1 v1 => match b with
      | .rmwAtm r2 w2 o2 a2 v2 => beqRmwOp r1 r2 && w1 == w2 && beqAtomOrd o1 o2 && a1 == a2 && v1 == v2
      | _ => false
  | .casAtm w1 s1 f1 a1 e1 d1 => match b with
      | .casAtm w2 s2 f2 a2 e2 d2 => w1 == w2 && beqAtomOrd s1 s2 && beqAtomOrd f1 f2 && a1 == a2 && e1 == e2 && d1 == d2
      | _ => false
  | .storeExcl w1 o1 a1 v1 => match b with
      | .storeExcl w2 o2 a2 v2 => w1 == w2 && beqAtomOrd o1 o2 && a1 == a2 && v1 == v2
      | _ => false
  | .call s1 c1 a1 => match b with | .call s2 c2 a2 => s1 == s2 && c1 == c2 && a1 == a2 | _ => false
  | .callInd t1 c1 a1 => match b with | .callInd t2 c2 a2 => t1 == t2 && c1 == c2 && a1 == a2 | _ => false
  | .syscall n1 a1 => match b with | .syscall n2 a2 => n1 == n2 && a1 == a2 | _ => false
  | .isaRaw i1 a1 => match b with | .isaRaw i2 a2 => i1 == i2 && a1 == a2 | _ => false

@[expose] def beqTerm : Term → Term → Bool
  | .br t1 a1, .br t2 a2 => t1 == t2 && a1 == a2
  | .condBr c1 tb1 ta1 eb1 ea1, .condBr c2 tb2 ta2 eb2 ea2 =>
      c1 == c2 && tb1 == tb2 && ta1 == ta2 && eb1 == eb2 && ea1 == ea2
  | .switch s1 arms1 def1, .switch s2 arms2 def2 =>
      s1 == s2 &&
        beqList (fun x y => x.1 == y.1 && x.2 == y.2) arms1 arms2 &&
        (match def1, def2 with
         | none, none => true
         | some x, some y => x.1 == y.1 && x.2 == y.2
         | _, _ => false)
  | .ret v1, .ret v2 => v1 == v2
  | .tailCall s1 c1 a1, .tailCall s2 c2 a2 => s1 == s2 && c1 == c2 && a1 == a2
  | .tailCallInd t1 c1 a1, .tailCallInd t2 c2 a2 => t1 == t2 && c1 == c2 && a1 == a2
  | .unreachable, .unreachable => true
  | _, _ => false

@[expose] def beqAllocaSlot (a b : AllocaSlot) : Bool :=
  a.size == b.size && a.align == b.align

@[expose] def beqV4Block (a b : V4Block) : Bool :=
  beqList (· == ·) a.params b.params &&
    beqList beqOp a.ops b.ops &&
    beqTerm a.term b.term

/-- Module-reducible structural equality on `V4Fn` (reduces in the kernel across modules). -/
@[expose] def beqV4Fn (a b : V4Fn) : Bool :=
  a.cc == b.cc && a.entry == b.entry &&
    beqList beqAllocaSlot a.allocas b.allocas &&
    beqList beqV4Block a.blocks b.blocks

private theorem beqList_eq_true_iff {α : Type} {eq : α → α → Bool}
    (heq : ∀ x y, eq x y = true ↔ x = y) (xs ys : List α) :
    beqList eq xs ys = true ↔ xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [beqList]
  | cons x xs ih =>
      cases ys with
      | nil => simp [beqList]
      | cons y ys => simp [beqList, heq, ih]

private theorem beqBinOp_eq_true_iff (a b : BinOp) : beqBinOp a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [beqBinOp]

private theorem beqUnOp_eq_true_iff (a b : UnOp) : beqUnOp a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [beqUnOp]

private theorem beqCmpPred_eq_true_iff (a b : CmpPred) : beqCmpPred a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [beqCmpPred]

private theorem beqOvfPred_eq_true_iff (a b : OvfPred) : beqOvfPred a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [beqOvfPred]

private theorem beqAtomOrd_eq_true_iff (a b : AtomOrd) : beqAtomOrd a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [beqAtomOrd]

private theorem beqRmwOp_eq_true_iff (a b : RmwOp) : beqRmwOp a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [beqRmwOp]

private theorem beqCorePureOp_refl (a : CorePureOp) : beqCorePureOp a a = true := by
  cases a with
  | const w v => cases w <;> simp [beqCorePureOp, castBv?]
  | _ =>
      simp [beqCorePureOp, beqBinOp_eq_true_iff, beqUnOp_eq_true_iff,
        beqCmpPred_eq_true_iff, beqOvfPred_eq_true_iff,
        w_beq_eq_true_iff, ty_beq_eq_true_iff]

private theorem eq_of_beqCorePureOp {a b : CorePureOp} (h : beqCorePureOp a b = true) : a = b := by
  cases a with
  | const w1 v1 =>
      cases b with
      | const w2 v2 =>
          cases w1 <;> cases w2 <;> simp [beqCorePureOp, castBv?] at h
          all_goals subst h; rfl
      | _ => simp [beqCorePureOp] at h
  | _ =>
      cases b <;> simp [beqCorePureOp, beqBinOp_eq_true_iff, beqUnOp_eq_true_iff,
        beqCmpPred_eq_true_iff, beqOvfPred_eq_true_iff,
        w_beq_eq_true_iff, ty_beq_eq_true_iff, and_assoc] at h
      all_goals try (rcases h with ⟨h1, h2, h3⟩; subst h1 h2 h3; rfl)
      all_goals try (rcases h with ⟨h1, h2⟩; subst h1 h2; rfl)
      all_goals try (subst h; rfl)
      all_goals try rfl

private theorem beqCorePureOp_eq_true_iff (a b : CorePureOp) :
    beqCorePureOp a b = true ↔ a = b :=
  ⟨eq_of_beqCorePureOp, fun h => h ▸ beqCorePureOp_refl a⟩

private theorem beqOp_refl (a : Op) : beqOp a a = true := by
  cases a <;>
    simp [beqOp, beqCorePureOp_eq_true_iff, beqAtomOrd_eq_true_iff, beqRmwOp_eq_true_iff,
      memW_beq_eq_true_iff, ty_beq_eq_true_iff]

private theorem eq_of_beqOp {a b : Op} (h : beqOp a b = true) : a = b := by
  cases a <;> cases b <;>
    simp [beqOp, beqCorePureOp_eq_true_iff, beqAtomOrd_eq_true_iff, beqRmwOp_eq_true_iff,
      memW_beq_eq_true_iff, ty_beq_eq_true_iff, and_assoc] at h
  all_goals try (rcases h with ⟨h1, h2, h3, h4, h5, h6⟩; subst h1 h2 h3 h4 h5 h6; rfl)
  all_goals try (rcases h with ⟨h1, h2, h3, h4, h5⟩; subst h1 h2 h3 h4 h5; rfl)
  all_goals try (rcases h with ⟨h1, h2, h3, h4⟩; subst h1 h2 h3 h4; rfl)
  all_goals try (rcases h with ⟨h1, h2, h3⟩; subst h1 h2 h3; rfl)
  all_goals try (rcases h with ⟨h1, h2⟩; subst h1 h2; rfl)
  all_goals try (subst h; rfl)

private theorem beqOp_eq_true_iff (a b : Op) : beqOp a b = true ↔ a = b :=
  ⟨eq_of_beqOp, fun h => h ▸ beqOp_refl a⟩

private theorem beqTerm_eq_true_iff (a b : Term) : beqTerm a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [beqTerm, and_assoc]
  case switch.switch s1 arms1 def1 s2 arms2 def2 =>
    have hArm : beqList (fun x y : BlockId × List VarId => x.1 == y.1 && x.2 == y.2) arms1 arms2 = true ↔
        arms1 = arms2 :=
      beqList_eq_true_iff (fun x y => by cases x; cases y; simp) arms1 arms2
    rw [hArm]
    cases def1 <;> cases def2 <;> simp
    case some.some x y => cases x; cases y; simp

theorem beqV4Fn_eq_true_iff (a b : V4Fn) : beqV4Fn a b = true ↔ a = b := by
  cases a with
  | mk cc1 entry1 allocas1 blocks1 =>
    cases b with
    | mk cc2 entry2 allocas2 blocks2 =>
      simp only [beqV4Fn, Bool.and_eq_true, beq_iff_eq, V4Fn.mk.injEq, and_assoc]
      have hAlloca : beqList beqAllocaSlot allocas1 allocas2 = true ↔ allocas1 = allocas2 :=
        beqList_eq_true_iff (fun x y => by cases x; cases y; simp [beqAllocaSlot]) allocas1 allocas2
      have hBlk : beqList beqV4Block blocks1 blocks2 = true ↔ blocks1 = blocks2 :=
        beqList_eq_true_iff (fun x y => by
          cases x; cases y
          simp only [beqV4Block, Bool.and_eq_true, V4Block.mk.injEq, and_assoc]
          rw [beqList_eq_true_iff ty_beq_eq_true_iff, beqList_eq_true_iff beqOp_eq_true_iff,
              beqTerm_eq_true_iff]) blocks1 blocks2
      rw [hAlloca, hBlk]

/-- Advance `st` across one `Op` with default sound facts. -/
@[expose] def Fact.stepOp (st : List Fact) : Op → List Fact
  | .pure pop args => .pureOp pop args :: st
  | .undef ty => .hasTy ty :: st
  | .assert _ => st
  | .load w _ => .hasTy w.toTy :: st
  | .store _ _ _ => st
  | .loadAtm w _ _ => .hasTy w.toTy :: st
  | .storeAtm _ _ _ _ => st
  | .rmwAtm _ w _ _ _ => .hasTy w.toTy :: st
  | .casAtm w _ _ _ _ _ => .hasTy w.toTy :: st
  | .storeExcl _ _ _ _ => .hasTy .bool :: st
  | .call _ _ _ => []
  | .callInd _ _ _ => []
  | .syscall _ _ => .unknown :: st
  | .isaRaw _ _ => []

/-- Generic `wpOp` monotonicity preserving `FactValid` across every `Op` constructor. -/
theorem wpOp_stepFact_preserve {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (op : Op) (st : List Fact) (env : List Val) (k1 k2 : List Val → Prop_)
    (hValid : FactValid (A.symAddr envCtx) ab (A.tlsBase cfg) st env)
    (hk : ∀ env', FactValid (A.symAddr envCtx) ab (A.tlsBase cfg) (Fact.stepOp st op) env' →
      A.logic.Entails (k1 env') (k2 env')) :
    A.logic.Entails (wpOp A lm envCtx cfg ab onExit op env k1)
      (wpOp A lm envCtx cfg ab onExit op env k2) := by
  let L := A.logic
  letI : IpmLogic Prop_ := L
  cases op with
  | pure pop args =>
      have hv' : FactValid (A.symAddr envCtx) ab (A.tlsBase cfg)
          (.pureOp pop args :: st)
          (evalCorePureOp (A.symAddr envCtx) ab (A.tlsBase cfg) pop (envGetList env args) :: env) :=
        FactValid.cons rfl hValid
      simp only [wpOp]
      cases pop with
      | bin bop w =>
          simp only
          split
          · exact IpmLogic.sepConj_mono_right _ (hk _ hv')
          · exact hk _ hv'
      | _ => exact hk _ hv'
  | undef ty =>
      simp only [wpOp]
      refine L.sepForallT_intro fun v => L.entails_trans (L.sepForallT_elim _ v) ?_
      refine L.sepImp_intro ?_
      rw [L.sepConj_comm]
      refine L.pure_sepConj_elim_left fun hty => ?_
      have hmp : L.Entails (L.sepImp (L.pure (v.ty = ty)) (k1 (v :: env))) (k1 (v :: env)) := by
        refine L.entails_trans (L.pure_sepConj_intro_left hty (L.entails_refl _)) ?_
        rw [L.sepConj_comm]
        exact IpmLogic.sepImp_mp _ _
      exact L.entails_trans hmp (hk (v :: env) (FactValid.cons hty hValid))
  | assert cond =>
      simp only [wpOp]
      exact IpmLogic.sepConj_mono_right _ (hk env hValid)
  | load w addr =>
      simp only [wpOp]
      refine IpmLogic.sepConj_mono_right _ (L.sepOr_elim ?_ ?_)
      · refine L.entails_trans ?_ (L.sepOr_intro_left _ _)
        refine L.sepExistsT_elim fun dq => L.entails_trans ?_ (L.sepExistsT_intro _ dq)
        refine L.sepExistsT_elim fun bs => L.entails_trans ?_ (L.sepExistsT_intro _ bs)
        refine IpmLogic.sepConj_mono_right _ (IpmLogic.sepConj_mono_right _ ?_)
        refine L.sepImp_intro (L.entails_trans (IpmLogic.sepImp_mp _ _) ?_)
        exact hk _ (FactValid.cons (Val.decodeLE_ty w bs) hValid)
      · refine L.entails_trans ?_ (L.sepOr_intro_right _ _)
        refine IpmLogic.sepConj_mono_right _ ?_
        refine L.sepForallT_intro fun bs => L.entails_trans (L.sepForallT_elim _ bs) ?_
        refine IpmLogic.sepImp_mono (L.entails_refl _) ?_
        refine L.sepImp_intro (L.entails_trans (IpmLogic.sepImp_mp _ _) ?_)
        exact hk _ (FactValid.cons (Val.decodeLE_ty w bs) hValid)
  | store w addr val =>
      simp only [wpOp]
      refine IpmLogic.sepConj_mono_right _ (L.bupd_mono (IpmLogic.sepConj_mono_right _ ?_))
      exact L.sepImp_intro (L.entails_trans (IpmLogic.sepImp_mp _ _) (hk env hValid))
  | loadAtm w ord addr =>
      simp only [wpOp]
      refine IpmLogic.sepConj_mono_right _ ?_
      refine L.sepExistsT_elim fun dq => L.entails_trans ?_ (L.sepExistsT_intro _ dq)
      refine L.sepExistsT_elim fun bs => L.entails_trans ?_ (L.sepExistsT_intro _ bs)
      refine IpmLogic.sepConj_mono_right _ (IpmLogic.sepConj_mono_right _ ?_)
      refine L.sepImp_intro (L.entails_trans (IpmLogic.sepImp_mp _ _) ?_)
      exact hk _ (FactValid.cons (Val.decodeLE_ty w bs) hValid)
  | storeAtm w ord addr val =>
      simp only [wpOp]
      refine IpmLogic.sepConj_mono_right _ (L.bupd_mono (IpmLogic.sepConj_mono_right _ ?_))
      exact L.sepImp_intro (L.entails_trans (IpmLogic.sepImp_mp _ _) (hk env hValid))
  | rmwAtm rop w ord addr val =>
      simp only [wpOp]
      refine IpmLogic.sepConj_mono_right _ (IpmLogic.sepConj_mono_right _ ?_)
      refine L.sepExistsT_elim fun bs => L.entails_trans ?_ (L.sepExistsT_intro _ bs)
      refine IpmLogic.sepConj_mono_right _ (IpmLogic.sepConj_mono_right _ ?_)
      refine L.sepImp_intro (L.entails_trans (IpmLogic.sepImp_mp _ _) ?_)
      exact hk _ (FactValid.cons (Val.decodeLE_ty w bs) hValid)
  | casAtm w os of addr exp des =>
      simp only [wpOp]
      refine IpmLogic.sepConj_mono_right _ ?_
      refine L.sepExistsT_elim fun bs => L.entails_trans ?_ (L.sepExistsT_intro _ bs)
      refine IpmLogic.sepConj_mono_right _
        (IpmLogic.sepConj_mono_right _ (IpmLogic.sepConj_mono_right _ ?_))
      refine L.sepImp_intro (L.entails_trans (IpmLogic.sepImp_mp _ _) ?_)
      exact hk _ (FactValid.cons (Val.decodeLE_ty w bs) hValid)
  | storeExcl w ord addr val =>
      simp only [wpOp]
      refine L.sepExistsT_elim fun fuel => L.entails_trans ?_ (L.sepExistsT_intro _ fuel)
      refine IpmLogic.sepConj_mono_right _ (IpmLogic.sepConj_mono_right _ ?_)
      refine L.sepOr_elim ?_ ?_
      · refine L.entails_trans ?_ (L.sepOr_intro_left _ _)
        refine IpmLogic.sepConj_mono_right _ ?_
        refine L.sepForallT_intro fun succeeded => L.entails_trans (L.sepForallT_elim _ succeeded) ?_
        cases succeeded
        · exact IpmLogic.sepImp_mono (L.entails_refl _)
            (IpmLogic.sepImp_mono (L.entails_refl _)
              (L.sepImp_intro (L.entails_trans (IpmLogic.sepImp_mp _ _)
                (hk _ (FactValid.cons rfl hValid)))))
        · exact L.sepImp_intro (L.entails_trans (IpmLogic.sepImp_mp _ _)
            (hk _ (FactValid.cons rfl hValid)))
      · refine L.entails_trans ?_ (L.sepOr_intro_right _ _)
        refine L.sepExistsT_elim fun oldBs => L.entails_trans ?_ (L.sepExistsT_intro _ oldBs)
        refine IpmLogic.sepConj_mono_right _ (IpmLogic.sepConj_mono_right _ ?_)
        refine L.sepForallT_intro fun succeeded => L.entails_trans (L.sepForallT_elim _ succeeded) ?_
        cases succeeded
        · exact IpmLogic.sepImp_mono (L.entails_refl _)
            (IpmLogic.sepImp_mono (L.entails_refl _)
              (L.sepImp_intro (L.entails_trans (IpmLogic.sepImp_mp _ _)
                (hk _ (FactValid.cons rfl hValid)))))
        · exact L.sepImp_intro (L.entails_trans (IpmLogic.sepImp_mp _ _)
            (hk _ (FactValid.cons rfl hValid)))
  | call sym cc args =>
      simp only [wpOp]
      refine L.sepExistsT_elim fun spec => L.entails_trans ?_ (L.sepExistsT_intro _ spec)
      refine IpmLogic.sepConj_mono_right _ (IpmLogic.sepConj_mono_right _ ?_)
      refine L.sepForallT_intro fun retVals => L.entails_trans (L.sepForallT_elim _ retVals) ?_
      exact L.sepImp_intro (L.entails_trans (IpmLogic.sepImp_mp _ _)
        (hk _ (FactValid.nil _)))
  | callInd tgt cc args =>
      simp only [wpOp]
      refine IpmLogic.sepConj_mono_right _ ?_
      refine L.sepExistsT_elim fun spec => L.entails_trans ?_ (L.sepExistsT_intro _ spec)
      refine IpmLogic.sepConj_mono_right _ (IpmLogic.sepConj_mono_right _ ?_)
      refine L.sepForallT_intro fun retVals => L.entails_trans (L.sepForallT_elim _ retVals) ?_
      exact L.sepImp_intro (L.entails_trans (IpmLogic.sepImp_mp _ _)
        (hk _ (FactValid.nil _)))
  | syscall nr args =>
      simp only [wpOp]
      refine IpmLogic.sepConj_mono_right _ ?_
      exact A.wpSyscall_mono lm cfg onExit onExit _ _ _ _ (fun _ _ h => h) fun r =>
        hk (r :: env) (FactValid.cons trivial hValid)
  | isaRaw id args =>
      simp only [wpOp]
      cases A.rawTable id with
      | none => exact L.entails_refl _
      | some entry =>
          rcases entry with ⟨_eff, timing, retTys⟩
          refine IpmLogic.sepConj_mono_right _ ?_
          refine L.sepForallT_intro fun outs => L.entails_trans (L.sepForallT_elim _ outs) ?_
          exact L.sepImp_intro (L.entails_trans (IpmLogic.sepImp_mp _ _)
            (hk _ (FactValid.nil _)))

/-- Congruence of `wpOp` when `opMapVars f op` reads identical values from `env`. -/
theorem wpOp_mapVars_eq {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (f : VarId → VarId) (op : Op) (env : List Val) (k : List Val → Prop_)
    (hf : ∀ v, envGet env (f v) = envGet env v) :
    wpOp A lm envCtx cfg ab onExit (opMapVars f op) env k =
      wpOp A lm envCtx cfg ab onExit op env k := by
  have hL : ∀ vs : List VarId, envGetList env (vs.map f) = envGetList env vs :=
    fun vs => envGetList_map hf
  cases op <;> simp only [opMapVars, wpOp, hf, hL]

/-- Congruence of `wpTerm` when `termMapVars f t` reads identical values from `env`. -/
theorem wpTerm_mapVars_eq {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (blkId : BlockId)
    (jump : BlockId → List Val → Prop_) (post tailPost : List Val → Prop_)
    (f : VarId → VarId) (t : Term) (env : List Val)
    (hf : ∀ v, envGet env (f v) = envGet env v) :
    wpTerm A lm envCtx blkId jump post tailPost (termMapVars f t) env =
      wpTerm A lm envCtx blkId jump post tailPost t env := by
  have hL : ∀ vs : List VarId, envGetList env (vs.map f) = envGetList env vs :=
    fun vs => envGetList_map hf
  cases t with
  | switch scrut arms defTgt =>
      simp only [termMapVars, wpTerm, hf, List.getElem?_map]
      cases hArm : arms[(envGet env scrut).asNat]? with
      | some p => simp only [Option.map_some, hL]
      | none =>
          cases defTgt with
          | none => rfl
          | some p => simp only [Option.map_none, Option.map_some, hL]
  | _ => simp only [termMapVars, wpTerm, hf, hL]

/-- Generic in-place block rewriter driven by `(stepOp, stepTerm)` over `List Fact`. -/
@[expose] def rewriteOpsWithFacts
    (step : List Fact → Op → Op × List Fact)
    (st : List Fact) : List Op → List Op × List Fact
  | [] => ([], st)
  | op :: rest =>
      let (op', st') := step st op
      let (rest', stEnd) := rewriteOpsWithFacts step st' rest
      (op' :: rest', stEnd)

/-- Generic in-place block rewriter transforming both `ops` and `term`. -/
@[expose] def rewriteBlockWithFacts
    (step : List Fact → Op → Op × List Fact)
    (stepTerm : List Fact → Term → Term)
    (blk : V4Block) : V4Block :=
  let (ops', stEnd) := rewriteOpsWithFacts step [] blk.ops
  { blk with ops := ops', term := stepTerm stEnd blk.term }

/-- Generic in-place function rewriter applying `rewriteBlockWithFacts` to every block. -/
@[expose] def rewriteFnWithFacts
    (step : List Fact → Op → Op × List Fact)
    (stepTerm : List Fact → Term → Term)
    (fn : V4Fn) : V4Fn :=
  { fn with blocks := fn.blocks.map (rewriteBlockWithFacts step stepTerm) }

/-- Master soundness combinator for any in-place `rewriteFnWithFacts` pass. -/
theorem rewriteFnWithFacts_refines {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (ctx : Prop_) (hPers : A.logic.Persistent ctx)
    (step : List Fact → Op → Op × List Fact)
    (stepTerm : List Fact → Term → Term)
    (hStep : ∀ envCtx cfg ab onExit st op env k1 k2,
      FactValid (A.symAddr envCtx) ab (A.tlsBase cfg) st env →
      (∀ env', FactValid (A.symAddr envCtx) ab (A.tlsBase cfg) (step st op).2 env' →
        A.logic.Entails (k1 env') (k2 env')) →
      A.logic.Entails
        (wpOp A lm envCtx cfg ab onExit (step st op).1 env k1)
        (wpOp A lm envCtx cfg ab onExit op env k2))
    (hTerm : ∀ envCtx cfg ab blkId jump post tailPost st t env,
      FactValid (A.symAddr envCtx) ab (A.tlsBase cfg) st env →
      A.logic.Entails
        (wpTerm A lm envCtx blkId jump post tailPost (stepTerm st t) env)
        (wpTerm A lm envCtx blkId jump post tailPost t env))
    (fn : V4Fn) :
    FnRefines A lm ctx hPers (rewriteFnWithFacts step stepTerm fn) fn := by
  refine FnRefines.of_block_equiv A lm ctx hPers rfl ?_ ?_
  · intro blkId hNone
    simp only [rewriteFnWithFacts, List.getElem?_map, Option.map_eq_none_iff] at hNone
    exact hNone
  · intro blkId bHi hHi
    simp only [rewriteFnWithFacts, List.getElem?_map, Option.map_eq_some_iff] at hHi
    rcases hHi with ⟨bLo, hLo, rfl⟩
    refine ⟨bLo, hLo, ?_⟩
    intro envCtx cfg ab onExit jump post tailPost args
    suffices hOps : ∀ (ops : List Op) (st : List Fact) (env : List Val),
        FactValid (A.symAddr envCtx) ab (A.tlsBase cfg) st env →
        A.logic.Entails
          (wpOps A lm envCtx cfg ab onExit (rewriteOpsWithFacts step st ops).1 env fun env' =>
            wpTerm A lm envCtx blkId jump post tailPost
              (stepTerm (rewriteOpsWithFacts step st ops).2 bLo.term) env')
          (wpOps A lm envCtx cfg ab onExit ops env fun env' =>
            wpTerm A lm envCtx blkId jump post tailPost bLo.term env') by
      simpa [rewriteBlockWithFacts] using hOps bLo.ops [] args.reverse (FactValid.nil _)
    intro ops
    induction ops with
    | nil =>
        intro st env hValid
        exact hTerm envCtx cfg ab blkId jump post tailPost st bLo.term env hValid
    | cons op rest ih =>
        intro st env hValid
        simp only [rewriteOpsWithFacts, wpOps]
        exact hStep envCtx cfg ab onExit st op env _ _ hValid fun env' hValid' =>
          ih (step st op).2 env' hValid'

/-- Master total-correctness soundness combinator (`FnRefinesTerm`) for any in-place
    `rewriteFnWithFacts` pass. -/
theorem rewriteFnWithFacts_refines_term {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (ctx : Prop_) (hPers : A.logic.Persistent ctx)
    (step : List Fact → Op → Op × List Fact)
    (stepTerm : List Fact → Term → Term)
    (hStep : ∀ envCtx cfg ab onExit st op env k1 k2,
      FactValid (A.symAddr envCtx) ab (A.tlsBase cfg) st env →
      (∀ env', FactValid (A.symAddr envCtx) ab (A.tlsBase cfg) (step st op).2 env' →
        A.logic.Entails (k1 env') (k2 env')) →
      A.logic.Entails
        (wpOp A lm envCtx cfg ab onExit (step st op).1 env k1)
        (wpOp A lm envCtx cfg ab onExit op env k2))
    (hTerm : ∀ envCtx cfg ab blkId jump post tailPost st t env,
      FactValid (A.symAddr envCtx) ab (A.tlsBase cfg) st env →
      A.logic.Entails
        (wpTerm A lm envCtx blkId jump post tailPost (stepTerm st t) env)
        (wpTerm A lm envCtx blkId jump post tailPost t env))
    (fn : V4Fn) :
    FnRefinesTerm A lm ctx hPers (rewriteFnWithFacts step stepTerm fn) fn := by
  refine FnRefinesTerm.of_block_equiv A lm ctx hPers rfl ?_ ?_
  · intro blkId hNone
    simp only [rewriteFnWithFacts, List.getElem?_map, Option.map_eq_none_iff] at hNone
    exact hNone
  · intro blkId bHi hHi
    simp only [rewriteFnWithFacts, List.getElem?_map, Option.map_eq_some_iff] at hHi
    rcases hHi with ⟨bLo, hLo, rfl⟩
    refine ⟨bLo, hLo, ?_⟩
    intro envCtx cfg ab onExit jump post tailPost args
    suffices hOps : ∀ (ops : List Op) (st : List Fact) (env : List Val),
        FactValid (A.symAddr envCtx) ab (A.tlsBase cfg) st env →
        A.logic.Entails
          (wpOps A lm envCtx cfg ab onExit (rewriteOpsWithFacts step st ops).1 env fun env' =>
            wpTerm A lm envCtx blkId jump post tailPost
              (stepTerm (rewriteOpsWithFacts step st ops).2 bLo.term) env')
          (wpOps A lm envCtx cfg ab onExit ops env fun env' =>
            wpTerm A lm envCtx blkId jump post tailPost bLo.term env') by
      simpa [rewriteBlockWithFacts] using hOps bLo.ops [] args.reverse (FactValid.nil _)
    intro ops
    induction ops with
    | nil =>
        intro st env hValid
        exact hTerm envCtx cfg ab blkId jump post tailPost st bLo.term env hValid
    | cons op rest ih =>
        intro st env hValid
        simp only [rewriteOpsWithFacts, wpOps]
        exact hStep envCtx cfg ab onExit st op env _ _ hValid fun env' hValid' =>
          ih (step st op).2 env' hValid'

/-- Master partial-correctness soundness combinator (`FnRefinesPartial`) for any in-place
    `rewriteFnWithFacts` pass. -/
theorem rewriteFnWithFacts_refines_partial {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (ctx : Prop_) (hPers : A.logic.Persistent ctx)
    (step : List Fact → Op → Op × List Fact)
    (stepTerm : List Fact → Term → Term)
    (hStep : ∀ envCtx cfg ab onExit st op env k1 k2,
      FactValid (A.symAddr envCtx) ab (A.tlsBase cfg) st env →
      (∀ env', FactValid (A.symAddr envCtx) ab (A.tlsBase cfg) (step st op).2 env' →
        A.logic.Entails (k1 env') (k2 env')) →
      A.logic.Entails
        (wpOp A lm envCtx cfg ab onExit (step st op).1 env k1)
        (wpOp A lm envCtx cfg ab onExit op env k2))
    (hTerm : ∀ envCtx cfg ab blkId jump post tailPost st t env,
      FactValid (A.symAddr envCtx) ab (A.tlsBase cfg) st env →
      A.logic.Entails
        (wpTerm A lm envCtx blkId jump post tailPost (stepTerm st t) env)
        (wpTerm A lm envCtx blkId jump post tailPost t env))
    (fn : V4Fn) :
    FnRefinesPartial A lm ctx hPers (rewriteFnWithFacts step stepTerm fn) fn := by
  refine FnRefinesPartial.of_block_equiv A lm ctx hPers rfl ?_ ?_
  · intro blkId hNone
    simp only [rewriteFnWithFacts, List.getElem?_map, Option.map_eq_none_iff] at hNone
    exact hNone
  · intro blkId bHi hHi
    simp only [rewriteFnWithFacts, List.getElem?_map, Option.map_eq_some_iff] at hHi
    rcases hHi with ⟨bLo, hLo, rfl⟩
    refine ⟨bLo, hLo, ?_⟩
    intro envCtx cfg ab onExit jump post tailPost args
    suffices hOps : ∀ (ops : List Op) (st : List Fact) (env : List Val),
        FactValid (A.symAddr envCtx) ab (A.tlsBase cfg) st env →
        A.logic.Entails
          (wpOps A lm envCtx cfg ab onExit (rewriteOpsWithFacts step st ops).1 env fun env' =>
            wpTerm A lm envCtx blkId jump post tailPost
              (stepTerm (rewriteOpsWithFacts step st ops).2 bLo.term) env')
          (wpOps A lm envCtx cfg ab onExit ops env fun env' =>
            wpTerm A lm envCtx blkId jump post tailPost bLo.term env') by
      simpa [rewriteBlockWithFacts] using hOps bLo.ops [] args.reverse (FactValid.nil _)
    intro ops
    induction ops with
    | nil =>
        intro st env hValid
        exact hTerm envCtx cfg ab blkId jump post tailPost st bLo.term env hValid
    | cons op rest ih =>
        intro st env hValid
        simp only [rewriteOpsWithFacts, wpOps]
        exact hStep envCtx cfg ab onExit st op env _ _ hValid fun env' hValid' =>
          ih (step st op).2 env' hValid'

/-! ## 4. Environment Filtering & Pure-Island Table Consistency (for DCE) -/

/-- Filter a runtime environment by a prefix boolean mask (`true` = kept, `false` = dropped;
    elements beyond `mask.length` are kept verbatim). -/
@[expose] def filterEnv : List Bool → List Val → List Val
  | [], env => env
  | true :: ms, v :: vs => v :: filterEnv ms vs
  | false :: ms, _ :: vs => filterEnv ms vs
  | _ :: _, [] => []

/-- Remap a De Bruijn `VarId` through `mask`, returning `none` if `v` hits a dropped slot. -/
@[expose] def remapVar : List Bool → VarId → Option VarId
  | [], v => some v
  | true :: _, 0 => some 0
  | true :: ms, k + 1 => (remapVar ms k).map (· + 1)
  | false :: _, 0 => none
  | false :: ms, k + 1 => remapVar ms k

theorem envGet_filterEnv_of_remapVar {mask : List Bool} {env : List Val} {v v' : VarId}
    (h : remapVar mask v = some v') :
    envGet (filterEnv mask env) v' = envGet env v := by
  induction mask generalizing env v v' with
  | nil =>
      simp only [remapVar, Option.some.injEq] at h
      subst h; rfl
  | cons b ms ih =>
      cases b with
      | true =>
          cases v with
          | zero =>
              simp only [remapVar, Option.some.injEq] at h
              subst h
              cases env <;> rfl
          | succ k =>
              simp only [remapVar, Option.map_eq_some_iff] at h
              rcases h with ⟨k', hk', rfl⟩
              cases env with
              | nil => rfl
              | cons x xs =>
                  simpa [filterEnv, envGet, List.getD] using ih hk' (env := xs)
      | false =>
          cases v with
          | zero => simp [remapVar] at h
          | succ k =>
              simp only [remapVar] at h
              cases env with
              | nil => rfl
              | cons x xs =>
                  simpa [filterEnv, envGet, List.getD] using ih h (env := xs)

theorem filterEnv_replicate_true_append (k : Nat) (mask : List Bool) (vs env : List Val)
    (hlen : vs.length = k) :
    filterEnv (List.replicate k true ++ mask) (vs ++ env) = vs ++ filterEnv mask env := by
  induction vs generalizing k with
  | nil =>
      subst hlen; rfl
  | cons v rest ih =>
      cases k with
      | zero => simp at hlen
      | succ k' =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          simp only [List.replicate_succ, List.cons_append, filterEnv, ih k' hlen]

theorem filterEnv_replicate_false_append (k : Nat) (mask : List Bool) (vs env : List Val)
    (hlen : vs.length = k) :
    filterEnv (List.replicate k false ++ mask) (vs ++ env) = filterEnv mask env := by
  induction vs generalizing k with
  | nil =>
      subst hlen; rfl
  | cons v rest ih =>
      cases k with
      | zero => simp at hlen
      | succ k' =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          simp only [List.replicate_succ, List.cons_append, filterEnv, ih k' hlen]

theorem filterEnv_all_true {mask : List Bool} (hall : mask.all id = true) (env : List Val) :
    filterEnv mask env = env := by
  induction mask generalizing env with
  | nil => rfl
  | cons b ms ih =>
      simp only [List.all_cons, id_eq, Bool.and_eq_true] at hall
      rcases hall with ⟨rfl, hms⟩
      cases env with
      | nil => rfl
      | cons v vs => simp [filterEnv, ih hms vs]

/-- Explicit metadata table entry for a pure `Op.isaRaw` island. -/
structure RawTableEntry where
  id : RawId
  eff : RawEffect
  timing : RawTiming
  retTys : List Ty
  deriving Repr, Inhabited

@[expose] section
deriving instance DecidableEq for RawTableEntry
end

/-- Look up a `RawId` in a finite list of `RawTableEntry` items. -/
@[expose] def rawTableLookup (entries : List RawTableEntry) (id : RawId) :
    Option (RawEffect × RawTiming × List Ty) :=
  match entries.find? (fun e => e.id == id) with
  | some e => some (e.eff, e.timing, e.retTys)
  | none => none

/-- Consistency predicate asserting that every entry in `tbl` matches `A.rawTable`. -/
@[expose] def RawTableConsistent {Prop_ : Type} (A : V4Arch Prop_)
    (tbl : RawId → Option (RawEffect × RawTiming × List Ty)) : Prop :=
  ∀ id entry, tbl id = some entry → A.rawTable id = some entry

theorem rawTableConsistent_empty {Prop_ : Type} (A : V4Arch Prop_) :
    RawTableConsistent A (rawTableLookup []) := by
  intro id entry h
  simp [rawTableLookup] at h

/-! ## 5. Writable Memory Splitting & Little-Endian Byte-Encoding Lemmas (for StoreCoalesce) -/

/-- Split exclusive writable ownership of `n + m` bytes into contiguous `n`-byte and `m`-byte
    writable regions. -/
theorem wpWritable_split {Prop_ : Type} (L : AtomSep.IPM.IpmLogic Prop_)
    (a : BitVec 64) (n m : Nat) (hBound : n + m ≤ 2 ^ 64) :
    L.Entails (wpWritable L a (n + m))
      (L.sepConj (wpWritable L a n) (wpWritable L (a + BitVec.ofNat 64 n) m)) := by
  letI : IpmLogic Prop_ := L
  unfold wpWritable
  refine L.sepOr_elim ?_ ?_
  · rw [L.ptsToUninit_add hBound]
    exact L.sepConj_mono (L.sepOr_intro_left _ _) (L.sepOr_intro_left _ _)
  · refine L.sepExistsT_elim fun oldBs => ?_
    refine L.pure_sepConj_elim_left fun hlen => ?_
    have hsplit : oldBs = oldBs.take n ++ oldBs.drop n := (List.take_append_drop n oldBs).symm
    have hlen1 : (oldBs.take n).length = n := by simp [List.length_take, hlen]
    have hlen2 : (oldBs.drop n).length = m := by simp [List.length_drop, hlen]
    have hpt : L.ptsTo a .full oldBs =
        L.sepConj (L.ptsTo a .full (oldBs.take n))
          (L.ptsTo (a + BitVec.ofNat 64 n) .full (oldBs.drop n)) := by
      have h := L.ptsTo_append (addr := a) (dq := .full)
        (bs1 := oldBs.take n) (bs2 := oldBs.drop n) (by omega)
      rw [← hsplit, hlen1] at h
      exact h
    rw [hpt]
    refine L.sepConj_mono ?_ ?_
    · refine L.entails_trans ?_ (L.sepOr_intro_right _ _)
      refine L.entails_trans ?_ (L.sepExistsT_intro _ (oldBs.take n))
      exact L.pure_sepConj_intro_left hlen1 (L.entails_refl _)
    · refine L.entails_trans ?_ (L.sepOr_intro_right _ _)
      refine L.entails_trans ?_ (L.sepExistsT_intro _ (oldBs.drop n))
      exact L.pure_sepConj_intro_left hlen2 (L.entails_refl _)

private theorem extractLsb'_append_lo {n m : Nat} (lo : BitVec n) (hi : BitVec m)
    (off len : Nat) (h : off + len ≤ n) :
    (hi ++ lo).extractLsb' off len = lo.extractLsb' off len := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hiLen
  have h1 : off + i < n := by omega
  simp only [BitVec.getLsbD_extractLsb', hiLen, decide_true, Bool.true_and,
    BitVec.getLsbD_append, h1, ↓reduceIte]

private theorem extractLsb'_append_hi {n m : Nat} (lo : BitVec n) (hi : BitVec m)
    (off len : Nat) (h : n ≤ off) :
    (hi ++ lo).extractLsb' off len = hi.extractLsb' (off - n) len := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hiLen
  have hNotLt : ¬ (off + i < n) := by omega
  have hSub : off + i - n = off - n + i := by omega
  simp only [BitVec.getLsbD_extractLsb', hiLen, decide_true, Bool.true_and,
    BitVec.getLsbD_append, hNotLt, ↓reduceIte, hSub]

private theorem extractLsb'_self {n : Nat} (v : BitVec n) :
    v.extractLsb' 0 n = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add]

theorem encodeLE_w16_append (lo hi : BitVec 8) :
    Val.encodeLE .w16 (.int .w16 (hi ++ lo)) =
      Val.encodeLE .w8 (.int .w8 lo) ++ Val.encodeLE .w8 (.int .w8 hi) := by
  simp only [Val.encodeLE, Val.asInt_int, AsmCore.leBytes16, List.cons_append, List.nil_append,
    List.cons.injEq, and_true]
  exact ⟨by rw [extractLsb'_append_lo lo hi 0 8 (by omega), extractLsb'_self],
         by rw [extractLsb'_append_hi lo hi 8 8 (by omega)]; exact extractLsb'_self hi⟩

theorem encodeLE_w32_append (lo hi : BitVec 16) :
    Val.encodeLE .w32 (.int .w32 (hi ++ lo)) =
      Val.encodeLE .w16 (.int .w16 lo) ++ Val.encodeLE .w16 (.int .w16 hi) := by
  simp only [Val.encodeLE, Val.asInt_int, AsmCore.leBytes32, AsmCore.leBytes16,
    List.cons_append, List.nil_append, List.cons.injEq, and_true]
  exact ⟨extractLsb'_append_lo lo hi 0 8 (by omega),
         extractLsb'_append_lo lo hi 8 8 (by omega),
         extractLsb'_append_hi lo hi 16 8 (by omega),
         extractLsb'_append_hi lo hi 24 8 (by omega)⟩

theorem encodeLE_w64_append (lo hi : BitVec 32) :
    Val.encodeLE .w64 (.int .w64 (hi ++ lo)) =
      Val.encodeLE .w32 (.int .w32 lo) ++ Val.encodeLE .w32 (.int .w32 hi) := by
  simp only [Val.encodeLE, Val.asInt_int, Val.as64, AsmCore.leBytes64, AsmCore.leBytes32,
    List.cons_append, List.nil_append, List.cons.injEq, and_true]
  exact ⟨extractLsb'_append_lo lo hi 0 8 (by omega),
         extractLsb'_append_lo lo hi 8 8 (by omega),
         extractLsb'_append_lo lo hi 16 8 (by omega),
         extractLsb'_append_lo lo hi 24 8 (by omega),
         extractLsb'_append_hi lo hi 32 8 (by omega),
         extractLsb'_append_hi lo hi 40 8 (by omega),
         extractLsb'_append_hi lo hi 48 8 (by omega),
         extractLsb'_append_hi lo hi 56 8 (by omega)⟩

theorem encodeLE_w128_append (lo hi : BitVec 64) :
    Val.encodeLE .w128 (.v128 (hi ++ lo)) =
      Val.encodeLE .w64 (.int .w64 lo) ++ Val.encodeLE .w64 (.int .w64 hi) := by
  simp only [Val.encodeLE, Val.as64, Val.as128, AsmCore.leBytes128]
  rw [extractLsb'_append_lo lo hi 0 64 (by omega), extractLsb'_self,
      extractLsb'_append_hi lo hi 64 64 (by omega), extractLsb'_self]

/-- Inserting `hi.zeroExtend (2*k)` at bit offset `k` into `lo.zeroExtend (2*k)` produces `hi ++ lo`. -/
theorem bvInsertBits_pair_append {k : Nat} (lo hi : BitVec k) :
    bvInsertBits k k (lo.zeroExtend (k + k)) (hi.zeroExtend (k + k)) = hi ++ lo := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hlt
  have hmask : ∀ j : Nat, j < k + k →
      ((BitVec.ofNat (k + k) (2 ^ k - 1)) <<< k).getLsbD j = decide (k ≤ j) := by
    intro j hj
    rw [BitVec.getLsbD_shiftLeft]
    by_cases hge : k ≤ j
    · have hjSub : j - k < k := by omega
      have hjSub2 : j - k < k + k := by omega
      have hNotLt : ¬ j < k := by omega
      simp only [hj, decide_true, Bool.true_and, hNotLt, decide_false, Bool.not_false,
        BitVec.getLsbD_ofNat, hjSub2, Nat.testBit_two_pow_sub_one, hjSub, hge]
    · simp [hge]
  unfold bvInsertBits
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    hmask i hlt, BitVec.getLsbD_append]
  by_cases hge : k ≤ i
  · have hNotLt : ¬ i < k := by omega
    have hiSub : i - k < k := by omega
    have hiSub2 : i - k < k + k := by omega
    simp only [hge, decide_true, Bool.not_true, Bool.and_false, Bool.false_or, hNotLt,
      ↓reduceIte, BitVec.getLsbD_shiftLeft, hlt, decide_false, Bool.not_false, Bool.true_and,
      BitVec.getLsbD_and, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one,
      BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, hiSub, hiSub2, Bool.and_true]
  · have hLt : i < k := by omega
    simp only [hge, decide_false, Bool.not_false, Bool.and_true, hLt, ↓reduceIte,
      BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, hlt, decide_true, Bool.true_and,
      BitVec.getLsbD_shiftLeft, Bool.not_true, Bool.false_and, Bool.or_false]

end ProofLib.V4.L2
