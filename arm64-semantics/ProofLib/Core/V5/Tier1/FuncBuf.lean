/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.V4.WP.Refinement
import ProofLib.Core.V4.WP.Algebra
import ProofLib.Core.V4.Core.Eval

/-!
# Functional-Monadic Effect IR (`FuncM`) & Indexed Buffer Memory (`BufMem`)

ISA-agnostic (zero architecture-specific imports) shallow monadic intermediate representation:
- `FuncM α` is a free monad suspending only genuine machine effects (`load`, `store`, `call`,
  `liftedCall`, `callInd`, `tailCall`, `tailCallInd`, `syscall`, `isaRaw`, `assert`, `undef`,
  `unreachable`) while keeping pure arithmetic, promoted local registers, and structured control
  flow directly in Lean.
- `wpFuncM` gives `FuncM` a compositional weakest-precondition semantics into any `V4Arch Prop_`
  (in `.erased` mode), with `bind`, `mono`, and `frame_l` laws.
- `BufCell`, `BufMem`, and `BufFuncMReaches` provide a pure functional byte-slice memory model
  with O(1) indexed cell focusing (`load_at`, `store_at`) and angelic uninitialized reads
  (`load_uninit_at`), discharging `wpFuncM` via `wpFuncM_of_bufFuncMReaches`.
-/

public section

set_option autoImplicit false

namespace ProofLib.Core.V5

open ProofLib.V4
open AtomSep (Dfrac)
open AtomSep.IPM (IpmLogic)

/-! ## 1. `FuncM`: Free-Monad Effect Tree -/

/-- Shallowly embedded structured effect tree over V4 `.erased` machine effects.
    Pure computation, promoted local registers, and structured control flow live directly in Lean. -/
inductive FuncM (α : Type) : Type where
  | ret (a : α)
  | unreachable
  | assert (cond : Bool) (k : Unit → FuncM α)
  | undef (ty : Ty) (k : Val → FuncM α)
  | load (w : MemW) (addr : BitVec 64) (k : Val → FuncM α)
  | store (w : MemW) (addr : BitVec 64) (val : Val) (k : Unit → FuncM α)
  | call (sym : SymId) (cc : CallConvId) (args : List Val) (k : List Val → FuncM α)
  | liftedCall (sym : SymId) (cc : CallConvId) (args : List Val)
      (cells : List (BitVec 64 × MemW × Option Val))
      (k : List Val → List (Option Val) → FuncM α)
  | callInd (target : BitVec 64) (cc : CallConvId) (args : List Val) (k : List Val → FuncM α)
  | tailCall (sym : SymId) (cc : CallConvId) (args : List Val)
  | tailCallInd (target : BitVec 64) (cc : CallConvId) (args : List Val)
  | syscall (nr : BitVec 64) (args : List Val) (k : Val → FuncM α)
  | isaRaw (id : RawId) (args : List Val) (k : List Val → FuncM α)

namespace FuncM

/-- Monadic bind on `FuncM`. -/
@[expose] def bind {α β : Type} : FuncM α → (α → FuncM β) → FuncM β
  | .ret a, f => f a
  | .unreachable, _ => .unreachable
  | .assert c k, f => .assert c (fun u => bind (k u) f)
  | .undef ty k, f => .undef ty (fun v => bind (k v) f)
  | .load w a k, f => .load w a (fun v => bind (k v) f)
  | .store w a v k, f => .store w a v (fun u => bind (k u) f)
  | .call sym cc args k, f => .call sym cc args (fun rs => bind (k rs) f)
  | .liftedCall sym cc args cells k, f => .liftedCall sym cc args cells (fun rs vs => bind (k rs vs) f)
  | .callInd tgt cc args k, f => .callInd tgt cc args (fun rs => bind (k rs) f)
  | .tailCall sym cc args, _ => .tailCall sym cc args
  | .tailCallInd tgt cc args, _ => .tailCallInd tgt cc args
  | .syscall nr args k, f => .syscall nr args (fun r => bind (k r) f)
  | .isaRaw id args k, f => .isaRaw id args (fun rs => bind (k rs) f)

instance : Monad FuncM where
  pure := FuncM.ret
  bind := FuncM.bind

/-- Bounded structured loop combinator: runs `step s` up to `fuel` iterations.
    Returning `.inl s'` continues the loop; `.inr b` exits with `b`. -/
@[expose] def whileFuel {σ β : Type} (step : σ → FuncM (σ ⊕ β)) : Nat → σ → FuncM β
  | 0, _ => .unreachable
  | n + 1, s =>
      bind (step s) fun
        | .inl s' => whileFuel step n s'
        | .inr b => .ret b

end FuncM

/-! ## 2. Weakest Precondition Semantics (`wpFuncM`) -/

private theorem sepConj_swap_l {Prop_ : Type} (L : IpmLogic Prop_) (R P Q : Prop_) :
    L.sepConj R (L.sepConj P Q) = L.sepConj P (L.sepConj R Q) := by
  rw [← L.sepConj_assoc, L.sepConj_comm R P, L.sepConj_assoc]

private theorem sepExistsT_mono {Prop_ α : Type} (L : IpmLogic Prop_) {Φ Ψ : α → Prop_}
    (h : ∀ x, L.Entails (Φ x) (Ψ x)) :
    L.Entails (L.sepExistsT Φ) (L.sepExistsT Ψ) :=
  L.sepExistsT_elim fun x => L.entails_trans (h x) (L.sepExistsT_intro Ψ x)

private theorem sepForallImp_mono {Prop_ α : Type} (L : IpmLogic Prop_)
    {P Φ Ψ : α → Prop_} (h : ∀ x, L.Entails (Φ x) (Ψ x)) :
    L.Entails (L.sepForallT fun x => L.sepImp (P x) (Φ x))
      (L.sepForallT fun x => L.sepImp (P x) (Ψ x)) :=
  L.sepForallT_intro fun x =>
    L.entails_trans (L.sepForallT_elim _ x) (L.sepImp_mono (L.entails_refl _) (h x))

private theorem sepCall_mono {Prop_ α β : Type} (L : IpmLogic Prop_)
    {P Q : α → Prop_} {S : α → β → Prop_} {K₁ K₂ : α → β → Prop_}
    (h : ∀ s r, L.Entails (K₁ s r) (K₂ s r)) :
    L.Entails
      (L.sepExistsT fun s => L.sepConj (P s) (L.sepConj (Q s)
        (L.sepForallT fun r => L.sepImp (S s r) (K₁ s r))))
      (L.sepExistsT fun s => L.sepConj (P s) (L.sepConj (Q s)
        (L.sepForallT fun r => L.sepImp (S s r) (K₂ s r)))) :=
  sepExistsT_mono L fun s =>
    L.sepConj_mono (L.entails_refl _) (L.sepConj_mono (L.entails_refl _) (sepForallImp_mono L (h s)))

private theorem sepConj_frame_r {Prop_ : Type} (L : IpmLogic Prop_)
    {R A B B' : Prop_} (h : L.Entails (L.sepConj R B) B') :
    L.Entails (L.sepConj R (L.sepConj A B)) (L.sepConj A B') := by
  rw [sepConj_swap_l L]
  exact L.sepConj_mono (L.entails_refl _) h

private theorem sepImp_frame_mono {Prop_ : Type} (L : IpmLogic Prop_)
    {R P Q Q' : Prop_} (h : L.Entails (L.sepConj R Q) Q') :
    L.Entails (L.sepConj R (L.sepImp P Q)) (L.sepImp P Q') := by
  letI : IpmLogic Prop_ := L
  refine L.sepImp_intro ?_
  rw [L.sepConj_assoc]
  exact L.entails_trans (L.sepConj_mono (L.entails_refl R) (AtomSep.IPM.IpmLogic.sepImp_mp P Q)) h

private theorem sepExistsT_frame_mono {Prop_ α : Type} (L : IpmLogic Prop_)
    {R : Prop_} {Φ Ψ : α → Prop_} (h : ∀ x, L.Entails (L.sepConj R (Φ x)) (Ψ x)) :
    L.Entails (L.sepConj R (L.sepExistsT Φ)) (L.sepExistsT Ψ) := by
  rw [L.sepConj_comm, L.sepExistsT_sepConj_left]
  refine L.sepExistsT_elim fun x => ?_
  rw [L.sepConj_comm]
  exact L.entails_trans (h x) (L.sepExistsT_intro Ψ x)

private theorem sepForallImp_frame_mono {Prop_ α : Type} (L : IpmLogic Prop_)
    {R : Prop_} {P Φ Ψ : α → Prop_} (h : ∀ x, L.Entails (L.sepConj R (Φ x)) (Ψ x)) :
    L.Entails (L.sepConj R (L.sepForallT fun x => L.sepImp (P x) (Φ x)))
      (L.sepForallT fun x => L.sepImp (P x) (Ψ x)) :=
  L.sepForallT_intro fun x =>
    L.entails_trans (L.sepConj_mono (L.entails_refl R) (L.sepForallT_elim _ x))
      (sepImp_frame_mono L (h x))

private theorem sepCall_frame_l {Prop_ α β : Type} (L : IpmLogic Prop_)
    {R : Prop_} {P Q : α → Prop_} {S : α → β → Prop_} {K₁ K₂ : α → β → Prop_}
    (h : ∀ s r, L.Entails (L.sepConj R (K₁ s r)) (K₂ s r)) :
    L.Entails
      (L.sepConj R (L.sepExistsT fun s => L.sepConj (P s) (L.sepConj (Q s)
        (L.sepForallT fun r => L.sepImp (S s r) (K₁ s r)))))
      (L.sepExistsT fun s => L.sepConj (P s) (L.sepConj (Q s)
        (L.sepForallT fun r => L.sepImp (S s r) (K₂ s r)))) :=
  sepExistsT_frame_mono L fun s =>
    sepConj_frame_r L (sepConj_frame_r L (sepForallImp_frame_mono L (h s)))

/-- Separation-logic resource for a single out/in-out stack cell passed across `FuncM.liftedCall`. -/
@[expose] def outCellRes {Prop_ : Type} (L : IpmLogic Prop_) :
    BitVec 64 × MemW × Option Val → Prop_
  | (addr, w, none) => L.ptsToUninit addr w.bytes
  | (addr, w, some v) => L.ptsTo addr .full (Val.encodeLE w v)

/-- Separating conjunction of out/in-out stack cells passed across `FuncM.liftedCall`. -/
@[expose] def outCellsRes {Prop_ : Type} (L : IpmLogic Prop_) :
    List (BitVec 64 × MemW × Option Val) → Prop_
  | [] => L.emp
  | c :: cs => L.sepConj (outCellRes L c) (outCellsRes L cs)

/-- Update the value slots of `cells` from a callee's returned `nextVals`. -/
@[expose] def updateCellVals :
    List (BitVec 64 × MemW × Option Val) → List (Option Val) → List (BitVec 64 × MemW × Option Val)
  | [], _ => []
  | (addr, w, _) :: cs, [] => (addr, w, none) :: updateCellVals cs []
  | (addr, w, _) :: cs, nv :: nvs => (addr, w, nv) :: updateCellVals cs nvs

/-- Well-typedness of `nextVals` against the widths of `cells`. -/
@[expose] def outValsWf : List (BitVec 64 × MemW × Option Val) → List (Option Val) → Prop
  | [], _ => True
  | _, [] => True
  | (_, w, _) :: cs, nv :: nvs =>
      (match nv with | none => True | some v => v.ty = w.toTy) ∧ outValsWf cs nvs

/-- Denotational `.erased`-mode weakest precondition of a `FuncM α` effect tree into any
    ISA-agnostic `V4Arch Prop_`. -/
@[expose] def wpFuncM {Prop_ : Type} {α : Type} (A : V4Arch Prop_)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (post : α → Prop_) (tailPost : List Val → Prop_) : FuncM α → Prop_
  | .ret a => post a
  | .unreachable => A.logic.pure False
  | .assert cond k =>
      A.logic.sepConj (A.logic.pure (cond = true))
        (wpFuncM A envCtx cfg onExit post tailPost (k ()))
  | .undef ty k =>
      A.logic.sepForallT fun v : Val =>
        A.logic.sepImp (A.logic.pure (v.ty = ty))
          (wpFuncM A envCtx cfg onExit post tailPost (k v))
  | .load w a k =>
      let L := A.logic
      L.sepOr
        (L.sepExistsT fun dq : Dfrac =>
          L.sepExistsT fun bs : List (BitVec 8) =>
            L.sepConj (L.pure (bs.length = w.bytes))
              (L.sepConj (L.ptsTo a dq bs)
                (L.sepImp (L.ptsTo a dq bs)
                  (wpFuncM A envCtx cfg onExit post tailPost (k (Val.decodeLE w bs))))))
        (L.sepConj (L.ptsToUninit a w.bytes)
          (L.sepForallT fun bs : List (BitVec 8) =>
            L.sepImp (L.pure (bs.length = w.bytes))
              (L.sepImp (L.ptsTo a .full bs)
                (wpFuncM A envCtx cfg onExit post tailPost (k (Val.decodeLE w bs))))))
  | .store w a v k =>
      let L := A.logic
      L.bupd (L.sepConj (wpWritable L a w.bytes)
        (L.sepImp (L.ptsTo a .full (Val.encodeLE w v))
          (wpFuncM A envCtx cfg onExit post tailPost (k ()))))
  | .call sym cc args k =>
      let L := A.logic
      L.sepExistsT fun spec : V4CallSpec Prop_ =>
        L.sepConj (L.pure (A.hasCall envCtx sym cc spec))
          (L.sepConj (spec.pre args)
            (L.sepForallT fun retVals : List Val =>
              L.sepImp (spec.post args retVals)
                (wpFuncM A envCtx cfg onExit post tailPost (k retVals))))
  | .liftedCall sym cc args cells k =>
      let L := A.logic
      L.sepExistsT fun spec : V4CallSpec Prop_ =>
        L.sepConj (L.pure (A.hasCall envCtx sym cc spec))
          (L.sepConj
            (L.sepImp (outCellsRes L cells) (spec.pre args))
            (L.sepForallT fun retVals : List Val =>
              L.sepImp (spec.post args retVals)
                (L.sepExistsT fun nextVals : List (Option Val) =>
                  L.sepConj (L.pure (nextVals.length = cells.length ∧ outValsWf cells nextVals))
                    (L.sepConj
                      (outCellsRes L (updateCellVals cells nextVals))
                      (wpFuncM A envCtx cfg onExit post tailPost (k retVals nextVals))))))
  | .callInd tgt cc args k =>
      let L := A.logic
      L.sepExistsT fun spec : V4CallSpec Prop_ =>
        L.sepConj (L.pure (A.hasCallInd envCtx tgt cc spec))
          (L.sepConj (spec.pre args)
            (L.sepForallT fun retVals : List Val =>
              L.sepImp (spec.post args retVals)
                (wpFuncM A envCtx cfg onExit post tailPost (k retVals))))
  | .tailCall sym cc args =>
      let L := A.logic
      L.sepExistsT fun spec : V4CallSpec Prop_ =>
        L.sepConj (L.pure (A.hasCall envCtx sym cc spec))
          (L.sepConj (spec.pre args)
            (L.sepForallT fun retVals : List Val =>
              L.sepImp (spec.post args retVals) (tailPost retVals)))
  | .tailCallInd tgt cc args =>
      let L := A.logic
      L.sepExistsT fun spec : V4CallSpec Prop_ =>
        L.sepConj (L.pure (A.hasCallInd envCtx tgt cc spec))
          (L.sepConj (spec.pre args)
            (L.sepForallT fun retVals : List Val =>
              L.sepImp (spec.post args retVals) (tailPost retVals)))
  | .syscall nr args k =>
      A.wpSyscall .erased cfg onExit nr args fun r =>
        wpFuncM A envCtx cfg onExit post tailPost (k r)
  | .isaRaw id args k =>
      let L := A.logic
      match A.rawTable id with
      | none => L.pure False
      | some (_eff, timing, retTys) =>
          let leak :=
            match timing with
            | .ditSafe => L.emp
            | .leakInputs => A.emitLeak .erased (.rawInputs id args)
            | .varTime => A.emitLeak .erased (.rawVarTime id)
          L.sepConj leak
            (L.sepForallT fun outs : List Val =>
              L.sepImp (L.pure (A.rawRel cfg id args outs ∧ outs.length = retTys.length))
                (wpFuncM A envCtx cfg onExit post tailPost (k outs)))

theorem wpFuncM_mono {Prop_ α : Type} (A : V4Arch Prop_) (envCtx : A.EnvCtx) (cfg : A.CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    {post₁ post₂ : α → Prop_} {tail₁ tail₂ : List Val → Prop_}
    (hPost : ∀ a, A.logic.Entails (post₁ a) (post₂ a))
    (hTail : ∀ rs, A.logic.Entails (tail₁ rs) (tail₂ rs)) :
    ∀ m : FuncM α,
      A.logic.Entails
        (wpFuncM A envCtx cfg onExit post₁ tail₁ m)
        (wpFuncM A envCtx cfg onExit post₂ tail₂ m) := by
  let L := A.logic
  intro m
  induction m with
  | ret a => exact hPost a
  | unreachable => exact L.entails_refl _
  | assert c k ih => exact L.sepConj_mono (L.entails_refl _) (ih ())
  | undef ty k ih => exact sepForallImp_mono L ih
  | load w a k ih =>
      refine L.sepOr_elim
        (L.entails_trans ?_ (L.sepOr_intro_left _ _))
        (L.entails_trans ?_ (L.sepOr_intro_right _ _))
      · exact sepExistsT_mono L fun _ => sepExistsT_mono L fun _ =>
          L.sepConj_mono (L.entails_refl _)
            (L.sepConj_mono (L.entails_refl _) (L.sepImp_mono (L.entails_refl _) (ih _)))
      · exact L.sepConj_mono (L.entails_refl _) <|
          sepForallImp_mono L fun _ => L.sepImp_mono (L.entails_refl _) (ih _)
  | store w a v k ih =>
      exact L.bupd_mono (L.sepConj_mono (L.entails_refl _) (L.sepImp_mono (L.entails_refl _) (ih ())))
  | call _ _ _ _ ih | callInd _ _ _ _ ih => exact sepCall_mono L fun _ => ih
  | liftedCall _ _ _ _ _ ih =>
      exact sepCall_mono L fun _ rs => sepExistsT_mono L fun nvs =>
        L.sepConj_mono (L.entails_refl _) (L.sepConj_mono (L.entails_refl _) (ih rs nvs))
  | tailCall _ _ _ | tailCallInd _ _ _ => exact sepCall_mono L fun _ => hTail
  | syscall nr args k ih =>
      exact A.wpSyscall_mono .erased cfg onExit onExit nr args _ _ (fun _ _ h => h) ih
  | isaRaw id args k ih =>
      simp only [wpFuncM]
      cases A.rawTable id with
      | none => exact L.entails_refl _
      | some triple => exact L.sepConj_mono (L.entails_refl _) (sepForallImp_mono L ih)

/-- Monadic bind law for `wpFuncM`: exact definitional equality. -/
theorem wpFuncM_bind {Prop_ α β : Type} (A : V4Arch Prop_) (envCtx : A.EnvCtx) (cfg : A.CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (post : β → Prop_) (tailPost : List Val → Prop_)
    (m : FuncM α) (f : α → FuncM β) :
    wpFuncM A envCtx cfg onExit post tailPost (m.bind f) =
      wpFuncM A envCtx cfg onExit
        (fun a => wpFuncM A envCtx cfg onExit post tailPost (f a))
        tailPost m := by
  induction m with
  | isaRaw id _ _ ih =>
      simp only [FuncM.bind, wpFuncM]
      cases A.rawTable id <;> simp only [ih]
  | _ => simp_all only [FuncM.bind, wpFuncM]

/-- Framing rule for `wpFuncM` (requires syscall framing hypothesis when syscalls occur). -/
theorem wpFuncM_frame_l {Prop_ α : Type} (A : V4Arch Prop_) (envCtx : A.EnvCtx) (cfg : A.CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (hSysFrame : ∀ (R : Prop_) (nr : BitVec 64) (args : List Val) (k : Val → Prop_),
      A.logic.Entails
        (A.logic.sepConj R (A.wpSyscall .erased cfg onExit nr args k))
        (A.wpSyscall .erased cfg onExit nr args (fun r => A.logic.sepConj R (k r))))
    (R : Prop_) (post : α → Prop_) (tailPost : List Val → Prop_) :
    ∀ m : FuncM α,
      A.logic.Entails
        (A.logic.sepConj R (wpFuncM A envCtx cfg onExit post tailPost m))
        (wpFuncM A envCtx cfg onExit
          (fun a => A.logic.sepConj R (post a))
          (fun rs => A.logic.sepConj R (tailPost rs)) m) := by
  let L := A.logic
  letI : IpmLogic Prop_ := L
  intro m
  induction m with
  | ret a => exact L.entails_refl _
  | unreachable =>
      rw [L.sepConj_comm]
      exact L.pure_sepConj_elim_left False.elim
  | assert c k ih => exact sepConj_frame_r L (ih ())
  | undef ty k ih => exact sepForallImp_frame_mono L ih
  | load w a k ih =>
      simp only [wpFuncM]
      rw [L.sepOr_sepConj_right]
      refine L.sepOr_elim
        (L.entails_trans ?_ (L.sepOr_intro_left _ _))
        (L.entails_trans ?_ (L.sepOr_intro_right _ _))
      · exact sepExistsT_frame_mono L fun _ => sepExistsT_frame_mono L fun _ =>
          sepConj_frame_r L <| sepConj_frame_r L <| sepImp_frame_mono L (ih _)
      · exact sepConj_frame_r L <| sepForallImp_frame_mono L fun _ => sepImp_frame_mono L (ih _)
  | store w a v k ih =>
      exact L.entails_trans (IpmLogic.bupd_frame_l R _) <| L.bupd_mono <|
        sepConj_frame_r L <| sepImp_frame_mono L (ih ())
  | call _ _ _ _ ih | callInd _ _ _ _ ih => exact sepCall_frame_l L fun _ => ih
  | liftedCall _ _ _ _ _ ih =>
      exact sepCall_frame_l L fun _ rs => sepExistsT_frame_mono L fun nvs =>
        sepConj_frame_r L (sepConj_frame_r L (ih rs nvs))
  | tailCall _ _ _ | tailCallInd _ _ _ => exact sepCall_frame_l L fun _ _ => L.entails_refl _
  | syscall nr args k ih =>
      exact L.entails_trans (hSysFrame R nr args _)
        (A.wpSyscall_mono .erased cfg onExit onExit nr args _ _ (fun _ _ h => h) ih)
  | isaRaw id args k ih =>
      simp only [wpFuncM]
      cases A.rawTable id with
      | none =>
          rw [L.sepConj_comm]
          exact L.pure_sepConj_elim_left False.elim
      | some triple => exact sepConj_frame_r L (sepForallImp_frame_mono L ih)

/-! ## 3. Operational Introduction Rules for `wpFuncM` -/

section WpFuncMIntro

variable {Prop_ α : Type} (A : V4Arch Prop_) (envCtx : A.EnvCtx) (cfg : A.CallCfg)
  (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)

theorem wpFuncM_load_ptsTo
    {w : MemW} {a : BitVec 64} {k : Val → FuncM α} {dq : Dfrac} {bs : List (BitVec 8)}
    {P : Prop_} {post : α → Prop_} {tailPost : List Val → Prop_}
    (hLen : bs.length = w.bytes)
    (hK : A.logic.Entails (A.logic.sepConj P (A.logic.ptsTo a dq bs))
      (wpFuncM A envCtx cfg onExit post tailPost (k (Val.decodeLE w bs)))) :
    A.logic.Entails (A.logic.sepConj (A.logic.ptsTo a dq bs) P)
      (wpFuncM A envCtx cfg onExit post tailPost (.load w a k)) := by
  let L := A.logic
  simp only [wpFuncM]
  refine L.entails_trans ?_ (L.sepOr_intro_left _ _)
  refine L.entails_trans ?_ (L.sepExistsT_intro _ dq)
  refine L.entails_trans ?_ (L.sepExistsT_intro _ bs)
  exact L.pure_sepConj_intro_left hLen (L.sepConj_mono (L.entails_refl _) (L.sepImp_intro hK))

/-- Load from uninitialized memory (`ptsToUninit a w.bytes`): reveals arbitrary bytes `bs` of
    length `w.bytes` and materializes them into `ptsTo a .full bs`. -/
theorem wpFuncM_load_uninit
    {w : MemW} {a : BitVec 64} {k : Val → FuncM α}
    {P : Prop_} {post : α → Prop_} {tailPost : List Val → Prop_}
    (hK : ∀ bs : List (BitVec 8), bs.length = w.bytes →
      A.logic.Entails (A.logic.sepConj P (A.logic.ptsTo a .full bs))
        (wpFuncM A envCtx cfg onExit post tailPost (k (Val.decodeLE w bs)))) :
    A.logic.Entails (A.logic.sepConj (A.logic.ptsToUninit a w.bytes) P)
      (wpFuncM A envCtx cfg onExit post tailPost (.load w a k)) := by
  let L := A.logic
  simp only [wpFuncM]
  refine L.entails_trans ?_ (L.sepOr_intro_right _ _)
  refine L.sepConj_mono (L.entails_refl _) ?_
  refine L.sepForallT_intro fun bs => L.sepImp_intro ?_
  rw [L.sepConj_comm]
  exact L.pure_sepConj_elim_left fun hLen => L.sepImp_intro (hK bs hLen)

theorem wpFuncM_store_full
    {w : MemW} {a : BitVec 64} {v : Val} {k : Unit → FuncM α} {oldBs : List (BitVec 8)}
    {P : Prop_} {post : α → Prop_} {tailPost : List Val → Prop_}
    (hLen : oldBs.length = w.bytes)
    (hK : A.logic.Entails (A.logic.sepConj P (A.logic.ptsTo a .full (Val.encodeLE w v)))
      (wpFuncM A envCtx cfg onExit post tailPost (k ()))) :
    A.logic.Entails (A.logic.sepConj (A.logic.ptsTo a .full oldBs) P)
      (wpFuncM A envCtx cfg onExit post tailPost (.store w a v k)) := by
  let L := A.logic
  simp only [wpFuncM, wpWritable]
  refine L.entails_trans ?_ (L.bupd_intro _)
  refine L.sepConj_mono ?_ (L.sepImp_intro hK)
  refine L.entails_trans ?_ (L.sepOr_intro_right _ _)
  refine L.entails_trans ?_ (L.sepExistsT_intro _ oldBs)
  exact L.pure_sepConj_intro_left hLen (L.entails_refl _)

theorem wpFuncM_store_uninit
    {w : MemW} {a : BitVec 64} {v : Val} {k : Unit → FuncM α}
    {P : Prop_} {post : α → Prop_} {tailPost : List Val → Prop_}
    (hK : A.logic.Entails (A.logic.sepConj P (A.logic.ptsTo a .full (Val.encodeLE w v)))
      (wpFuncM A envCtx cfg onExit post tailPost (k ()))) :
    A.logic.Entails (A.logic.sepConj (A.logic.ptsToUninit a w.bytes) P)
      (wpFuncM A envCtx cfg onExit post tailPost (.store w a v k)) := by
  let L := A.logic
  simp only [wpFuncM, wpWritable]
  refine L.entails_trans ?_ (L.bupd_intro _)
  exact L.sepConj_mono (L.sepOr_intro_left _ _) (L.sepImp_intro hK)

private theorem sepCall_intro {Prop_ α β : Type} (L : IpmLogic Prop_) (s : α) {C : α → Prop}
    {P F : Prop_} {Q : α → Prop_} {S K : α → β → Prop_}
    (hC : C s) (hQ : L.Entails P (Q s)) (hK : ∀ r, L.Entails (L.sepConj F (S s r)) (K s r)) :
    L.Entails (L.sepConj P F)
      (L.sepExistsT fun x => L.sepConj (L.pure (C x))
        (L.sepConj (Q x) (L.sepForallT fun r => L.sepImp (S x r) (K x r)))) := by
  refine L.entails_trans ?_ (L.sepExistsT_intro _ s)
  exact L.pure_sepConj_intro_left hC
    (L.sepConj_mono hQ (L.sepForallT_intro fun r => L.sepImp_intro (hK r)))

theorem wpFuncM_call_intro
    {sym : SymId} {cc : CallConvId} {args : List Val} {k : List Val → FuncM α}
    (spec : V4CallSpec Prop_) (hCall : A.hasCall envCtx sym cc spec)
    {P : Prop_} {post : α → Prop_} {tailPost : List Val → Prop_}
    (hK : ∀ retVals : List Val,
      A.logic.Entails (A.logic.sepConj P (spec.post args retVals))
        (wpFuncM A envCtx cfg onExit post tailPost (k retVals))) :
    A.logic.Entails (A.logic.sepConj (spec.pre args) P)
      (wpFuncM A envCtx cfg onExit post tailPost (.call sym cc args k)) :=
  sepCall_intro A.logic spec hCall (A.logic.entails_refl _) hK

/-- `bupd`-precondition call introduction in `wpFuncM`: lifts a `|==>` update on the precondition
    split to an outer `|==>` around `wpFuncM (.call ...)`. -/
theorem wpFuncM_call_bupd_intro
    {sym : SymId} {cc : CallConvId} {args : List Val} {k : List Val → FuncM α}
    (spec : V4CallSpec Prop_) (hCall : A.hasCall envCtx sym cc spec)
    {Pre F : Prop_} {post : α → Prop_} {tailPost : List Val → Prop_}
    (hPre : A.logic.Entails Pre (A.logic.bupd (A.logic.sepConj (spec.pre args) F)))
    (hK : ∀ retVals : List Val,
      A.logic.Entails (A.logic.sepConj F (spec.post args retVals))
        (wpFuncM A envCtx cfg onExit post tailPost (k retVals))) :
    A.logic.Entails Pre
      (A.logic.bupd (wpFuncM A envCtx cfg onExit post tailPost (.call sym cc args k))) :=
  A.logic.entails_trans hPre (A.logic.bupd_mono (wpFuncM_call_intro A envCtx cfg onExit spec hCall hK))

/-- Direct `bupd`-spec call introduction in `wpFuncM`: eliminates `|==>` when the callee's registered
    specification absorbs `|==>` on its precondition (e.g. via `fnSpecAt_v4SpecExact_of_abiCallOk_bupd`). -/
theorem wpFuncM_call_bupd_pre
    {sym : SymId} {cc : CallConvId} {args : List Val} {k : List Val → FuncM α}
    (spec : V4CallSpec Prop_)
    (hCall : A.hasCall envCtx sym cc { spec with pre := fun vs => A.logic.bupd (spec.pre vs) })
    {Pre F : Prop_} {post : α → Prop_} {tailPost : List Val → Prop_}
    (hPre : A.logic.Entails Pre (A.logic.sepConj (A.logic.bupd (spec.pre args)) F))
    (hK : ∀ retVals : List Val,
      A.logic.Entails (A.logic.sepConj F (spec.post args retVals))
        (wpFuncM A envCtx cfg onExit post tailPost (k retVals))) :
    A.logic.Entails Pre
      (wpFuncM A envCtx cfg onExit post tailPost (.call sym cc args k)) :=
  A.logic.entails_trans hPre
    (wpFuncM_call_intro A envCtx cfg onExit { spec with pre := fun vs => A.logic.bupd (spec.pre vs) } hCall hK)

/-- Framing introduction rule for `FuncM.liftedCall`: promoted stack cells `cells` are supplied
    automatically from the caller's promoted field partition. -/
theorem wpFuncM_liftedCall_intro
    {sym : SymId} {cc : CallConvId} {args : List Val}
    {cells : List (BitVec 64 × MemW × Option Val)}
    {k : List Val → List (Option Val) → FuncM α}
    (spec : V4CallSpec Prop_) (hCall : A.hasCall envCtx sym cc spec)
    {P F : Prop_} {post : α → Prop_} {tailPost : List Val → Prop_}
    (hPre : A.logic.Entails (A.logic.sepConj P (outCellsRes A.logic cells)) (spec.pre args))
    (hPost : ∀ retVals : List Val,
      A.logic.Entails (A.logic.sepConj F (spec.post args retVals))
        (A.logic.sepExistsT fun nextVals : List (Option Val) =>
          A.logic.sepConj (A.logic.pure (nextVals.length = cells.length ∧ outValsWf cells nextVals))
            (A.logic.sepConj
              (outCellsRes A.logic (updateCellVals cells nextVals))
              (wpFuncM A envCtx cfg onExit post tailPost (k retVals nextVals))))) :
    A.logic.Entails (A.logic.sepConj P F)
      (wpFuncM A envCtx cfg onExit post tailPost (.liftedCall sym cc args cells k)) :=
  sepCall_intro A.logic spec hCall (A.logic.sepImp_intro hPre) hPost

/-- Single out/in-out parameter specialization of `wpFuncM_liftedCall_intro`: avoids list packing
    when a call passes one promoted stack slot. -/
theorem wpFuncM_liftedCall_1_intro
    {sym : SymId} {cc : CallConvId} {args : List Val}
    {addr : BitVec 64} {w : MemW} {curVal : Option Val}
    {k : List Val → List (Option Val) → FuncM α}
    (spec : V4CallSpec Prop_) (hCall : A.hasCall envCtx sym cc spec)
    {P F : Prop_} {post : α → Prop_} {tailPost : List Val → Prop_}
    (hPre : A.logic.Entails (A.logic.sepConj P (outCellRes A.logic (addr, w, curVal))) (spec.pre args))
    (hPost : ∀ retVals : List Val,
      A.logic.Entails (A.logic.sepConj F (spec.post args retVals))
        (A.logic.sepExistsT fun nextVal : Option Val =>
          A.logic.sepConj
            (A.logic.pure (match nextVal with | none => True | some v => v.ty = w.toTy))
            (A.logic.sepConj
              (outCellRes A.logic (addr, w, nextVal))
              (wpFuncM A envCtx cfg onExit post tailPost (k retVals [nextVal]))))) :
    A.logic.Entails (A.logic.sepConj P F)
      (wpFuncM A envCtx cfg onExit post tailPost (.liftedCall sym cc args [(addr, w, curVal)] k)) := by
  let L := A.logic
  refine wpFuncM_liftedCall_intro A envCtx cfg onExit spec hCall ?_ ?_
  · simp only [outCellsRes, L.sepConj_emp]
    exact hPre
  · intro rs
    refine L.entails_trans (hPost rs) <|
      L.sepExistsT_elim fun nv => L.entails_trans ?_ (L.sepExistsT_intro _ [nv])
    refine L.pure_sepConj_elim_left fun hTy =>
      L.pure_sepConj_intro_left ⟨rfl, ⟨hTy, trivial⟩⟩ ?_
    simp only [updateCellVals, outCellsRes, L.sepConj_emp]
    exact L.entails_refl _

/-- `bupd`-precondition `FuncM.liftedCall` introduction (when callee spec absorbs `|==>` or caller
    reclaims `ptsTo` into `ptsToUninit` before the call). -/
theorem wpFuncM_liftedCall_bupd_intro
    {sym : SymId} {cc : CallConvId} {args : List Val}
    {cells : List (BitVec 64 × MemW × Option Val)}
    {k : List Val → List (Option Val) → FuncM α}
    (spec : V4CallSpec Prop_) (hCall : A.hasCall envCtx sym cc spec)
    {Pre P F : Prop_} {post : α → Prop_} {tailPost : List Val → Prop_}
    (hSplit : A.logic.Entails Pre (A.logic.bupd (A.logic.sepConj P F)))
    (hPre : A.logic.Entails (A.logic.sepConj P (outCellsRes A.logic cells)) (spec.pre args))
    (hPost : ∀ retVals : List Val,
      A.logic.Entails (A.logic.sepConj F (spec.post args retVals))
        (A.logic.sepExistsT fun nextVals : List (Option Val) =>
          A.logic.sepConj (A.logic.pure (nextVals.length = cells.length ∧ outValsWf cells nextVals))
            (A.logic.sepConj
              (outCellsRes A.logic (updateCellVals cells nextVals))
              (wpFuncM A envCtx cfg onExit post tailPost (k retVals nextVals))))) :
    A.logic.Entails Pre
      (A.logic.bupd (wpFuncM A envCtx cfg onExit post tailPost (.liftedCall sym cc args cells k))) :=
  A.logic.entails_trans hSplit (A.logic.bupd_mono (wpFuncM_liftedCall_intro A envCtx cfg onExit spec hCall hPre hPost))

/-- Single out-param `bupd` specialization of `wpFuncM_liftedCall_bupd_intro`. -/
theorem wpFuncM_liftedCall_1_bupd_intro
    {sym : SymId} {cc : CallConvId} {args : List Val}
    {addr : BitVec 64} {w : MemW} {curVal : Option Val}
    {k : List Val → List (Option Val) → FuncM α}
    (spec : V4CallSpec Prop_) (hCall : A.hasCall envCtx sym cc spec)
    {Pre P F : Prop_} {post : α → Prop_} {tailPost : List Val → Prop_}
    (hSplit : A.logic.Entails Pre (A.logic.bupd (A.logic.sepConj P F)))
    (hPre : A.logic.Entails (A.logic.sepConj P (outCellRes A.logic (addr, w, curVal))) (spec.pre args))
    (hPost : ∀ retVals : List Val,
      A.logic.Entails (A.logic.sepConj F (spec.post args retVals))
        (A.logic.sepExistsT fun nextVal : Option Val =>
          A.logic.sepConj
            (A.logic.pure (match nextVal with | none => True | some v => v.ty = w.toTy))
            (A.logic.sepConj
              (outCellRes A.logic (addr, w, nextVal))
              (wpFuncM A envCtx cfg onExit post tailPost (k retVals [nextVal]))))) :
    A.logic.Entails Pre
      (A.logic.bupd (wpFuncM A envCtx cfg onExit post tailPost (.liftedCall sym cc args [(addr, w, curVal)] k))) :=
  A.logic.entails_trans hSplit (A.logic.bupd_mono (wpFuncM_liftedCall_1_intro A envCtx cfg onExit spec hCall hPre hPost))

theorem wpFuncM_tailCall_intro
    {sym : SymId} {cc : CallConvId} {args : List Val}
    (spec : V4CallSpec Prop_) (hCall : A.hasCall envCtx sym cc spec)
    {P : Prop_} {post : α → Prop_} {tailPost : List Val → Prop_}
    (hK : ∀ retVals : List Val,
      A.logic.Entails (A.logic.sepConj P (spec.post args retVals)) (tailPost retVals)) :
    A.logic.Entails (A.logic.sepConj (spec.pre args) P)
      (wpFuncM A envCtx cfg onExit post tailPost (.tailCall sym cc args)) :=
  sepCall_intro A.logic spec hCall (A.logic.entails_refl _) hK

end WpFuncMIntro

/-! ## 4. Pure Functional Buffer Memory (`BufCell` & `BufMem`) -/

/-- A single functional memory region (either initialized byte slice or uninitialized chunk). -/
inductive BufCell : Type where
  | init (base : BitVec 64) (dq : Dfrac) (bytes : List (BitVec 8))
  | uninit (base : BitVec 64) (len : Nat)
  deriving DecidableEq, Repr

/-- Functional list of disjoint memory regions. -/
abbrev BufMem := List BufCell

/-- Separation-logic interpretation of a single `BufCell`. -/
@[expose] def interpBufCell {Prop_ : Type} (L : IpmLogic Prop_) : BufCell → Prop_
  | .init base dq bs => L.ptsTo base dq bs
  | .uninit base len => L.ptsToUninit base len

/-- Separation-logic interpretation of a `BufMem`. -/
@[expose] def interpBufMem {Prop_ : Type} (L : IpmLogic Prop_) : BufMem → Prop_
  | [] => L.emp
  | c :: rest => L.sepConj (interpBufCell L c) (interpBufMem L rest)

/-- Functional byte-slice replacement at byte offset `off`. -/
@[expose] def updateBytes (bs : List (BitVec 8)) (off : Nat) (patch : List (BitVec 8)) :
    List (BitVec 8) :=
  bs.take off ++ patch ++ bs.drop (off + patch.length)

private theorem bitvec_add_sub_toNat (base addr : BitVec 64) :
    base + BitVec.ofNat 64 (addr - base).toNat = addr := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_sub]
  have hb := base.isLt
  have ha := addr.isLt
  omega

/-- Pure read of `w` bytes at `addr` from a single `BufCell`. -/
@[expose] def BufCell.read (c : BufCell) (addr : BitVec 64) (w : MemW) : Option Val :=
  match c with
  | .uninit _ _ => none
  | .init base _ bs =>
      let off := (addr - base).toNat
      if bs.length ≤ 2 ^ 64 ∧ off + w.bytes ≤ bs.length then
        some (Val.decodeLE w ((bs.drop off).take w.bytes))
      else
        none

/-- Pure write of `w` bytes of `v` at `addr` into a single `BufCell` (returning replacement cells). -/
@[expose] def BufCell.write (c : BufCell) (addr : BitVec 64) (w : MemW) (v : Val) :
    Option (List BufCell) :=
  match c with
  | .init base dq bs =>
      let off := (addr - base).toNat
      if dq = .full ∧ bs.length ≤ 2 ^ 64 ∧ off + w.bytes ≤ bs.length then
        some [.init base .full (updateBytes bs off (Val.encodeLE w v))]
      else
        none
  | .uninit base len =>
      let off := (addr - base).toNat
      if len ≤ 2 ^ 64 ∧ off + w.bytes ≤ len then
        let prefixCells := if off = 0 then [] else [.uninit base off]
        let midCell := BufCell.init addr .full (Val.encodeLE w v)
        let rem := len - (off + w.bytes)
        let suffixCells :=
          if rem = 0 then [] else [.uninit (addr + BitVec.ofNat 64 w.bytes) rem]
        some (prefixCells ++ [midCell] ++ suffixCells)
      else
        none

/-- Pure split of an `.uninit base len` cell after materializing `bs` (`bs.length = w.bytes`) at
    byte offset `off` (matching `BufCell.write` on `.uninit`). -/
@[expose] def BufCell.uninitMaterialize (base : BitVec 64) (len off : Nat) (w : MemW)
    (bs : List (BitVec 8)) : List BufCell :=
  let pre := if off == 0 then [] else [.uninit base off]
  let post := if off + w.bytes == len then []
              else [.uninit (base + BitVec.ofNat 64 (off + w.bytes)) (len - (off + w.bytes))]
  pre ++ [.init (base + BitVec.ofNat 64 off) .full bs] ++ post

/-- Replace the single cell at index `idx` of `m` with the list of cells `rep`. -/
@[expose] def BufMem.replaceAt (m : BufMem) (idx : Nat) (rep : List BufCell) : BufMem :=
  m.take idx ++ rep ++ m.drop (idx + 1)

private theorem interpBufMem_append {Prop_ : Type} (L : IpmLogic Prop_) (m₁ m₂ : BufMem) :
    interpBufMem L (m₁ ++ m₂) = L.sepConj (interpBufMem L m₁) (interpBufMem L m₂) := by
  induction m₁ with
  | nil => simp only [List.nil_append, interpBufMem, L.emp_sepConj]
  | cons c rest ih =>
      simp only [List.cons_append, interpBufMem, ih, L.sepConj_assoc]

theorem interpBufMem_focusAt {Prop_ : Type} (L : IpmLogic Prop_) (m : BufMem) (idx : Nat)
    {c : BufCell} (h : m[idx]? = some c) :
    interpBufMem L m =
      L.sepConj (interpBufCell L c) (interpBufMem L (m.take idx ++ m.drop (idx + 1))) := by
  induction m generalizing idx with
  | nil => simp at h
  | cons x rest ih =>
      cases idx with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at h
          subst h
          simp [interpBufMem]
      | succ k =>
          simp only [List.getElem?_cons_succ] at h
          simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append, interpBufMem]
          rw [ih k h, sepConj_swap_l L]

theorem interpBufMem_replaceAt {Prop_ : Type} (L : IpmLogic Prop_) (m : BufMem) (idx : Nat)
    (rep : List BufCell) :
    interpBufMem L (m.replaceAt idx rep) =
      L.sepConj (interpBufMem L rep) (interpBufMem L (m.take idx ++ m.drop (idx + 1))) := by
  unfold BufMem.replaceAt
  rw [interpBufMem_append, interpBufMem_append, interpBufMem_append]
  rw [L.sepConj_assoc, sepConj_swap_l L (interpBufMem L (m.take idx)) (interpBufMem L rep),
    ← L.sepConj_assoc]

private theorem ptsTo_split3 {Prop_ : Type} (L : IpmLogic Prop_)
    {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {off len : Nat}
    (hBound : bs.length ≤ 2 ^ 64) (hRange : off + len ≤ bs.length) :
    L.ptsTo base dq bs =
      L.sepConj (L.ptsTo base dq (bs.take off))
        (L.sepConj (L.ptsTo (base + BitVec.ofNat 64 off) dq ((bs.drop off).take len))
          (L.ptsTo (base + BitVec.ofNat 64 (off + len)) dq (bs.drop (off + len)))) := by
  have hDrop : bs.drop off = (bs.drop off).take len ++ bs.drop (off + len) := by
    rw [← List.drop_drop, List.take_append_drop]
  have hEq : bs = bs.take off ++ ((bs.drop off).take len ++ bs.drop (off + len)) := by
    rw [← hDrop, List.take_append_drop]
  have hl0 : (bs.take off).length = off := by simp [List.length_take]; omega
  have hl1 : ((bs.drop off).take len).length = len := by
    simp [List.length_take, List.length_drop]; omega
  conv => lhs; rw [hEq]
  rw [L.ptsTo_append (by simp only [List.length_append, List.length_drop, hl0, hl1]; omega), hl0,
    L.ptsTo_append (by simp only [List.length_drop, hl1]; omega), hl1,
    BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem ptsToUninit_split_local {Prop_ : Type} (L : IpmLogic Prop_)
    (base : BitVec 64) {n total : Nat} (hBound : total ≤ 2 ^ 64) (hLe : n ≤ total) :
    L.ptsToUninit base total =
      L.sepConj (L.ptsToUninit base n)
        (L.ptsToUninit (base + BitVec.ofNat 64 n) (total - n)) := by
  conv => lhs; rw [show total = n + (total - n) by omega]
  exact L.ptsToUninit_add (by omega)

private theorem ptsToUninit_split3 {Prop_ : Type} (L : IpmLogic Prop_)
    (base : BitVec 64) {off w len : Nat}
    (hBound : len ≤ 2 ^ 64) (hRange : off + w ≤ len) :
    L.ptsToUninit base len =
      L.sepConj (L.ptsToUninit base off)
        (L.sepConj (L.ptsToUninit (base + BitVec.ofNat 64 off) w)
          (L.ptsToUninit (base + BitVec.ofNat 64 (off + w)) (len - (off + w)))) := by
  rw [ptsToUninit_split_local L base (n := off) hBound (by omega),
    ptsToUninit_split_local L (base + BitVec.ofNat 64 off) (n := w) (by omega) (by omega),
    BitVec.add_assoc, ← BitVec.ofNat_add, show len - off - w = len - (off + w) by omega]

private theorem interpBufMem_uninitOpt {Prop_ : Type} (L : IpmLogic Prop_)
    (base : BitVec 64) (n : Nat) :
    interpBufMem L (if n = 0 then [] else [.uninit base n]) = L.ptsToUninit base n := by
  split
  · next h => subst h; simp [interpBufMem, L.ptsToUninit_zero]
  · simp [interpBufMem, interpBufCell, L.sepConj_emp]

private theorem ptsTo_updateBytes {Prop_ : Type} (L : IpmLogic Prop_)
    {base : BitVec 64} {dq : Dfrac} {bs patch : List (BitVec 8)} {off : Nat}
    (hBound : bs.length ≤ 2 ^ 64) (hRange : off + patch.length ≤ bs.length) :
    L.ptsTo base dq (updateBytes bs off patch) =
      L.sepConj (L.ptsTo base dq (bs.take off))
        (L.sepConj (L.ptsTo (base + BitVec.ofNat 64 off) dq patch)
          (L.ptsTo (base + BitVec.ofNat 64 (off + patch.length)) dq
            (bs.drop (off + patch.length)))) := by
  unfold updateBytes
  rw [List.append_assoc]
  have hl0 : (bs.take off).length = off := by simp [List.length_take]; omega
  rw [L.ptsTo_append (by simp only [List.length_append, List.length_drop, hl0]; omega), hl0,
    L.ptsTo_append (by simp only [List.length_drop]; omega), BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem sepConj_pull_mid {Prop_ : Type} (L : IpmLogic Prop_) (A B C P : Prop_) :
    L.sepConj (L.sepConj A (L.sepConj B C)) P =
      L.sepConj B (L.sepConj A (L.sepConj C P)) := by
  rw [L.sepConj_assoc, L.sepConj_assoc, sepConj_swap_l L A B (L.sepConj C P)]

private theorem sepConj_restore_mid {Prop_ : Type} (L : IpmLogic Prop_) (A B C P : Prop_) :
    L.sepConj (L.sepConj A (L.sepConj C P)) B =
      L.sepConj (L.sepConj A (L.sepConj B C)) P := by
  rw [L.sepConj_comm, ← sepConj_pull_mid L A B C P]

private theorem sepConj_uninit_repack {Prop_ : Type} (L : IpmLogic Prop_) (X Y Z W : Prop_) :
    L.sepConj (L.sepConj X (L.sepConj Y Z)) W =
      L.sepConj (L.sepConj (L.sepConj X W) Y) Z := by
  rw [L.sepConj_comm, sepConj_swap_l L W X, ← L.sepConj_assoc, ← L.sepConj_assoc]

/-- Soundness of pure `BufCell.read` into `wpFuncM (.load ...)`. -/
theorem BufCell.read_sound {Prop_ α : Type} (A : V4Arch Prop_) (envCtx : A.EnvCtx)
    (cfg : A.CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    {c : BufCell} {addr : BitVec 64} {w : MemW} {v : Val} {k : Val → FuncM α}
    {P : Prop_} {post : α → Prop_} {tailPost : List Val → Prop_}
    (hRead : c.read addr w = some v)
    (hK : A.logic.Entails (A.logic.sepConj (interpBufCell A.logic c) P)
      (wpFuncM A envCtx cfg onExit post tailPost (k v))) :
    A.logic.Entails (A.logic.sepConj (interpBufCell A.logic c) P)
      (wpFuncM A envCtx cfg onExit post tailPost (.load w addr k)) := by
  let L := A.logic
  cases c with
  | uninit _ _ => simp [BufCell.read] at hRead
  | init base dq bs =>
      simp only [BufCell.read] at hRead
      split at hRead
      · rename_i hCond
        rcases hCond with ⟨hBound, hRange⟩
        injection hRead with hv
        subst hv
        have hSplit := ptsTo_split3 L (base := base) (dq := dq) hBound hRange
        rw [bitvec_add_sub_toNat] at hSplit
        simp only [interpBufCell] at hK ⊢
        rw [hSplit, sepConj_pull_mid L]
        refine wpFuncM_load_ptsTo A envCtx cfg onExit
          (by simp only [List.length_take, List.length_drop]; omega) ?_
        rw [sepConj_restore_mid L, ← hSplit]
        exact hK
      · contradiction

/-- Soundness of pure `BufCell.write` into `wpFuncM (.store ...)`. -/
theorem BufCell.write_sound {Prop_ α : Type} (A : V4Arch Prop_) (envCtx : A.EnvCtx)
    (cfg : A.CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    {c : BufCell} {addr : BitVec 64} {w : MemW} {v : Val} {cs' : List BufCell}
    {k : Unit → FuncM α} {P : Prop_} {post : α → Prop_} {tailPost : List Val → Prop_}
    (hWrite : c.write addr w v = some cs')
    (hK : A.logic.Entails (A.logic.sepConj (interpBufMem A.logic cs') P)
      (wpFuncM A envCtx cfg onExit post tailPost (k ()))) :
    A.logic.Entails (A.logic.sepConj (interpBufCell A.logic c) P)
      (wpFuncM A envCtx cfg onExit post tailPost (.store w addr v k)) := by
  let L := A.logic
  cases c with
  | init base dq bs =>
      simp only [BufCell.write] at hWrite
      split at hWrite
      · rename_i hCond
        rcases hCond with ⟨rfl, hBound, hRange⟩
        injection hWrite with hCs
        subst hCs
        have hSplit := ptsTo_split3 L (base := base) (dq := .full) hBound hRange
        have hEncLen := Val.encodeLE_length w v
        have hUpd := ptsTo_updateBytes L (base := base) (dq := .full) (bs := bs)
          (patch := Val.encodeLE w v) (off := (addr - base).toNat) hBound (by rw [hEncLen]; exact hRange)
        rw [bitvec_add_sub_toNat] at hSplit
        rw [hEncLen, bitvec_add_sub_toNat] at hUpd
        simp only [interpBufCell, interpBufMem, L.sepConj_emp] at hK ⊢
        rw [hSplit, sepConj_pull_mid L]
        refine wpFuncM_store_full A envCtx cfg onExit
          (by simp only [List.length_take, List.length_drop]; omega) ?_
        rw [sepConj_restore_mid L, ← hUpd]
        exact hK
      · contradiction
  | uninit base len =>
      simp only [BufCell.write] at hWrite
      split at hWrite
      · rename_i hCond
        rcases hCond with ⟨hBound, hRange⟩
        injection hWrite with hCs
        subst hCs
        have hSplit := ptsToUninit_split3 L base hBound hRange
        rw [BitVec.ofNat_add, ← BitVec.add_assoc, bitvec_add_sub_toNat] at hSplit
        simp only [interpBufCell]
        rw [hSplit, sepConj_pull_mid L]
        refine wpFuncM_store_uninit A envCtx cfg onExit ?_
        refine L.entails_trans ?_ hK
        simp only [interpBufMem_append, interpBufMem, interpBufCell, L.sepConj_emp,
          interpBufMem_uninitOpt]
        rw [sepConj_uninit_repack L]
        exact L.entails_refl _
      · contradiction

/-- Soundness of reading (and materializing) arbitrary bytes `bs` from an `.uninit base len`
    `BufCell` at offset `off`. -/
theorem BufCell.read_uninit_sound {Prop_ α : Type} (A : V4Arch Prop_) (envCtx : A.EnvCtx)
    (cfg : A.CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    {base addr : BitVec 64} {len off : Nat} {w : MemW} {k : Val → FuncM α}
    {P : Prop_} {post : α → Prop_} {tailPost : List Val → Prop_}
    (hAddr : addr = base + BitVec.ofNat 64 off)
    (hBound : len ≤ 2 ^ 64) (hRange : off + w.bytes ≤ len)
    (hK : ∀ bs : List (BitVec 8), bs.length = w.bytes →
      A.logic.Entails
        (A.logic.sepConj (interpBufMem A.logic (BufCell.uninitMaterialize base len off w bs)) P)
        (wpFuncM A envCtx cfg onExit post tailPost (k (Val.decodeLE w bs)))) :
    A.logic.Entails (A.logic.sepConj (interpBufCell A.logic (.uninit base len)) P)
      (wpFuncM A envCtx cfg onExit post tailPost (.load w addr k)) := by
  let L := A.logic
  subst hAddr
  simp only [interpBufCell]
  rw [ptsToUninit_split3 L base hBound hRange, sepConj_pull_mid L]
  refine wpFuncM_load_uninit A envCtx cfg onExit fun bs hBsLen => ?_
  refine L.entails_trans ?_ (hK bs hBsLen)
  rw [sepConj_uninit_repack L]
  refine L.sepConj_mono ?_ (L.entails_refl P)
  simp only [BufCell.uninitMaterialize, interpBufMem_append, interpBufMem, interpBufCell,
    L.sepConj_emp, beq_iff_eq]
  rw [interpBufMem_uninitOpt L base off]
  have hSuf : interpBufMem L
      (if off + w.bytes = len then []
       else [.uninit (base + BitVec.ofNat 64 (off + w.bytes)) (len - (off + w.bytes))]) =
      L.ptsToUninit (base + BitVec.ofNat 64 (off + w.bytes)) (len - (off + w.bytes)) := by
    split
    · next h => simp [h, interpBufMem, L.ptsToUninit_zero]
    · simp [interpBufMem, interpBufCell, L.sepConj_emp]
  rw [hSuf]
  exact L.entails_refl _

/-! ## 5. O(1) Indexed Zero-SL Execution (`BufFuncMReaches`) -/

/-- Relational, zero-SL execution of a call-free `FuncM α` program over `BufMem`, supporting:
    - O(1) indexed cell reads/writes (`load_at`, `store_at`) without linear overlap proofs
    - Angelic `.uninit` reads (`load_uninit_at`) for uninitialized memory scans. -/
inductive BufFuncMReaches {α : Type} : BufMem → FuncM α → (α → BufMem → Prop) → Prop where
  | ret {m : BufMem} {a : α} {Q : α → BufMem → Prop} (hQ : Q a m) :
      BufFuncMReaches m (.ret a) Q
  | assert {m : BufMem} {cond : Bool} {k : Unit → FuncM α} {Q : α → BufMem → Prop}
      (hC : cond = true) (hK : BufFuncMReaches m (k ()) Q) :
      BufFuncMReaches m (.assert cond k) Q
  | undef {m : BufMem} {ty : Ty} {k : Val → FuncM α} {Q : α → BufMem → Prop}
      (hK : ∀ v : Val, v.ty = ty → BufFuncMReaches m (k v) Q) :
      BufFuncMReaches m (.undef ty k) Q
  | load_at {m : BufMem} {idx : Nat} {c : BufCell} {w : MemW} {addr : BitVec 64} {v : Val}
      {k : Val → FuncM α} {Q : α → BufMem → Prop}
      (hIdx : m[idx]? = some c) (hRd : c.read addr w = some v)
      (hK : BufFuncMReaches m (k v) Q) :
      BufFuncMReaches m (.load w addr k) Q
  | load_uninit_at {m : BufMem} {idx : Nat} {base addr : BitVec 64} {len off : Nat}
      {w : MemW} {k : Val → FuncM α} {Q : α → BufMem → Prop}
      (hIdx : m[idx]? = some (.uninit base len))
      (hAddr : addr = base + BitVec.ofNat 64 off)
      (hBound : len ≤ 2 ^ 64) (hRange : off + w.bytes ≤ len)
      (hK : ∀ bs : List (BitVec 8), bs.length = w.bytes →
        BufFuncMReaches (m.replaceAt idx (BufCell.uninitMaterialize base len off w bs))
          (k (Val.decodeLE w bs)) Q) :
      BufFuncMReaches m (.load w addr k) Q
  | store_at {m : BufMem} {idx : Nat} {c : BufCell} {w : MemW} {addr : BitVec 64} {v : Val}
      {cs' : List BufCell} {k : Unit → FuncM α} {Q : α → BufMem → Prop}
      (hIdx : m[idx]? = some c) (hWr : c.write addr w v = some cs')
      (hK : BufFuncMReaches (m.replaceAt idx cs') (k ()) Q) :
      BufFuncMReaches m (.store w addr v k) Q

theorem BufFuncMReaches.mono {α : Type} {m : BufMem} {prog : FuncM α}
    {Q₁ Q₂ : α → BufMem → Prop}
    (h : BufFuncMReaches m prog Q₁) (hImp : ∀ a m', Q₁ a m' → Q₂ a m') :
    BufFuncMReaches m prog Q₂ := by
  induction h with
  | ret hQ => exact .ret (hImp _ _ hQ)
  | assert hC _ ih => exact .assert hC (ih hImp)
  | undef _ ih => exact .undef fun v hv => ih v hv hImp
  | load_at hIdx hRd _ ih => exact .load_at hIdx hRd (ih hImp)
  | load_uninit_at hIdx hAddr hBound hRange _ ih =>
      exact .load_uninit_at hIdx hAddr hBound hRange fun bs hLen => ih bs hLen hImp
  | store_at hIdx hWr _ ih => exact .store_at hIdx hWr (ih hImp)

/-- One-time soundness of `BufFuncMReaches` into `wpFuncM`: discharges indexed loads/stores and
    angelic `.uninit` reads with zero separation logic inside the body. -/
theorem wpFuncM_of_bufFuncMReaches {Prop_ α : Type} (A : V4Arch Prop_) (envCtx : A.EnvCtx)
    (cfg : A.CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    {m : BufMem} {prog : FuncM α} {Q : α → BufMem → Prop} {F : Prop_}
    {post : α → Prop_} {tailPost : List Val → Prop_}
    (hReach : BufFuncMReaches m prog Q)
    (hPost : ∀ a m', Q a m' →
      A.logic.Entails (A.logic.sepConj (interpBufMem A.logic m') F) (post a)) :
    A.logic.Entails (A.logic.sepConj (interpBufMem A.logic m) F)
      (wpFuncM A envCtx cfg onExit post tailPost prog) := by
  let L := A.logic
  induction hReach with
  | ret hQ => exact hPost _ _ hQ
  | assert hC _ ih =>
      simp only [wpFuncM]
      exact L.pure_sepConj_intro_left hC (ih hPost)
  | undef _ ih =>
      simp only [wpFuncM]
      refine L.sepForallT_intro fun v => L.sepImp_intro ?_
      rw [L.sepConj_comm]
      exact L.pure_sepConj_elim_left fun hTy => ih v hTy hPost
  | @load_at m idx c w addr v k _ hIdx hRd _ ih =>
      rw [interpBufMem_focusAt L m idx hIdx, L.sepConj_assoc]
      refine BufCell.read_sound A envCtx cfg onExit hRd ?_
      rw [← L.sepConj_assoc, ← interpBufMem_focusAt L m idx hIdx]
      exact ih hPost
  | @load_uninit_at m idx base addr len off w k _ hIdx hAddr hBound hRange _ ih =>
      rw [interpBufMem_focusAt L m idx hIdx, L.sepConj_assoc]
      refine BufCell.read_uninit_sound A envCtx cfg onExit hAddr hBound hRange fun bs hBsLen => ?_
      rw [← L.sepConj_assoc, ← interpBufMem_replaceAt L m idx _]
      exact ih bs hBsLen hPost
  | @store_at m idx c w addr v cs' k _ hIdx hWr _ ih =>
      rw [interpBufMem_focusAt L m idx hIdx, L.sepConj_assoc]
      refine BufCell.write_sound A envCtx cfg onExit hWr ?_
      rw [← L.sepConj_assoc, ← interpBufMem_replaceAt L m idx cs']
      exact ih hPost

end ProofLib.Core.V5
