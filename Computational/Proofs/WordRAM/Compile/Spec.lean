/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Interface  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.RamLib.Spec

/-! # DSL → word-RAM compiler: block contracts (`FramePre`, `ExprOK`, `compFitsW`, `CompOK`). Untrusted. -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Spec

open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg Fits)
open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Iface)
open RamLib.Spec (BlockSpec)
open Interface (numRegs regHp regFp Slots FrameRepr Repr FrameDiscipline EnvFitsW ValFitsW
  exprFitsW wireSpec wireEval AnsPred guardRun wireEvalA gsupp)
open OracleComp OracleSpec

variable {S : Sig}

/-- Frame/heap precondition shared by expression and computation blocks. -/
@[expose] def FramePre (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) {Γ : List (Ty S)}
    (ρ : Env Γ) (offs : Slots) (hb dst room head : Nat) (c : RAMCfg numRegs) : Prop :=
  let fp := c.data.regs regFp
  let hp := c.data.regs regHp
  FrameRepr w enc hb hp c.data.mem fp ρ offs ∧ (∀ o ∈ offs, o < dst) ∧ 0 < hb ∧
  fp + dst + room ≤ hb ∧ hb ≤ hp ∧ Fits w (hp + head) ∧ EnvFitsW w enc ρ

/-- Expression block contract. -/
@[expose] def ExprOK (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    {O : Ops S} {Γ : List (Ty S)} {t : Ty S} (p : RAMProgram numRegs) (o len : Nat)
    (e : Expr O Γ t) (offs : Slots) (dst room : Nat) (time : Env Γ → Nat) : Prop :=
  ∀ (ρ : Env Γ) (hb : Nat) {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)],
  ∃ g : RAMCfg numRegs → RAMCfg numRegs,
    BlockSpec (spec := spec) w M p o len
      (fun c => FramePre w enc ρ offs hb dst room (time ρ) c ∧ exprFitsW w enc e ρ)
      (fun c c' => c' = g c ∧ c'.queries = c.queries ∧
        FrameDiscipline w enc t hb dst room (time ρ) c (e.eval ρ) c')
      (time ρ) (fun c => pure (some (g c)))

section CompSec

variable {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

/-- `NatsFit` for a computation at `ρ` under answer predicate `A`. -/
@[expose] def compFitsW (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I) :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Env Γ → Prop
  | _, _, .ret e, ρ => exprFitsW w enc e ρ
  | _, _, .bind c k, ρ => compFitsW w enc A c ρ ∧
      ∀ x ∈ gsupp I A (wireEval c ρ), ValFitsW w enc _ x ∧ compFitsW w enc A k (.cons x ρ)
  | _, _, .ite b c d, ρ =>
      exprFitsW w enc b ρ ∧ (if b.eval ρ then compFitsW w enc A c ρ else compFitsW w enc A d ρ)
  | _, _, .caseOpt e n s, ρ => exprFitsW w enc e ρ ∧ match e.eval ρ with
    | Option.none => compFitsW w enc A n ρ
    | Option.some x => compFitsW w enc A s (.cons x ρ)
  | _, _, .caseSum e l r, ρ => exprFitsW w enc e ρ ∧ match e.eval ρ with
    | Sum.inl x => compFitsW w enc A l (.cons x ρ)
    | Sum.inr y => compFitsW w enc A r (.cons y ρ)
  | _, _, .sample s e, ρ => exprFitsW w enc e ρ ∧
      ∀ x ∈ support (I.smp.samp s (e.eval ρ)), ValFitsW w enc (I.smp.sTy s) x
  | _, _, .query g e, ρ => exprFitsW w enc e ρ ∧ ∀ y, A g (e.eval ρ) y → ValFitsW w enc _ y
  | _, _, .iter n e body, ρ => Fits w n ∧ exprFitsW w enc e ρ ∧
      ∀ j < n, ∀ a ∈ gsupp I A (ReductionDsl.iterM (fun a => wireEval body (.cons a ρ)) j (e.eval ρ)),
        ValFitsW w enc _ a ∧ compFitsW w enc A body (.cons a ρ)
  | _, _, .findM K l p, ρ => Fits w K ∧ exprFitsW w enc l ρ ∧
      ∀ x ∈ (l.eval ρ).take K, compFitsW w enc A p (.cons x ρ)
  | _, _, .anyM K l p, ρ => Fits w K ∧ exprFitsW w enc l ρ ∧
      ∀ x ∈ (l.eval ρ).take K, compFitsW w enc A p (.cons x ρ)
  | _, _, .mapM K l f, ρ => Fits w K ∧ exprFitsW w enc l ρ ∧
      ∀ x ∈ (l.eval ρ).take K, compFitsW w enc A f (.cons x ρ)
  | _, _, .consumeFirstM K l p mk, ρ => Fits w K ∧ exprFitsW w enc l ρ ∧
      ∀ x ∈ (l.eval ρ).take K, compFitsW w enc A p (.cons x ρ) ∧ exprFitsW w enc mk (.cons x ρ)
  | _, _, .foldM K l z f, ρ => Fits w K ∧ exprFitsW w enc l ρ ∧ exprFitsW w enc z ρ ∧
      ∀ j < K, ∀ (x : _), (l.eval ρ)[j]? = some x →
        ∀ acc ∈ gsupp I A (ReductionDsl.foldML (fun x acc => wireEval f (.cons x (.cons acc ρ)))
            (z.eval ρ) ((l.eval ρ).take j)),
          ValFitsW w enc _ acc ∧ compFitsW w enc A f (.cons x (.cons acc ρ))

/-- Computation block contract under answer predicate `A`. -/
@[expose] def CompOK (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {Γ : List (Ty S)} {t : Ty S} (p : RAMProgram numRegs) (o len : Nat) (cm : Comp O I Γ t)
    (offs : Slots) (dst room : Nat) (time : Env Γ → Nat) : Prop :=
  ∀ (ρ : Env Γ) (hb : Nat),
  ∃ F : RAMCfg numRegs → OracleComp (unifSpec + wireSpec I) (Option (t.denote × RAMCfg numRegs)),
    (∀ c, Option.map Prod.fst <$> guardRun I A (F c) = wireEvalA I A cm ρ) ∧
    (∀ c, FramePre w enc ρ offs hb dst room (time ρ) c ∧ compFitsW w enc A cm ρ →
      ∀ v c', some (v, c') ∈ support (F c) →
        FrameDiscipline w enc t hb dst room (time ρ) c v c') ∧
    BlockSpec (spec := wireSpec I) w M p o len
      (fun c => FramePre w enc ρ offs hb dst room (time ρ) c ∧ compFitsW w enc A cm ρ)
      (fun c c' => ∃ v, some (v, c') ∈ support (F c) ∧
        FrameDiscipline w enc t hb dst room (time ρ) c v c')
      (time ρ) (fun c => Option.map Prod.snd <$> F c)

end CompSec

end Computational.Proofs.WordRAM.Compile.Spec
