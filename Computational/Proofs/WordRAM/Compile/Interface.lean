/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.MainSecurity.OracleWordRAM
public import Computational.Proofs.IntermediateSpecs.ReductionDsl.Core

/-! # DSL → word-RAM compiler: shared interface (`Repr`, `FrameDiscipline`, `wireEval`, `exprFitsW`). Untrusted. -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Interface

open _root_.MainSecurity (RAMProgram RAMCfg Fits wordsFor unpackWords)
open _root_.ReductionDsl (Sig Ty Var Env Ops Expr Comp Iface GameCodec bits)
open OracleComp OracleSpec

@[expose] def numRegs : Nat := 16
@[expose] def regHp : Fin numRegs := ⟨0, by decide⟩
@[expose] def regFp : Fin numRegs := ⟨1, by decide⟩

@[expose] def cellPtr (mem : Nat → Nat) : Nat → Nat → Nat
  | p, 0 => p
  | p, k + 1 => cellPtr mem (mem (p + 1)) k

@[expose] def trieFind (mem : Nat → Nat) : Nat → Nat → Nat → Option Nat
  | 0, p, _ => if p = 0 then none else some p
  | d + 1, p, i => if p = 0 then none else trieFind mem d (mem (p + if i.testBit d then 1 else 0)) i

@[expose] def triePathBelow (mem : Nat → Nat) (hb hp : Nat) : Nat → Nat → Nat → Prop
  | 0, p, _ => p ≠ 0 → hb ≤ p ∧ p + 1 ≤ hp
  | d + 1, p, i => p ≠ 0 →
      hb ≤ p ∧ p + 2 ≤ hp ∧ triePathBelow mem hb hp d (mem (p + if i.testBit d then 1 else 0)) i

@[expose] def tblWord (w : Nat) (mem : Nat → Nat) (x i : Nat) : Nat :=
  match trieFind mem w (mem (x + 1)) i with
  | none => mem x
  | some b => mem b

@[expose] def BlobAt (w : Nat) (mem : Nat → Nat) (hb hp p : Nat) (bs : List Bool) : Prop :=
  mem p = bs.length ∧ hb ≤ p ∧ p + 1 + wordsFor w bs.length ≤ hp ∧
    unpackWords w mem (p + 1) bs.length = bs

@[expose] def Repr {S : Sig} (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (hb hp : Nat)
    (mem : Nat → Nat) : (t : Ty S) → t.denote → Nat → Prop
  | .base b, v, x => 0 < x ∧ Fits w (enc b v).length ∧ BlobAt w mem hb hp x (enc b v)
  | .unit, _, x => x = 0
  | .bool, v, x => x = if v then 1 else 0
  | .nat, n, x => x = n ∧ Fits w n
  | .opt _, none, x => x = 0
  | .opt t, some a, x => 0 < x ∧ hb ≤ x ∧ x + 1 ≤ hp ∧ Repr w enc hb hp mem t a (mem x)
  | .prod t u, v, x =>
      0 < x ∧ hb ≤ x ∧ x + 2 ≤ hp ∧ Repr w enc hb hp mem t v.1 (mem x) ∧
        Repr w enc hb hp mem u v.2 (mem (x + 1))
  | .sum t _, .inl a, x =>
      0 < x ∧ hb ≤ x ∧ x + 2 ≤ hp ∧ mem x = 0 ∧ Repr w enc hb hp mem t a (mem (x + 1))
  | .sum _ u, .inr b, x =>
      0 < x ∧ hb ≤ x ∧ x + 2 ≤ hp ∧ mem x = 1 ∧ Repr w enc hb hp mem u b (mem (x + 1))
  | .list t, l, x =>
      0 < x ∧ hb ≤ x ∧ x + 2 ≤ hp ∧ mem x = l.length ∧ Fits w l.length ∧
        ∀ k (hk : k < l.length),
          hb ≤ cellPtr mem (mem (x + 1)) k ∧ cellPtr mem (mem (x + 1)) k + 2 ≤ hp ∧
          Repr w enc hb hp mem t (l.get ⟨k, hk⟩) (mem (cellPtr mem (mem (x + 1)) k))
  | .tbl t, m, x =>
      0 < x ∧ hb ≤ x ∧ x + 2 ≤ hp ∧
        ∀ i, Fits w i → triePathBelow mem hb hp w (mem (x + 1)) i ∧
          Repr w enc hb hp mem t (m i) (tblWord w mem x i)

abbrev Slots := List Nat

@[expose] def varIdx {S : Sig} : {Γ : List (Ty S)} → {t : Ty S} → Var Γ t → Nat
  | _, _, .zero => 0
  | _, _, .succ v => varIdx v + 1

@[expose] def FrameRepr {S : Sig} (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (hb hp : Nat)
    (mem : Nat → Nat) (fp : Nat) : {Γ : List (Ty S)} → Env Γ → Slots → Prop
  | [], .nil, _ => True
  | t :: _, .cons v ρ, o :: offs =>
      Repr w enc hb hp mem t v (mem (fp + o)) ∧ FrameRepr w enc hb hp mem fp ρ offs
  | _ :: _, .cons _ _, [] => False

structure Block where
  len : Nat
  code : Nat → RAMProgram numRegs
  len_eq : ∀ o, (code o).length = len

@[expose] def Placed (p : RAMProgram numRegs) (o : Nat) (b : Block) : Prop :=
  ∀ k (hk : k < b.len), p[o + k]? = some ((b.code o)[k]'(by rw [b.len_eq]; exact hk))

@[expose] def FrameDiscipline {S : Sig} (w : Nat) (enc : (b : S.Base) → S.den b → List Bool)
    (t : Ty S) (hb dst room T : Nat) (c : RAMCfg numRegs) (v : t.denote) (c' : RAMCfg numRegs) :
    Prop :=
  let fp := c.data.regs regFp
  let hp := c.data.regs regHp
  let hp' := c'.data.regs regHp
  c'.data.regs regFp = fp ∧ hp ≤ hp' ∧ hp' ≤ hp + T ∧
  Repr w enc hb hp' c'.data.mem t v (c'.data.mem (fp + dst)) ∧
  (∀ a, a < hp → (a < fp + dst ∨ fp + dst + room ≤ a) → c'.data.mem a = c.data.mem a)

section Wire

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

@[expose] def wireSpec (I : Iface S T) : OracleSpec (Σ g : I.Tag, (I.dom g).denote) :=
  fun gx => (I.cod gx.1).denote

@[expose] def wireCoins (I : Iface S T) : QueryImpl unifSpec (OracleComp (unifSpec + wireSpec I)) :=
  fun u => (query (spec := unifSpec + wireSpec I) (.inl u) :
    OracleComp (unifSpec + wireSpec I) (unifSpec.Range u))

@[expose] def wireEval : {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Env Γ →
    OracleComp (unifSpec + wireSpec I) t.denote
  | _, _, .ret e, ρ => pure (e.eval ρ)
  | _, _, .bind c k, ρ => wireEval c ρ >>= fun x => wireEval k (.cons x ρ)
  | _, _, .ite b c d, ρ => if b.eval ρ then wireEval c ρ else wireEval d ρ
  | _, _, .caseOpt e n s, ρ => match e.eval ρ with
    | Option.none => wireEval n ρ
    | Option.some x => wireEval s (.cons x ρ)
  | _, _, .caseSum e l r, ρ => match e.eval ρ with
    | Sum.inl x => wireEval l (.cons x ρ)
    | Sum.inr y => wireEval r (.cons y ρ)
  | _, _, .sample s e, ρ => simulateQ (wireCoins I) (I.smp.samp s (e.eval ρ))
  | _, _, .query g e, ρ =>
    (query (spec := unifSpec + wireSpec I) (.inr ⟨g, e.eval ρ⟩) :
      OracleComp (unifSpec + wireSpec I) (I.cod g).denote)
  | _, _, .iter n e body, ρ => ReductionDsl.iterM (fun a => wireEval body (.cons a ρ)) n (e.eval ρ)
  | _, _, .findM K l p, ρ =>
    ReductionDsl.findML (fun x => wireEval p (.cons x ρ)) ((l.eval ρ).take K)
  | _, _, .anyM K l p, ρ =>
    ReductionDsl.anyML (fun x => wireEval p (.cons x ρ)) ((l.eval ρ).take K)
  | _, _, .mapM K l f, ρ =>
    ReductionDsl.mapML (fun x => wireEval f (.cons x ρ)) ((l.eval ρ).take K)
  | _, _, .consumeFirstM K l p mk, ρ =>
    ReductionDsl.consumeFirstML (fun x => wireEval p (.cons x ρ)) (fun x => mk.eval (.cons x ρ))
      ((l.eval ρ).take K)
  | _, _, .foldM K l z f, ρ =>
    ReductionDsl.foldML (fun x acc => wireEval f (.cons x (.cons acc ρ))) (z.eval ρ)
      ((l.eval ρ).take K)

abbrev AnsPred (I : Iface S T) : Type :=
  ∀ g : I.Tag, (I.dom g).denote → (I.cod g).denote → Prop

open Classical in
@[expose] noncomputable def ansGuard (I : Iface S T) (A : AnsPred I) :
    QueryImpl (unifSpec + wireSpec I) (OptionT (OracleComp (unifSpec + wireSpec I)))
  | .inl u => OptionT.lift (query (spec := unifSpec + wireSpec I) (.inl u) :
      OracleComp (unifSpec + wireSpec I) (unifSpec.Range u))
  | .inr ⟨g, x⟩ => do
      let y ← OptionT.lift (query (spec := unifSpec + wireSpec I) (.inr ⟨g, x⟩) :
        OracleComp (unifSpec + wireSpec I) (I.cod g).denote)
      if A g x y then pure y else failure

@[expose] noncomputable def guardRun (I : Iface S T) (A : AnsPred I) {α : Type}
    (oa : OracleComp (unifSpec + wireSpec I) (Option α)) :
    OracleComp (unifSpec + wireSpec I) (Option α) :=
  (simulateQ (ansGuard I A) oa).run >>= fun o => pure o.join

@[expose] noncomputable def wireEvalA (I : Iface S T) (A : AnsPred I) {Γ : List (Ty S)} {t : Ty S}
    (cm : Comp O I Γ t) (ρ : Env Γ) : OracleComp (unifSpec + wireSpec I) (Option t.denote) :=
  (simulateQ (ansGuard I A) (wireEval cm ρ)).run

@[expose] def gsupp (I : Iface S T) (A : AnsPred I) {α : Type}
    (oa : OracleComp (unifSpec + wireSpec I) α) : Set α :=
  {x | some x ∈ support (simulateQ (ansGuard I A) oa).run}

@[expose] def wireBridge (I : Iface S T) : QueryImpl (unifSpec + wireSpec I) (OracleComp T)
  | .inl n => I.fwdU n
  | .inr ⟨g, x⟩ => I.dec g x <$> (liftM (T.query (I.enc g x)) : OracleComp T _)

@[expose] def WireBridgeSound (I : Iface S T) (O : Ops S) : Prop :=
  ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ρ : Env Γ),
    simulateQ (wireBridge I) (wireEval c ρ) = c.eval ρ

end Wire

section Fits

variable {S : Sig} {O : Ops S}

@[expose] def ValFitsW (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) :
    (t : Ty S) → t.denote → Prop
  | .base b, v => Fits w (enc b v).length
  | .unit, _ | .bool, _ | .opt _, none => True
  | .nat, n => Fits w n
  | .opt t, some a => ValFitsW w enc t a
  | .prod t u, v => ValFitsW w enc t v.1 ∧ ValFitsW w enc u v.2
  | .sum t _, .inl a => ValFitsW w enc t a
  | .sum _ u, .inr b => ValFitsW w enc u b
  | .list t, l => Fits w l.length ∧ ∀ x ∈ l, ValFitsW w enc t x
  | .tbl t, m => ∀ i, Fits w i → ValFitsW w enc t (m i)

@[expose] def EnvFitsW (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) :
    {Γ : List (Ty S)} → Env Γ → Prop
  | [], .nil => True
  | t :: _, .cons v ρ => ValFitsW w enc t v ∧ EnvFitsW w enc ρ

@[expose] def opFitsK : Nat := 16

@[expose] def exprFitsW (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) :
    {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Env Γ → Prop
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .none, _ | _, _, .nil, _ => True
  | _, _, .nat n, _ => Fits w n
  | _, _, .add a b, ρ => exprFitsW w enc a ρ ∧ exprFitsW w enc b ρ ∧ Fits w (a.eval ρ + b.eval ρ)
  | _, _, .sub a b, ρ | _, _, .lt a b, ρ | _, _, .eqN a b, ρ | _, _, .and a b, ρ
  | _, _, .pair a b, ρ | _, _, .take a b, ρ | _, _, .tget a b, ρ =>
      exprFitsW w enc a ρ ∧ exprFitsW w enc b ρ
  | _, _, .mulK k a, ρ => Fits w k ∧ exprFitsW w enc a ρ ∧ Fits w (k * a.eval ρ)
  | _, _, .divK k a, ρ | _, _, .modK k a, ρ => Fits w k ∧ exprFitsW w enc a ρ
  | _, _, .not a, ρ | _, _, .fst a, ρ | _, _, .snd a, ρ | _, _, .inl a, ρ | _, _, .inr a, ρ
  | _, _, .some a, ρ | _, _, .len a, ρ | _, _, .tconst a, ρ => exprFitsW w enc a ρ
  | _, _, .ite c a b, ρ =>
      exprFitsW w enc c ρ ∧ (if c.eval ρ then exprFitsW w enc a ρ else exprFitsW w enc b ρ)
  | _, _, .caseOpt e n s, ρ => exprFitsW w enc e ρ ∧ match e.eval ρ with
    | Option.none => exprFitsW w enc n ρ
    | Option.some x => exprFitsW w enc s (.cons x ρ)
  | _, _, .caseSum e l r, ρ => exprFitsW w enc e ρ ∧ match e.eval ρ with
    | Sum.inl x => exprFitsW w enc l (.cons x ρ)
    | Sum.inr y => exprFitsW w enc r (.cons y ρ)
  | _, _, .letE e b, ρ => exprFitsW w enc e ρ ∧ exprFitsW w enc b (.cons (e.eval ρ) ρ)
  | _, _, .op o a, ρ => exprFitsW w enc a ρ ∧ ValFitsW w enc (O.cod o) (O.eval o (a.eval ρ)) ∧
      Fits w (opFitsK * w * (O.ioW o (a.eval ρ) + 1))
  | _, _, .cons x l, ρ =>
      exprFitsW w enc x ρ ∧ exprFitsW w enc l ρ ∧ Fits w ((l.eval ρ).length + 1)
  | _, _, .appendL K a b, ρ => Fits w K ∧ exprFitsW w enc a ρ ∧ exprFitsW w enc b ρ
  | _, _, .findB K l p, ρ | _, _, .anyB K l p, ρ | _, _, .mapB K l p, ρ =>
      Fits w K ∧ exprFitsW w enc l ρ ∧ ∀ x ∈ (l.eval ρ).take K, exprFitsW w enc p (.cons x ρ)
  | _, _, .foldrB K l z f, ρ => Fits w K ∧ exprFitsW w enc l ρ ∧ exprFitsW w enc z ρ ∧
      ∀ (j : Nat) (x : _), ((l.eval ρ).take K)[j]? = some x →
        exprFitsW w enc f (.cons x (.cons
          ((((l.eval ρ).take K).drop (j + 1)).foldr (fun y acc => f.eval (.cons y (.cons acc ρ)))
            (z.eval ρ)) ρ))
  | _, _, .tset m i a, ρ => exprFitsW w enc m ρ ∧ exprFitsW w enc i ρ ∧ exprFitsW w enc a ρ

end Fits

section Size

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

@[expose] def exprSize : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Nat
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .none | _, _, .nil => 1
  | _, _, .nat n => 1 + bits n
  | _, _, .mulK k a | _, _, .divK k a | _, _, .modK k a => 1 + bits k + exprSize a
  | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a
  | _, _, .op _ a | _, _, .len a | _, _, .tconst a => 1 + exprSize a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .letE a b | _, _, .cons a b | _, _, .take a b | _, _, .tget a b =>
      1 + exprSize a + exprSize b
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b =>
      1 + exprSize c + exprSize a + exprSize b
  | _, _, .appendL K a b | _, _, .findB K a b | _, _, .anyB K a b | _, _, .mapB K a b =>
      1 + bits K + exprSize a + exprSize b
  | _, _, .foldrB K l z f => 1 + bits K + exprSize l + exprSize z + exprSize f

@[expose] def compSize : {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Nat
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => 1 + exprSize e
  | _, _, .bind c k => 1 + compSize c + compSize k
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
      1 + exprSize b + compSize c + compSize d
  | _, _, .iter n e b | _, _, .findM n e b | _, _, .anyM n e b | _, _, .mapM n e b =>
      1 + bits n + exprSize e + compSize b
  | _, _, .consumeFirstM K l p mk => 1 + bits K + exprSize l + compSize p + exprSize mk
  | _, _, .foldM K l z f => 1 + bits K + exprSize l + exprSize z + compSize f

end Size

end Computational.Proofs.WordRAM.Compile.Interface
