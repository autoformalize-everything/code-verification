/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.DynSites  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCoreKReach  -- proof-setup: allow-public-import
public import Computational.Specifications.MainSecurity.RAMCore  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCanonDomShort  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.PqDynSites
import Computational.Proofs.WordRAM.Compile.Templates.BytesLt

/-!
# Reflective `dynX` Evaluator for `Auth.msgk` (`#18 PQ-AU-SIM-mk`) (`AuthMkSimDynXEval`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).

1. `dynX_reSampC_eq`: the run-local site sum of `reSampC (pqBaseSampFn w _) c` under the tight table
   `auMkTightSiteD` equals that of `c` over raw `pqPrfMkIface` under `auMkRawTightSiteD`.
2. A generic, kernel-computable **abstract evaluator** `evalExprDXG` / `evalCompDXG` over value
   *shapes* `BShp` (linear byte-length / nat bounds `c + kq * L`) and symbolic fuel polynomials
   `FuelPoly`, parametric in operator / sampler / query hooks; loops consume symbolic cap tags
   `LoopCapTag` (matched against the syntactic loop bounds `compLoopCaps`).
3. Soundness `evalCompDXG_sound` (in `AuthMkSimDynXSound`; hooks in `AuthMkSimDynXHooks`): on success the evaluator's polynomial bounds `dynX` and its output
   shape covers every reachable value. No cap hypothesis, linear in the single scalar `L`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec)
open _root_.ReductionDsl (AtomicSort Comp Env Expr Iface Ty Var pqAtomicOps pqAtomicSig iterM
  foldML)
open _root_.SignalPqxdh.Costed (pqPrfMkIface)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqPrfMkAnsBridge)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auPrfMkCapG)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlHeightCap)

/-! ## §1. Raw (pre-`reSampC`) site table -/

/-- Raw query weight. -/
@[expose] def auMkRawBitsQ (w : ℕ) (g : pqPrfMkIface.Tag) (x : (pqPrfMkIface.dom g).denote) : ℕ :=
  49 * (BitCodec.encode (pqPrfMkAnsBridge.toQ g x)).length + 68 * auPrfMkCapG authAnsCap g + w + 14306

/-- Raw tight site table: exact `(pqAuthEMF w).opX`, samplers `6`, queries `auMkRawBitsQ`. -/
@[expose] def auMkRawTightSiteD (w : ℕ) : SiteD pqAtomicOps pqPrfMkIface :=
  ⟨(pqAuthEMF w).opX, fun _ _ => 6, auMkRawBitsQ w⟩

/-! ## §2. Shapes, fuel polynomials and cap tags -/

/-- Linear bound `c + kq * L`. -/
structure BLin where
  c : ℕ
  kq : ℕ
  deriving DecidableEq, Repr

@[expose] def BLin.eval (L : ℕ) (b : BLin) : ℕ := b.c + b.kq * L

@[expose] def BLin.max (a b : BLin) : BLin := ⟨Nat.max a.c b.c, Nat.max a.kq b.kq⟩

@[expose] def BLin.add (a b : BLin) : BLin := ⟨a.c + b.c, a.kq + b.kq⟩

@[expose] def BLin.le (a b : BLin) : Bool := decide (a.c ≤ b.c) && decide (a.kq ≤ b.kq)

/-- Value shapes: a `BLin` length bound on every base value (only meaningful on byte sorts), an
optional `BLin` bound on naturals, structural on composite types (element shape on lists/tables,
inner shape on options). -/
@[reducible, expose] def BShp : Ty pqAtomicSig → Type
  | .base _ => BLin
  | .nat => Option BLin
  | .prod t u | .sum t u => BShp t × BShp u
  | .opt t | .list t | .tbl t => BShp t
  | .unit | .bool => Unit

/-- Base-value shape predicate (byte lengths only). -/
@[expose] def baseOK (L : ℕ) : (b : AtomicSort) → BLin → (pqAtomicSig.den b) → Prop
  | .pbytes _, s, x => x.length ≤ s.eval L
  | .bytes _, s, x => x.length ≤ s.eval L
  | _, _, _ => True

@[expose] def natOK (L : ℕ) : Option BLin → ℕ → Prop
  | some b, n => n ≤ b.eval L
  | none, _ => True

@[expose] def BShpOK (L : ℕ) : (t : Ty pqAtomicSig) → BShp t → t.denote → Prop
  | .base b, s, x => baseOK L b s x
  | .unit, _, _ => True
  | .bool, _, _ => True
  | .nat, s, n => natOK L s n
  | .opt t, s, x => ∀ v, x = some v → BShpOK L t s v
  | .prod t u, s, x => BShpOK L t s.1 x.1 ∧ BShpOK L u s.2 x.2
  | .sum t u, s, x => (∀ a, x = .inl a → BShpOK L t s.1 a) ∧ (∀ b, x = .inr b → BShpOK L u s.2 b)
  | .list t, s, xs => ∀ x ∈ xs, BShpOK L t s x
  | .tbl t, s, f => ∀ i, BShpOK L t s (f i)

@[expose] def natJoin : Option BLin → Option BLin → Option BLin
  | some a, some b => some (a.max b)
  | _, _ => none

@[expose] def natLe : Option BLin → Option BLin → Bool
  | _, none => true
  | some a, some b => a.le b
  | none, some _ => false

/-- Least shape (identity for `join`). -/
@[expose] def BShp.bot : (t : Ty pqAtomicSig) → BShp t
  | .base _ => ⟨0, 0⟩
  | .nat => some ⟨0, 0⟩
  | .prod t u | .sum t u => (BShp.bot t, BShp.bot u)
  | .opt t | .list t | .tbl t => BShp.bot t
  | .unit | .bool => ()

/-- Shape join (covers both arguments). -/
@[expose] def BShp.join : (t : Ty pqAtomicSig) → BShp t → BShp t → BShp t
  | .base _, a, b => BLin.max a b
  | .nat, a, b => natJoin a b
  | .prod t u, a, b => (BShp.join t a.1 b.1, BShp.join u a.2 b.2)
  | .sum t u, a, b => (BShp.join t a.1 b.1, BShp.join u a.2 b.2)
  | .opt t, a, b => BShp.join t a b
  | .list t, a, b => BShp.join t a b
  | .tbl t, a, b => BShp.join t a b
  | .unit, _, _ => ()
  | .bool, _, _ => ()

/-- Decidable shape order (`a ≤ b` ⇒ every `a`-value is a `b`-value). -/
@[expose] def BShp.le : (t : Ty pqAtomicSig) → BShp t → BShp t → Bool
  | .base _, a, b => BLin.le a b
  | .nat, a, b => natLe a b
  | .prod t u, a, b => BShp.le t a.1 b.1 && BShp.le u a.2 b.2
  | .sum t u, a, b => BShp.le t a.1 b.1 && BShp.le u a.2 b.2
  | .opt t, a, b => BShp.le t a b
  | .list t, a, b => BShp.le t a b
  | .tbl t, a, b => BShp.le t a b
  | .unit, _, _ => true
  | .bool, _, _ => true

/-- Environment of shapes. -/
inductive EnvBShp : List (Ty pqAtomicSig) → Type
  | nil : EnvBShp []
  | cons {t : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)} : BShp t → EnvBShp Γ → EnvBShp (t :: Γ)

@[expose] def EnvBShp.get : {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} → EnvBShp Γ →
    Var Γ t → BShp t
  | _, _, .cons s _, .zero => s
  | _, _, .cons _ sh, .succ v => EnvBShp.get sh v

@[expose] def EnvBShpOK (L : ℕ) : {Γ : List (Ty pqAtomicSig)} → EnvBShp Γ → Env Γ → Prop
  | _, .nil, _ => True
  | _, .cons s sh, .cons x ρ => BShpOK L _ s x ∧ EnvBShpOK L sh ρ

/-- Symbolic fuel polynomial. -/
structure FuelPoly where
  c : ℕ
  kOn : ℕ
  kOn2 : ℕ
  kDh : ℕ
  kDh2 : ℕ
  kRo : ℕ
  kH : ℕ
  kL : ℕ
  kHL : ℕ
  /-- coefficient of `K_on · L` (a `kOn`-bounded loop over an `L`-linear body) -/
  kOnL : ℕ
  /-- coefficient of `M_dh · L` (a `kDh`/`kDh4`-bounded loop over an `L`-linear body) -/
  kDhL : ℕ
  deriving DecidableEq, Repr

@[expose] def FuelPoly.eval (F : AuthKindFuels) (M_dh L : ℕ) (p : FuelPoly) : ℕ :=
  p.c + p.kOn * F.K_on + p.kOn2 * (F.K_on * F.K_on) + p.kDh * M_dh + p.kDh2 * (M_dh * M_dh) +
    p.kRo * F.K_ro + p.kH * avlHeightCap F.K_cap + p.kL * L + p.kHL * (avlHeightCap F.K_cap * L) +
    p.kOnL * (F.K_on * L) + p.kDhL * (M_dh * L)

@[expose] def FuelPoly.zero : FuelPoly := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

@[expose] def FuelPoly.const (n : ℕ) : FuelPoly := ⟨n, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

@[expose] def FuelPoly.add (p q : FuelPoly) : FuelPoly :=
  ⟨p.c + q.c, p.kOn + q.kOn, p.kOn2 + q.kOn2, p.kDh + q.kDh, p.kDh2 + q.kDh2, p.kRo + q.kRo,
    p.kH + q.kH, p.kL + q.kL, p.kHL + q.kHL, p.kOnL + q.kOnL, p.kDhL + q.kDhL⟩

@[expose] def FuelPoly.max (p q : FuelPoly) : FuelPoly :=
  ⟨Nat.max p.c q.c, Nat.max p.kOn q.kOn, Nat.max p.kOn2 q.kOn2, Nat.max p.kDh q.kDh,
    Nat.max p.kDh2 q.kDh2, Nat.max p.kRo q.kRo, Nat.max p.kH q.kH, Nat.max p.kL q.kL,
    Nat.max p.kHL q.kHL, Nat.max p.kOnL q.kOnL, Nat.max p.kDhL q.kDhL⟩

@[expose] def FuelPoly.smul (k : ℕ) (p : FuelPoly) : FuelPoly :=
  ⟨k * p.c, k * p.kOn, k * p.kOn2, k * p.kDh, k * p.kDh2, k * p.kRo, k * p.kH, k * p.kL, k * p.kHL,
    k * p.kOnL, k * p.kDhL⟩

/-- Symbolic loop-bound tags. -/
inductive LoopCapTag
  | const (k : ℕ) | kOn | kDh | kDh4 | kRo | hCap
  deriving DecidableEq, Repr

@[expose] def LoopCapTag.ok (F : AuthKindFuels) (M_dh K : ℕ) : LoopCapTag → Prop
  | .const k => K ≤ k
  | .kOn => K ≤ F.K_on
  | .kDh => K ≤ M_dh
  | .kDh4 => K ≤ 4 * M_dh
  | .kRo => K ≤ F.K_ro
  | .hCap => K ≤ avlHeightCap F.K_cap

/-- `K · p` as a fuel polynomial, for `K` bounded by the tag (`none` if not representable). -/
@[expose] def FuelPoly.mulTag : LoopCapTag → FuelPoly → Option FuelPoly
  | .const k, p => some (p.smul k)
  | .kOn, p =>
    if p.kOn2 == 0 && p.kDh == 0 && p.kDh2 == 0 && p.kRo == 0 && p.kH == 0 && p.kHL == 0 &&
        p.kOnL == 0 && p.kDhL == 0 then
      some ⟨0, p.c, p.kOn, 0, 0, 0, 0, 0, 0, p.kL, 0⟩ else none
  | .kDh, p =>
    if p.kOn == 0 && p.kOn2 == 0 && p.kDh2 == 0 && p.kRo == 0 && p.kH == 0 && p.kHL == 0 &&
        p.kOnL == 0 && p.kDhL == 0 then
      some ⟨0, 0, 0, p.c, p.kDh, 0, 0, 0, 0, 0, p.kL⟩ else none
  | .kDh4, p =>
    if p.kOn == 0 && p.kOn2 == 0 && p.kDh2 == 0 && p.kRo == 0 && p.kH == 0 && p.kHL == 0 &&
        p.kOnL == 0 && p.kDhL == 0 then
      some ⟨0, 0, 0, 4 * p.c, 4 * p.kDh, 0, 0, 0, 0, 0, 4 * p.kL⟩ else none
  | .kRo, p =>
    if p.kOn == 0 && p.kOn2 == 0 && p.kDh == 0 && p.kDh2 == 0 && p.kRo == 0 && p.kH == 0 &&
        p.kL == 0 && p.kHL == 0 && p.kOnL == 0 && p.kDhL == 0 then
      some ⟨0, 0, 0, 0, 0, p.c, 0, 0, 0, 0, 0⟩ else none
  | .hCap, p =>
    if p.kOn == 0 && p.kOn2 == 0 && p.kDh == 0 && p.kDh2 == 0 && p.kRo == 0 && p.kH == 0 &&
        p.kHL == 0 && p.kOnL == 0 && p.kDhL == 0 then
      some ⟨0, 0, 0, 0, 0, 0, p.c, 0, p.kL, 0, 0⟩ else none

/-- Pop one cap tag. -/
@[expose] def popCap : List LoopCapTag → Option (LoopCapTag × List LoopCapTag)
  | [] => none
  | t :: ts => some (t, ts)

@[expose] def guardB (b : Bool) : Option Unit := if b then some () else none

/-! ## §3. Syntactic loop bounds (DFS pre-order) -/

/-- Syntactic loop bounds of an expression, DFS pre-order (a loop's own bound first). -/
@[expose] def exprLoopCaps : {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    Expr pqAtomicOps Γ t → List ℕ
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => []
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .letE a b | _, _, .tget a b => exprLoopCaps a ++ exprLoopCaps b
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .op _ a | _, _, .len a
  | _, _, .tconst a => exprLoopCaps a
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .tset a b c =>
    exprLoopCaps a ++ exprLoopCaps b ++ exprLoopCaps c
  | _, _, .findB K l p | _, _, .anyB K l p | _, _, .mapB K l p =>
    K :: (exprLoopCaps l ++ exprLoopCaps p)
  | _, _, .foldrB K l z f => K :: (exprLoopCaps l ++ exprLoopCaps z ++ exprLoopCaps f)

variable {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}

/-- Syntactic loop bounds of a computation, DFS pre-order. -/
@[expose] def compLoopCaps : {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    Comp pqAtomicOps I Γ t → List ℕ
  | _, _, .ret e => exprLoopCaps e
  | _, _, .bind c k => compLoopCaps c ++ compLoopCaps k
  | _, _, .ite b c d => exprLoopCaps b ++ compLoopCaps c ++ compLoopCaps d
  | _, _, .caseOpt e n s => exprLoopCaps e ++ compLoopCaps n ++ compLoopCaps s
  | _, _, .caseSum e l r => exprLoopCaps e ++ compLoopCaps l ++ compLoopCaps r
  | _, _, .sample _ e => exprLoopCaps e
  | _, _, .query _ e => exprLoopCaps e
  | _, _, .iter n e body => n :: (exprLoopCaps e ++ compLoopCaps body)
  | _, _, .findM K l p | _, _, .anyM K l p => K :: (exprLoopCaps l ++ compLoopCaps p)
  | _, _, .mapM K l f => K :: (exprLoopCaps l ++ compLoopCaps f)
  | _, _, .consumeFirstM K l p mk => K :: (exprLoopCaps l ++ compLoopCaps p ++ exprLoopCaps mk)
  | _, _, .foldM K l z f => K :: (exprLoopCaps l ++ exprLoopCaps z ++ compLoopCaps f)

/-! ## §4. The abstract evaluator -/

/-- Operator hook: charge and output shape of `o` on an argument of the given shape. -/
abbrev OpHook : Type :=
  (o : pqAtomicOps.Op) → BShp (pqAtomicOps.dom o) → Option (FuelPoly × BShp (pqAtomicOps.cod o))

/-- Sampler / query hooks. -/
structure CompHooks (I : Iface pqAtomicSig T) where
  sOut : (s : I.smp.Samp) → BShp (I.smp.sDom s) → Option (FuelPoly × BShp (I.smp.sTy s))
  qOut : (g : I.Tag) → BShp (I.dom g) → Option (FuelPoly × BShp (I.cod g))

@[expose] def natAdd : Option BLin → Option BLin → Option BLin
  | some a, some b => some (a.add b)
  | _, _ => none

@[expose] def natMulK (k : ℕ) : Option BLin → Option BLin
  | some a => some ⟨k * a.c, k * a.kq⟩
  | none => none

/-- Result of the evaluator: fuel, output shape, remaining cap tags. -/
abbrev DXRes (t : Ty pqAtomicSig) : Type := FuelPoly × BShp t × List LoopCapTag

/-- **Abstract expression evaluator.** -/
@[expose] def evalExprDXG (H : OpHook) : {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    List LoopCapTag → EnvBShp Γ → Expr pqAtomicOps Γ t → Option (DXRes t)
  | _, _, cs, sh, .var v => some (.zero, sh.get v, cs)
  | _, _, cs, _, .unit => some (.zero, (), cs)
  | _, _, cs, _, .bool _ => some (.zero, (), cs)
  | _, _, cs, _, .nat n => some (.zero, some ⟨n, 0⟩, cs)
  | _, _, cs, sh, .add a b =>
    (evalExprDXG H cs sh a).bind fun ra => (evalExprDXG H ra.2.2 sh b).bind fun rb =>
      some (ra.1.add rb.1, natAdd ra.2.1 rb.2.1, rb.2.2)
  | _, _, cs, sh, .sub a b =>
    (evalExprDXG H cs sh a).bind fun ra => (evalExprDXG H ra.2.2 sh b).bind fun rb =>
      some (ra.1.add rb.1, ra.2.1, rb.2.2)
  | _, _, cs, sh, .mulK k a =>
    (evalExprDXG H cs sh a).bind fun ra => some (ra.1, natMulK k ra.2.1, ra.2.2)
  | _, _, cs, sh, .divK _ a =>
    (evalExprDXG H cs sh a).bind fun ra => some (ra.1, ra.2.1, ra.2.2)
  | _, _, cs, sh, .modK _ a =>
    (evalExprDXG H cs sh a).bind fun ra => some (ra.1, ra.2.1, ra.2.2)
  | _, _, cs, sh, .lt a b | _, _, cs, sh, .eqN a b | _, _, cs, sh, .and a b =>
    (evalExprDXG H cs sh a).bind fun ra => (evalExprDXG H ra.2.2 sh b).bind fun rb =>
      some (ra.1.add rb.1, (), rb.2.2)
  | _, _, cs, sh, .not a => (evalExprDXG H cs sh a).bind fun ra => some (ra.1, (), ra.2.2)
  | _, t, cs, sh, .ite c a b =>
    (evalExprDXG H cs sh c).bind fun rc => (evalExprDXG H rc.2.2 sh a).bind fun ra =>
      (evalExprDXG H ra.2.2 sh b).bind fun rb =>
        some (rc.1.add (ra.1.max rb.1), BShp.join t ra.2.1 rb.2.1, rb.2.2)
  | _, _, cs, sh, .pair a b =>
    (evalExprDXG H cs sh a).bind fun ra => (evalExprDXG H ra.2.2 sh b).bind fun rb =>
      some (ra.1.add rb.1, (ra.2.1, rb.2.1), rb.2.2)
  | _, _, cs, sh, .fst a => (evalExprDXG H cs sh a).bind fun ra => some (ra.1, ra.2.1.1, ra.2.2)
  | _, _, cs, sh, .snd a => (evalExprDXG H cs sh a).bind fun ra => some (ra.1, ra.2.1.2, ra.2.2)
  | _, .sum _ u, cs, sh, .inl a =>
    (evalExprDXG H cs sh a).bind fun ra => some (ra.1, (ra.2.1, BShp.bot u), ra.2.2)
  | _, .sum t _, cs, sh, .inr a =>
    (evalExprDXG H cs sh a).bind fun ra => some (ra.1, (BShp.bot t, ra.2.1), ra.2.2)
  | _, .opt t, cs, _, .none => some (.zero, BShp.bot t, cs)
  | _, _, cs, sh, .some a => (evalExprDXG H cs sh a).bind fun ra => some (ra.1, ra.2.1, ra.2.2)
  | _, u, cs, sh, .caseOpt (t := a) e n s =>
    (evalExprDXG H cs sh e).bind fun re => (evalExprDXG H re.2.2 sh n).bind fun rn =>
      (evalExprDXG H rn.2.2 (@EnvBShp.cons a _ re.2.1 sh) s).bind fun rs =>
        some (re.1.add (rn.1.max rs.1), BShp.join u rn.2.1 rs.2.1, rs.2.2)
  | _, v, cs, sh, .caseSum e l r =>
    (evalExprDXG H cs sh e).bind fun re => (evalExprDXG H re.2.2 (.cons re.2.1.1 sh) l).bind
      fun rl => (evalExprDXG H rl.2.2 (.cons re.2.1.2 sh) r).bind fun rr =>
        some (re.1.add (rl.1.max rr.1), BShp.join v rl.2.1 rr.2.1, rr.2.2)
  | _, _, cs, sh, .letE x b =>
    (evalExprDXG H cs sh x).bind fun rx => (evalExprDXG H rx.2.2 (.cons rx.2.1 sh) b).bind
      fun rb => some (rx.1.add rb.1, rb.2.1, rb.2.2)
  | _, _, cs, sh, .op o a =>
    (evalExprDXG H cs sh a).bind fun ra => (H o ra.2.1).bind fun ro =>
      some (ra.1.add ro.1, ro.2, ra.2.2)
  | _, .list t, cs, _, .nil => some (.zero, BShp.bot t, cs)
  | _, .list t, cs, sh, .cons x l =>
    (evalExprDXG H cs sh x).bind fun rx => (evalExprDXG H rx.2.2 sh l).bind fun rl =>
      some (rx.1.add rl.1, BShp.join t rx.2.1 rl.2.1, rl.2.2)
  | _, _, cs, sh, .len l => (evalExprDXG H cs sh l).bind fun rl => some (rl.1, none, rl.2.2)
  | _, _, cs, sh, .take n l =>
    (evalExprDXG H cs sh n).bind fun rn => (evalExprDXG H rn.2.2 sh l).bind fun rl =>
      some (rn.1.add rl.1, rl.2.1, rl.2.2)
  | _, .list t, cs, sh, .appendL _ a b =>
    (evalExprDXG H cs sh a).bind fun ra => (evalExprDXG H ra.2.2 sh b).bind fun rb =>
      some (ra.1.add rb.1, BShp.join t ra.2.1 rb.2.1, rb.2.2)
  | _, _, cs, sh, .findB (t := a) _ l p =>
    (popCap cs).bind fun pc => (evalExprDXG H pc.2 sh l).bind fun rl =>
      (evalExprDXG H rl.2.2 (@EnvBShp.cons a _ rl.2.1 sh) p).bind fun rp => (rp.1.mulTag pc.1).bind fun m =>
        some (rl.1.add m, rl.2.1, rp.2.2)
  | _, _, cs, sh, .anyB (t := a) _ l p =>
    (popCap cs).bind fun pc => (evalExprDXG H pc.2 sh l).bind fun rl =>
      (evalExprDXG H rl.2.2 (@EnvBShp.cons a _ rl.2.1 sh) p).bind fun rp => (rp.1.mulTag pc.1).bind fun m =>
        some (rl.1.add m, (), rp.2.2)
  | _, _, cs, sh, .mapB (t := a) _ l f =>
    (popCap cs).bind fun pc => (evalExprDXG H pc.2 sh l).bind fun rl =>
      (evalExprDXG H rl.2.2 (@EnvBShp.cons a _ rl.2.1 sh) f).bind fun rf => (rf.1.mulTag pc.1).bind fun m =>
        some (rl.1.add m, rf.2.1, rf.2.2)
  | _, u, cs, sh, .foldrB (t := a) _ l z f =>
    (popCap cs).bind fun pc => (evalExprDXG H pc.2 sh l).bind fun rl =>
      (evalExprDXG H rl.2.2 sh z).bind fun rz =>
        (evalExprDXG H rz.2.2 (@EnvBShp.cons a _ rl.2.1 (.cons rz.2.1 sh)) f).bind fun rf0 =>
        (evalExprDXG H rz.2.2
          (@EnvBShp.cons a _ rl.2.1 (.cons (BShp.join u rz.2.1 rf0.2.1) sh)) f).bind fun rf =>
          (guardB (BShp.le u rf.2.1 (BShp.join u rz.2.1 rf0.2.1))).bind fun _ =>
            (rf.1.mulTag pc.1).bind fun m =>
              some ((rl.1.add rz.1).add m, BShp.join u rz.2.1 rf0.2.1, rf.2.2)
  | _, _, cs, sh, .tconst a => (evalExprDXG H cs sh a).bind fun ra => some (ra.1, ra.2.1, ra.2.2)
  | _, _, cs, sh, .tget m i =>
    (evalExprDXG H cs sh m).bind fun rm => (evalExprDXG H rm.2.2 sh i).bind fun ri =>
      some (rm.1.add ri.1, rm.2.1, ri.2.2)
  | _, .tbl t, cs, sh, .tset m i a =>
    (evalExprDXG H cs sh m).bind fun rm => (evalExprDXG H rm.2.2 sh i).bind fun ri =>
      (evalExprDXG H ri.2.2 sh a).bind fun ra =>
        some ((rm.1.add ri.1).add ra.1, BShp.join t rm.2.1 ra.2.1, ra.2.2)

/-- **Abstract computation evaluator.** -/
@[expose] def evalCompDXG (H : OpHook) (CH : CompHooks I) : {Γ : List (Ty pqAtomicSig)} →
    {t : Ty pqAtomicSig} → List LoopCapTag → EnvBShp Γ → Comp pqAtomicOps I Γ t →
    Option (DXRes t)
  | _, _, cs, sh, .ret e => evalExprDXG H cs sh e
  | _, _, cs, sh, .bind c k =>
    (evalCompDXG H CH cs sh c).bind fun rc => (evalCompDXG H CH rc.2.2 (.cons rc.2.1 sh) k).bind
      fun rk => some (rc.1.add rk.1, rk.2.1, rk.2.2)
  | _, t, cs, sh, .ite b c d =>
    (evalExprDXG H cs sh b).bind fun rb => (evalCompDXG H CH rb.2.2 sh c).bind fun rc =>
      (evalCompDXG H CH rc.2.2 sh d).bind fun rd =>
        some (rb.1.add (rc.1.max rd.1), BShp.join t rc.2.1 rd.2.1, rd.2.2)
  | _, u, cs, sh, .caseOpt (t := a) e n s =>
    (evalExprDXG H cs sh e).bind fun re => (evalCompDXG H CH re.2.2 sh n).bind fun rn =>
      (evalCompDXG H CH rn.2.2 (@EnvBShp.cons a _ re.2.1 sh) s).bind fun rs =>
        some (re.1.add (rn.1.max rs.1), BShp.join u rn.2.1 rs.2.1, rs.2.2)
  | _, v, cs, sh, .caseSum e l r =>
    (evalExprDXG H cs sh e).bind fun re => (evalCompDXG H CH re.2.2 (.cons re.2.1.1 sh) l).bind
      fun rl => (evalCompDXG H CH rl.2.2 (.cons re.2.1.2 sh) r).bind fun rr =>
        some (re.1.add (rl.1.max rr.1), BShp.join v rl.2.1 rr.2.1, rr.2.2)
  | _, _, cs, sh, .sample s e =>
    (evalExprDXG H cs sh e).bind fun re => (CH.sOut s re.2.1).bind fun ro =>
      some (re.1.add ro.1, ro.2, re.2.2)
  | _, _, cs, sh, .query g e =>
    (evalExprDXG H cs sh e).bind fun re => (CH.qOut g re.2.1).bind fun ro =>
      some (re.1.add ro.1, ro.2, re.2.2)
  | _, t, cs, sh, .iter _ e body =>
    (popCap cs).bind fun pc => (evalExprDXG H pc.2 sh e).bind fun re =>
      (evalCompDXG H CH re.2.2 (.cons re.2.1 sh) body).bind fun rb0 =>
      (evalCompDXG H CH re.2.2 (.cons (BShp.join t re.2.1 rb0.2.1) sh) body).bind fun rb =>
        (guardB (BShp.le t rb.2.1 (BShp.join t re.2.1 rb0.2.1))).bind fun _ =>
          (rb.1.mulTag pc.1).bind fun m => some (re.1.add m, BShp.join t re.2.1 rb0.2.1, rb.2.2)
  | _, _, cs, sh, .findM (t := a) _ l p =>
    (popCap cs).bind fun pc => (evalExprDXG H pc.2 sh l).bind fun rl =>
      (evalCompDXG H CH rl.2.2 (@EnvBShp.cons a _ rl.2.1 sh) p).bind fun rp =>
        (rp.1.mulTag pc.1).bind fun m => some (rl.1.add m, rl.2.1, rp.2.2)
  | _, _, cs, sh, .anyM (t := a) _ l p =>
    (popCap cs).bind fun pc => (evalExprDXG H pc.2 sh l).bind fun rl =>
      (evalCompDXG H CH rl.2.2 (@EnvBShp.cons a _ rl.2.1 sh) p).bind fun rp =>
        (rp.1.mulTag pc.1).bind fun m => some (rl.1.add m, (), rp.2.2)
  | _, _, cs, sh, .mapM (t := a) _ l f =>
    (popCap cs).bind fun pc => (evalExprDXG H pc.2 sh l).bind fun rl =>
      (evalCompDXG H CH rl.2.2 (@EnvBShp.cons a _ rl.2.1 sh) f).bind fun rf =>
        (rf.1.mulTag pc.1).bind fun m => some (rl.1.add m, rf.2.1, rf.2.2)
  | _, .prod .bool (.list t), cs, sh, .consumeFirstM _ l p mk =>
    (popCap cs).bind fun pc => (evalExprDXG H pc.2 sh l).bind fun rl =>
      (evalCompDXG H CH rl.2.2 (@EnvBShp.cons t _ rl.2.1 sh) p).bind fun rp =>
        (evalExprDXG H rp.2.2 (@EnvBShp.cons t _ rl.2.1 sh) mk).bind fun rm =>
          ((rp.1.add rm.1).mulTag pc.1).bind fun m =>
            some (rl.1.add m, ((), BShp.join t rl.2.1 rm.2.1), rm.2.2)
  | _, u, cs, sh, .foldM (t := a) _ l z f =>
    (popCap cs).bind fun pc => (evalExprDXG H pc.2 sh l).bind fun rl =>
      (evalExprDXG H rl.2.2 sh z).bind fun rz =>
        (evalCompDXG H CH rz.2.2 (@EnvBShp.cons a _ rl.2.1 (.cons rz.2.1 sh)) f).bind fun rf0 =>
        (evalCompDXG H CH rz.2.2
          (@EnvBShp.cons a _ rl.2.1 (.cons (BShp.join u rz.2.1 rf0.2.1) sh)) f).bind fun rf =>
          (guardB (BShp.le u rf.2.1 (BShp.join u rz.2.1 rf0.2.1))).bind fun _ =>
            (rf.1.mulTag pc.1).bind fun m =>
              some ((rl.1.add rz.1).add m, BShp.join u rz.2.1 rf0.2.1, rf.2.2)

/-! ### Equation lemmas (definitional) -/

section Eqns
variable (H : OpHook) (CH : CompHooks I) {Γ : List (Ty pqAtomicSig)} (cs : List LoopCapTag)
  (sh : EnvBShp Γ)

theorem evalCompDXG_bind {a t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ a)
    (k : Comp pqAtomicOps I (a :: Γ) t) :
    evalCompDXG H CH cs sh (.bind c k) =
      (evalCompDXG H CH cs sh c).bind fun rc =>
        (evalCompDXG H CH rc.2.2 (.cons rc.2.1 sh) k).bind fun rk =>
          some (rc.1.add rk.1, rk.2.1, rk.2.2) := rfl

theorem evalCompDXG_ite {t : Ty pqAtomicSig} (b : Expr pqAtomicOps Γ .bool)
    (c d : Comp pqAtomicOps I Γ t) :
    evalCompDXG H CH cs sh (.ite b c d) =
      (evalExprDXG H cs sh b).bind fun rb => (evalCompDXG H CH rb.2.2 sh c).bind fun rc =>
        (evalCompDXG H CH rc.2.2 sh d).bind fun rd =>
          some (rb.1.add (rc.1.max rd.1), BShp.join t rc.2.1 rd.2.1, rd.2.2) := rfl

theorem evalCompDXG_caseOpt {a u : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ (.opt a))
    (n : Comp pqAtomicOps I Γ u) (s : Comp pqAtomicOps I (a :: Γ) u) :
    evalCompDXG H CH cs sh (.caseOpt e n s) =
      (evalExprDXG H cs sh e).bind fun re => (evalCompDXG H CH re.2.2 sh n).bind fun rn =>
        (evalCompDXG H CH rn.2.2 (@EnvBShp.cons a _ re.2.1 sh) s).bind fun rs =>
          some (re.1.add (rn.1.max rs.1), BShp.join u rn.2.1 rs.2.1, rs.2.2) := rfl

theorem evalCompDXG_caseSum {a b v : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ (.sum a b))
    (l : Comp pqAtomicOps I (a :: Γ) v) (r : Comp pqAtomicOps I (b :: Γ) v) :
    evalCompDXG H CH cs sh (.caseSum e l r) =
      (evalExprDXG H cs sh e).bind fun re =>
        (evalCompDXG H CH re.2.2 (.cons re.2.1.1 sh) l).bind fun rl =>
          (evalCompDXG H CH rl.2.2 (.cons re.2.1.2 sh) r).bind fun rr =>
            some (re.1.add (rl.1.max rr.1), BShp.join v rl.2.1 rr.2.1, rr.2.2) := rfl

end Eqns

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval
