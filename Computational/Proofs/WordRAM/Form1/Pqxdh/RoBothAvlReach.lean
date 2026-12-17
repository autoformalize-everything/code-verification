/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`roAvlTy`, `roRootAvlTy`, `roBothAvlTy`, `syncRoBothC`, `ro*ShadowArmC` in statements)
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK
-- proof-setup: allow-public-import (`mapQueryComp` in statements)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp
-- proof-setup: allow-public-import (`compQFit`, `run_simulateQ_ansGuard_inl` in statements)
public import Computational.Proofs.WordRAM.Compile.CompileSim
-- proof-setup: allow-public-import (`SampFn`, `reSampI`, `reSampC` in statements)
public import Computational.Proofs.WordRAM.Compile.ReSamp
-- proof-setup: allow-public-import (`EvalDistEq` `=ᵈ` in `gsupp_reSampC_eq_of_deq`)
public import VCVio.EvalDist.EvalDistEq
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableBalance
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Form1.PqPrimAnsBound

/-!
# Shared `roBothAvlTy` Reachability, Constant-Blob Bounds, and `reSampC`/`mapQueryComp` Transport (`RoBothAvlReach`, `SR-07a`)

Untrusted, proofs only (`Computational/Proofs/`). Shared foundation for `Auth` clusters `C2`
(`sig`, `gdh`), `C3a` (`ck`, `mk`, `int`), and `C3b` (`shcr`, `cpa`):

1. **Universal `gsupp`, `compFitsW`, and `compQFit` transport across `reSampC` and `mapQueryComp`:**
   * `gsupp_reSampC_eq` / `gsupp_reSampC_eq_of_deq`, `compFitsW_reSampC_iff`, and
     `compQFit_reSampC_iff` transfer guarded wire support, word-fit obligations, and query-domain
     shortness across sampler re-implementation (`reSampI I f`) whenever `f` preserves sampler
     supports (automatic from `f s x =ᵈ I.smp.samp s x`).
   * `gsupp_mapQueryComp_subset`, `compFitsW_mapQueryComp`, and `compQFit_mapQueryComp` transfer
     the same predicates across query canonicalization (`CanonComp.mapQueryComp`), plus one-line
     discharge `compQFit_of_queriesNone` / `mapQueryComp_of_queriesNone` for query-free computations.
2. **Unconditional `QueriesIn (fun _ => False)` and `compQFit` for all `SplitRo` / `AuthCoreK`
   AVL table operations** (`avlSearchB192C`, `avlSearchPair32C`, `avlInsertAtPathC`,
   `roShadowStepC`, `roRootShadowStepC`, `ro{,Root}{Base,Fixed}ShadowArmC`, `syncRoHead*`,
   `syncRoBothC`, `sync{Base,Fixed}ShadowRespC`).
3. **Balancing-free structural & constant-blob invariant `RoBothAvlInv L_key m hBnd` on `roBothAvlTy`:**
   * Bounds `root ≤ m`, `count ≤ m`, every `shapeTbl i` entry by `(m, m, hBnd)`, every key length
     by a step-count-independent bound `L_key` (e.g. `max 192 n` for `n`-bit adversary `roQuery` /
     `roRootQuery` inputs), and **every** value entry by exact 32-byte protocol bounds
     (`DrKeyBytes32` on `roAvlTy`, `Pair32Bytes32` on `roRootAvlTy`).
   * Yields **constant-in-`k`** `Ty.BaseFits (max 1 ((L_key + 31) / 32))` (avoiding `2 ^ 64`
     overflow at `w = 64, b.q_on = 0`), `Ty.Fits`, and `ValFitsW w sEnc roBothAvlTy`, while
     guaranteeing `DrKeyBytes32` (`spqrKey.length ≤ 32` for `AuthDomShort`) on every `roAvlTy` hit.
   * Preserved across `emptyRoBothAvlE` (`L_key = 0, m = 0, hBnd = 0`), `avlSearch*`,
     `avlInsertAtPathC`, `ro{,Root}ShadowStepC`, and `syncRoBothC`, with explicit satisfiability
     witnesses at **`w = 64`** and **`w = 192, n = 2 ^ 130`**.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits)
open _root_.ReductionDsl (AtomicPureOp B Comp Env Expr Iface Ops PB Sig Ty Var bits drKeyT findML
  anyML mapML consumeFirstML foldML iterM pqAtomicOps pqAtomicSig)
open Computational.Proofs.SignalPqxdh.AtomicLift (AtomicIface mapSamp)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs
  (aop avlCountE avlEmptyE avlHeightCap avlInsertAtPathC avlKvE avlLoopAccTy avlMkE avlPathItemTy
   avlRebalanceStepE avlRootE avlSearchB192C avlSearchPair32C avlSearchResTy avlShapeE avlShapeTy
   avlTy dfltB192E dfltDrKeyE dfltPair32E dfltPbytesPair32E mkShapeNodeE orBoolE)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableBalance
  (avlBalanceNodePure avlRebalanceStepE_eval avlRebalanceStepPure eval_ite eval_letE joinHeightPure
   joinHeightPure_eq tsetPure)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK
  (authBaseAtomicTy authBaseShadowStTy authFixedAtomicTy authFixedShadowStTy authRespAtomicTy
   baseRoCacheE baseRootRoCacheE emptyRoAvlE emptyRoBothAvlE emptyRoRootAvlE fixedHasWonE
   fixedRoCacheE fixedRootRoCacheE listHeadOptE listHeadOptE_eval roAvlTy roBaseShadowArmC
   roBothAvlTy roFixedShadowArmC roListAtomicTy roRootAvlTy roRootBaseShadowArmC
   roRootFixedShadowArmC roRootListAtomicTy roRootShadowStepC roShadowStepC syncBaseShadowRespC
   syncFixedShadowRespC syncRoBothC syncRoHeadB192C syncRoHeadPair32C)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW ansGuard exprFitsW gsupp
  wireCoins wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit run_simulateQ_ansGuard_inl)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_coins_subset gsupp_foldML_fits
  gsupp_iterM_fits mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI)
open Computational.Proofs.WordRAM.Form1.PqPrimAnsBound (bytes_encode_length)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (mapQueryComp)

/-! ## 1. `gsupp`, `compFitsW`, and `compQFit` Transport Across `reSampC` and `mapQueryComp` -/

section GsuppOne

variable {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

theorem mem_gsupp_pure_iff (A : AnsPred I) {α : Type} {a y : α} :
    y ∈ gsupp I A (pure a : OracleComp (unifSpec + wireSpec I) α) ↔ y = a := by
  constructor
  · exact mem_gsupp_pure
  · rintro rfl
    simp [gsupp]

theorem mem_gsupp_bind_iff (A : AnsPred I) {α β : Type}
    (oa : OracleComp (unifSpec + wireSpec I) α)
    (g : α → OracleComp (unifSpec + wireSpec I) β) (y : β) :
    y ∈ gsupp I A (oa >>= g) ↔ ∃ x ∈ gsupp I A oa, y ∈ gsupp I A (g x) := by
  constructor
  · exact mem_gsupp_bind
  · rintro ⟨x, hx, hy⟩
    simp only [gsupp, Set.mem_ofPred_eq, simulateQ_bind, OptionT.run_bind, Option.elimM,
      mem_support_bind_iff] at hx hy ⊢
    exact ⟨some x, hx, hy⟩

theorem gsupp_coins_eq (A : AnsPred I) {α : Type} (p : ProbComp α) :
    gsupp I A (simulateQ (wireCoins I) p) = support p := by
  apply Set.Subset.antisymm (gsupp_coins_subset A p)
  induction p using OracleComp.inductionOn with
  | pure a =>
    intro y hy
    simp only [support_pure, Set.mem_singleton_iff] at hy
    subst hy
    rw [simulateQ_pure]
    exact (mem_gsupp_pure_iff A).mpr rfl
  | query_bind t mx ih =>
    intro y hy
    rw [mem_support_bind_iff] at hy
    obtain ⟨u, _, hy'⟩ := hy
    rw [simulateQ_query_bind]
    simp only [gsupp, Set.mem_ofPred_eq, wireCoins]
    change some y ∈ support (simulateQ (ansGuard I A)
      (liftM ((unifSpec + wireSpec I).query (.inl t)) >>=
        fun v => simulateQ (wireCoins I) (mx v))).run
    rw [run_simulateQ_ansGuard_inl, mem_support_bind_iff]
    exact ⟨u, by simp only [support_liftM]; exact ⟨u, rfl⟩, ih u hy'⟩

end GsuppOne

section GsuppTwo

variable {S : Sig} {ι₁ ι₂ : Type} {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂}
  {I₁ : Iface S T₁} {I₂ : Iface S T₂} (A₁ : AnsPred I₁) (A₂ : AnsPred I₂)

private theorem gsupp_pure_sub {α : Type} (a : α) :
    gsupp I₁ A₁ (pure a : OracleComp (unifSpec + wireSpec I₁) α) ⊆
      gsupp I₂ A₂ (pure a : OracleComp (unifSpec + wireSpec I₂) α) := by
  intro y hy
  have h := (mem_gsupp_pure_iff A₁).mp hy
  exact (mem_gsupp_pure_iff A₂).mpr h

theorem gsupp_bind_congr_sub {α β : Type}
    {oa₁ : OracleComp (unifSpec + wireSpec I₁) α}
    {oa₂ : OracleComp (unifSpec + wireSpec I₂) α}
    {g₁ : α → OracleComp (unifSpec + wireSpec I₁) β}
    {g₂ : α → OracleComp (unifSpec + wireSpec I₂) β}
    (hoa : gsupp I₁ A₁ oa₁ ⊆ gsupp I₂ A₂ oa₂)
    (hg : ∀ x ∈ gsupp I₁ A₁ oa₁, gsupp I₁ A₁ (g₁ x) ⊆ gsupp I₂ A₂ (g₂ x)) :
    gsupp I₁ A₁ (oa₁ >>= g₁) ⊆ gsupp I₂ A₂ (oa₂ >>= g₂) := by
  intro y hy
  obtain ⟨x, hx, hy'⟩ := (mem_gsupp_bind_iff A₁ oa₁ g₁ y).mp hy
  exact (mem_gsupp_bind_iff A₂ oa₂ g₂ y).mpr ⟨x, hoa hx, hg x hx hy'⟩

private theorem gsupp_iterM_sub {α : Type}
    {f₁ : α → OracleComp (unifSpec + wireSpec I₁) α}
    {f₂ : α → OracleComp (unifSpec + wireSpec I₂) α}
    (hf : ∀ a, gsupp I₁ A₁ (f₁ a) ⊆ gsupp I₂ A₂ (f₂ a)) :
    ∀ (n : ℕ) (a : α), gsupp I₁ A₁ (iterM f₁ n a) ⊆ gsupp I₂ A₂ (iterM f₂ n a)
  | 0, a => by simp only [iterM]; exact gsupp_pure_sub A₁ A₂ a
  | n + 1, a => by
    simp only [iterM]
    exact gsupp_bind_congr_sub A₁ A₂ (hf a) fun x _ => gsupp_iterM_sub hf n x

private theorem gsupp_findML_sub {α : Type}
    {p₁ : α → OracleComp (unifSpec + wireSpec I₁) Bool}
    {p₂ : α → OracleComp (unifSpec + wireSpec I₂) Bool}
    (hp : ∀ x, gsupp I₁ A₁ (p₁ x) ⊆ gsupp I₂ A₂ (p₂ x)) :
    ∀ (xs : List α), gsupp I₁ A₁ (findML p₁ xs) ⊆ gsupp I₂ A₂ (findML p₂ xs)
  | [] => by simp only [findML]; exact gsupp_pure_sub A₁ A₂ _
  | x :: xs => by
    simp only [findML]
    refine gsupp_bind_congr_sub A₁ A₂ (hp x) fun b _ => ?_
    cases b
    · exact gsupp_findML_sub hp xs
    · exact gsupp_pure_sub A₁ A₂ _

private theorem gsupp_anyML_sub {α : Type}
    {p₁ : α → OracleComp (unifSpec + wireSpec I₁) Bool}
    {p₂ : α → OracleComp (unifSpec + wireSpec I₂) Bool}
    (hp : ∀ x, gsupp I₁ A₁ (p₁ x) ⊆ gsupp I₂ A₂ (p₂ x)) :
    ∀ (xs : List α), gsupp I₁ A₁ (anyML p₁ xs) ⊆ gsupp I₂ A₂ (anyML p₂ xs)
  | [] => by simp only [anyML]; exact gsupp_pure_sub A₁ A₂ _
  | x :: xs => by
    simp only [anyML]
    refine gsupp_bind_congr_sub A₁ A₂ (hp x) fun b _ => ?_
    cases b
    · exact gsupp_anyML_sub hp xs
    · exact gsupp_pure_sub A₁ A₂ _

private theorem gsupp_mapML_sub {α β : Type}
    {f₁ : α → OracleComp (unifSpec + wireSpec I₁) β}
    {f₂ : α → OracleComp (unifSpec + wireSpec I₂) β}
    (hf : ∀ x, gsupp I₁ A₁ (f₁ x) ⊆ gsupp I₂ A₂ (f₂ x)) :
    ∀ (xs : List α), gsupp I₁ A₁ (mapML f₁ xs) ⊆ gsupp I₂ A₂ (mapML f₂ xs)
  | [] => by simp only [mapML]; exact gsupp_pure_sub A₁ A₂ _
  | x :: xs => by
    simp only [mapML]
    exact gsupp_bind_congr_sub A₁ A₂ (hf x) fun _ _ =>
      gsupp_bind_congr_sub A₁ A₂ (gsupp_mapML_sub hf xs) fun _ _ => gsupp_pure_sub A₁ A₂ _

private theorem gsupp_consumeFirstML_sub {α : Type}
    {p₁ : α → OracleComp (unifSpec + wireSpec I₁) Bool}
    {p₂ : α → OracleComp (unifSpec + wireSpec I₂) Bool}
    (mk : α → α)
    (hp : ∀ x, gsupp I₁ A₁ (p₁ x) ⊆ gsupp I₂ A₂ (p₂ x)) :
    ∀ (xs : List α),
      gsupp I₁ A₁ (consumeFirstML p₁ mk xs) ⊆ gsupp I₂ A₂ (consumeFirstML p₂ mk xs)
  | [] => by simp only [consumeFirstML]; exact gsupp_pure_sub A₁ A₂ _
  | x :: xs => by
    simp only [consumeFirstML]
    refine gsupp_bind_congr_sub A₁ A₂ (hp x) fun b _ => ?_
    cases b
    · exact gsupp_bind_congr_sub A₁ A₂ (gsupp_consumeFirstML_sub mk hp xs) fun _ _ =>
        gsupp_pure_sub A₁ A₂ _
    · exact gsupp_pure_sub A₁ A₂ _

private theorem gsupp_foldML_sub {α β : Type}
    {f₁ : α → β → OracleComp (unifSpec + wireSpec I₁) β}
    {f₂ : α → β → OracleComp (unifSpec + wireSpec I₂) β}
    (hf : ∀ x acc, gsupp I₁ A₁ (f₁ x acc) ⊆ gsupp I₂ A₂ (f₂ x acc)) :
    ∀ (xs : List α) (b : β), gsupp I₁ A₁ (foldML f₁ b xs) ⊆ gsupp I₂ A₂ (foldML f₂ b xs)
  | [], _ => by simp only [foldML]; exact gsupp_pure_sub A₁ A₂ _
  | x :: xs, b => by
    simp only [foldML]
    exact gsupp_bind_congr_sub A₁ A₂ (hf x b) fun b' _ => gsupp_foldML_sub hf xs b'

end GsuppTwo

section ReSampTransport

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

/-- **`gsupp` invariance across `reSampC`** whenever `f` has the same sampler supports as `I`. -/
theorem gsupp_reSampC_eq (f : SampFn I)
    (hf : ∀ s x, support (f s x) = support (I.smp.samp s x)) (A : AnsPred I) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ),
      gsupp (reSampI I f) A (wireEval (reSampC f cm) ρ) = gsupp I A (wireEval cm ρ) := by
  have hSub :
      ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ),
        gsupp (reSampI I f) A (wireEval (reSampC f cm) ρ) ⊆ gsupp I A (wireEval cm ρ) ∧
          gsupp I A (wireEval cm ρ) ⊆ gsupp (reSampI I f) A (wireEval (reSampC f cm) ρ) := by
    intro Γ t cm
    induction cm with
    | ret _ | query _ _ =>
      intro ρ; exact ⟨Set.Subset.rfl, Set.Subset.rfl⟩
    | sample s e =>
      intro ρ
      let A_re : AnsPred (reSampI I f) := A
      show gsupp (reSampI I f) A_re (simulateQ (wireCoins (reSampI I f)) (f s (e.eval ρ))) ⊆
          gsupp I A (simulateQ (wireCoins I) (I.smp.samp s (e.eval ρ))) ∧
        gsupp I A (simulateQ (wireCoins I) (I.smp.samp s (e.eval ρ))) ⊆
          gsupp (reSampI I f) A_re (simulateQ (wireCoins (reSampI I f)) (f s (e.eval ρ)))
      rw [gsupp_coins_eq A_re, gsupp_coins_eq A, hf s (e.eval ρ)]
      exact ⟨Set.Subset.rfl, Set.Subset.rfl⟩
    | bind c k ihc ihk =>
      intro ρ
      exact ⟨gsupp_bind_congr_sub (I₁ := reSampI I f) (I₂ := I) A A (ihc ρ).1
          (fun x _ => (ihk (.cons x ρ)).1),
        gsupp_bind_congr_sub (I₁ := I) (I₂ := reSampI I f) A A (ihc ρ).2
          (fun x _ => (ihk (.cons x ρ)).2)⟩
    | ite b c d ihc ihd =>
      intro ρ; dsimp only [reSampC, wireEval]
      split_ifs <;> [exact ihc ρ; exact ihd ρ]
    | caseOpt e n s ihn ihs =>
      intro ρ; dsimp only [reSampC, wireEval]
      cases e.eval ρ <;> [exact ihn ρ; exact ihs _]
    | caseSum e l r ihl ihr =>
      intro ρ; dsimp only [reSampC, wireEval]
      cases e.eval ρ <;> [exact ihl _; exact ihr _]
    | iter n e body ihb =>
      intro ρ; dsimp only [reSampC, wireEval]
      exact ⟨gsupp_iterM_sub (I₁ := reSampI I f) (I₂ := I) A A
          (fun a => (ihb (.cons a ρ)).1) n (e.eval ρ),
        gsupp_iterM_sub (I₁ := I) (I₂ := reSampI I f) A A
          (fun a => (ihb (.cons a ρ)).2) n (e.eval ρ)⟩
    | findM K l p ihp =>
      intro ρ; dsimp only [reSampC, wireEval]
      exact ⟨gsupp_findML_sub (I₁ := reSampI I f) (I₂ := I) A A (fun x => (ihp (.cons x ρ)).1) _,
        gsupp_findML_sub (I₁ := I) (I₂ := reSampI I f) A A (fun x => (ihp (.cons x ρ)).2) _⟩
    | anyM K l p ihp =>
      intro ρ; dsimp only [reSampC, wireEval]
      exact ⟨gsupp_anyML_sub (I₁ := reSampI I f) (I₂ := I) A A (fun x => (ihp (.cons x ρ)).1) _,
        gsupp_anyML_sub (I₁ := I) (I₂ := reSampI I f) A A (fun x => (ihp (.cons x ρ)).2) _⟩
    | mapM K l g ihg =>
      intro ρ; dsimp only [reSampC, wireEval]
      exact ⟨gsupp_mapML_sub (I₁ := reSampI I f) (I₂ := I) A A (fun x => (ihg (.cons x ρ)).1) _,
        gsupp_mapML_sub (I₁ := I) (I₂ := reSampI I f) A A (fun x => (ihg (.cons x ρ)).2) _⟩
    | consumeFirstM K l p mk ihp =>
      intro ρ; dsimp only [reSampC, wireEval]
      exact ⟨gsupp_consumeFirstML_sub (I₁ := reSampI I f) (I₂ := I) A A _
          (fun x => (ihp (.cons x ρ)).1) _,
        gsupp_consumeFirstML_sub (I₁ := I) (I₂ := reSampI I f) A A _
          (fun x => (ihp (.cons x ρ)).2) _⟩
    | foldM K l z g ihg =>
      intro ρ; dsimp only [reSampC, wireEval]
      exact ⟨gsupp_foldML_sub (I₁ := reSampI I f) (I₂ := I) A A
          (fun x acc => (ihg (.cons x (.cons acc ρ))).1) _ _,
        gsupp_foldML_sub (I₁ := I) (I₂ := reSampI I f) A A
          (fun x acc => (ihg (.cons x (.cons acc ρ))).2) _ _⟩
  intro Γ t cm ρ
  exact Set.Subset.antisymm (hSub cm ρ).1 (hSub cm ρ).2

/-- **`gsupp` invariance across `reSampC`** from distributional equality `f s x =ᵈ I.smp.samp s x`. -/
theorem gsupp_reSampC_eq_of_deq (f : SampFn I)
    (hf : ∀ s x, f s x =ᵈ I.smp.samp s x) (A : AnsPred I)
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ) :
    gsupp (reSampI I f) A (wireEval (reSampC f cm) ρ) = gsupp I A (wireEval cm ρ) :=
  gsupp_reSampC_eq f (fun s x => support_eq_of_evalDistEq (hf s x)) A cm ρ

/-- **`compFitsW` equivalence across `reSampC`** whenever `f` preserves sampler supports. -/
theorem compFitsW_reSampC_iff (f : SampFn I)
    (hf : ∀ s x, support (f s x) = support (I.smp.samp s x))
    (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ),
      compFitsW (I := reSampI I f) w enc A (reSampC f cm) ρ ↔
        compFitsW (I := I) w enc A cm ρ
  | _, _, .ret _, _ | _, _, .query _ _, _ => Iff.rfl
  | _, _, .sample s e, ρ => by
    dsimp only [reSampC, compFitsW, reSampI]
    rw [hf s (e.eval ρ)]
  | _, _, .bind c k, ρ => by
    dsimp only [reSampC, compFitsW]
    rw [compFitsW_reSampC_iff f hf w enc A c ρ, gsupp_reSampC_eq f hf A c ρ]
    exact and_congr_right fun _ => forall_congr' fun x => imp_congr_right fun _ =>
      and_congr_right fun _ => compFitsW_reSampC_iff f hf w enc A k (.cons x ρ)
  | _, _, .ite b c d, ρ => by
    dsimp only [reSampC, compFitsW]
    split_ifs <;> [
      exact and_congr_right fun _ => compFitsW_reSampC_iff f hf w enc A c ρ;
      exact and_congr_right fun _ => compFitsW_reSampC_iff f hf w enc A d ρ]
  | _, _, .caseOpt e n s, ρ => by
    dsimp only [reSampC, compFitsW]
    cases e.eval ρ <;> [
      exact and_congr_right fun _ => compFitsW_reSampC_iff f hf w enc A n ρ;
      exact and_congr_right fun _ => compFitsW_reSampC_iff f hf w enc A s _]
  | _, _, .caseSum e l r, ρ => by
    dsimp only [reSampC, compFitsW]
    cases e.eval ρ <;> [
      exact and_congr_right fun _ => compFitsW_reSampC_iff f hf w enc A l _;
      exact and_congr_right fun _ => compFitsW_reSampC_iff f hf w enc A r _]
  | _, _, .iter n e body, ρ => by
    dsimp only [reSampC, compFitsW]
    refine and_congr_right fun _ => and_congr_right fun _ =>
      forall_congr' fun j => imp_congr_right fun _ => ?_
    have hIter :
        gsupp (reSampI I f) A
          (iterM (fun a => wireEval (reSampC f body) (.cons a ρ)) j (e.eval ρ)) =
        gsupp I A (iterM (fun a => wireEval body (.cons a ρ)) j (e.eval ρ)) := by
      apply Set.Subset.antisymm
      · exact gsupp_iterM_sub (I₁ := reSampI I f) (I₂ := I) A A
          (fun a => by rw [gsupp_reSampC_eq f hf A body (.cons a ρ)]) j _
      · exact gsupp_iterM_sub (I₁ := I) (I₂ := reSampI I f) A A
          (fun a => by rw [gsupp_reSampC_eq f hf A body (.cons a ρ)]) j _
    rw [hIter]
    exact forall_congr' fun a => imp_congr_right fun _ =>
      and_congr_right fun _ => compFitsW_reSampC_iff f hf w enc A body (.cons a ρ)
  | _, _, .findM _ _ p, ρ | _, _, .anyM _ _ p, ρ | _, _, .mapM _ _ p, ρ => by
    dsimp only [reSampC, compFitsW]
    exact and_congr_right fun _ => and_congr_right fun _ =>
      forall_congr' fun x => imp_congr_right fun _ =>
        compFitsW_reSampC_iff f hf w enc A p (.cons x ρ)
  | _, _, .consumeFirstM _ _ p _, ρ => by
    dsimp only [reSampC, compFitsW]
    exact and_congr_right fun _ => and_congr_right fun _ =>
      forall_congr' fun x => imp_congr_right fun _ =>
        and_congr_left fun _ => compFitsW_reSampC_iff f hf w enc A p (.cons x ρ)
  | _, _, .foldM K l z g, ρ => by
    dsimp only [reSampC, compFitsW]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      forall_congr' fun j => imp_congr_right fun _ => forall_congr' fun x =>
        imp_congr_right fun _ => ?_
    have hFold :
        gsupp (reSampI I f) A
          (foldML (fun x' acc => wireEval (reSampC f g) (.cons x' (.cons acc ρ)))
            (z.eval ρ) ((l.eval ρ).take j)) =
        gsupp I A
          (foldML (fun x' acc => wireEval g (.cons x' (.cons acc ρ)))
            (z.eval ρ) ((l.eval ρ).take j)) := by
      apply Set.Subset.antisymm
      · exact gsupp_foldML_sub (I₁ := reSampI I f) (I₂ := I) A A
          (fun x' acc => by rw [gsupp_reSampC_eq f hf A g (.cons x' (.cons acc ρ))]) _ _
      · exact gsupp_foldML_sub (I₁ := I) (I₂ := reSampI I f) A A
          (fun x' acc => by rw [gsupp_reSampC_eq f hf A g (.cons x' (.cons acc ρ))]) _ _
    rw [hFold]
    exact forall_congr' fun acc => imp_congr_right fun _ =>
      and_congr_right fun _ => compFitsW_reSampC_iff f hf w enc A g (.cons x (.cons acc ρ))

/-- **`compQFit` equivalence across `reSampC`** whenever `f` preserves sampler supports. -/
theorem compQFit_reSampC_iff (f : SampFn I)
    (hf : ∀ s x, support (f s x) = support (I.smp.samp s x))
    (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ),
      compQFit (I := reSampI I f) A Q (reSampC f cm) ρ ↔ compQFit (I := I) A Q cm ρ
  | _, _, .ret _, _ | _, _, .sample _ _, _ | _, _, .query _ _, _ => Iff.rfl
  | _, _, .bind c k, ρ => by
    dsimp only [reSampC, compQFit]
    rw [compQFit_reSampC_iff f hf A Q c ρ, gsupp_reSampC_eq f hf A c ρ]
    exact and_congr_right fun _ => forall_congr' fun x => imp_congr_right fun _ =>
      compQFit_reSampC_iff f hf A Q k (.cons x ρ)
  | _, _, .ite b c d, ρ => by
    dsimp only [reSampC, compQFit]
    split_ifs <;> [
      exact compQFit_reSampC_iff f hf A Q c ρ;
      exact compQFit_reSampC_iff f hf A Q d ρ]
  | _, _, .caseOpt e n s, ρ => by
    dsimp only [reSampC, compQFit]
    cases e.eval ρ <;> [
      exact compQFit_reSampC_iff f hf A Q n ρ;
      exact compQFit_reSampC_iff f hf A Q s _]
  | _, _, .caseSum e l r, ρ => by
    dsimp only [reSampC, compQFit]
    cases e.eval ρ <;> [
      exact compQFit_reSampC_iff f hf A Q l _;
      exact compQFit_reSampC_iff f hf A Q r _]
  | _, _, .iter n e body, ρ => by
    dsimp only [reSampC, compQFit]
    refine forall_congr' fun j => imp_congr_right fun _ => ?_
    have hIter :
        gsupp (reSampI I f) A
          (iterM (fun a => wireEval (reSampC f body) (.cons a ρ)) j (e.eval ρ)) =
        gsupp I A (iterM (fun a => wireEval body (.cons a ρ)) j (e.eval ρ)) := by
      apply Set.Subset.antisymm
      · exact gsupp_iterM_sub (I₁ := reSampI I f) (I₂ := I) A A
          (fun a => by rw [gsupp_reSampC_eq f hf A body (.cons a ρ)]) j _
      · exact gsupp_iterM_sub (I₁ := I) (I₂ := reSampI I f) A A
          (fun a => by rw [gsupp_reSampC_eq f hf A body (.cons a ρ)]) j _
    rw [hIter]
    exact forall_congr' fun a => imp_congr_right fun _ =>
      compQFit_reSampC_iff f hf A Q body (.cons a ρ)
  | _, _, .findM _ _ p, ρ | _, _, .anyM _ _ p, ρ | _, _, .mapM _ _ p, ρ
  | _, _, .consumeFirstM _ _ p _, ρ => by
    dsimp only [reSampC, compQFit]
    exact forall_congr' fun x => imp_congr_right fun _ =>
      compQFit_reSampC_iff f hf A Q p (.cons x ρ)
  | _, _, .foldM K l z g, ρ => by
    dsimp only [reSampC, compQFit]
    refine forall_congr' fun j => imp_congr_right fun _ => forall_congr' fun x =>
      imp_congr_right fun _ => ?_
    have hFold :
        gsupp (reSampI I f) A
          (foldML (fun x' acc => wireEval (reSampC f g) (.cons x' (.cons acc ρ)))
            (z.eval ρ) ((l.eval ρ).take j)) =
        gsupp I A
          (foldML (fun x' acc => wireEval g (.cons x' (.cons acc ρ)))
            (z.eval ρ) ((l.eval ρ).take j)) := by
      apply Set.Subset.antisymm
      · exact gsupp_foldML_sub (I₁ := reSampI I f) (I₂ := I) A A
          (fun x' acc => by rw [gsupp_reSampC_eq f hf A g (.cons x' (.cons acc ρ))]) _ _
      · exact gsupp_foldML_sub (I₁ := I) (I₂ := reSampI I f) A A
          (fun x' acc => by rw [gsupp_reSampC_eq f hf A g (.cons x' (.cons acc ρ))]) _ _
    rw [hFold]
    exact forall_congr' fun acc => imp_congr_right fun _ =>
      compQFit_reSampC_iff f hf A Q g (.cons x (.cons acc ρ))

end ReSampTransport

/-- Exact 32-byte component bound on a `drKeyT` triple `(rk, (ck, spqrKey))`. -/
@[expose] def DrKeyBytes32 (dk : List UInt8 × (List UInt8 × List UInt8)) : Prop :=
  dk.1.length ≤ 32 ∧ dk.2.1.length ≤ 32 ∧ dk.2.2.length ≤ 32

/-- Exact 32-byte component bound on a `(PB 32 × PB 32)` pair. -/
@[expose] def Pair32Bytes32 (p : List UInt8 × List UInt8) : Prop :=
  p.1.length ≤ 32 ∧ p.2.length ≤ 32

/-- Generic structural & leaf invariant on `avlTy K V` after `m` insertions with height bound
`hBnd`: `root ≤ m`, `count ≤ m`, every `kvTbl i` satisfies `PK` / `PV`, and every `shapeTbl i`
has child indices `≤ m` and height `≤ hBnd`. -/
@[expose] def AvlStructInv {K V : Ty pqAtomicSig}
    (PK : K.denote → Prop) (PV : V.denote → Prop)
    (m hBnd : ℕ) (t : (avlTy K V).denote) : Prop :=
  t.1 ≤ m ∧
  t.2.1 ≤ m ∧
  (∀ i : ℕ, PK (t.2.2.1 i).1 ∧ PV (t.2.2.1 i).2) ∧
  (∀ i : ℕ, (t.2.2.2 i).1 ≤ m ∧ (t.2.2.2 i).2.1 ≤ m ∧ (t.2.2.2 i).2.2 ≤ hBnd)

/-- Structural & constant-blob invariant on `roAvlTy` (`B 192 → drKeyT`) with step-independent key
byte-length cap `L_key` and exact 32-byte values `DrKeyBytes32`. -/
@[expose] def RoAvlInv (L_key m hBnd : ℕ) (t : roAvlTy.denote) : Prop :=
  AvlStructInv (fun (k : List (BitVec 8)) => k.length ≤ L_key) DrKeyBytes32 m hBnd t

end Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach
