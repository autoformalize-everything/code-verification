/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.FsAssembly  -- proof-setup: allow-public-import statements use fsTblAdv/fsTblCoin/advCls/coinCls
public import Computational.Proofs.ReductionDsl.FsAtomicBounds  -- proof-setup: allow-public-import statements discharge fsCostedRedsInst query bounds
import Computational.Proofs.ReductionDsl.Soundness

/-!
# Output query-cap discharges (`hY`) for lifted FS reductions (`FsQueryCaps`)

Untrusted, proofs only. Proves generic `OpQuery` static query bounds, `advCls` / `coinCls`
`IsQueryBoundP` transfer lemmas (`liftRed_advCls_queryBound`, `liftRed2_advCls_queryBound`,
`liftRed2_coinCls_queryBound`), and `fsTblAdv`/`fsTblCoin` cost/class properties.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Session.FsQueryCaps

open OracleComp OracleSpec
open _root_.ReductionDsl (Sig Ty Ops Expr Comp Iface GameCodec CostedReduction
  TwoStageCostedReduction isGameQuery atomicFsOps atomicSymOps atomicPtEncOps AtomicSymOp)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed OpQTbl SampQTbl withOpQ qFree guardQ liftE
  liftC liftRed liftRed_init liftRed_handle liftRed_finish liftRed2)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl fsTbl)
open Computational.Proofs.ReductionDsl.OpQueryPad (coinEmb)
open Computational.Proofs.WordRAM.Session.FsAssembly (fsTblAdv fsTblCoin)
open _root_.CryptoVerification.E2E.RAM (advCls coinCls)
open _root_.CryptoVerification.LibsignalSession (evalTwoStage1)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey)
open SessionPrim (sessPrimSpec)

/-! ## 1. Generic `OpQuery` static query bounds -/

section LiftQueries

variable {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
  (I : Iface S T) (E : TEmbed T T') (tbl : OpQTbl O T')

/-- Weight counting only original base-interface (`I.Tag`) queries in `withOpQ`. -/
def wBase (stbl : SampQTbl I T') (w : I.Tag → ℕ) : (withOpQ I E tbl stbl).Tag → ℕ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) w)

@[simp] theorem wBase_inl (stbl : SampQTbl I T') (w : I.Tag → ℕ)
    (g : {o : O.Op // (tbl o).isSome = true}) : wBase I E tbl stbl w (.inl g) = 0 := by
  unfold wBase; rfl

@[simp] theorem wBase_inr_inl (stbl : SampQTbl I T') (w : I.Tag → ℕ)
    (g : {s : I.smp.Samp // (stbl s).isSome = true}) :
    wBase I E tbl stbl w (.inr (.inl g)) = 0 := by
  unfold wBase; rfl

@[simp] theorem wBase_inr_inr (stbl : SampQTbl I T') (w : I.Tag → ℕ) (g : I.Tag) :
    wBase I E tbl stbl w (.inr (.inr g)) = w g := by
  unfold wBase; rfl

/-- Weight counting only lifted op (`tbl`) queries in `withOpQ`. -/
def wOp (stbl : SampQTbl I T') : (withOpQ I E tbl stbl).Tag → ℕ :=
  Sum.elim (fun _ => 1) (fun _ => 0)

@[simp] theorem wOp_inl (stbl : SampQTbl I T') (g : {o : O.Op // (tbl o).isSome = true}) :
    wOp I E tbl stbl (.inl g) = 1 := by
  unfold wOp; rfl

@[simp] theorem wOp_inr (stbl : SampQTbl I T')
    (g : {s : I.smp.Samp // (stbl s).isSome = true} ⊕ I.Tag) :
    wOp I E tbl stbl (.inr g) = 0 := by
  unfold wOp; rfl

/-- `liftE` never emits an `.inr` (base target) query. -/
theorem liftE_queries_base_zero (stbl : SampQTbl I T') (w : I.Tag → ℕ)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    (liftE I E tbl stbl e).queries (wBase I E tbl stbl w) (fun _ => 0) = 0 := by
  induction e with
  | op o _ iha =>
    simp only [liftE]
    by_cases h : (tbl o).isSome = true
    · simp [h, Comp.queries, iha]
    · simp only [h, ↓reduceDIte, Bool.false_eq_true, guardQ]
      split_ifs <;> simp [Comp.queries, iha]
  | _ =>
    simp only [liftE, guardQ]; try split_ifs
    all_goals simp [Comp.queries, Comp.wk1, Comp.wk2, Comp.renameM_queries, *]

/-- `liftC` with `noStbl` preserves base-interface query counts under zero sampler weight. -/
theorem liftC_queries_base_eq (w : I.Tag → ℕ) {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    (liftC I E tbl (noStbl I) c).queries (wBase I E tbl (noStbl I) w) (fun _ => 0) =
      c.queries w (fun _ => 0) := by
  have hE := fun {Γ' t'} (e : Expr O Γ' t') => liftE_queries_base_zero I E tbl (noStbl I) w e
  induction c with
  | ret e => simpa only [liftC, Comp.queries] using hE e
  | bind _ _ ihc ihk => simp only [liftC, Comp.queries, ihc, ihk]
  | sample _ e =>
    have he := hE e
    dsimp only [liftC, noStbl]
    by_cases hq : qFree tbl e = true
    · simp [hq, Comp.queries]
    · simp [hq, Comp.queries, he]
  | query _ e =>
    have he := hE e
    simp only [liftC]
    by_cases hq : qFree tbl e = true
    · simp [hq, Comp.queries]
    · simp [hq, Comp.queries, he]
  | ite b _ _ ihc ihd | caseOpt b _ _ ihc ihd | caseSum b _ _ ihc ihd =>
    have hb := hE b; simp only [liftC]
    split_ifs <;> simp [Comp.queries, Comp.wk1, Comp.renameM_queries, hb, ihc, ihd]
  | iter _ e _ ihb =>
    have he := hE e; simp only [liftC]
    split_ifs <;> simp [Comp.queries, Comp.renameM_queries, he, ihb]
  | findM _ l _ ihp | anyM _ l _ ihp | mapM _ l _ ihp =>
    have hl := hE l; simp only [liftC]
    split_ifs <;> simp [Comp.queries, Comp.renameM_queries, hl, ihp]
  | consumeFirstM _ l _ mk ihp =>
    have hl := hE l; have hmk := hE mk; simp only [liftC]
    split_ifs <;> simp [Comp.queries, Comp.renameM_queries, hl, hmk, ihp]
  | foldM _ l z _ ihf =>
    have hl := hE l; have hz := hE z; simp only [liftC]
    split_ifs <;> simp [Comp.queries, Comp.wk1, Comp.renameM_queries, hl, hz, ihf]

/-- When every tabled op costs at least `1`, `liftE e` emits at most `e.cost` op queries. -/
theorem liftE_queries_op_le_cost (stbl : SampQTbl I T')
    (hc1 : ∀ o, (tbl o).isSome = true → 1 ≤ O.cost o)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    (liftE I E tbl stbl e).queries (wOp I E tbl stbl) (fun _ => 0) ≤ e.cost := by
  induction e with
  | op o _ iha =>
    simp only [liftE]
    by_cases h : (tbl o).isSome = true
    · have := hc1 o h
      simp only [h, ↓reduceDIte, Comp.queries, Expr.cost, wOp_inl]; omega
    · simp only [h, ↓reduceDIte, Bool.false_eq_true, guardQ]
      split_ifs <;> simp only [Comp.queries, Expr.cost] <;> omega
  | findB K _ _ ihl ihp | anyB K _ _ ihl ihp | mapB K _ _ ihl ihp =>
    have hm := Nat.mul_le_mul_left K (ihp.trans (Nat.le_add_right _ 1))
    simp only [liftE, guardQ]
    split_ifs <;> simp only [Comp.queries, Expr.cost, Comp.renameM_queries] <;> omega
  | foldrB K _ _ _ ihl ihz ihf =>
    have hm := Nat.mul_le_mul_left K (ihf.trans (Nat.le_add_right _ 1))
    simp only [liftE, guardQ]
    split_ifs <;> simp only [Comp.queries, Expr.cost, Comp.wk2, Comp.renameM_queries] <;> omega
  | _ =>
    simp only [liftE, guardQ]; try split_ifs
    all_goals simp only [Comp.queries, Expr.cost, Comp.wk1, Comp.wk2, Comp.renameM_queries, max_def] at *
    all_goals first | omega | (split_ifs at * <;> omega)

/-- When every tabled op costs at least `1`, `liftC c` emits at most `c.cost` op queries. -/
theorem liftC_queries_op_le_cost (hc1 : ∀ o, (tbl o).isSome = true → 1 ≤ O.cost o)
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    (liftC I E tbl (noStbl I) c).queries (wOp I E tbl (noStbl I)) (fun _ => 0) ≤ c.cost := by
  have hE := fun {Γ' t'} (e : Expr O Γ' t') => liftE_queries_op_le_cost I E tbl (noStbl I) hc1 e
  induction c with
  | ret e => have := hE e; simp only [liftC, Comp.cost]; omega
  | bind _ _ ihc ihk => simp only [liftC, Comp.queries, Comp.cost]; omega
  | ite b _ _ ihc ihd | caseOpt b _ _ ihc ihd | caseSum b _ _ ihc ihd =>
    have := hE b
    simp only [liftC]
    split_ifs <;> simp only [Comp.queries, Comp.cost, Comp.wk1, Comp.renameM_queries, max_def] <;>
      split_ifs <;> omega
  | sample _ e =>
    have he := hE e
    dsimp only [liftC, noStbl]
    by_cases hq : qFree tbl e = true
    · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceDIte, hq, ↓reduceIte,
        Comp.queries, Comp.cost]; omega
    · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceDIte, hq, ↓reduceIte,
        Comp.queries, Comp.cost]; omega
  | query _ e =>
    have he := hE e; simp only [liftC]
    by_cases hq : qFree tbl e = true
    · simp only [hq, ↓reduceIte, Comp.queries, Comp.cost, wOp_inr]; omega
    · simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.queries, Comp.cost, wOp_inr]; omega
  | iter n e _ ihb =>
    have he := hE e; have hm := Nat.mul_le_mul_left n (ihb.trans (Nat.le_add_right _ 1))
    simp only [liftC]
    split_ifs <;> simp only [Comp.queries, Comp.cost, Comp.renameM_queries] <;> omega
  | findM K l _ ihp | anyM K l _ ihp | mapM K l _ ihp =>
    have hl := hE l; have hm := Nat.mul_le_mul_left K (ihp.trans (Nat.le_add_right _ 1))
    simp only [liftC]
    split_ifs <;> simp only [Comp.queries, Comp.cost, Comp.renameM_queries] <;> omega
  | consumeFirstM K l p mk ihp =>
    have hl := hE l; have hmk := hE mk
    have hm1 := Nat.mul_le_mul_left K ((Nat.add_le_add hmk ihp).trans (by omega :
      mk.cost + p.cost ≤ p.cost + mk.cost + 1))
    rw [Nat.mul_add] at hm1
    have hm0 := Nat.mul_le_mul_left K (ihp.trans (by omega : p.cost ≤ p.cost + mk.cost + 1))
    simp only [liftC]
    split_ifs <;> simp only [Comp.queries, Comp.cost, Comp.renameM_queries, add_zero, zero_add] <;>
      omega
  | foldM K l z _ ihf =>
    have hl := hE l; have hz := hE z; have hm := Nat.mul_le_mul_left K (ihf.trans (Nat.le_add_right _ 1))
    simp only [liftC]
    split_ifs <;> simp only [Comp.queries, Comp.cost, Comp.wk1, Comp.renameM_queries] <;> omega

end LiftQueries

/-! ## 2. Generic `advCls` / `coinCls` `IsQueryBoundP` lemmas -/

section GenericCls

private theorem isGameQuery_of_isRight {κ : Type} {G : OracleSpec κ} {α : Type}
    {oa : OracleComp (unifSpec + G) α} {q : ℕ}
    (h : IsQueryBoundP oa (fun t => t.isRight = true) q) :
    IsQueryBoundP oa (isGameQuery (G := G)) q := by
  induction oa using OracleComp.inductionOn generalizing q with
  | pure _ => exact trivial
  | query_bind t _ ih =>
    rw [isQueryBoundP_query_bind_iff] at h ⊢
    rcases t with _ | _
    · exact ⟨Or.inl id, fun u => ih u (h.2 u)⟩
    · exact ⟨Or.inr (h.1.resolve_left (by simp)), fun u => by simpa [isGameQuery] using ih u (h.2 u)⟩

private theorem fwdU_advCls_zero {ℓ : ℕ} {Pt ιW : Type} {W : OracleSpec ιW}
    {S : Sig} {O : Ops S} {I : Iface S (unifSpec + W)}
    (tbl : OpQTbl O (unifSpec + (sessPrimSpec ℓ Pt + W)))
    (hIU : ∀ n, I.fwdU n =
      (liftM ((unifSpec + W).query (.inl n)) : OracleComp (unifSpec + W) (unifSpec.Range n)))
    (j : Fin 2) (n : ℕ) :
    IsQueryBoundP ((withOpQ I (TEmbed.mid (sessPrimSpec ℓ Pt) W) tbl (noStbl I)).fwdU n)
      (fun i => advCls ℓ Pt ιW j i = true) 0 := by
  show IsQueryBoundP (simulateQ (TEmbed.mid (sessPrimSpec ℓ Pt) W).impl (I.fwdU n)) _ 0
  rw [hIU n, simulateQ_query]
  change IsQueryBoundP (liftM ((unifSpec + (sessPrimSpec ℓ Pt + W)).query (.inl n)) >>= pure) _ 0
  rw [isQueryBoundP_query_bind_iff]
  exact ⟨Or.inl (by simp [advCls]), fun _ => trivial⟩

private theorem fwdU_coinCls_zero {ℓ : ℕ} {Pt : Type}
    {S : Sig} {O : Ops S} {I : Iface S unifSpec}
    (tbl : OpQTbl O (unifSpec + sessPrimSpec ℓ Pt))
    (hIU : ∀ n, I.fwdU n =
      (liftM (unifSpec.query n) : OracleComp unifSpec (unifSpec.Range n)))
    (j : Fin 1) (n : ℕ) :
    IsQueryBoundP ((withOpQ I (coinEmb (sessPrimSpec ℓ Pt)) tbl (noStbl I)).fwdU n)
      (fun i => coinCls ℓ Pt j i = true) 0 := by
  show IsQueryBoundP (simulateQ (coinEmb (sessPrimSpec ℓ Pt)).impl (I.fwdU n)) _ 0
  rw [hIU n, simulateQ_query]
  change IsQueryBoundP (liftM ((unifSpec + sessPrimSpec ℓ Pt).query (.inl n)) >>= pure) _ 0
  rw [isQueryBoundP_query_bind_iff]
  exact ⟨Or.inl (by simp [coinCls]), fun _ => trivial⟩

private theorem hw0_advCls {ℓ : ℕ} {Pt ιW : Type} {W : OracleSpec ιW}
    {S : Sig} {O : Ops S} (I : Iface S (unifSpec + W))
    (tbl : OpQTbl O (unifSpec + (sessPrimSpec ℓ Pt + W)))
    (htbl : ∀ o (hs : (tbl o).isSome = true) x, advCls ℓ Pt ιW 0 (((tbl o).get hs).q x) = false)
    (g' x')
    (hp : advCls ℓ Pt ιW 0 ((withOpQ I (TEmbed.mid (sessPrimSpec ℓ Pt) W) tbl (noStbl I)).enc g' x') =
      true) :
    1 ≤ wBase I (TEmbed.mid (sessPrimSpec ℓ Pt) W) tbl (noStbl I) (fun _ => 1) g' := by
  rcases g' with ⟨o, hs⟩ | ⟨_, hs⟩ | _
  · change advCls ℓ Pt ιW 0 (((tbl o).get hs).q x') = true at hp
    rw [htbl o hs x'] at hp; cases hp
  · cases hs
  · simp

private theorem hw1_advCls {ℓ : ℕ} {Pt ιW : Type} {W : OracleSpec ιW}
    {S : Sig} {O : Ops S} (I : Iface S (unifSpec + W))
    (tbl : OpQTbl O (unifSpec + (sessPrimSpec ℓ Pt + W))) (g' x')
    (hp : advCls ℓ Pt ιW 1 ((withOpQ I (TEmbed.mid (sessPrimSpec ℓ Pt) W) tbl (noStbl I)).enc g' x') =
      true) :
    1 ≤ wOp I (TEmbed.mid (sessPrimSpec ℓ Pt) W) tbl (noStbl I) g' := by
  rcases g' with ⟨_, _⟩ | ⟨_, hs⟩ | g
  · simp
  · cases hs
  · change advCls ℓ Pt ιW 1 ((TEmbed.mid (sessPrimSpec ℓ Pt) W).emb (I.enc g x')) = true at hp
    rcases h : I.enc g x' with _ | _ <;> simp [h, TEmbed.mid, advCls] at hp

private theorem liftRed2_wOp_queryBound {S : Sig} {O : Ops S} {ι ι' κ : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} {I : Iface S T} {G : OracleSpec κ}
    {Cd : GameCodec S G} {rIn aIn out : Ty S}
    (Emb : TEmbed T T') (tbl : OpQTbl O T') {P : T'.Domain → Prop} [DecidablePred P]
    (hc1 : ∀ o, (tbl o).isSome = true → 1 ≤ O.cost o)
    (hw : ∀ g' x', P ((withOpQ I Emb tbl (noStbl I)).enc g' x') → 1 ≤ wOp I Emb tbl (noStbl I) g')
    (hfwd : ∀ n, IsQueryBoundP ((withOpQ I Emb tbl (noStbl I)).fwdU n) P 0)
    (R : TwoStageCostedReduction O I G Cd rIn aIn .bool .unit .unit out)
    (hch0 : ∀ w, (liftC I Emb tbl (noStbl I) R.chDone).queries w (fun _ => 0) = 0)
    (hhp0 : ∀ w, (liftC I Emb tbl (noStbl I) R.handlePost).queries w (fun _ => 0) = 0)
    {qF cc : ℕ} (hcc : R.totalCost qF ≤ cc)
    (Adv : aIn.denote → OracleComp (unifSpec + G) Bool) (x : rIn.denote) :
    IsQueryBoundP (evalTwoStage1 (liftRed2 I Emb tbl (noStbl I) R) qF false Adv x) P cc := by
  let R' := liftRed2 I Emb tbl (noStbl I) R
  have hb1 := R'.eval1_queryBound P (wOp I Emb tbl (noStbl I)) (fun _ => 0) hw hfwd Adv x qF false
  refine (isQueryBoundP_bind hb1 fun o _ =>
    R'.eval2_queryBound P (wOp I Emb tbl (noStbl I)) (fun _ => 0) hw hfwd o.2 () qF false).mono ?_
  change ((liftC I Emb tbl (noStbl I) R.init).queries (wOp I Emb tbl (noStbl I)) (fun _ => 0) +
    qF * (liftC I Emb tbl (noStbl I) R.handlePre).queries (wOp I Emb tbl (noStbl I)) (fun _ => 0) +
    (liftC I Emb tbl (noStbl I) R.chDone).queries (wOp I Emb tbl (noStbl I)) (fun _ => 0)) +
    ((liftC I Emb tbl (noStbl I) R.resume).queries (wOp I Emb tbl (noStbl I)) (fun _ => 0) +
    qF * (liftC I Emb tbl (noStbl I) R.handlePost).queries (wOp I Emb tbl (noStbl I)) (fun _ => 0) +
    (liftC I Emb tbl (noStbl I) R.finish).queries (wOp I Emb tbl (noStbl I)) (fun _ => 0)) ≤ cc
  rw [hch0, hhp0]
  have hi := liftC_queries_op_le_cost I Emb tbl hc1 R.init
  have hpre := liftC_queries_op_le_cost I Emb tbl hc1 R.handlePre
  have hres := liftC_queries_op_le_cost I Emb tbl hc1 R.resume
  have hf := liftC_queries_op_le_cost I Emb tbl hc1 R.finish
  have hmPre : R.handlePre.cost ≤ max I.uCost (max R.handlePre.cost R.handlePost.cost + Cd.codecCost) :=
    ((le_max_left _ _).trans (Nat.le_add_right _ _)).trans (le_max_right _ _)
  have hmRes : R.resume.cost ≤ max R.chDone.cost R.resume.cost := le_max_right _ _
  have hmul := Nat.mul_le_mul_left qF (hpre.trans hmPre)
  dsimp only [TwoStageCostedReduction.totalCost] at hcc
  omega

/-- **Single-stage `advCls` query bound** from `R.totalQueries ≤ qOut` and `R.totalCost ≤ cc`. -/
theorem liftRed_advCls_queryBound {ℓ : ℕ} {Pt ιW κ : Type} {W : OracleSpec ιW}
    {S : Sig} {O : Ops S} {I : Iface S (unifSpec + W)} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut out : Ty S}
    (tbl : OpQTbl O (unifSpec + (sessPrimSpec ℓ Pt + W)))
    (hc1 : ∀ o, (tbl o).isSome = true → 1 ≤ O.cost o)
    (htbl : ∀ o (hs : (tbl o).isSome = true) x,
      advCls ℓ Pt ιW 0 (((tbl o).get hs).q x) = false)
    (hIU : ∀ n, I.fwdU n =
      (liftM ((unifSpec + W).query (.inl n)) : OracleComp (unifSpec + W) (unifSpec.Range n)))
    (R : CostedReduction O I G Cd rIn aIn aOut out)
    {qF qOut cc : ℕ}
    (hqOut : R.totalQueries (fun _ => 1) (fun _ => 0) qF ≤ qOut)
    (hcc : R.totalCost qF ≤ cc)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote)
    (hQ : ∀ a, IsQueryBoundP (Adv a) (fun q => q.isRight = true) qF) :
    ∀ j : Fin 2, IsQueryBoundP
      ((liftRed I (TEmbed.mid (sessPrimSpec ℓ Pt) W) tbl (noStbl I) R).eval Adv x)
      (fun i => advCls ℓ Pt ιW j i = true) (![qOut, cc] j) := by
  have hQ' : ∀ a, IsQueryBoundP (Adv a) (isGameQuery (G := G)) qF :=
    fun a => isGameQuery_of_isRight (hQ a)
  let Emb := TEmbed.mid (sessPrimSpec ℓ Pt) W
  let R' := liftRed I Emb tbl (noStbl I) R
  intro j; fin_cases j
  · refine (R'.queryBound_eval (fun i => advCls ℓ Pt ιW 0 i = true)
      (wBase I Emb tbl (noStbl I) (fun _ => 1)) (fun _ => 0)
      (hw0_advCls I tbl htbl) (fwdU_advCls_zero tbl hIU 0) Adv qF hQ' x).mono ?_
    change R'.totalQueries (wBase I Emb tbl (noStbl I) (fun _ => 1)) (fun _ => 0) qF ≤ qOut
    dsimp only [R', CostedReduction.totalQueries, liftRed_init, liftRed_handle, liftRed_finish]
    erw [liftC_queries_base_eq I Emb tbl (fun _ => 1) R.init,
      liftC_queries_base_eq I Emb tbl (fun _ => 1) R.handle,
      liftC_queries_base_eq I Emb tbl (fun _ => 1) R.finish]
    exact hqOut
  · refine (R'.queryBound_eval (fun i => advCls ℓ Pt ιW 1 i = true)
      (wOp I Emb tbl (noStbl I)) (fun _ => 0)
      (hw1_advCls I tbl) (fwdU_advCls_zero tbl hIU 1) Adv qF hQ' x).mono ?_
    change (liftC I Emb tbl (noStbl I) R.init).queries (wOp I Emb tbl (noStbl I)) (fun _ => 0) +
      qF * (liftC I Emb tbl (noStbl I) R.handle).queries (wOp I Emb tbl (noStbl I)) (fun _ => 0) +
      (liftC I Emb tbl (noStbl I) R.finish).queries (wOp I Emb tbl (noStbl I)) (fun _ => 0) ≤ cc
    have hi := liftC_queries_op_le_cost I Emb tbl hc1 R.init
    have hh := liftC_queries_op_le_cost I Emb tbl hc1 R.handle
    have hf := liftC_queries_op_le_cost I Emb tbl hc1 R.finish
    have hmul := Nat.mul_le_mul_left qF
      (hh.trans ((Nat.le_add_right R.handle.cost Cd.codecCost).trans (le_max_right I.uCost _)))
    dsimp only [CostedReduction.totalCost] at hcc
    omega

/-- **Two-stage `advCls` query bound** when `chDone` and `handlePost` are query-free after lifting
(holds for all FS two-stage reductions). -/
theorem liftRed2_advCls_queryBound {ℓ : ℕ} {Pt ιW κ : Type} {W : OracleSpec ιW}
    {S : Sig} {O : Ops S} {I : Iface S (unifSpec + W)} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn out : Ty S}
    (tbl : OpQTbl O (unifSpec + (sessPrimSpec ℓ Pt + W)))
    (hc1 : ∀ o, (tbl o).isSome = true → 1 ≤ O.cost o)
    (htbl : ∀ o (hs : (tbl o).isSome = true) x,
      advCls ℓ Pt ιW 0 (((tbl o).get hs).q x) = false)
    (hIU : ∀ n, I.fwdU n =
      (liftM ((unifSpec + W).query (.inl n)) : OracleComp (unifSpec + W) (unifSpec.Range n)))
    (R : TwoStageCostedReduction O I G Cd rIn aIn .bool .unit .unit out)
    (hch0 : ∀ w, (liftC I (TEmbed.mid (sessPrimSpec ℓ Pt) W) tbl (noStbl I) R.chDone).queries
      w (fun _ => 0) = 0)
    (hhp0 : ∀ w, (liftC I (TEmbed.mid (sessPrimSpec ℓ Pt) W) tbl (noStbl I) R.handlePost).queries
      w (fun _ => 0) = 0)
    {qF qOut cc : ℕ}
    (hqOut : R.totalQueries (fun _ => 1) (fun _ => 0) qF ≤ qOut)
    (hcc : R.totalCost qF ≤ cc)
    (Adv : aIn.denote → OracleComp (unifSpec + G) Bool) (x : rIn.denote) :
    ∀ j : Fin 2, IsQueryBoundP
      (evalTwoStage1 (liftRed2 I (TEmbed.mid (sessPrimSpec ℓ Pt) W) tbl (noStbl I) R)
        qF false Adv x)
      (fun i => advCls ℓ Pt ιW j i = true) (![qOut, cc] j) := by
  let Emb := TEmbed.mid (sessPrimSpec ℓ Pt) W
  let R' := liftRed2 I Emb tbl (noStbl I) R
  intro j; fin_cases j
  · have hb1 := R'.eval1_queryBound (fun i => advCls ℓ Pt ιW 0 i = true)
      (wBase I Emb tbl (noStbl I) (fun _ => 1)) (fun _ => 0)
      (hw0_advCls I tbl htbl) (fwdU_advCls_zero tbl hIU 0) Adv x qF false
    refine (isQueryBoundP_bind hb1 fun o _ =>
      R'.eval2_queryBound (fun i => advCls ℓ Pt ιW 0 i = true)
        (wBase I Emb tbl (noStbl I) (fun _ => 1)) (fun _ => 0)
        (hw0_advCls I tbl htbl) (fwdU_advCls_zero tbl hIU 0) o.2 () qF false).mono ?_
    change ((liftC I Emb tbl (noStbl I) R.init).queries (wBase I Emb tbl (noStbl I) (fun _ => 1)) (fun _ => 0) +
      qF * (liftC I Emb tbl (noStbl I) R.handlePre).queries (wBase I Emb tbl (noStbl I) (fun _ => 1)) (fun _ => 0) +
      (liftC I Emb tbl (noStbl I) R.chDone).queries (wBase I Emb tbl (noStbl I) (fun _ => 1)) (fun _ => 0)) +
      ((liftC I Emb tbl (noStbl I) R.resume).queries (wBase I Emb tbl (noStbl I) (fun _ => 1)) (fun _ => 0) +
      qF * (liftC I Emb tbl (noStbl I) R.handlePost).queries (wBase I Emb tbl (noStbl I) (fun _ => 1)) (fun _ => 0) +
      (liftC I Emb tbl (noStbl I) R.finish).queries (wBase I Emb tbl (noStbl I) (fun _ => 1)) (fun _ => 0)) ≤ qOut
    erw [hch0, hhp0, liftC_queries_base_eq I Emb tbl (fun _ => 1) R.init,
      liftC_queries_base_eq I Emb tbl (fun _ => 1) R.handlePre,
      liftC_queries_base_eq I Emb tbl (fun _ => 1) R.resume,
      liftC_queries_base_eq I Emb tbl (fun _ => 1) R.finish]
    dsimp only [TwoStageCostedReduction.totalQueries] at hqOut
    have hmul := Nat.mul_le_mul_left qF (le_max_left (R.handlePre.queries (fun _ => 1) (fun _ => 0))
      (R.handlePost.queries (fun _ => 1) (fun _ => 0)))
    have hmr := le_max_right (R.chDone.queries (fun _ => 1) (fun _ => 0))
      (R.resume.queries (fun _ => 1) (fun _ => 0))
    omega
  · exact liftRed2_wOp_queryBound Emb tbl hc1 (hw1_advCls I tbl) (fwdU_advCls_zero tbl hIU 1)
      R hch0 hhp0 hcc Adv x

/-- **Two-stage `coinCls` query bound** when `I.Tag = Empty` (e.g. `coinOnlyBaseIface`) and
`chDone` / `handlePost` are query-free after lifting. -/
theorem liftRed2_coinCls_queryBound {ℓ : ℕ} {Pt κ : Type}
    {S : Sig} {O : Ops S} {I : Iface S unifSpec} {G : OracleSpec κ}
    {Cd : GameCodec S G} {rIn aIn out : Ty S}
    (hEmpty : I.Tag → False)
    (tbl : OpQTbl O (unifSpec + sessPrimSpec ℓ Pt))
    (hc1 : ∀ o, (tbl o).isSome = true → 1 ≤ O.cost o)
    (hIU : ∀ n, I.fwdU n =
      (liftM (unifSpec.query n) : OracleComp unifSpec (unifSpec.Range n)))
    (R : TwoStageCostedReduction O I G Cd rIn aIn .bool .unit .unit out)
    (hch0 : ∀ w, (liftC I (coinEmb (sessPrimSpec ℓ Pt)) tbl (noStbl I) R.chDone).queries
      w (fun _ => 0) = 0)
    (hhp0 : ∀ w, (liftC I (coinEmb (sessPrimSpec ℓ Pt)) tbl (noStbl I) R.handlePost).queries
      w (fun _ => 0) = 0)
    {qF cc : ℕ} (hcc : R.totalCost qF ≤ cc)
    (Adv : aIn.denote → OracleComp (unifSpec + G) Bool) (x : rIn.denote) :
    ∀ j : Fin 1, IsQueryBoundP
      (evalTwoStage1 (liftRed2 I (coinEmb (sessPrimSpec ℓ Pt)) tbl (noStbl I) R)
        qF false Adv x)
      (fun i => coinCls ℓ Pt j i = true) (![cc] j) := by
  intro j; fin_cases j
  refine liftRed2_wOp_queryBound (coinEmb (sessPrimSpec ℓ Pt)) tbl hc1 ?_
    (fwdU_coinCls_zero tbl hIU 0) R hch0 hhp0 hcc Adv x
  rintro (⟨_, _⟩ | ⟨_, hs⟩ | g) _ _
  · simp
  · cases hs
  · exact (hEmpty g).elim

end GenericCls

/-! ## 3. Concrete `fsTbl` cost and class properties -/

section FsInst

variable {ℓ : ℕ} {Pt : Type} (C : Crypto) (encT : Pt → PublicKey)

private theorem fsTbl_one_le_cost {ι' : Type} {T' : OracleSpec ι'}
    (pe : TEmbed (sessPrimSpec ℓ Pt) T') :
    ∀ o, (fsTbl ℓ Pt pe C encT o).isSome = true → 1 ≤ (atomicFsOps ℓ Pt C encT).cost o := by
  rintro (o | o | o) hs
  · cases hs
  · cases o; simp [atomicFsOps, atomicPtEncOps, ReductionDsl.Ops.sum]
  · cases o <;> simp only [atomicFsOps, atomicSymOps, ReductionDsl.Ops.sum, Sum.elim_inr,
      AtomicSymOp.cost] <;> omega

/-- Every tabled op in `fsTblAdv` has cost `≥ 1`. -/
theorem fsTblAdv_one_le_cost {ιW : Type} (W : OracleSpec ιW) :
    ∀ o, (fsTblAdv ℓ Pt C encT W o).isSome = true → 1 ≤ (atomicFsOps ℓ Pt C encT).cost o :=
  fsTbl_one_le_cost C encT (TEmbed.primL (sessPrimSpec ℓ Pt) W)

/-- Every tabled op in `fsTblCoin` has cost `≥ 1`. -/
theorem fsTblCoin_one_le_cost :
    ∀ o, (fsTblCoin ℓ Pt C encT o).isSome = true → 1 ≤ (atomicFsOps ℓ Pt C encT).cost o :=
  fsTbl_one_le_cost C encT _

/-- `fsTblAdv` never emits a class-`0` (`W`) query. -/
theorem fsTblAdv_advCls0_false {ιW : Type} (W : OracleSpec ιW) :
    ∀ o (hs : (fsTblAdv ℓ Pt C encT W o).isSome = true) x,
      advCls ℓ Pt ιW 0 (((fsTblAdv ℓ Pt C encT W o).get hs).q x) = false := by
  rintro (o | o | o) hs x
  · cases hs
  · cases o; rfl
  · cases o <;> rfl

end FsInst

end Computational.Proofs.WordRAM.Session.FsQueryCaps
