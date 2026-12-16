/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.SM.DeliverForge -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperDefs
import Computational.Proofs.ReductionDsl.Bridge
import Computational.Proofs.ReductionDsl.Notation
import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePRNG
import Computational.Proofs.CryptoGames.SM.Theorem8.Lemma10Aux

/-!
# Costed Challenge Simulators for `DeliverForgePaper`

Defines the `CostedReduction` programs `challSimDFPaperProg` and coin-stripping
`challSimDF'PaperProg` for `SM.specDF` under `corrAllowedPaper`, with evaluation agreement, query,
and cost bounds.
-/

public section

open ReductionDsl OracleSpec OracleComp
open scoped Computational.Proofs.ReductionDsl.Notation

namespace CryptoGames.SM

open CryptoGames.SM.Construction

local macro_rules
  | `(rdsl_pat| .transmit $p:term)     => `(rdsl_pat| .inl (.inl (.inl (.inl (.inl $p)))))
  | `(rdsl_pat| .challenge $p:term)    => `(rdsl_pat| .inl (.inl (.inl (.inl (.inr $p)))))
  | `(rdsl_pat| .deliver $p:term)      => `(rdsl_pat| .inl (.inl (.inl (.inr $p))))
  | `(rdsl_pat| .inject $p:term)       => `(rdsl_pat| .inl (.inl (.inr $p)))
  | `(rdsl_pat| .corrupt $p:term)      => `(rdsl_pat| .inl (.inr $p))
  | `(rdsl_pat| .deliverForge $p:term) => `(rdsl_pat| .inr $p)

section ChallSimDFPaperProg

variable {Key St St₂ Msg Coins RCoins C : Type}
  {init : Party → Key → Option St} {send : St → Msg → Coins → Option (St × C)}
  {receive : St → C → RCoins → Option (St × ℕ × ℕ × Msg)}
  {eqMsg : Msg → Msg → Bool} {eqCt : C → C → Bool} {blank : Msg → Msg}
  {injOK : C → Bool} {stOK : Party → St → Bool} {φ : St → Option St₂} {stSort : SMSort}
  {sampKey : ProbComp (Option Key)} {sampCoins : ProbComp (Option Coins)}
  {sampRCoins : ProbComp (Option RCoins)}

local macro "withSM" f:ident args:term:max* : term =>
  `($f (Key := Key) (St := St) (St₂ := St₂) (RCoins := RCoins)
    (init := init) (send := send) (receive := receive) (eqMsg := eqMsg) (eqCt := eqCt)
    (blank := blank) (injOK := injOK) (stOK := stOK) (φ := φ) (stSort := stSort)
    (sampKey := sampKey) (sampCoins := sampCoins) (sampRCoins := sampRCoins) $args*)

local notation "StD" => SMSort.den Key St St₂ Msg Coins RCoins C stSort
local notation "S" => smSig Key St St₂ Msg Coins RCoins C
local notation "OO" => smOps init send receive eqMsg eqCt blank injOK stOK φ
local notation "SIfaceDF" =>
  smIfaceDF Key St St₂ Msg Coins RCoins C stSort sampKey sampCoins sampRCoins
local notation "SCodecDF" => smCodecDF Key St St₂ Msg Coins RCoins C stSort
local notation "SQ" => smQ Key St St₂ Msg Coins RCoins C
local notation "SR" => smR Key St St₂ Msg Coins RCoins C stSort
local notation "SQDF" => smQDF Key St St₂ Msg Coins RCoins C
local notation "SRDF" => smRDF Key St St₂ Msg Coins RCoins C stSort
local notation "Mir" => Thm1.Mirror Msg C
local notation "txArg" =>
  (Ty.prod Ty.bool (Ty.prod (Ty.base SMSort.msg) (Ty.opt (Ty.base SMSort.coins))) : Ty S)
local notation "chArg" =>
  (Ty.prod Ty.bool (Ty.prod (Ty.base SMSort.msg) (Ty.prod (Ty.base SMSort.msg) (Ty.opt (Ty.base SMSort.coins)))) : Ty S)
local macro "Ex" g:term:max t:term:max : term => `(Expr OO $g $t)
local macro "supp_eq" h:ident : tactic =>
  `(tactic| (simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
    map_pure, Prod.map, support_pure, Set.mem_singleton_iff] at $h:ident; subst $h:ident))

@[expose] def mCorrAllowedPaperE
    {O' : Ops S} {Γ} (K : ℕ) (s : Expr O' Γ mirrorTy) (p : Expr O' Γ .bool) :
    Expr O' Γ .bool :=
  rdslExpr =>
    letE (s, p) fun (s0, p0) =>
      !(anyB K (mChall s0) fun pos => boolEq (posSender pos) (otherE p0))

private theorem mCorrAllowedPaperE_eval {O' : Ops S} {Γ} (K : ℕ) (s : Expr O' Γ mirrorTy)
    (p : Expr O' Γ .bool) (ρ : Env Γ) (st : Thm1.Mirror Msg C) (P : Party)
    (hChall : st.chall.length ≤ K)
    (hs : s.eval ρ = mirrorEnc st) (hp : p.eval ρ = partyEnc P) :
    (mCorrAllowedPaperE (Key := Key) (St := St) (St₂ := St₂) (RCoins := RCoins) K s p).eval ρ =
      st.corrAllowedPaper P := by
  unfold mCorrAllowedPaperE GameState.corrAllowedPaper
  rw [letE_eval, show (Expr.pair s p).eval ρ = (mirrorEnc st, partyEnc P) by simp [Expr.eval, hs, hp]]
  have htCh : (st.chall.map posEnc).take K = st.chall.map posEnc :=
    List.take_of_length_le (by simpa using hChall)
  have hCh0 : (mChall (.fst (Expr.v0 (O := O')))).eval
      (Env.cons (t := .prod mirrorTy .bool) (mirrorEnc st, partyEnc P) ρ) = st.chall.map posEnc := rfl
  simp only [Expr.eval, hCh0, htCh]
  congr 1; rw [any_map_eq]; congr 1; funext pos
  simp [posSender, otherE, posEnc, ← partyEnc_other, partyEnc_beq, Expr.eval, Expr.v0, Expr.v1]

@[expose] def simCorrCDFPaper (K : ℕ) {Γ}
    (s : Expr OO Γ mirrorTy)
    (p : Expr OO Γ .bool) :
    Comp OO SIfaceDF Γ (.prod (.opt (.base stSort)) mirrorTy) :=
  rdsl do
    (s0, p0) ← return (s, p)
    if !(mCorrAllowedPaperE K s0 p0) then
      return (none, s0)
    else
      res ← query (I := SIfaceDF) SMTagDF.cr p0
      if isSomeE res then
        return (res, mAfterCorrE K s0 p0)
      else
        return (res, s0)

@[expose] def simHandleCDFPaper (K Δ qep : ℕ) :
    Comp OO SIfaceDF [mirrorTy, SQDF] (.prod SRDF mirrorTy) :=
  rdsl [s, q] do
    match q with
    | .transmit arg =>
      (r, s') ← simTransmitCDF Δ qep s arg
      return (.inl (.inl (.inl (.inl (.inl r)))), s')
    | .challenge arg =>
      (r, s') ← simChallCDF Δ qep s arg
      return (.inl (.inl (.inl (.inl (.inr r)))), s')
    | .deliver arg =>
      (r, s') ← simDeliverCDF K s arg
      return (.inl (.inl (.inl (.inr r))), s')
    | .inject arg =>
      (r, s') ← simInjectCDF K s arg
      return (.inl (.inl (.inr r)), s')
    | .corrupt arg =>
      (r, s') ← simCorrCDFPaper K s arg
      return (.inl (.inr r), s')
    | .deliverForge arg =>
      (r, s') ← simDeliverForgeCDF K s arg
      return (.inr r, s')

/-- Costed `DeliverForge.challSimDFPaper` challenge simulator over `SM.specDF`. -/
@[expose, reducible] def challSimDFPaperProg (K Δ qep : ℕ) :
    CostedReduction OO SIfaceDF (SM.specDF StD Msg Coins C) SCodecDF .unit .unit .bool .bool where
  σ := mirrorTy
  init := simInitCDF
  handle := simHandleCDFPaper K Δ qep
  finish := rdsl [_, guess] do return guess

local notation "simImplDFPaper'" =>
  DeliverForge.simImplDFPaper (St := StD) (Msg := Msg) (Coins := Coins) (C := C)

section SimImplDFPaperSimp

variable [DecidableEq C] (Δ qep : ℕ)

@[simp] theorem simImplDFPaper_inl (n : ℕ) :
    simImplDFPaper' Δ qep (.inl n) =
      StateT.lift (query (spec := unifSpec + SM.specDF StD Msg Coins C) (.inl n)) := rfl
@[simp] theorem simImplDFPaper_tr (q : Party × Msg × Option Coins) :
    simImplDFPaper' Δ qep (.inr (.inl (.inl (.inl (.inl (.inl q)))))) =
      DeliverForge.simTransmitDF Δ qep q := rfl
@[simp] theorem simImplDFPaper_ch (q : Party × Msg × Msg × Option Coins) :
    simImplDFPaper' Δ qep (.inr (.inl (.inl (.inl (.inl (.inr q)))))) =
      DeliverForge.simChallDF Δ qep q := rfl
@[simp] theorem simImplDFPaper_dl (q : Party × C) :
    simImplDFPaper' Δ qep (.inr (.inl (.inl (.inl (.inr q))))) =
      DeliverForge.simDeliverDF q := rfl
@[simp] theorem simImplDFPaper_ij (q : Party × C) :
    simImplDFPaper' Δ qep (.inr (.inl (.inl (.inr q)))) =
      DeliverForge.simInjectDF q := rfl
@[simp] theorem simImplDFPaper_cr (P : Party) :
    simImplDFPaper' Δ qep (.inr (.inl (.inr P))) = DeliverForge.simCorrDFPaper P := rfl
@[simp] theorem simImplDFPaper_df (q : Party × C × C) :
    simImplDFPaper' Δ qep (.inr (.inr q)) = DeliverForge.simDeliverForgeDF q := rfl

end SimImplDFPaperSimp

private theorem simCorrCDFPaper_eval (K : ℕ) {Γ} (s : Ex Γ mirrorTy) (p : Ex Γ .bool)
    (ρ : Env Γ) (st : Mir) (P : Party)
    (hTrans : st.trans.length ≤ K) (hChall : st.chall.length ≤ K)
    (hs : s.eval ρ = mirrorEnc st) (hp : p.eval ρ = partyEnc P) :
    (withSM simCorrCDFPaper K s p).eval ρ =
      Prod.map id mirrorEnc <$>
        ((DeliverForge.simCorrDFPaper (St := StD) (Msg := Msg) (Coins := Coins) (C := C) P).run st) := by
  unfold simCorrCDFPaper DeliverForge.simCorrDFPaper
  rw [Comp.eval_bind_ret, show (Expr.pair s p).eval ρ = (mirrorEnc st, partyEnc P) by simp [Expr.eval, hs, hp]]
  set ρ₁ := Env.cons (t := (.prod mirrorTy .bool : Ty S)) (mirrorEnc st, partyEnc P) ρ
  rw [Comp.eval_ite, show (Expr.not (mCorrAllowedPaperE K (.fst (Expr.v0 (O := OO))) (.snd .v0))).eval ρ₁ =
      !(st.corrAllowedPaper P) by
    simp only [Expr.eval]; rw [mCorrAllowedPaperE_eval K (.fst .v0) (.snd .v0) ρ₁ st P hChall rfl rfl]]
  cases hca : st.corrAllowedPaper P
  · simp [ρ₁, hca, Comp.eval, Expr.eval, Expr.v0, StateT.run_bind, StateT.run_get]
  · simp only [ρ₁, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [simCorrBody_eval_core K (Comp.query (I := SIfaceDF) SMTagDF.cr (.snd .v0))
      (DeliverForge.corrQueryDF (St := StD) (Msg := Msg) (Coins := Coins) (C := C) P)
      ρ st P hTrans (by rw [query_crDF_eval]; simp [partyDec_partyEnc, Expr.eval, Expr.v0])]
    simp [StateT.run_bind, StateT.run_get, hca]

@[simp] theorem mirrorClearComp_corrAllowedPaper (s : Mir) (P : Party) :
    (mirrorClearComp s).corrAllowedPaper P = s.corrAllowedPaper P := rfl

private theorem simImplDFPaper_clearComp [DecidableEq C] (Δ qep : ℕ)
    (t : (SM.specDF StD Msg Coins C).Domain) (st : Mir) :
    Prod.map id mirrorClearComp <$> ((simImplDFPaper' Δ qep (.inr t)).run st) =
    Prod.map id mirrorClearComp <$> ((simImplDFPaper' Δ qep (.inr t)).run (mirrorClearComp st)) := by
  have hDF := simImplDF_clearComp (Key := Key) (St := St) (St₂ := St₂) (Msg := Msg)
    (Coins := Coins) (RCoins := RCoins) (C := C) (stSort := stSort) Δ qep
  rcases t with (((((q | q) | q) | q) | P) | q)
  · exact hDF (.inl (.inl (.inl (.inl (.inl q))))) st
  · exact hDF (.inl (.inl (.inl (.inl (.inr q))))) st
  · exact hDF (.inl (.inl (.inl (.inr q)))) st
  · exact hDF (.inl (.inl (.inr q))) st
  · simp only [simImplDFPaper_cr, DeliverForge.simCorrDFPaper,
      StateT.run_bind, StateT.run_get, pure_bind, mirrorClearComp_corrAllowedPaper]
    by_cases hnot : !(st.corrAllowedPaper P)
    · simp [hnot, StateT.run_pure, Prod.map]
    · simp only [hnot, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, stateT_lift_run,
        bind_assoc, pure_bind, map_bind]
      refine bind_congr fun res => ?_; cases res <;> simp [StateT.run_set, StateT.run_pure, Prod.map]
  · exact hDF (.inr q) st

private theorem challSimDFPaperProg_step_clearComp [DecidableEq C] (K Δ qep m : ℕ)
    (heqCt : eqCt = (· == ·)) (t : (SM.specDF StD Msg Coins C).Domain)
    (v : (@mirrorTy Key St St₂ Msg Coins RCoins C).denote) (hInv : MirrorBoundInv K (m + 1) v) :
    (Prod.map id (mirrorClearComp ∘ mirrorDec) <$>
      (((withSM challSimDFPaperProg K Δ qep).impl (.inr t)).run v)) =
      ((clearCompImpl (simImplDFPaper' Δ qep) (.inr t)).run (mirrorClearComp (mirrorDec v))) ∧
    ∀ r ∈ support (((withSM challSimDFPaperProg K Δ qep).impl (.inr t)).run v),
      MirrorBoundInv K m r.2 := by
  have hDF := (withSM challSimDFProg_step_clearComp K Δ qep m heqCt)
  rcases t with (((((q | q) | q) | q) | P) | q)
  · exact hDF (.inl (.inl (.inl (.inl (.inl q))))) v hInv
  · exact hDF (.inl (.inl (.inl (.inl (.inr q))))) v hInv
  · exact hDF (.inl (.inl (.inl (.inr q)))) v hInv
  · exact hDF (.inl (.inl (.inr q))) v hInv
  · set st := mirrorDec v; have hv : v = mirrorEnc st := (mirrorEnc_mirrorDec v).symm
    have hTrans : st.trans.length ≤ K := Nat.le_trans (Nat.le_add_right _ _) hInv.1
    have hChall : st.chall.length ≤ K := Nat.le_trans (Nat.le_add_right _ _) hInv.2
    have hInv0 : MirrorBoundInv (Key := Key) (St := St) (St₂ := St₂) (Coins := Coins) (RCoins := RCoins)
        K m (mirrorEnc st) := by rw [← hv]; exact hInv.mono (Nat.le_succ m)
    rw [hv, clearCompImpl, StateT.run_mk, ← simImplDFPaper_clearComp Δ qep (.inl (.inr P)) st]
    have hrun : (((withSM challSimDFPaperProg K Δ qep).impl (.inr (.inl (.inr P)))).run (mirrorEnc st)) =
        Prod.map id mirrorEnc <$> ((DeliverForge.simCorrDFPaper (St := StD) (Msg := Msg) (Coins := Coins) (C := C) P).run st) := by
      unfold challSimDFPaperProg CostedReduction.impl handlerImpl simHandleCDFPaper smCodecDF smCodec
      simp only [StateT.run_mk, Comp.eval, Expr.eval, Expr.v0, Expr.v1,
        Env.get_cons_zero, Env.get_cons_succ, bind_assoc, pure_bind]
      rw [simCorrCDFPaper_eval K .v2 (.var .zero) _ st P hTrans hChall rfl rfl]; simp
    rw [hrun]; refine ⟨by rw [Functor.map_map]; congr 1; funext ⟨a, s⟩; simp [Prod.map], fun x hx => ?_⟩
    simp only [DeliverForge.simCorrDFPaper, StateT.run_bind, StateT.run_get, pure_bind] at hx
    by_cases hnot : !(st.corrAllowedPaper P)
    · simp only [hnot, ↓reduceIte] at hx; supp_eq hx; exact hInv0
    · simp only [hnot, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, stateT_lift_run,
        bind_assoc, pure_bind, map_bind, mem_support_bind_iff] at hx
      obtain ⟨_ | stP, -, hx⟩ := hx <;>
        (simp only [Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ↓reduceIte] at hx; supp_eq hx)
      · exact hInv0
      · exact mirrorBoundInv_afterCorr P hInv
  · exact hDF (.inr q) v hInv

@[expose] def simTransmitC'DFPaper (Δ qep : ℕ) {Γ}
    (s : Expr OO Γ mirrorTy)
    (arg : Expr OO Γ (.prod .bool (.prod (.base .msg) (.opt (.base .coins))))) :
    Comp OO SIfaceDF Γ (.prod (.opt (.base .ct)) mirrorTy) :=
  rdsl do
    (s0, p, m, _) ← return (s, arg)
    optC ← query (I := SIfaceDF) SMTagDF.tr (p, m, none)
    match optC with
    | none => return (none, s0)
    | some ct =>
      match mEpMgmtE Δ qep s0 p false with
      | none => return (some ct, s0)
      | some s₁ =>
        let pos := (p, pGet (mEpoch s₁) p, pGet (mIdx s₁) p + 1)
        let rec_ := (pos, m, ct)
        return (some ct, mRecordE Δ s₁ p rec_ false)

@[expose] def simChallC'DFPaper (Δ qep : ℕ) {Γ}
    (s : Expr OO Γ mirrorTy)
    (arg : Expr OO Γ
      (.prod .bool (.prod (.base .msg) (.prod (.base .msg) (.opt (.base .coins)))))) :
    Comp OO SIfaceDF Γ (.prod (.opt (.base .ct)) mirrorTy) :=
  rdsl do
    (s0, p, m₀, m₁, _) ← return (s, arg)
    match mEpMgmtE Δ qep s0 p false with
    | none => return (none, s0)
    | some s1 =>
      if !(mSafeChE Δ s1 p) then
        return (none, s0)
      else
        let mb := if mB s0 then m₁ else m₀
        optC ← query (I := SIfaceDF) SMTagDF.tr (p, mb, none)
        match optC with
        | none => return (none, s0)
        | some ct =>
          let pos := (p, pGet (mEpoch s1) p, pGet (mIdx s1) p + 1)
          let rec_ := (pos, mb, ct)
          return (some ct, mRecordE Δ s1 p rec_ true)

@[expose] def simHandleC'DFPaper (K Δ qep : ℕ) :
    Comp OO SIfaceDF [mirrorTy, SQDF] (.prod SRDF mirrorTy) :=
  rdsl [s, q] do
    match q with
    | .transmit arg =>
      (r, s') ← simTransmitC'DFPaper Δ qep s arg
      return (.inl (.inl (.inl (.inl (.inl r)))), s')
    | .challenge arg =>
      (r, s') ← simChallC'DFPaper Δ qep s arg
      return (.inl (.inl (.inl (.inl (.inr r)))), s')
    | .deliver arg =>
      (r, s') ← simDeliverCDF K s arg
      return (.inl (.inl (.inl (.inr r))), s')
    | .inject arg =>
      (r, s') ← simInjectCDF K s arg
      return (.inl (.inl (.inr r)), s')
    | .corrupt arg =>
      (r, s') ← simCorrCDFPaper K s arg
      return (.inl (.inr r), s')
    | .deliverForge arg =>
      (r, s') ← simDeliverForgeCDF K s arg
      return (.inr r, s')

/-- Costed coin-stripping `DeliverForge.challSimDF'Paper` challenge simulator over `SM.specDF`. -/
@[expose, reducible] def challSimDF'PaperProg (K Δ qep : ℕ) :
    CostedReduction OO SIfaceDF (SM.specDF StD Msg Coins C) SCodecDF .unit .unit .bool .bool where
  σ := mirrorTy
  init := simInitCDF
  handle := simHandleC'DFPaper K Δ qep
  finish := rdsl [_, guess] do return guess

local notation "simImplDF'Paper'" =>
  DeliverForge.simImplDF'Paper (St := StD) (Msg := Msg) (Coins := Coins) (C := C)

section SimImplDF'PaperSimp

variable [DecidableEq C] (Δ qep : ℕ)

@[simp] theorem simImplDF'Paper_inl (n : ℕ) :
    simImplDF'Paper' Δ qep (.inl n) =
      StateT.lift (query (spec := unifSpec + SM.specDF StD Msg Coins C) (.inl n)) := rfl
@[simp] theorem simImplDF'Paper_tr (q : Party × Msg × Option Coins) :
    simImplDF'Paper' Δ qep (.inr (.inl (.inl (.inl (.inl (.inl q)))))) =
      DeliverForge.simTransmitDF'Paper Δ qep q := rfl
@[simp] theorem simImplDF'Paper_ch (q : Party × Msg × Msg × Option Coins) :
    simImplDF'Paper' Δ qep (.inr (.inl (.inl (.inl (.inl (.inr q)))))) =
      DeliverForge.simChallDF'Paper Δ qep q := rfl
@[simp] theorem simImplDF'Paper_dl (q : Party × C) :
    simImplDF'Paper' Δ qep (.inr (.inl (.inl (.inl (.inr q))))) =
      DeliverForge.simDeliverDF q := rfl
@[simp] theorem simImplDF'Paper_ij (q : Party × C) :
    simImplDF'Paper' Δ qep (.inr (.inl (.inl (.inr q)))) =
      DeliverForge.simInjectDF q := rfl
@[simp] theorem simImplDF'Paper_cr (P : Party) :
    simImplDF'Paper' Δ qep (.inr (.inl (.inr P))) = DeliverForge.simCorrDFPaper P := rfl
@[simp] theorem simImplDF'Paper_df (q : Party × C × C) :
    simImplDF'Paper' Δ qep (.inr (.inr q)) = DeliverForge.simDeliverForgeDF q := rfl

end SimImplDF'PaperSimp

theorem simImplDF'Paper_clearComp [DecidableEq C] (Δ qep : ℕ)
    (t : (SM.specDF StD Msg Coins C).Domain) (st : Mir) :
    Prod.map id mirrorClearComp <$> ((simImplDF'Paper' Δ qep (.inr t)).run st) =
    Prod.map id mirrorClearComp <$> ((simImplDF'Paper' Δ qep (.inr t)).run (mirrorClearComp st)) := by
  rcases t with (((((⟨P, m, _⟩ | ⟨P, m₀, m₁, _⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩)
  · exact simTransmit_clearComp_gen Δ qep P m false _ st
  · exact simChall_clearComp_gen Δ qep (fun P _ mb => DeliverForge.transmitQueryDF (St := StD) P mb none) P m₀ m₁ false st
  · exact simImplDFPaper_clearComp Δ qep (.inl (.inl (.inl (.inr (P, c))))) st
  · exact simImplDFPaper_clearComp Δ qep (.inl (.inl (.inr (P, c)))) st
  · exact simImplDFPaper_clearComp Δ qep (.inl (.inr P)) st
  · exact simImplDFPaper_clearComp Δ qep (.inr (P, c, c')) st

private theorem challSimDF'PaperProg_impl_run_eq (K Δ qep : ℕ)
    (t : (SM.specDF StD Msg Coins C).Domain) (v : (@mirrorTy Key St St₂ Msg Coins RCoins C).denote)
    (hNe : match t with | .inl (.inl (.inl (.inl _))) => False | _ => True) :
    (((withSM challSimDF'PaperProg K Δ qep).impl (.inr t)).run v) =
      (((withSM challSimDFPaperProg K Δ qep).impl (.inr t)).run v) := by
  rcases t with (((((_ | _) | q) | q) | q) | q)
  · exact hNe.elim
  · exact hNe.elim
  all_goals
    unfold challSimDF'PaperProg challSimDFPaperProg CostedReduction.impl handlerImpl
      simHandleC'DFPaper simHandleCDFPaper smCodecDF smCodec
    simp only [StateT.run_mk, Comp.eval, Expr.eval, Expr.v0, Expr.v1,
      Env.get_cons_zero, Env.get_cons_succ]

private theorem clearCompImpl_simImplDF'Paper_eq [DecidableEq C] (Δ qep : ℕ)
    (t : (SM.specDF StD Msg Coins C).Domain)
    (h : match t with | .inl (.inl (.inl (.inl _))) => False | _ => True) :
    clearCompImpl (simImplDF'Paper' Δ qep) (.inr t) =
    clearCompImpl (simImplDFPaper' Δ qep) (.inr t) := by
  rcases t with (((((_ | _) | _) | _) | _) | _)
  · exact h.elim
  · exact h.elim
  · rfl
  · rfl
  · rfl
  · rfl

theorem challSimDF'PaperProg_step_clearComp [DecidableEq C] (K Δ qep m : ℕ)
    (heqCt : eqCt = (· == ·)) (t : (SM.specDF StD Msg Coins C).Domain)
    (v : (@mirrorTy Key St St₂ Msg Coins RCoins C).denote) (hInv : MirrorBoundInv K (m + 1) v) :
    (Prod.map id (mirrorClearComp ∘ mirrorDec) <$>
      (((withSM challSimDF'PaperProg K Δ qep).impl (.inr t)).run v)) =
      ((clearCompImpl (simImplDF'Paper' Δ qep) (.inr t)).run (mirrorClearComp (mirrorDec v))) ∧
    ∀ r ∈ support (((withSM challSimDF'PaperProg K Δ qep).impl (.inr t)).run v),
      MirrorBoundInv K m r.2 := by
  have hP := (withSM challSimDFPaperProg_step_clearComp K Δ qep m heqCt)
  rcases t with (((((⟨P, msg, r⟩ | ⟨P, m₀, m₁, r⟩) | q) | q) | q) | q)
  · set st := mirrorDec v; have hv : v = mirrorEnc st := (mirrorEnc_mirrorDec v).symm
    rw [hv, clearCompImpl, StateT.run_mk, ← simImplDF'Paper_clearComp Δ qep (.inl (.inl (.inl (.inl (.inl (P, msg, r)))))) st]
    have hrun : (((withSM challSimDF'PaperProg K Δ qep).impl (.inr (.inl (.inl (.inl (.inl (.inl (P, msg, r)))))))).run (mirrorEnc st)) =
        Prod.map id mirrorEnc <$> ((DeliverForge.simTransmitDF'Paper (St := StD) Δ qep (P, msg, r)).run st) := by
      unfold challSimDF'PaperProg CostedReduction.impl handlerImpl simHandleC'DFPaper smCodecDF smCodec
      simp only [StateT.run_mk, Comp.eval, Expr.eval, Expr.v0, Expr.v1,
        Env.get_cons_zero, Env.get_cons_succ, bind_assoc, pure_bind]
      unfold simTransmitC'DFPaper DeliverForge.simTransmitDF'Paper
      rw [simTransmit_eval_core Δ qep .v5 (.var .zero) _ _ (DeliverForge.transmitQueryDF (St := StD) P msg none)
        false _ st P msg r rfl rfl (by rw [query_trDF_eval]; simp [partyDec_partyEnc, Expr.eval, Expr.v0])
        (fun _ => rfl)]; simp only [Prod.mk.eta, bind_pure]; rfl
    rw [hrun]; refine ⟨by rw [Functor.map_map]; congr 1; funext ⟨a, s⟩; simp [Prod.map], fun x hx => ?_⟩
    unfold DeliverForge.simTransmitDF'Paper at hx; exact simTransmit_inv_gen hInv x hx
  · set st := mirrorDec v; have hv : v = mirrorEnc st := (mirrorEnc_mirrorDec v).symm
    rw [hv, clearCompImpl, StateT.run_mk, ← simImplDF'Paper_clearComp Δ qep (.inl (.inl (.inl (.inl (.inr (P, m₀, m₁, r)))))) st]
    have hrun : (((withSM challSimDF'PaperProg K Δ qep).impl (.inr (.inl (.inl (.inl (.inl (.inr (P, m₀, m₁, r)))))))).run (mirrorEnc st)) =
        Prod.map id mirrorEnc <$> ((DeliverForge.simChallDF'Paper (St := StD) Δ qep (P, m₀, m₁, r)).run st) := by
      unfold challSimDF'PaperProg CostedReduction.impl handlerImpl simHandleC'DFPaper smCodecDF smCodec
      simp only [StateT.run_mk, Comp.eval, Expr.eval, Expr.v0, Expr.v1,
        Env.get_cons_zero, Env.get_cons_succ, bind_assoc, pure_bind]
      unfold simChallC'DFPaper DeliverForge.simChallDF'Paper
      rw [simChall_eval_core Δ qep .v5 (.var .zero) _ _ (fun _ mb => DeliverForge.transmitQueryDF (St := StD) P mb none)
        false _ st P m₀ m₁ r rfl rfl rfl
        (fun _ => by rw [query_trDF_eval]; simp [mB, mirrorEnc, gsEnc, partyDec_partyEnc, Expr.eval, Expr.v1])]
      simp only [Prod.mk.eta, bind_pure]; rfl
    rw [hrun]; refine ⟨by rw [Functor.map_map]; congr 1; funext ⟨a, s⟩; simp [Prod.map], fun x hx => ?_⟩
    simp only [DeliverForge.simChallDF'Paper, StateT.run_bind, StateT.run_get, pure_bind] at hx
    exact simChall_inv_gen (sendC := fun _ mb => DeliverForge.transmitQueryDF (St := StD) P mb none) hInv x hx
  all_goals
    rw [challSimDF'PaperProg_impl_run_eq K Δ qep _ v trivial,
      clearCompImpl_simImplDF'Paper_eq Δ qep _ trivial]
    exact hP _ v hInv

/-- Evaluation agreement between `challSimDF'PaperProg` and `DeliverForge.challSimDF'Paper` for
`q ≤ K` game queries. -/
theorem challSimDF'PaperProg_eval [DecidableEq Msg] [DecidableEq C] (K Δ qep : ℕ)
    (heqCt : eqCt = (· == ·)) (A : DeliverForge.AdversaryDF StD Msg Coins C)
    (q : ℕ) (hq : DeliverForge.MakesAtMostQueriesDF A q) (hqK : q ≤ K) :
    (withSM challSimDF'PaperProg K Δ qep).eval (fun _ => A) () =
      DeliverForge.challSimDF'Paper Δ qep A := by
  rw [simProg_eval_core (I := SIfaceDF) (C_ := SCodecDF) K (withSM simInitCDF)
    (withSM simHandleC'DFPaper K Δ qep) _ (fun _ b' => pure b') (simImplDF'Paper' Δ qep)
    simInitCDF_eval (fun _ => rfl) (fun _ => rfl) (simImplDF'Paper_clearComp Δ qep)
    (fun m t v hv => challSimDF'PaperProg_step_clearComp K Δ qep m heqCt t v hv)
    (fun _ _ _ => rfl) A q ((makesAtMostQueriesDF_iff_isGameQuery A q).mp hq) hqK]
  unfold DeliverForge.challSimDF'Paper
  refine bind_congr fun b => ?_; rw [StateT.run', map_eq_bind_pure_comp]; rfl

@[simp] theorem simHandleC'DFPaper_queries (K Δ qep : ℕ) :
    (withSM simHandleC'DFPaper K Δ qep).queries (fun _ => 1) (fun _ => 0) = 1 := by
  simp [simHandleC'DFPaper, simTransmitC'DFPaper, simChallC'DFPaper, simDeliverCDF, simInjectCDF,
    simCorrCDFPaper, simDeliverForgeCDF, Comp.queries]

@[simp] theorem challSimDF'PaperProg_totalQueries (K Δ qep q : ℕ) :
    (withSM challSimDF'PaperProg K Δ qep).totalQueries (fun _ => 1) (fun _ => 0) q = q := by
  simp [CostedReduction.totalQueries, challSimDF'PaperProg, Comp.queries]

theorem challSimDF'PaperProg_totalCost (K Δ qep q : ℕ) :
    (withSM challSimDF'PaperProg K Δ qep).totalCost q =
      41 + q * ((withSM simHandleC'DFPaper K Δ qep).cost + 7) := by
  simp only [CostedReduction.totalCost, challSimDF'PaperProg, simInitCDF_cost, smCodecDF, smIfaceDF,
    Comp.cost, Expr.cost, Expr.v1]
  rw [max_eq_right (by omega)]; omega

end ChallSimDFPaperProg

end CryptoGames.SM
