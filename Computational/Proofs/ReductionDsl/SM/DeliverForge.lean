/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.SM.Theorem1 -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.SM.RedCKA -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.SM.RedPRNG -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.SM.RedFS -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForge -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.Bridge
import Computational.Proofs.ReductionDsl.Notation
public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePRNG -- shake: keep -- proof-setup: allow-public-import

/-!
# Costed Reductions for `DeliverForge`

Defines the deep-embedded `CostedReduction` simulator `challSimDFProg`, the six-oracle engine
dispatcher `implECDF`, and the reductions `redCKAAuthDFProg`, `redPRNGAuthDFProg`, and
`redFSAuthDFProg` over `SM.specDF`.-/

public section

set_option linter.unusedSectionVars false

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

/-! ## Challenge simulator -/

section ChallSimDFProg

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

local notation "S" => smSig Key St St₂ Msg Coins RCoins C
local notation "OO" => smOps init send receive eqMsg eqCt blank injOK stOK φ
local notation "SIfaceDF" =>
  smIfaceDF Key St St₂ Msg Coins RCoins C stSort sampKey sampCoins sampRCoins
local notation "SCodecDF" => smCodecDF Key St St₂ Msg Coins RCoins C stSort
local notation "SQ" => smQ Key St St₂ Msg Coins RCoins C
local notation "SR" => smR Key St St₂ Msg Coins RCoins C stSort
local notation "SQDF" => smQDF Key St St₂ Msg Coins RCoins C
local notation "SRDF" => smRDF Key St St₂ Msg Coins RCoins C stSort
local notation "StD" => SMSort.den Key St St₂ Msg Coins RCoins C stSort
local notation "Mir" => Thm1.Mirror Msg C
local notation "txArg" =>
  (Ty.prod Ty.bool (Ty.prod (Ty.base SMSort.msg) (Ty.opt (Ty.base SMSort.coins))) : Ty S)
local notation "chArg" =>
  (Ty.prod Ty.bool (Ty.prod (Ty.base SMSort.msg) (Ty.prod (Ty.base SMSort.msg) (Ty.opt (Ty.base SMSort.coins)))) : Ty S)
local notation "dlArg" => (Ty.prod Ty.bool (Ty.base SMSort.ct) : Ty S)
local notation "dfArg" => (Ty.prod Ty.bool (Ty.prod (Ty.base SMSort.ct) (Ty.base SMSort.ct)) : Ty S)
local notation "rrT" => smRrTy Key St St₂ Msg Coins RCoins C
local macro "Ex" g:term:max t:term:max : term => `(Expr OO $g $t)
local notation "opO" => Expr.op (O := OO)

@[expose] def simTransmitCDF (Δ qep : ℕ) {Γ}
    (s : Expr OO Γ mirrorTy)
    (arg : Expr OO Γ (.prod .bool (.prod (.base .msg) (.opt (.base .coins))))) :
    Comp OO SIfaceDF Γ (.prod (.opt (.base .ct)) mirrorTy) :=
  rdsl do
    (s0, q@(p, m, r)) ← return (s, arg)
    optC ← query (I := SIfaceDF) SMTagDF.tr q
    match optC with
    | none => return (none, s0)
    | some ct =>
      match mEpMgmtE Δ qep s0 p (isSomeE r) with
      | none => return (some ct, s0)
      | some s₁ =>
        let pos := (p, pGet (mEpoch s₁) p, pGet (mIdx s₁) p + 1)
        let rec_ := (pos, m, ct)
        return (some ct, mRecordE Δ s₁ p rec_ false)

@[expose] def simChallCDF (Δ qep : ℕ) {Γ}
    (s : Expr OO Γ mirrorTy)
    (arg : Expr OO Γ
      (.prod .bool (.prod (.base .msg) (.prod (.base .msg) (.opt (.base .coins)))))) :
    Comp OO SIfaceDF Γ (.prod (.opt (.base .ct)) mirrorTy) :=
  rdsl do
    (s0, p, m₀, m₁, r) ← return (s, arg)
    match mEpMgmtE Δ qep s0 p (isSomeE r) with
    | none => return (none, s0)
    | some s1 =>
      if !(mSafeChE Δ s1 p) then
        return (none, s0)
      else
        let mb := if mB s0 then m₁ else m₀
        optC ← query (I := SIfaceDF) SMTagDF.tr (p, mb, r)
        match optC with
        | none => return (none, s0)
        | some ct =>
          let pos := (p, pGet (mEpoch s1) p, pGet (mIdx s1) p + 1)
          let rec_ := (pos, mb, ct)
          return (some ct, mRecordE Δ s1 p rec_ true)

@[expose] def simDeliverCDF (K : ℕ) {Γ}
    (s : Expr OO Γ mirrorTy)
    (arg : Expr OO Γ (.prod .bool (.base .ct))) :
    Comp OO SIfaceDF Γ (.prod (.opt (smRrTy Key St St₂ Msg Coins RCoins C)) mirrorTy) :=
  rdsl do
    (s0, q@(p0, ct)) ← return (s, arg)
    optRr ← query (I := SIfaceDF) SMTagDF.dl q
    match optRr with
    | none => return (none, s0)
    | some rr =>
      match rr with
      | .inl _ => return (some (.inl ()), s0)
      | .inr tim@(t', i', m) =>
        match mInTransitE K s0 (otherE p0) ct with
        | none => return (some (.inr tim), s0)
        | some r =>
          let rPos := recPos r
          let mOut := if mChallContainsE K s0 rPos then none else m
          return (some (.inr (t', i', mOut)), mAcceptE K s0 p0 rPos)

@[expose] def simInjectCDF (K : ℕ) {Γ}
    (s : Expr OO Γ mirrorTy)
    (arg : Expr OO Γ (.prod .bool (.base .ct))) :
    Comp OO SIfaceDF Γ (.prod (.opt (smRrTy Key St St₂ Msg Coins RCoins C)) mirrorTy) :=
  rdsl do
    (s0, q@(p0, _)) ← return (s, arg)
    optRr ← query (I := SIfaceDF) SMTagDF.ij q
    match optRr with
    | none => return (none, s0)
    | some rr =>
      match rr with
      | .inl _ => return (some (.inl ()), s0)
      | .inr tim@(t', i', _) =>
        let pos := (otherE p0, t', i')
        return (some (.inr tim), mAcceptE K s0 p0 pos)

@[expose] def simCorrCDF (K : ℕ) {Γ}
    (s : Expr OO Γ mirrorTy)
    (p : Expr OO Γ .bool) :
    Comp OO SIfaceDF Γ (.prod (.opt (.base stSort)) mirrorTy) :=
  rdsl do
    (s0, p0) ← return (s, p)
    res ← query (I := SIfaceDF) SMTagDF.cr p0
    if isSomeE res then
      return (res, mAfterCorrE K s0 p0)
    else
      return (res, s0)

@[expose] def simDeliverForgeCDF (K : ℕ) {Γ}
    (s : Expr OO Γ mirrorTy)
    (arg : Expr OO Γ (.prod .bool (.prod (.base .ct) (.base .ct)))) :
    Comp OO SIfaceDF Γ (.prod (.opt (smRrTy Key St St₂ Msg Coins RCoins C)) mirrorTy) :=
  rdsl do
    (s0, q@(p0, _)) ← return (s, arg)
    optRr ← query (I := SIfaceDF) SMTagDF.df q
    match optRr with
    | none => return (none, s0)
    | some rr =>
      match rr with
      | .inl _ => return (some (.inl ()), s0)
      | .inr tim@(t', i', _) =>
        let pos := (otherE p0, t', i')
        return (some (.inr tim), mAcceptE K s0 p0 pos)

@[expose] def simHandleCDF (K Δ qep : ℕ) :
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
      (r, s') ← simCorrCDF K s arg
      return (.inl (.inr r), s')
    | .deliverForge arg =>
      (r, s') ← simDeliverForgeCDF K s arg
      return (.inr r, s')

@[expose] def simInitCDF : Comp OO SIfaceDF [.unit] (.prod .unit mirrorTy) :=
  rdsl [_] do
    b ← sample (I := SIfaceDF) SMSamp.bit ()
    return ((), mMk ((), ()) b false (0, 0) (0, 0) none [] [] [] (tconst 0, tconst 0) [] [])

/-- Costed `DeliverForge.challSimDF` challenge simulator over `SM.specDF`. -/
@[expose, reducible] def challSimDFProg (K Δ qep : ℕ) :
    CostedReduction OO SIfaceDF
      (SM.specDF (SMSort.den Key St St₂ Msg Coins RCoins C stSort) Msg Coins C)
      SCodecDF .unit .unit .bool .bool where
  σ := mirrorTy
  init := simInitCDF
  handle := simHandleCDF K Δ qep
  finish := rdsl [_, guess] do return guess

local notation "simImplDF'" => @DeliverForge.simImplDF StD Msg Coins C _
local macro "unfold_dfH" : tactic =>
  `(tactic| (unfold challSimDFProg CostedReduction.impl handlerImpl simHandleCDF smCodecDF smCodec
             simp only [StateT.run_mk, Comp.eval, Expr.eval, Expr.v0, Expr.v1,
               Env.get_cons_zero, Env.get_cons_succ, bind_assoc, pure_bind]))

@[simp] theorem query_trDF_eval {Γ} (e : Ex Γ txArg) (ρ : Env Γ) :
    (Comp.query (I := SIfaceDF) SMTagDF.tr e).eval ρ =
      DeliverForge.transmitQueryDF (St := StD) (partyDec (e.eval ρ).1) (e.eval ρ).2.1 (e.eval ρ).2.2 := by
  simp [Comp.eval, smIfaceDF, DeliverForge.transmitQueryDF]

@[simp] theorem query_dlDF_eval {Γ} (e : Ex Γ dlArg) (ρ : Env Γ) :
    (Comp.query (I := SIfaceDF) SMTagDF.dl e).eval ρ =
      Option.map smRrEnc <$> DeliverForge.deliverQueryDF (St := StD) (Coins := Coins) (partyDec (e.eval ρ).1) (e.eval ρ).2 := by
  simp [Comp.eval, smIfaceDF, DeliverForge.deliverQueryDF]

@[simp] theorem query_ijDF_eval {Γ} (e : Ex Γ dlArg) (ρ : Env Γ) :
    (Comp.query (I := SIfaceDF) SMTagDF.ij e).eval ρ =
      Option.map smRrEnc <$> DeliverForge.injectQueryDF (St := StD) (Coins := Coins) (partyDec (e.eval ρ).1) (e.eval ρ).2 := by
  simp [Comp.eval, smIfaceDF, DeliverForge.injectQueryDF]

@[simp] theorem query_crDF_eval {Γ} (e : Ex Γ .bool) (ρ : Env Γ) :
    (Comp.query (I := SIfaceDF) SMTagDF.cr e).eval ρ =
      DeliverForge.corrQueryDF (St := StD) (Msg := Msg) (Coins := Coins) (C := C) (partyDec (e.eval ρ)) := by
  simp [Comp.eval, smIfaceDF, DeliverForge.corrQueryDF]

@[simp] theorem query_dfDF_eval {Γ} (e : Ex Γ dfArg) (ρ : Env Γ) :
    (Comp.query (I := SIfaceDF) SMTagDF.df e).eval ρ =
      Option.map smRrEnc <$> DeliverForge.deliverForgeQuery (St := StD) (Coins := Coins)
        (partyDec (e.eval ρ).1) (e.eval ρ).2.1 (e.eval ρ).2.2 := by
  simp [Comp.eval, smIfaceDF, DeliverForge.deliverForgeQuery]

section SimImplDFSimp

variable [DecidableEq C] (Δ qep : ℕ)

@[simp] theorem simImplDF_inl (n : ℕ) :
    simImplDF' Δ qep (.inl n) =
      StateT.lift (query (spec := unifSpec + SM.specDF StD Msg Coins C) (.inl n)) := rfl
@[simp] theorem simImplDF_tr (q : Party × Msg × Option Coins) :
    simImplDF' Δ qep (.inr (.inl (.inl (.inl (.inl (.inl q)))))) =
      DeliverForge.simTransmitDF Δ qep q := rfl
@[simp] theorem simImplDF_ch (q : Party × Msg × Msg × Option Coins) :
    simImplDF' Δ qep (.inr (.inl (.inl (.inl (.inl (.inr q)))))) =
      DeliverForge.simChallDF Δ qep q := rfl
@[simp] theorem simImplDF_dl (q : Party × C) :
    simImplDF' Δ qep (.inr (.inl (.inl (.inl (.inr q))))) = DeliverForge.simDeliverDF q := rfl
@[simp] theorem simImplDF_ij (q : Party × C) :
    simImplDF' Δ qep (.inr (.inl (.inl (.inr q)))) = DeliverForge.simInjectDF q := rfl
@[simp] theorem simImplDF_cr (P : Party) :
    simImplDF' Δ qep (.inr (.inl (.inr P))) = DeliverForge.simCorrDF P := rfl
@[simp] theorem simImplDF_df (q : Party × C × C) :
    simImplDF' Δ qep (.inr (.inr q)) = DeliverForge.simDeliverForgeDF q := rfl

end SimImplDFSimp

theorem simImplDF_clearComp [DecidableEq C] (Δ qep : ℕ)
    (t : (SM.specDF StD Msg Coins C).Domain) (st : Thm1.Mirror Msg C) :
    Prod.map id mirrorClearComp <$> ((simImplDF' Δ qep (.inr t)).run st) =
    Prod.map id mirrorClearComp <$> ((simImplDF' Δ qep (.inr t)).run (mirrorClearComp st)) := by
  rcases t with (((((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩)
  · exact simTransmit_clearComp_gen Δ qep P m r.isSome _ st
  · exact simChall_clearComp_gen Δ qep (fun P _ mb => DeliverForge.transmitQueryDF (St := StD) P mb r) P m₀ m₁ r.isSome st
  · exact simDeliver_clearComp_gen P c _ st
  · exact simAccept_clearComp_gen P _ st
  · exact simCorr_clearComp_gen P _ st
  · exact simAccept_clearComp_gen P _ st

theorem challSimDFProg_step_clearComp [DecidableEq C] (K Δ qep m : ℕ)
    (heqCt : eqCt = (· == ·)) (t : (SM.specDF StD Msg Coins C).Domain)
    (v : (@mirrorTy Key St St₂ Msg Coins RCoins C).denote) (hInv : MirrorBoundInv K (m + 1) v) :
    (Prod.map id (mirrorClearComp ∘ mirrorDec) <$>
      (((withSM challSimDFProg K Δ qep).impl (.inr t)).run v)) =
      ((clearCompImpl (simImplDF' Δ qep) (.inr t)).run (mirrorClearComp (mirrorDec v))) ∧
    ∀ r ∈ support (((withSM challSimDFProg K Δ qep).impl (.inr t)).run v),
      MirrorBoundInv K m r.2 := by
  set st := mirrorDec v; have hv : v = mirrorEnc st := (mirrorEnc_mirrorDec v).symm
  have hTrans : st.trans.length ≤ K := Nat.le_trans (Nat.le_add_right _ _) hInv.1
  have hChall : st.chall.length ≤ K := Nat.le_trans (Nat.le_add_right _ _) hInv.2
  rw [hv, clearCompImpl, StateT.run_mk, ← simImplDF_clearComp Δ qep t st]
  rcases t with (((((⟨P, msg, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩)
  · have hrun : (((withSM challSimDFProg K Δ qep).impl (.inr (.inl (.inl (.inl (.inl (.inl (P, msg, r)))))))).run (mirrorEnc st)) =
        Prod.map id mirrorEnc <$> ((DeliverForge.simTransmitDF (St := StD) Δ qep (P, msg, r)).run st) := by
      unfold_dfH; unfold simTransmitCDF DeliverForge.simTransmitDF
      rw [simTransmit_eval_core Δ qep .v5 (.var .zero) _ _ (DeliverForge.transmitQueryDF (St := StD) P msg r)
        r.isSome _ st P msg r rfl rfl (by rw [query_trDF_eval]; simp [partyDec_partyEnc, Expr.eval, Expr.v0])
        (fun _ => by simp [isSomeE_eval, Expr.eval, Expr.v2])]
      simp only [Prod.mk.eta, bind_pure]; rfl
    rw [hrun]; refine ⟨by rw [Functor.map_map]; congr 1; funext ⟨a, s⟩; simp [Prod.map], fun x hx => ?_⟩
    unfold DeliverForge.simTransmitDF at hx; exact simTransmit_inv_gen hInv x hx
  · have hrun : (((withSM challSimDFProg K Δ qep).impl (.inr (.inl (.inl (.inl (.inl (.inr (P, m₀, m₁, r)))))))).run (mirrorEnc st)) =
        Prod.map id mirrorEnc <$> ((DeliverForge.simChallDF (St := StD) Δ qep (P, m₀, m₁, r)).run st) := by
      unfold_dfH; unfold simChallCDF DeliverForge.simChallDF
      rw [simChall_eval_core Δ qep .v5 (.var .zero) _ _ (fun _ mb => DeliverForge.transmitQueryDF (St := StD) P mb r)
        r.isSome _ st P m₀ m₁ r rfl rfl (by simp [isSomeE_eval, Expr.eval, Expr.v0])
        (fun _ => by rw [query_trDF_eval]; simp [mB, mirrorEnc, gsEnc, partyDec_partyEnc, Expr.eval, Expr.v1])]
      simp only [Prod.mk.eta, bind_pure]; rfl
    rw [hrun]; refine ⟨by rw [Functor.map_map]; congr 1; funext ⟨a, s⟩; simp [Prod.map], fun x hx => ?_⟩
    simp only [DeliverForge.simChallDF, StateT.run_bind, StateT.run_get, pure_bind] at hx
    exact simChall_inv_gen (sendC := fun _ mb => DeliverForge.transmitQueryDF (St := StD) P mb r) hInv x hx
  · have hrun : (((withSM challSimDFProg K Δ qep).impl (.inr (.inl (.inl (.inl (.inr (P, c))))))).run (mirrorEnc st)) =
      (do let res ← DeliverForge.deliverQueryDF (St := StD) (Coins := Coins) P c
          match res, st.inTransit P.other c with
          | some (.accepted t' i' m'), some r =>
            pure (some (.accepted t' i' (if st.chall.contains r.pos then none else m')),
              mirrorEnc ({ st with comp := st.comp.take K }.accept P () r.pos))
          | _, _ => pure (res, mirrorEnc st)) := by
      unfold_dfH; unfold simDeliverCDF
      rw [simDeliver_eval_trunc_core K .v4 (.var .zero) _ (DeliverForge.deliverQueryDF (St := StD) (Coins := Coins) P c)
        _ st P c heqCt hTrans hChall rfl rfl (by rw [query_dlDF_eval]; simp [partyDec_partyEnc, Expr.eval, Expr.v0])]
      simp only [bind_assoc]; refine bind_congr fun res => ?_
      rcases res with _ | (_ | ⟨t', i', m'⟩) <;> rcases st.inTransit P.other c with _ | r <;> simp [smRrEnc, smRrDec]
    rw [hrun, simImplDF_dl]; unfold DeliverForge.simDeliverDF; exact simDeliver_step_clearComp P c _ hInv
  · have hrun : (((withSM challSimDFProg K Δ qep).impl (.inr (.inl (.inl (.inr (P, c)))))).run (mirrorEnc st)) =
      (do let res ← DeliverForge.injectQueryDF (St := StD) (Coins := Coins) P c
          match res with
          | some (.accepted t' i' m') =>
            pure (some (.accepted t' i' m'), mirrorEnc ({ st with comp := st.comp.take K }.accept P () ⟨P.other, t', i'⟩))
          | _ => pure (res, mirrorEnc st)) := by
      unfold_dfH; unfold simInjectCDF
      rw [simAcceptTail_eval_trunc_core (argT := .base .ct) K .v3 (.var .zero) _
        (DeliverForge.injectQueryDF (St := StD) (Coins := Coins) P c) _ st P c hTrans hChall rfl rfl
        (by rw [query_ijDF_eval]; simp [partyDec_partyEnc, Expr.eval, Expr.v0])]
      simp only [bind_assoc]; refine bind_congr fun res => ?_
      rcases res with _ | (_ | ⟨t', i', m'⟩) <;> simp [smRrEnc, smRrDec]
    rw [hrun, simImplDF_ij]; unfold DeliverForge.simInjectDF; exact simAccept_step_clearComp P _ hInv
  · have hrun : (((withSM challSimDFProg K Δ qep).impl (.inr (.inl (.inr P)))).run (mirrorEnc st)) =
        Prod.map id mirrorEnc <$> ((DeliverForge.simCorrDF (St := StD) (Msg := Msg) (Coins := Coins) (C := C) P).run st) := by
      unfold_dfH; unfold simCorrCDF DeliverForge.simCorrDF
      rw [simCorr_eval_core K .v2 (.var .zero) _ (DeliverForge.corrQueryDF (St := StD) (Msg := Msg) (Coins := Coins) (C := C) P)
        _ st P hTrans rfl rfl (by rw [query_crDF_eval]; simp [partyDec_partyEnc, Expr.eval, Expr.v0])]
      simp only [Prod.mk.eta, bind_pure]
    rw [hrun]; refine ⟨by rw [Functor.map_map]; congr 1; funext ⟨a, s⟩; simp [Prod.map], fun x hx => ?_⟩
    unfold DeliverForge.simCorrDF at hx; exact simCorr_inv_gen P _ hInv x hx
  · have hrun : (((withSM challSimDFProg K Δ qep).impl (.inr (.inr (P, c, c')))).run (mirrorEnc st)) =
      (do let res ← DeliverForge.deliverForgeQuery (St := StD) (Coins := Coins) P c c'
          match res with
          | some (.accepted t' i' m') =>
            pure (some (.accepted t' i' m'), mirrorEnc ({ st with comp := st.comp.take K }.accept P () ⟨P.other, t', i'⟩))
          | _ => pure (res, mirrorEnc st)) := by
      unfold_dfH; unfold simDeliverForgeCDF
      rw [simAcceptTail_eval_trunc_core (argT := .prod (.base .ct) (.base .ct)) K (.var (.succ .zero)) (.var .zero)
        _ (DeliverForge.deliverForgeQuery (St := StD) (Coins := Coins) P c c') _ st P (c, c')
        hTrans hChall rfl rfl (by rw [query_dfDF_eval]; simp [partyDec_partyEnc, Expr.eval, Expr.v0])]
      simp only [bind_assoc]; refine bind_congr fun res => ?_
      rcases res with _ | (_ | ⟨t', i', m'⟩) <;> simp [smRrEnc, smRrDec]
    rw [hrun, simImplDF_df]; unfold DeliverForge.simDeliverForgeDF; exact simAccept_step_clearComp P _ hInv

theorem simInitCDF_eval (ρ : Env [.unit]) :
    (withSM simInitCDF).eval ρ =
      (do
        let b ← (liftM ($ᵗ Bool : ProbComp Bool) :
          DeliverForge.AdversaryCompDF StD Msg Coins C Bool)
        return ((), mirrorEnc ({ st := fun _ => (), b } : Thm1.Mirror Msg C))) := rfl

theorem makesAtMostQueriesDF_iff_isGameQuery
    (oa : DeliverForge.AdversaryDF StD Msg Coins C) (q : ℕ) :
    DeliverForge.MakesAtMostQueriesDF oa q ↔
      oa.IsQueryBoundP (isGameQuery (G := SM.specDF StD Msg Coins C)) q :=
  isQueryBoundP_congr oa (by funext x; cases x <;> simp [isGameQuery]) q

@[simp] theorem simHandleCDF_queries (K Δ qep : ℕ) :
    (withSM simHandleCDF K Δ qep).queries (fun _ => 1) (fun _ => 0) = 1 := by
  simp [simHandleCDF, simTransmitCDF, simChallCDF, simDeliverCDF, simInjectCDF, simCorrCDF,
    simDeliverForgeCDF, Comp.queries]

@[simp] theorem simInitCDF_queries :
    (withSM simInitCDF).queries (fun _ => 1) (fun _ => 0) = 0 := by
  simp [simInitCDF, Comp.queries]

@[simp] theorem challSimDFProg_totalQueries (K Δ qep q : ℕ) :
    (withSM challSimDFProg K Δ qep).totalQueries (fun _ => 1) (fun _ => 0) q = q := by
  simp [CostedReduction.totalQueries, challSimDFProg, Comp.queries]

theorem simInitCDF_cost : (withSM simInitCDF).cost = 39 := by
  simp [simInitCDF, mMk, smIfaceDF, smSamplers, Comp.cost, Expr.cost, Expr.v0, bits]

end ChallSimDFProg

end CryptoGames.SM

/-! ## Engine dispatch -/

namespace CryptoGames.SM.Engine

open Construction CKA DeliverForge

variable {KC Γ CCoins T I KR RSt K SS RS M E : Type}
  {ckaInitA ckaInitB : KC → Γ} {ckaSend : Γ → CCoins → Γ × T × I} {ckaReceive : Γ → T → Γ × I}
  {prngInit : KR → RSt} {prngUp : RSt → I → RSt × K}
  {fsInitSender : K → SS} {fsInitReceiver : K → RS}
  {fsSend : SS → Header T → M → SS × E} {fsReceive : RS → Header T → E → Option (RS × ℕ × M)}
  {eqT : T → T → Bool} {eqI : I → I → Bool} {eqM : M → M → Bool} {eqE : E → E → Bool}
  {lam : I} {defaultE : E}

local notation "S" => ckaSig KC Γ CCoins T I KR RSt K SS RS M E
local notation "OO" =>
  ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE
local notation "hdrTy" => ckaHdrTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "hdrCtTy" => ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "psTy" => ckaPsTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "rrTy" => ckaRrTy KC Γ CCoins T I KR RSt K SS RS M E
local macro "vpT'" a:term:max b:term:max c:term:max d:term:max : term =>
  `(@vpTblTy KC Γ CCoins T I KR RSt K SS RS M E $a $b $c $d)

@[expose] def hdrEqE {Γ'} (c₁ c₂ : Expr OO Γ' hdrCtTy) : Expr OO Γ' .bool :=
  rdslExpr =>
    letE (c₁, c₂) fun (a, b) =>
      (a.1.1 == b.1.1) && optTEqE a.1.2 b.1.2

theorem hdrEqE_eval [DecidableEq T] {Γ'}
    (c₁ c₂ : Expr OO Γ' hdrCtTy) (ρ : Env Γ')
    (heqT : eqT = (· == ·)) :
    (hdrEqE c₁ c₂).eval ρ = ((c₁.eval ρ).1 == (c₂.eval ρ).1) := by
  rcases h1 : c₁.eval ρ with ⟨⟨t₁, o₁⟩, e₁⟩
  rcases h2 : c₂.eval ρ with ⟨⟨t₂, o₂⟩, e₂⟩
  simp only [hdrEqE, Expr.eval, Expr.v0, Env.get_cons_zero, h1, h2]
  rw [optTEqE_eval _ _ _ heqT]
  simp only [Expr.eval, Env.get_cons_zero]
  by_cases ht : t₁ = t₂ <;> cases o₁ <;> cases o₂ <;> simp [ht, BEq.beq]

/-- Costed `DeliverForge.deliverForgeE` handler with list-scan bound `L`. -/
@[expose] def deliverForgeEC
    {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {I' : Iface S (unifSpec + TSpec)}
    {γvT svT ssvT rsvT hsT : Ty S}
    (hk : HooksC OO I' γvT svT ssvT rsvT hsT)
    (L Δ qep : ℕ) (cfg : ConfigEC OO)
    {Γ'} (es : Expr OO Γ' (esTy (vpT' γvT svT ssvT rsvT) hsT))
    (arg : Expr OO Γ' (.prod .bool (.prod hdrCtTy hdrCtTy))) :
    Comp OO I' Γ' (.prod (.opt rrTy) (esTy (vpT' γvT svT ssvT rsvT) hsT)) :=
  rdsl do
    (es0, p0, c0, c'0) ← return (es, arg)
    let s0 := esG es0
    if orE (esAbort es0) (cGsWin s0) then
      return (none, es0)
    else
      match cInTransitE L s0 (otherE p0) c0 with
      | none => return (none, es0)
      | some r1 =>
        let bad1 :=
          orE (isSomeE (cInTransitE L s0 (otherE p0) c'0))
            (orE (cCompContainsE L s0 (cRecPos r1))
              (!(hdrEqE c0 c'0)))
        if bad1 then
          return (none, es0)
        else
          (vrRes, h') ← vRecvC hk (esH es0) s0 p0 (pGet (cGsSt s0) p0) c'0 none
          match vrRes with
          | none => return (none, esMk s0 h' true)
          | some optTup =>
            match optTup with
            | none => return (some (.inl ()), esSetH es0 h')
            | some (st', t', i', m') =>
              let es4' := esSetH es0 h'
              if orE (nat (qep + 1) < t') (!(t' == posEpoch (cRecPos r1))) then
                return (some (.inl ()), es4')
              else
                let pos := (otherE p0, t', i')
                if cTrivialE L Δ s0 pos then
                  (optAcc, es_acc) ← commitEC hk L es4' s0 p0 (pGet (cGsSt s0) p0) st' pos
                  match optAcc with
                  | none => return (none, es_acc)
                  | some s_acc =>
                    return (some (.inr (t', i', some m')), esSetG es_acc s_acc)
                else
                  let g4 := if cfg.injectFullE t' then cGsSetWin s0 true else s0
                  return (some (.inl ()), esSetG es4' g4)

/-- Six-oracle costed engine dispatcher for `DeliverForge.implEDF`. -/
@[expose] def implECDF
    {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {I' : Iface S (unifSpec + TSpec)}
    {γvT svT ssvT rsvT hsT : Ty S}
    (hk : HooksC OO I' γvT svT ssvT rsvT hsT)
    (L Δ qep maxSkip : ℕ) (cfg : ConfigEC OO) (π : Policy)
    {Γ'} (es : Expr OO Γ' (esTy (vpT' γvT svT ssvT rsvT) hsT))
    (q : Expr OO Γ' (ckaSMQDF KC Γ CCoins T I KR RSt K SS RS M E)) :
    Comp OO I' Γ' (.prod (ckaSMRDF KC Γ CCoins T I KR RSt K SS RS M E)
      (esTy (vpT' γvT svT ssvT rsvT) hsT)) :=
  rdsl do
    (es0, q0) ← return (es, q)
    match q0 with
    | .inl qBase =>
      (r, es') ← implEC hk L Δ qep maxSkip cfg π es0 qBase
      return (.inl r, es')
    | .inr qDf =>
      (r, es') ← deliverForgeEC hk L Δ qep cfg es0 qDf
      return (.inr r, es')

theorem deliverForgeEC_eval_core {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S (unifSpec + TSpec)} {γvT svT ssvT rsvT hsT : Ty S} {HS : Type}
    [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    (hsEncFn : HS → hsT.denote) (HBounded : HS → Prop) {HBoundedPost : HS → Prop}
    {VROk : rsvT.denote → Prop} (hkC : HooksC OO I' γvT svT ssvT rsvT hsT)
    (hk : Hooks TSpec HS Γ T RSt SS RS M E CCoins γvT.denote svT.denote ssvT.denote rsvT.denote)
    (hHk : HooksCAgrees hsEncFn HBounded (HBoundedPost := HBoundedPost) (VROk := VROk) hkC hk)
    (L qep : ℕ) (cfgC : ConfigEC OO) (cfg : Config M) (hCfg : ConfigECAgrees cfgC cfg)
    (heqT : eqT = (· == ·)) (heqE : eqE = (· == ·))
    (trivE : ∀ {Γ''}, Expr OO Γ'' (cGsTy (vpT' γvT svT ssvT rsvT)) → Expr OO Γ'' posTy → Expr OO Γ'' .bool)
    (triv : GameState (VP γvT.denote T svT.denote ssvT.denote rsvT.denote) M (Header T × E) → Pos → Bool)
    (hTriv : ∀ {Γ''} (sE : Expr OO Γ'' (cGsTy (vpT' γvT svT ssvT rsvT))) (posE : Expr OO Γ'' posTy)
      (ρ' : Env Γ'') (st : GameState (VP γvT.denote T svT.denote ssvT.denote rsvT.denote) M (Header T × E)) (pos₀ : Pos),
      st.trans.length ≤ L → st.comp.dedup.length ≤ L →
      sE.eval ρ' = cGsEnc vpTblEnc st → posE.eval ρ' = posEnc pos₀ →
      (trivE sE posE).eval ρ' = triv st pos₀)
    {Γ'} (esE : Expr OO Γ' (esTy (vpT' γvT svT ssvT rsvT) hsT))
    (argE : Expr OO Γ' (.prod .bool (.prod hdrCtTy hdrCtTy))) (ρ : Env Γ')
    (es : EState (VP γvT.denote T svT.denote ssvT.denote rsvT.denote) M (Header T × E) HS)
    (P : Party) (c c' : Header T × E)
    (hHB : HBounded es.h) (hBound : SMStateBoundedEngine L es.g)
    (hVR : ∀ t v, (es.g.st P).vR t = some v → VROk v)
    (hes : esE.eval ρ = esEnc vpTblEnc hsEncFn es) (harg : argE.eval ρ = (partyEnc P, c, c')) :
    (rdsl do
      (es0, p0, c0, c'0) ← return (esE, argE)
      let s0 := esG es0
      if orE (esAbort es0) (cGsWin s0) then return (none, es0)
      else match cInTransitE L s0 (otherE p0) c0 with
        | none => return (none, es0)
        | some r1 =>
          let bad1 := orE (isSomeE (cInTransitE L s0 (otherE p0) c'0))
            (orE (cCompContainsE L s0 (cRecPos r1)) (!(hdrEqE c0 c'0)))
          if bad1 then return (none, es0)
          else
            (vrRes, h') ← vRecvC hkC (esH es0) s0 p0 (pGet (cGsSt s0) p0) c'0 none
            match vrRes with
            | none => return (none, esMk s0 h' true)
            | some optTup => match optTup with
              | none => return (some (.inl ()), esSetH es0 h')
              | some (st', t', i', m') =>
                let es4' := esSetH es0 h'
                if orE (nat (qep + 1) < t') (!(t' == posEpoch (cRecPos r1))) then
                  return (some (.inl ()), es4')
                else
                  let pos := (otherE p0, t', i')
                  if trivE s0 pos then
                    (optAcc, es_acc) ← commitEC hkC L es4' s0 p0 (pGet (cGsSt s0) p0) st' pos
                    match optAcc with
                    | none => return (none, es_acc)
                    | some s_acc => return (some (.inr (t', i', some m')), esSetG es_acc s_acc)
                  else
                    let g4 := if cfgC.injectFullE t' then cGsSetWin s0 true else s0
                    return (some (.inl ()), esSetG es4' g4) :
      Comp OO I' Γ' (.prod (.opt rrTy) (esTy (vpT' γvT svT ssvT rsvT) hsT))).eval ρ =
      Prod.map (Option.map smRrEnc) (esEnc vpTblEnc hsEncFn) <$>
        ((do
          let es ← get
          let s := es.g
          if es.abort || s.win then return none
          match s.inTransit P.other c with
          | none => return none
          | some r =>
            if (s.inTransit P.other c').isSome || s.comp.contains r.pos || c.1 != c'.1 then
              return none
            match ← liftH (vRecv hk s P (s.st P) c' none) with
            | none => abortE; return none
            | some none => return some .rejected
            | some (some (st', t', i', m')) =>
              if qep + 1 < t' || t' != r.pos.epoch then return some .rejected
              let pos : Pos := ⟨P.other, t', i'⟩
              if triv s pos then
                match ← commitE hk s P (s.st P) st' pos with
                | none => return none
                | some s₁ => modify fun es => { es with g := s₁ }; return some (.accepted t' i' (some m'))
              else
                if cfg.injectFull t' then modify fun es => { es with g := { es.g with win := true } }
                return some .rejected :
          EM TSpec γvT.denote T svT.denote ssvT.denote rsvT.denote M E HS (Option (RecvResult M))).run es) := by
  rw [eval_bind_ret,
    show (Expr.pair esE argE).eval ρ = (esEnc vpTblEnc hsEncFn es, partyEnc P, c, c') by simp [Expr.eval, hes, harg]]
  set ρ₁ := Env.cons (t := .prod (esTy (vpT' γvT svT ssvT rsvT) hsT)
    (.prod .bool (.prod hdrCtTy hdrCtTy))) (esEnc vpTblEnc hsEncFn es, partyEnc P, c, c') ρ
  rw [eval_ite, show (orE (esAbort (.fst (Expr.v0 (O := OO)))) (cGsWin (esG (.fst .v0)))).eval ρ₁ =
      (es.abort || es.g.win) by simp [ρ₁, orE_eval, esAbort, cGsWin, esG, esEnc, cGsEnc, Expr.eval, Expr.v0],
    StateT.run_bind, StateT.run_get, pure_bind]
  by_cases h1 : (es.abort || es.g.win)
  · simp [ρ₁, h1, eval_ret, StateT.run_pure, Prod.map, Expr.eval, Expr.v0]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte, eval_caseOpt]
    rw [cInTransitE_eval vpTblEnc L (esG (.fst .v0)) (otherE (.fst (.snd .v0))) (.fst (.snd (.snd .v0)))
        ρ₁ es.g P.other heqT heqE hBound.trans_le rfl (by simp [ρ₁, otherE, partyEnc_other, Expr.eval, Expr.v0])]
    dsimp only [ρ₁, Expr.eval, Expr.v0, Env.get_cons_zero]
    rcases htr : es.g.inTransit P.other c with _ | r
    · simp [Comp.eval, StateT.run_pure, Prod.map, Expr.eval]
    · simp only [Option.map_some]
      set ρ₂ := Env.cons (t := cRecTy) (cRecEnc r) ρ₁
      have hInTr' := cInTransitE_eval vpTblEnc L (esG (.fst (Expr.v1 (O := OO)))) (otherE (.fst (.snd .v1))) (.snd (.snd (.snd .v1)))
        ρ₂ es.g P.other heqT heqE hBound.trans_le
        (by simp [ρ₂, ρ₁, esG, esEnc, Expr.eval, Expr.v1])
        (by simp [ρ₂, ρ₁, otherE, partyEnc_other, Expr.eval, Expr.v1])
      have hComp := cCompContainsE_eval vpTblEnc (O' := OO) L (esG (.fst .v1)) (cRecPos (.var .zero)) ρ₂ es.g r.pos hBound.comp_le rfl rfl
      have hHdr : (hdrEqE (.fst (.snd (.snd (Expr.v1 (O := OO))))) (.snd (.snd (.snd .v1)))).eval ρ₂ =
          (c.1 == c'.1) := by rw [hdrEqE_eval _ _ _ heqT]; rfl
      rw [eval_ite, show (orE (isSomeE (cInTransitE L (esG (.fst (Expr.v1 (O := OO)))) (otherE (.fst (.snd .v1)))
            (.snd (.snd (.snd .v1)))))
          (orE (cCompContainsE L (esG (.fst .v1)) (cRecPos (.var .zero)))
            (.not (hdrEqE (.fst (.snd (.snd .v1))) (.snd (.snd (.snd .v1))))))).eval ρ₂ =
          ((es.g.inTransit P.other c').isSome || es.g.comp.contains r.pos || c.1 != c'.1) by
        simp only [orE_eval, isSomeE_eval, not_eval, hInTr', Option.isSome_map, hComp, hHdr, bne, Bool.or_assoc]; rfl]
      by_cases hbad : ((es.g.inTransit P.other c').isSome || es.g.comp.contains r.pos || c.1 != c'.1)
      · simp only [hbad, ↓reduceIte]
        simp [ρ₂, ρ₁, eval_ret, StateT.run_pure, Prod.map, Expr.eval, Expr.v1]
      · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
        erw [recvTailC_eval hsEncFn HBounded hkC hk hHk L cfgC cfg hCfg ρ₂ es P c' hHB hBound hVR
          (.fst .v1) (.fst (.snd .v1)) (.snd (.snd (.snd .v1))) rfl rfl rfl
          (.fst .v2) (.fst .v3) (.fst .v4) (.fst (.snd .v4))
          (orE (.lt (.nat (qep + 1)) (.fst (.snd .v0))) (.not (.eqN (.fst (.snd .v0)) (posEpoch (cRecPos .v3)))))
          (trivE (esG (.fst .v4)) (.pair (otherE (.fst (.snd .v4))) (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0))))))
          (fun t' => (decide (qep + 1 < t') || t' != r.pos.epoch) = true) (triv es.g)
          (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
          (fun _ t' _ _ _ => by
            simp only [orE_eval, ρ₂, cRecPos, posEpoch, cRecEnc, posEnc,
              Expr.eval, Expr.v0, Expr.v3, Env.get_cons_zero, Env.get_cons_succ, bne, BEq.beq]
            by_cases ht : t' = r.pos.epoch <;> by_cases hq : qep + 1 < t' <;> simp [ht, hq])
          (fun _ t' i' _ _ => hTriv (esG (.fst .v4)) _ _ es.g ⟨P.other, t', i'⟩ hBound.trans_le hBound.comp_le rfl
            (by simp [ρ₂, ρ₁, otherE, posEnc, partyEnc_other, Expr.eval, Expr.v0, Expr.v4]))]
        congr 1

theorem deliverForgeEC_eval {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S (unifSpec + TSpec)} {γvT svT ssvT rsvT hsT : Ty S} {HS : Type}
    [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    (hsEncFn : HS → hsT.denote) (HBounded : HS → Prop) {HBoundedPost : HS → Prop}
    {VROk : rsvT.denote → Prop} (hkC : HooksC OO I' γvT svT ssvT rsvT hsT)
    (hk : Hooks TSpec HS Γ T RSt SS RS M E CCoins γvT.denote svT.denote ssvT.denote rsvT.denote)
    (hHk : HooksCAgrees hsEncFn HBounded (HBoundedPost := HBoundedPost) (VROk := VROk) hkC hk)
    (L Δ qep : ℕ) (cfgC : ConfigEC OO) (cfg : Config M) (hCfg : ConfigECAgrees cfgC cfg)
    (heqT : eqT = (· == ·)) (heqE : eqE = (· == ·))
    {Γ'} (esE : Expr OO Γ' (esTy (vpT' γvT svT ssvT rsvT) hsT))
    (argE : Expr OO Γ' (.prod .bool (.prod hdrCtTy hdrCtTy))) (ρ : Env Γ')
    (es : EState (VP γvT.denote T svT.denote ssvT.denote rsvT.denote) M (Header T × E) HS)
    (P : Party) (c c' : Header T × E)
    (hHB : HBounded es.h) (hBound : SMStateBoundedEngine L es.g)
    (hVR : ∀ t v, (es.g.st P).vR t = some v → VROk v)
    (hes : esE.eval ρ = esEnc vpTblEnc hsEncFn es) (harg : argE.eval ρ = (partyEnc P, c, c')) :
    (deliverForgeEC hkC L Δ qep cfgC esE argE).eval ρ =
      Prod.map (Option.map smRrEnc) (esEnc vpTblEnc hsEncFn) <$> (deliverForgeE hk Δ qep cfg (P, c, c')).run es := by
  unfold deliverForgeEC deliverForgeE
  refine (deliverForgeEC_eval_core hsEncFn HBounded hkC hk hHk L qep cfgC cfg hCfg heqT heqE
    (cTrivialE L Δ) (fun g => g.trivial Δ)
    (fun sE posE ρ' st pos₀ hT hC hs hp => cTrivialE_eval vpTblEnc L Δ sE posE ρ' st pos₀ hT hC hs hp)
    esE argE ρ es P c c' hHB hBound hVR hes harg).trans ?_
  congr 1; simp only [StateT.run_bind, StateT.run_get, pure_bind]
  split_ifs <;> try rfl
  rcases es.g.inTransit P.other c with _ | r; · rfl
  dsimp only; split_ifs <;> try rfl
  simp only [StateT.run_bind]; refine bind_congr fun ⟨vr, h'⟩ => ?_
  rcases vr with _ | _ | ⟨st', t', i', m'⟩ <;> try rfl
  dsimp only; split_ifs <;> try rfl
  simp only [StateT.run_bind]; refine bind_congr fun ⟨cm, es''⟩ => ?_; rcases cm with _ | s₁ <;> rfl

section DFSupport

variable [DecidableEq T] [DecidableEq E] {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
  {γV σV ssV rsV HS : Type}
local notation "ES'" => EState (VP γV T σV ssV rsV) M (Header T × E) HS

theorem deliverForgeE_support_core (hk : Hooks TSpec HS Γ T RSt SS RS M E CCoins γV σV ssV rsV)
    (qep : ℕ) (cfg : Config M) (es : ES') (P : Party) (c c' : Header T × E) (triv : Pos → Bool)
    (Inv : ES' → Prop) (hUnch : Inv es)
    (hSameG : ∀ {vrRes h'},
      (vrRes, h') ∈ support ((vRecv hk es.g P (es.g.st P) c' none).run es.h) →
      ∀ (ab w : Bool), Inv { g := if w then { es.g with win := true } else es.g, h := h', abort := ab })
    (hCommit : ∀ {st' t' i' m' h' cmRes es''},
      (some (some (st', t', i', m')), h') ∈ support ((vRecv hk es.g P (es.g.st P) c' none).run es.h) →
      (cmRes, es'') ∈ support ((commitE hk es.g P (es.g.st P) st' ⟨P.other, t', i'⟩).run { es with h := h' }) →
      match cmRes with | none => Inv es'' | some s₁ => Inv { es'' with g := s₁ }) :
    ∀ res ∈ support (((do
      let es ← get; let s := es.g
      if es.abort || s.win then return none
      match s.inTransit P.other c with
      | none => return none
      | some r =>
        if (s.inTransit P.other c').isSome || s.comp.contains r.pos || c.1 != c'.1 then return none
        match ← liftH (vRecv hk s P (s.st P) c' none) with
        | none => abortE; return none
        | some none => return some .rejected
        | some (some (st', t', i', m')) =>
          if qep + 1 < t' || t' != r.pos.epoch then return some .rejected
          let pos : Pos := ⟨P.other, t', i'⟩
          if triv pos then
            match ← commitE hk s P (s.st P) st' pos with
            | none => return none
            | some s₁ => modify fun es => { es with g := s₁ }; return some (.accepted t' i' (some m'))
          else
            if cfg.injectFull t' then modify fun es => { es with g := { es.g with win := true } }
            return some .rejected : EM TSpec γV T σV ssV rsV M E HS (Option (RecvResult M)))).run es),
      Inv res.2 := by
  intro res hmem; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
  by_cases hab : (es.abort || es.g.win)
  · simp only [hab, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem; subst hmem; exact hUnch
  · simp only [hab, Bool.false_eq_true, ↓reduceIte] at hmem
    rcases htr : es.g.inTransit P.other c with _ | r
    · simp only [htr, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem; subst hmem; exact hUnch
    · simp only [htr] at hmem
      by_cases hbad : ((es.g.inTransit P.other c').isSome || es.g.comp.contains r.pos || c.1 != c'.1)
      · simp only [hbad, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem; subst hmem; exact hUnch
      · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hmem
        exact recvTail_support hk cfg es P c'
          (fun t' => (decide (qep + 1 < t') || t' != r.pos.epoch) = true) triv Inv hSameG hCommit res (by
            convert hmem using 2)

theorem deliverForgeE_support (hk : Hooks TSpec HS Γ T RSt SS RS M E CCoins γV σV ssV rsV)
    {Δ qep : ℕ} (cfg : Config M) (es : ES') (P : Party) (c c' : Header T × E)
    (Inv : ES' → Prop) (hUnch : Inv es)
    (hSameG : ∀ {vrRes h'},
      (vrRes, h') ∈ support ((vRecv hk es.g P (es.g.st P) c' none).run es.h) →
      ∀ (ab w : Bool), Inv { g := if w then { es.g with win := true } else es.g, h := h', abort := ab })
    (hCommit : ∀ {st' t' i' m' h' cmRes es''},
      (some (some (st', t', i', m')), h') ∈ support ((vRecv hk es.g P (es.g.st P) c' none).run es.h) →
      (cmRes, es'') ∈ support ((commitE hk es.g P (es.g.st P) st' ⟨P.other, t', i'⟩).run { es with h := h' }) →
      match cmRes with | none => Inv es'' | some s₁ => Inv { es'' with g := s₁ }) :
    ∀ res ∈ support ((deliverForgeE hk Δ qep cfg (P, c, c')).run es), Inv res.2 :=
  deliverForgeE_support_core hk qep cfg es P c c' (es.g.trivial Δ) Inv hUnch hSameG hCommit

theorem deliverForgeE_inv (hk : Hooks TSpec HS Γ T RSt SS RS M E CCoins γV σV ssV rsV)
    {L B q Δ qep : ℕ} (cfg : Config M) (es : ES')
    (arg : Party × (Header T × E) × (Header T × E)) (hInv : SMEngineInv L B (q + 1) es.g) :
    ∀ res ∈ support ((deliverForgeE hk Δ qep cfg arg).run es), SMEngineInv L B q res.2.g := by
  rcases arg with ⟨P, c, c'⟩; have hInvQ := hInv.mono (Nat.le_succ q)
  refine deliverForgeE_support hk cfg es P c c' (fun e => SMEngineInv L B q e.g) hInvQ
    (fun _ _ w => by cases w <;> [exact hInvQ; exact hInvQ.of_lists_eq rfl rfl rfl rfl rfl])
    fun {_ _ _ _ h' cmRes es''} _ hcm => ?_
  have ⟨hEs'', hAcc⟩ := commitE_inv hk { es with h := h' } es.g P (es.g.st P) _ _ hInvQ hInvQ _ hcm
  rcases cmRes with _ | s₁ <;> [exact hEs''; exact hAcc s₁ rfl]

theorem deliverForgeE_vrInv {VROkStep : ℕ → rsV → Prop}
    (hk : Hooks TSpec HS Γ T RSt SS RS M E CCoins γV σV ssV rsV) (hVRHk : HooksVRInv VROkStep hk)
    {L B q Δ qep : ℕ} (cfg : Config M) (es : ES')
    (arg : Party × (Header T × E) × (Header T × E))
    (hInv : SMEngineInv L B (q + 1) es.g) (hVR : SMVRInv VROkStep B (q + 1) es.g) :
    ∀ res ∈ support ((deliverForgeE hk Δ qep cfg arg).run es), SMVRInv VROkStep B q res.2.g := by
  rcases arg with ⟨P, c, c'⟩
  have hVRQ := SMVRInv.mono (VROkStep := VROkStep) hVRHk.mono (Nat.le_succ q) hVR
  have hBq : B - (q + 1) + 1 = B - q := by have := hInv.trans_le; omega
  refine deliverForgeE_support hk cfg es P c c' (fun e => SMVRInv VROkStep B q e.g) hVRQ
    (fun _ _ w => by cases w <;> exact hVRQ) fun {st' t' i' m' h' cmRes es''} hvr hcm => ?_
  have hSt'VR : ∀ t₀ v₀, st'.vR t₀ = some v₀ → VROkStep (B - q) v₀ := by
    rw [← hBq]
    exact vRecv_vrInv hk hVRHk es.g P (es.g.st P) c' none es.h (hVR P) _ hvr st' t' i' m' rfl
  have ⟨hEs'', hAcc⟩ := commitE_vrInv hk hVRHk { es with h := h' } es.g P (es.g.st P)
    st' ⟨P.other, t', i'⟩ hVRQ hVRQ hSt'VR _ hcm
  rcases cmRes with _ | s₁ <;> [exact hEs''; exact hAcc s₁ rfl]

theorem deliverForgeE_b_eq (hk : Hooks TSpec HS Γ T RSt SS RS M E CCoins γV σV ssV rsV)
    {Δ qep : ℕ} (cfg : Config M) (es : ES') (arg : Party × (Header T × E) × (Header T × E)) :
    ∀ res ∈ support ((deliverForgeE hk Δ qep cfg arg).run es), res.2.g.b = es.g.b := by
  rcases arg with ⟨P, c, c'⟩
  refine deliverForgeE_support hk cfg es P c c' (fun e => e.g.b = es.g.b) rfl
    (fun _ _ w => by cases w <;> rfl) fun {_ _ _ _ h' cmRes es''} _ hcm => ?_
  have ⟨hEs'', hAcc⟩ := commitE_b_eq hk { es with h := h' } es.g P (es.g.st P) _ _ _ hcm
  rcases cmRes with _ | s₁ <;> [exact hEs''; exact hAcc s₁ rfl]

end DFSupport

end CryptoGames.SM.Engine

namespace CryptoGames.SM.Construction

open Engine Engine.RedPRNG CKA PRFPRNG

variable {KC Γ CCoins T I KR RSt K SS RS M E : Type}
  {ckaInitA ckaInitB : KC → Γ} {ckaSend : Γ → CCoins → Γ × T × I} {ckaReceive : Γ → T → Γ × I}
  {prngInit : KR → RSt} {prngUp : RSt → I → RSt × K}
  {fsInitSender : K → SS} {fsInitReceiver : K → RS}
  {fsSend : SS → Header T → M → SS × E} {fsReceive : RS → Header T → E → Option (RS × ℕ × M)}
  {eqT : T → T → Bool} {eqI : I → I → Bool} {eqM : M → M → Bool} {eqE : E → E → Bool}
  {lam : I} {defaultE : E} {sampKR : ProbComp KR} {sampKC : ProbComp KC}
  {sampCCoins : ProbComp CCoins} {sampI : ProbComp I} {sampK : ProbComp K}

local notation "S" => ckaSig KC Γ CCoins T I KR RSt K SS RS M E
local notation "hdrTy" => ckaHdrTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "hdrCtTy" => ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "psTy" => ckaPsTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "rrTy" => ckaRrTy KC Γ CCoins T I KR RSt K SS RS M E
local macro "withAll" f:ident args:term:max* : term =>
  `($f (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
    (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
    (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
    (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
    (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
    (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
    (sampI := sampI) (sampK := sampK) $args*)
local macro "withSmps" f:ident args:term:max* : term =>
  `($f (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
    (sampI := sampI) (sampK := sampK) $args*)

/-! ## Authenticity reductions -/

section HooksCKACDF

local notation "OO" =>
  ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE
local notation "II" =>
  ckaIface KC Γ CCoins T I KR RSt K SS RS M E sampKR sampKC sampCCoins sampI sampK

/-- Costed `DeliverForge.redCKAAuthDF` reduction over `SM.specDF`. -/
@[expose] def redCKAAuthDFProg (L B Δcka qep maxSkip : ℕ) (tL : Option ℕ) (t : ℕ) :
    CostedReduction OO II
      (SM.specDF (PartyState Γ T RSt SS RS) M CCoins (Header T × E))
      (ckaSMCodecDF KC Γ CCoins T I KR RSt K SS RS M E)
      .unit .unit .bool .bool where
  σ := ckaEsTy
  init := rdsl [_] do
    es ← initCKAEStateC (raw ⟨true, tL, t⟩) false
    return ((), es)
  handle := rdsl [st, q] do
    implECDF (raw (hooksCKAC B Δcka ⟨true, tL, t⟩)) L (raw (2 + Δcka)) qep maxSkip
      (raw (modeCfgEC OO ⟨true, tL, t⟩)) (raw (⟨true, tL, t⟩ : Mode).policy) st q
  finish := rdsl [st, _] do
    return authOutE L (raw (2 + Δcka)) (raw (⟨true, tL, t⟩ : Mode).policy) st

@[simp] theorem deliverForgeEC_hooksCKAC_queries (L B Δcka qep : ℕ) (mo : Mode) {Γ'}
    (es : Expr OO Γ' ckaEsTy) (arg : Expr OO Γ' (.prod .bool (.prod hdrCtTy hdrCtTy))) :
    (deliverForgeEC (withAll hooksCKAC B Δcka mo) L (2 + Δcka) qep (modeCfgEC OO mo) es arg).queries
      (fun _ => 1) (fun _ => 0) = 2 := by
  simp [deliverForgeEC, vRecvC, vRecvStep1C, commitEC, hooksCKAC, Comp.queries]

@[simp] theorem implECDF_hooksCKAC_queries (L B Δcka qep maxSkip : ℕ) (mo : Mode) {Γ'}
    (es : Expr OO Γ' ckaEsTy) (q : Expr OO Γ' (ckaSMQDF KC Γ CCoins T I KR RSt K SS RS M E)) :
    (implECDF (withAll hooksCKAC B Δcka mo) L (2 + Δcka) qep maxSkip (modeCfgEC OO mo)
      mo.policy es q).queries (fun _ => 1) (fun _ => 0) = 2 := by
  simp [implECDF, implEC_hooksCKAC_queries, deliverForgeEC_hooksCKAC_queries, Comp.queries]

@[simp] theorem redCKAAuthDFProg_totalQueries (L B Δcka qep maxSkip : ℕ)
    (tL : Option ℕ) (t q : ℕ) :
    (withAll redCKAAuthDFProg L B Δcka qep maxSkip tL t).totalQueries (fun _ => 1) (fun _ => 0) q = q * 2 := by
  simp [CostedReduction.totalQueries, redCKAAuthDFProg, Comp.queries]

theorem redCKAAuthDFProg_totalCost (L B Δcka qep maxSkip : ℕ) (tL : Option ℕ) (t q : ℕ) :
    (withAll redCKAAuthDFProg L B Δcka qep maxSkip tL t).totalCost q =
      491 +
        q * ((implECDF (Γ' := [ckaEsTy, ckaSMQDF KC Γ CCoins T I KR RSt K SS RS M E])
          (withAll hooksCKAC B Δcka ⟨true, tL, t⟩) L (2 + Δcka) qep maxSkip (modeCfgEC OO ⟨true, tL, t⟩)
          (⟨true, tL, t⟩ : Mode).policy .v0 .v1).cost + 13) +
        (authOutE (O' := OO) L (2 + Δcka) (⟨true, tL, t⟩ : Mode).policy
          (Expr.v0 : Expr OO [ckaEsTy, .bool] ckaEsTy)).cost := by
  simp only [CostedReduction.totalCost, redCKAAuthDFProg, ckaSMCodecDF, ckaSMCodec, ckaIface,
    Comp.cost, initCKAEStateC_cost, Expr.cost, Expr.v0]
  rw [max_eq_right (by omega)]; omega

end HooksCKACDF

section HooksPRNGCDF

local notation "OO" =>
  prngOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE
local notation "II" =>
  prngIface KC Γ CCoins T I KR RSt K SS RS M E sampKR sampKC sampCCoins sampI sampK

/-- Costed `DeliverForge.redPRNGAuthDF` reduction over `SM.specDF`. -/
@[expose] def redPRNGAuthDFProg (L B Δcka qep maxSkip : ℕ) (tL : Option ℕ) (t : ℕ) :
    CostedReduction OO II
      (SM.specDF (PartyState Γ T RSt SS RS) M CCoins (Header T × E))
      (prngSMCodecDF KC Γ CCoins T I KR RSt K SS RS M E)
      .unit .unit .bool .bool where
  σ := prngEsTy
  init := rdsl [_] do
    es ← initPRNGEStateC (raw ⟨true, tL, t⟩) false
    return ((), es)
  handle := rdsl [st, q] do
    implECDF (raw (hooksPRNGC B ⟨true, tL, t⟩)) L (raw (2 + Δcka)) qep maxSkip
      (raw (modeCfgEC OO ⟨true, tL, t⟩)) (raw (⟨true, tL, t⟩ : Mode).policy) st q
  finish := rdsl [st, _] do
    return authOutE L (raw (2 + Δcka)) (raw (⟨true, tL, t⟩ : Mode).policy) st

@[simp] theorem deliverForgeEC_hooksPRNGC_queries (L B Δcka qep : ℕ) (mo : Mode) {Γ'}
    (es : Expr OO Γ' prngEsTy) (arg : Expr OO Γ' (.prod .bool (.prod hdrCtTy hdrCtTy))) :
    (deliverForgeEC (withAll hooksPRNGC B mo) L (2 + Δcka) qep (modeCfgEC OO mo) es arg).queries
      (fun _ => 1) (fun _ => 0) = 1 := by
  simp [deliverForgeEC, vRecvC, vRecvStep1C, commitEC, hooksPRNGC, Comp.queries]

@[simp] theorem implECDF_hooksPRNGC_queries (L B Δcka qep maxSkip : ℕ) (mo : Mode) {Γ'}
    (es : Expr OO Γ' prngEsTy) (q : Expr OO Γ' (ckaSMQDF KC Γ CCoins T I KR RSt K SS RS M E)) :
    (implECDF (withAll hooksPRNGC B mo) L (2 + Δcka) qep maxSkip (modeCfgEC OO mo)
      mo.policy es q).queries (fun _ => 1) (fun _ => 0) = 2 := by
  simp [implECDF, implEC_hooksPRNGC_queries, deliverForgeEC_hooksPRNGC_queries, Comp.queries]

@[simp] theorem redPRNGAuthDFProg_totalQueries (L B Δcka qep maxSkip : ℕ)
    (tL : Option ℕ) (t q : ℕ) :
    (withAll redPRNGAuthDFProg L B Δcka qep maxSkip tL t).totalQueries (fun _ => 1) (fun _ => 0) q = 2 + q * 2 := by
  simp [CostedReduction.totalQueries, redPRNGAuthDFProg, Comp.queries]

theorem redPRNGAuthDFProg_totalCost (L B Δcka qep maxSkip : ℕ) (tL : Option ℕ) (t q : ℕ) :
    (withAll redPRNGAuthDFProg L B Δcka qep maxSkip tL t).totalCost q =
      (withAll initPRNGEStateC ⟨true, tL, t⟩ (.bool false : Expr OO [.unit] .bool)).cost + 6 +
        q * ((implECDF (I' := II) (Γ' := [prngEsTy, ckaSMQDF KC Γ CCoins T I KR RSt K SS RS M E])
          (withAll hooksPRNGC B ⟨true, tL, t⟩) L (2 + Δcka) qep maxSkip (modeCfgEC OO ⟨true, tL, t⟩)
          (⟨true, tL, t⟩ : Mode).policy .v0 .v1).cost + 13) +
        (authOutE (O' := OO) L (2 + Δcka) (⟨true, tL, t⟩ : Mode).policy
          (Expr.v0 : Expr OO [prngEsTy, .bool] prngEsTy)).cost := by
  simp only [CostedReduction.totalCost, redPRNGAuthDFProg, prngSMCodecDF, ckaSMCodecDF, prngIface,
    Comp.cost, Expr.cost]
  have hV0 : (Expr.v0 : Expr OO [prngEsTy, .unit] prngEsTy).cost = 1 := rfl
  rw [hV0, max_eq_right (by omega)]; omega

end HooksPRNGCDF

section HooksFSCDF

local notation "OO" =>
  prngOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE
local notation "II" =>
  fsaeadHeaderAdIface KC Γ CCoins T I KR RSt K SS RS M E sampKR sampKC sampCCoins sampI sampK
local notation "esTyFS" => fsEsTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "FSES" =>
  EState (VP Γ T RSt (Option SS) (Option RS)) M (Header T × E) (FSState T RSt K I SS RS E)
local macro "Ex" g:term:max t:term:max : term => `(Expr OO $g $t)
local notation "opO" => Expr.op (O := OO)

theorem deliverForgeE_hooksFSL_eq [DecidableEq T] [DecidableEq I] [DecidableEq E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E)
    (L Δ qep : ℕ) (cfg : Config M) (Δcka : ℕ) (mo : Mode) (j : ℕ) :
    DeliverForge.deliverForgeE (hooksFSL cka prng fs L Δcka mo j) Δ qep cfg =
      DeliverForge.deliverForgeE (hooksFS cka prng fs Δcka mo j) Δ qep cfg := by
  funext q; unfold DeliverForge.deliverForgeE; rw [vRecv_hooksFSL_eq, commitE_hooksFSL_eq]

theorem fs_inv_of_vRecv_commit [DecidableEq T] [DecidableEq I] [DecidableEq E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) {L B q : ℕ} (Δcka : ℕ) (mo : Mode) (j : ℕ)
    (es : FSES) (P : Party) (c : Header T × E) (hInv : FSEngineInv L B (q + 1) es) :
    (∀ {vrRes h'},
      (vrRes, h') ∈ support ((vRecv (hooksFS cka prng fs Δcka mo j) es.g P (es.g.st P) c none).run es.h) →
      ∀ (ab w : Bool), SMEngineInv L B q (if w then { es.g with win := true } else es.g) →
        FSEngineInv L B q { g := if w then { es.g with win := true } else es.g, h := h', abort := ab }) ∧
    (∀ {st' t' i' m' h' cmRes es''},
      (some (some (st', t', i', m')), h') ∈ support ((vRecv (hooksFS cka prng fs Δcka mo j) es.g P (es.g.st P) c none).run es.h) →
      (cmRes, es'') ∈ support ((commitE (hooksFS cka prng fs Δcka mo j) es.g P (es.g.st P) st' ⟨P.other, t', i'⟩).run { es with h := h' }) →
      match cmRes with
      | none => SMEngineInv L B q es''.g → FSEngineInv L B q es''
      | some s₁ => SMEngineInv L B q s₁ → FSEngineInv L B q { es'' with g := s₁ }) := by
  have hInvQ := hInv.mono (Nat.le_succ q)
  refine ⟨fun hvr ab w hSm => ?_, fun hvr hcm => ?_⟩
  · have hPres := vRecv_fs_preserve cka prng fs Δcka mo j es.g P (es.g.st P) c none es.h (hInv.vR_none_of_gt P) _ hvr
    dsimp only at hPres
    refine ⟨hSm, by dsimp only; have := hInv.table_le; have := hPres.1; omega,
      by dsimp only; have := hInv.sessions_le; have := hPres.2.1; omega,
      by dsimp only; have := hInv.fsTrans_le; have := hPres.2.2.1; omega,
      fun Q => by cases w <;> exact hInvQ.tcur_le Q,
      fun Q t ht => by cases w <;> exact hInvQ.vR_none_of_gt Q t ht⟩
  · have hPres := vRecv_fs_preserve cka prng fs Δcka mo j es.g P (es.g.st P) c none es.h (hInv.vR_none_of_gt P) _ hvr
    dsimp only at hPres
    rw [commitE_fs_eq, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hcm
    rcases hcm with ⟨rfl, rfl⟩; intro hSm; have hst' := hPres.2.2.2 _ _ _ _ rfl
    refine ⟨hSm, by dsimp only; have := hInv.table_le; have := hPres.1; omega,
      by dsimp only; have := hInv.sessions_le; have := hPres.2.1; omega,
      by dsimp only; have := hInv.fsTrans_le; have := hPres.2.2.1; omega, fun Q => ?_, fun Q t ht => ?_⟩
    · dsimp only [SM.GameState.accept]
      by_cases hQ : Q = P
      · subst hQ; simp only [Function.update_self]; have := hInv.tcur_le Q; have := hst'.1; omega
      · simp only [Function.update_of_ne hQ]; exact hInvQ.tcur_le Q
    · dsimp only [SM.GameState.accept] at ht ⊢
      by_cases hQ : Q = P
      · subst hQ; simp only [Function.update_self] at ht ⊢; exact hst'.2 t ht
      · simp only [Function.update_of_ne hQ] at ht ⊢; exact hInv.vR_none_of_gt Q t ht

theorem deliverForgeE_fs_inv [DecidableEq T] [DecidableEq I] [DecidableEq E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E)
    {L B q Δ qep : ℕ} (cfg : Config M) (Δcka : ℕ) (mo : Mode) (j : ℕ)
    (es : FSES) (arg : Party × (Header T × E) × (Header T × E))
    (hInv : FSEngineInv L B (q + 1) es) :
    ∀ res ∈ support
      ((DeliverForge.deliverForgeE (hooksFS cka prng fs Δcka mo j) Δ qep cfg arg).run es),
      FSEngineInv L B q res.2 := by
  rcases arg with ⟨P, c, c'⟩
  have ⟨h1, h2⟩ := fs_inv_of_vRecv_commit cka prng fs Δcka mo j es P c' hInv
  have hSmQ : SMEngineInv L B q es.g := hInv.sm.mono (Nat.le_succ q)
  refine deliverForgeE_support (hooksFS cka prng fs Δcka mo j) cfg es P c c' (FSEngineInv L B q)
    (hInv.mono (Nat.le_succ q)) (fun hvr ab w => h1 hvr ab w (by cases w <;> [exact hSmQ; exact hSmQ.of_lists_eq rfl rfl rfl rfl rfl]))
    fun {st' t' i' m' h' cmRes es''} hvr hcm => ?_
  have hSm' := commitE_inv (hooksFS cka prng fs Δcka mo j) { es with h := h' } es.g P
    (es.g.st P) st' ⟨P.other, t', i'⟩ hSmQ hSmQ _ hcm
  have hStep := h2 hvr hcm; rcases cmRes with _ | s₁
  · exact hStep hSm'.1
  · exact hStep (hSm'.2 _ rfl)

/-- Costed `DeliverForge.redFSAuthDF` reduction over `SM.specDF`. -/
@[expose] def redFSAuthDFProg (L B Δcka qep maxSkip : ℕ) (j : ℕ) (tL : Option ℕ) (t : ℕ) :
    CostedReduction OO II
      (SM.specDF (PartyState Γ T RSt SS RS) M CCoins (Header T × E))
      (prngSMCodecDF KC Γ CCoins T I KR RSt K SS RS M E)
      .unit .unit .bool .bool where
  σ := esTyFS
  init := rdsl [_] do
    es ← initFSEStateC L (raw ⟨true, tL, t⟩) j false
    return ((), es)
  handle := rdsl [st, q] do
    implECDF (raw (hooksFSC L B Δcka ⟨true, tL, t⟩ j)) L (raw (2 + Δcka)) qep maxSkip
      (raw (modeCfgEC OO ⟨true, tL, t⟩)) (raw (⟨true, tL, t⟩ : Mode).policy) st q
  finish := rdsl [_, _] do
    sample (O := OO) (I := II) CKASamp.bit ()

@[simp] theorem deliverForgeEC_hooksFSC_queries (L B Δcka qep : ℕ) (mo : Mode) (j : ℕ) {Γ'}
    (es : Ex Γ' esTyFS) (arg : Ex Γ' (.prod .bool (.prod hdrCtTy hdrCtTy))) :
    (deliverForgeEC (withAll hooksFSC L B Δcka mo j) L (2 + Δcka) qep (modeCfgEC OO mo) es arg).queries
      (fun _ => 1) (fun _ => 0) = 1 := by
  simp [deliverForgeEC, vRecvC, vRecvStep1C, commitEC, hooksFSC, Comp.queries]

@[simp] theorem deliverForgeEC_hooksFSC_decQueries (L B Δcka qep : ℕ) (mo : Mode) (j : ℕ) {Γ'}
    (es : Ex Γ' esTyFS) (arg : Ex Γ' (.prod .bool (.prod hdrCtTy hdrCtTy))) :
    (deliverForgeEC (withAll hooksFSC L B Δcka mo j) L (2 + Δcka) qep (modeCfgEC OO mo) es arg).queries
      fsHdrDecWt (fun _ => 0) = 1 := by
  simp [deliverForgeEC, vRecvC, vRecvStep1C, commitEC, hooksFSC, Comp.queries]

@[simp] theorem implECDF_hooksFSC_queries (L B Δcka qep maxSkip : ℕ) (mo : Mode) (j : ℕ) {Γ'}
    (es : Ex Γ' esTyFS) (q : Ex Γ' (ckaSMQDF KC Γ CCoins T I KR RSt K SS RS M E)) :
    (implECDF (withAll hooksFSC L B Δcka mo j) L (2 + Δcka) qep maxSkip (modeCfgEC OO mo)
      mo.policy es q).queries (fun _ => 1) (fun _ => 0) = 2 := by
  simp [implECDF, implEC_hooksFSC_queries, deliverForgeEC_hooksFSC_queries, Comp.queries]

@[simp] theorem implECDF_hooksFSC_decQueries (L B Δcka qep maxSkip : ℕ) (mo : Mode) (j : ℕ) {Γ'}
    (es : Ex Γ' esTyFS) (q : Ex Γ' (ckaSMQDF KC Γ CCoins T I KR RSt K SS RS M E)) :
    (implECDF (withAll hooksFSC L B Δcka mo j) L (2 + Δcka) qep maxSkip (modeCfgEC OO mo)
      mo.policy es q).queries fsHdrDecWt (fun _ => 0) = 1 := by
  simp [implECDF, implEC_hooksFSC_decQueries, deliverForgeEC_hooksFSC_decQueries, Comp.queries]

@[simp] theorem redFSAuthDFProg_totalQueries (L B Δcka qep maxSkip : ℕ) (j : ℕ)
    (tL : Option ℕ) (t q : ℕ) :
    (withAll redFSAuthDFProg L B Δcka qep maxSkip j tL t).totalQueries (fun _ => 1) (fun _ => 0) q = q * 2 := by
  simp [CostedReduction.totalQueries, redFSAuthDFProg, Comp.queries]

theorem redFSAuthDFProg_totalCost (L B Δcka qep maxSkip : ℕ) (j : ℕ) (tL : Option ℕ) (t q : ℕ) :
    (withAll redFSAuthDFProg L B Δcka qep maxSkip j tL t).totalCost q =
      (withAll initFSEStateC L ⟨true, tL, t⟩ j (.bool false : Ex [.unit] .bool)).cost + 7 +
        q * ((implECDF (I' := II) (Γ' := [esTyFS, ckaSMQDF KC Γ CCoins T I KR RSt K SS RS M E])
          (withAll hooksFSC L B Δcka ⟨true, tL, t⟩ j) L (2 + Δcka) qep maxSkip
          (modeCfgEC OO ⟨true, tL, t⟩) (⟨true, tL, t⟩ : Mode).policy .v0 .v1).cost + 13) := by
  simp only [CostedReduction.totalCost, redFSAuthDFProg, prngSMCodecDF, ckaSMCodecDF,
    fsaeadHeaderAdIface, prngSamplers, ckaSamplers, Comp.cost, Expr.cost]
  have hV0 : (Expr.v0 : Ex [esTyFS, .unit] esTyFS).cost = 1 := rfl
  rw [hV0, max_eq_right (by omega)]; omega

end HooksFSCDF

section FromAEADPRGDF

variable {MK C : Type}
local notation "AEADFSES" =>
  EState (VP Γ T RSt (Option (FSAEAD.RatchetSenderState K))
    (Option (FSAEAD.RatchetReceiverState K MK))) M (Header T × (ℕ × C))
    (FSState T RSt K I (FSAEAD.RatchetSenderState K) (FSAEAD.RatchetReceiverState K MK) (ℕ × C))

theorem deliverForgeE_fsClamp_eq [DecidableEq T] [DecidableEq I] [DecidableEq C]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (ae : AEADScheme MK (ℕ × Header T) M C)
    (G : ℕ → PRGScheme K (K × MK)) (maxSkip B B_q q Δcka qep : ℕ) (mo : Mode) (j : ℕ)
    (hB : (B_q + 1) * (maxSkip + 1) ≤ B) (es : AEADFSES)
    (arg : Party × (Header T × (ℕ × C)) × (Header T × (ℕ × C)))
    (hVR : SMVRInv (FSVROkStep maxSkip) B_q (q + 1) es.g)
    (hExt : FSVROkStep maxSkip (B_q - (q + 1)) (es.h.ext.map Prod.snd)) :
    (DeliverForge.deliverForgeE
        (hooksFS cka prng (fsClamp B (FSAEAD.fromAEADPRG ae G maxSkip)) Δcka mo j)
        (2 + Δcka) qep mo.cfg arg).run es =
      (DeliverForge.deliverForgeE
        (hooksFS cka prng (FSAEAD.fromAEADPRG ae G maxSkip) Δcka mo j)
        (2 + Δcka) qep mo.cfg arg).run es := by
  have hkB : (B_q - (q + 1) + 1) * (maxSkip + 1) ≤ B :=
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.sub_le _ _) 1)).trans hB
  rcases arg with ⟨P, c, c'⟩; unfold DeliverForge.deliverForgeE
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  by_cases hab : (es.abort || es.g.win)
  · simp only [hab, ↓reduceIte]
  · simp only [hab, Bool.false_eq_true, ↓reduceIte]
    rcases htr : es.g.inTransit P.other c with _ | r
    · rfl
    · dsimp only
      by_cases hbad : ((es.g.inTransit P.other c').isSome || es.g.comp.contains r.pos || c.1 != c'.1)
      · simp only [hbad, ↓reduceIte]
      · simp only [hbad, Bool.false_eq_true, ↓reduceIte, run_liftH_bind]
        rw [vRecv_fsClamp_eq cka prng ae G maxSkip B (B_q - (q + 1)) Δcka mo j hkB
          es.g P (es.g.st P) c' none es.h (hVR P) hExt]; rfl

theorem deliverForgeE_ext_snd [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq C]
    [Inhabited C] [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (ae : AEADScheme MK (ℕ × Header T) M C)
    (G : ℕ → PRGScheme K (K × MK)) (maxSkip k Δcka qep : ℕ) (mo : Mode) (j : ℕ)
    (es : AEADFSES) (arg : Party × (Header T × (ℕ × C)) × (Header T × (ℕ × C)))
    (hVR : ∀ P t₀ v, (es.g.st P).vR t₀ = some v → FSVROkStep maxSkip k v)
    (hExt : FSVROkStep maxSkip k (es.h.ext.map Prod.snd)) :
    ∀ res ∈ support
      ((DeliverForge.deliverForgeE
        (hooksFS cka prng (FSAEAD.fromAEADPRG ae G maxSkip) Δcka mo j)
        (2 + Δcka) qep mo.cfg arg).run es),
      FSVROkStep maxSkip (k + 1) (res.2.h.ext.map Prod.snd) := by
  rcases arg with ⟨P, c, c'⟩
  refine deliverForgeE_support (hooksFS cka prng (FSAEAD.fromAEADPRG ae G maxSkip) Δcka mo j)
    mo.cfg es P c c' (fun e => FSVROkStep maxSkip (k + 1) (e.h.ext.map Prod.snd))
    (hExt.mono (Nat.le_succ k))
    (fun hvr _ _ => vRecv_ext_snd cka prng ae G maxSkip k Δcka mo j es.g P (es.g.st P) c' none
      es.h (hVR P) hExt _ hvr) (fun hvr hcm => ?_)
  rw [commitE_fs_eq, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hcm
  rcases hcm with ⟨rfl, rfl⟩
  exact vRecv_ext_snd cka prng ae G maxSkip k Δcka mo j es.g P (es.g.st P) c' none es.h (hVR P) hExt _ hvr

theorem qb_vRecv_tail_one
    {Q : (ReductionsQueries.RSpec SS RS T M E).Domain → Prop} [DecidablePred Q]
    (hQu : ∀ u, ¬ Q (.inl u))
    [DecidableEq M] [DecidableEq T] [DecidableEq E] [DecidableEq I] [Inhabited E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka : ℕ) (cfg : Config M) (mo : Mode) (j : ℕ)
    (es : EState (VP Γ T RSt (Option SS) (Option RS)) M (Header T × E) (FSState T RSt K I SS RS E))
    (P : Party) (c : Header T × E) (badT : ℕ → Prop) [DecidablePred badT] (triv : Pos → Bool) :
    ReductionsQueries.QB Q ((do
      match ← liftH (vRecv (hooksFS cka prng fs Δcka mo j) es.g P (es.g.st P) c none) with
      | none => abortE; return (none : Option (RecvResult M))
      | some none => return some .rejected
      | some (some (st', t', i', m')) =>
        if badT t' then return some .rejected
        else if triv ⟨P.other, t', i'⟩ then
          match ← commitE (hooksFS cka prng fs Δcka mo j) es.g P (es.g.st P) st' ⟨P.other, t', i'⟩ with
          | none => return none
          | some s₁ => modify fun es => { es with g := s₁ }; return some (.accepted t' i' (some m'))
        else
          if cfg.injectFull t' then modify fun es => { es with g := { es.g with win := true } }
          return some .rejected) :
      EM (FSAEAD.spec SS RS (Header T) M E) Γ T RSt (Option SS) (Option RS) M E
        (FSState T RSt K I SS RS E) (Option (RecvResult M))) 1 := by
  open ReductionsQueries in
  refine qb_bind_r (qb_liftH (qb_vRecv_one hQu cka prng fs Δcka mo j es.g P (es.g.st P) c none)) fun res => ?_
  rcases res with _ | _ | ⟨st', t', i', m'⟩
  · exact qb_bind0 qb_abortE fun _ => qb_pure none 0
  · exact qb_pure _ 0
  · dsimp only; split_ifs
    · exact qb_pure _ 0
    · refine qb_bind0 (qb_commitE cka prng fs Δcka mo j es.g P (es.g.st P) st' _) fun s₁? => ?_
      rcases s₁? with _ | s₁
      · exact qb_pure none 0
      · exact qb_bind0 (qb_modify _) fun _ => qb_pure _ 0
    · exact qb_bind0 (qb_modify _) fun _ => qb_pure _ 0
    · exact qb_pure _ 0

theorem qb_deliverForgeE_one
    {Q : (ReductionsQueries.RSpec SS RS T M E).Domain → Prop} [DecidablePred Q]
    (hQu : ∀ u, ¬ Q (.inl u))
    [DecidableEq M] [DecidableEq T] [DecidableEq E] [DecidableEq I] [Inhabited E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep : ℕ) (mo : Mode) (j : ℕ)
    (q : Party × (Header T × E) × (Header T × E)) :
    ReductionsQueries.QB Q
      (DeliverForge.deliverForgeE (hooksFS cka prng fs Δcka mo j) (2 + Δcka) qep mo.cfg q) 1 := by
  open ReductionsQueries in
  rcases q with ⟨P, c, c'⟩; unfold DeliverForge.deliverForgeE
  refine qb_bind0 qb_get fun es => ?_
  dsimp only; split_ifs
  · exact qb_pure none 1
  · cases htr : es.g.inTransit P.other c with
    | none => exact qb_pure none 1
    | some r =>
      dsimp only; split_ifs
      · exact qb_pure none 1
      · have hq := qb_vRecv_tail_one hQu cka prng fs Δcka mo.cfg mo j es P c'
          (fun t' => (decide (qep + 1 < t') || t' != r.pos.epoch) = true) (es.g.trivial (2 + Δcka))
        dsimp only at hq; convert hq using 1; congr 1; funext x; rcases x with _ | _ | ⟨_, _, _, _⟩ <;> rfl

end FromAEADPRGDF


/-! ### 3.4 Stage-2 `(tL, par)`-Bucket `redCKAAuthDFBucketProg` (`[B8]`) -/

section HooksCKABucketParDF

local notation "OO" =>
  ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE
local notation "II" =>
  ckaIface KC Γ CCoins T I KR RSt K SS RS M E sampKR sampKC sampCCoins sampI sampK
local macro "Ex" g:term:max t:term:max : term => `(Expr OO $g $t)
local notation "opO" => Expr.op (O := OO)

/-- Epoch admissibility predicate for `(tL, par)`-bucket authenticity (`Δbucket = 4` after `B1` + `B2`):
`validGuessE Δbucket tL t0` and sender parity `partyEnc (Party.senderOf t0) == par`. -/
@[expose] def validGuessBucketParE {S' : Sig} {O' : Ops S'} (Δbucket : ℕ) (tL : Option ℕ) (par : Bool) {Γ'}
    (tE : Expr O' Γ' .nat) : Expr O' Γ' .bool :=
  rdslExpr =>
    validGuessE (raw Δbucket) (optNatLit (raw tL)) tE &&
      (if bool par then senderOfE tE else !(senderOfE tE))

/-- Pure answer expression for `(tL, par)`-bucket `redCKAAuthDF`: accepts forged CKA headers
(`honest = none`) in any epoch `t0` admissible for `(Δbucket, tL, par)` when `γ` is local,
aborting (`none`) if `γ` is still external. -/
@[expose] def ckaStartRecvBucketParAnsE (Δbucket : ℕ) (tL : Option ℕ) (par : Bool) {Γ'}
    (hE : Ex Γ' ckaHsTy) (tE : Ex Γ' .nat) (γvE : Ex Γ' (.opt (.base .γ)))
    (σE : Ex Γ' (.base .sig)) (tnE : Ex Γ' (.base .t)) :
    Ex Γ' (.opt (.opt (.prod (.opt (.base .γ)) (.prod (.base .sig) (.base .rs))))) :=
  rdslExpr =>
    letE (hE, tE, γvE, σE, tnE) fun (h0, t0, γv0, σ0, tn0) =>
      let honest :=
        match tget h0 t0 with
        | none => none
        | some (tCached, ikCached) =>
          if opO CKAOp.eqT (tCached, tn0) then some ikCached else none
      match honest with
      | none =>
        if validGuessBucketParE (raw Δbucket) (raw tL) (raw par) t0 then
          match γv0 with
          | none => none
          | some γ =>
            let kOut := opO CKAOp.ckaReceive (γ, tn0)
            let pOut := opO CKAOp.prngUp (σ0, kOut.2)
            let rs := opO CKAOp.fsInitReceiver pOut.2
            some (some (some kOut.1, pOut.1, rs))
        else some none
      | some ik =>
        let pOut := opO CKAOp.prngUp (σ0, ik)
        let rs := opO CKAOp.fsInitReceiver pOut.2
        let γv' := match γv0 with | none => none | some γ => some (opO CKAOp.ckaReceive (γ, tn0)).1
        some (some (γv', pOut.1, rs))

/-- Costed `HooksC` bundle for `(tL, par)`-bucket `redCKAAuthDF`. -/
@[expose] def hooksCKABucketParC (B Δcka Δbucket : ℕ) (tL : Option ℕ) (par : Bool) :
    HooksC OO II (.opt (.base .γ)) (.base .sig) (.base .ss) (.base .rs) ckaHsTy where
  startSend := ckaStartSendC Δcka ⟨true, tL, 0⟩
  startRecv hE _ctxE _pE tE γvE σE tnE := rdsl do
    return (ckaStartRecvBucketParAnsE Δbucket tL par hE tE γvE σE tnE, hE)
  fsSend := ckaFsSendC
  fsRecv := ckaFsRecvC B
  commit := ckaCommitC Δcka ⟨true, tL, 0⟩
  reveal := ckaRevealC

/-- Authenticity `ConfigEC` for `(tL, par)`-bucket `redCKAAuthDF`. -/
@[expose] def bucketParAuthCfgEC (Δbucket : ℕ) (tL : Option ℕ) (par : Bool) :
    ConfigEC OO where
  deliverWin := false
  injectFullE {_} t' := validGuessBucketParE Δbucket tL par t'
  challOKE {_} _ := .bool false
  challMsgE {_} _ b m0 m1 := .ite b m1 m0

/-- Stage-2 `(tL, par)`-bucket `redCKAAuthDF` program over `SM.specDF` (`[B8]`),
parameterized by `Δbucket : ℕ` (`3 + Δcka` = `4` at `Δcka = 1`). -/
@[expose] def redCKAAuthDFBucketProgGen (L B Δcka Δbucket qep maxSkip : ℕ) (tL : Option ℕ) (par : Bool) :
    CostedReduction OO II
      (SM.specDF (PartyState Γ T RSt SS RS) M CCoins (Header T × E))
      (ckaSMCodecDF KC Γ CCoins T I KR RSt K SS RS M E)
      .unit .unit .bool .bool where
  σ := ckaBucketEsTy
  init := rdsl [_] do
    es ← initCKAEStateC (raw ⟨true, tL, 0⟩) false
    return ((), (es, none))
  handle := rdsl [st, q] do
    (es0, winEp0, q0) ← return (st.1, st.2, q)
    match q0 with
    | .inl qBase =>
      match qBase with
      | .inl (.inl (.inl (.inl x))) =>
        (p0, m0, r0) ← return x
        if orE (esAbort es0) (cGsWin (esG es0)) then
          return (.inl (inl (inl (inl (inl none)))), (es0, winEp0))
        else
          match cEpMgmtE (raw (2 + Δcka)) (raw qep) (esG es0) p0 (isSomeE r0) with
          | none => return (.inl (inl (inl (inl (inl none)))), (es0, winEp0))
          | some s1 =>
            (res, h') ← vSendC (raw (hooksCKABucketParC B Δcka Δbucket tL par)) (esH es0) s1 p0 (pGet (cGsSt s1) p0) m0 none r0
            match res with
            | none => return (.inl (inl (inl (inl (inl none)))), (esMk (esG es0) h' true, winEp0))
            | some (st', ct) =>
              let recE := ((p0, pGet (cGsEpoch s1) p0, pGet (cGsIdx s1) p0 + 1), m0, ct)
              let g' := cRecordE (raw L) (raw (2 + Δcka)) s1 p0 st' recE false
              return (.inl (inl (inl (inl (inl (some ct))))), (esMk g' h' (esAbort es0), winEp0))
      | .inl (.inl (.inl (.inr _))) =>
        return (.inl (inl (inl (inl (inr none)))), (es0, winEp0))
      | .inl (.inl (.inr x)) =>
        (out, es') ← deliverEC (raw (hooksCKABucketParC B Δcka Δbucket tL par)) L maxSkip
          (raw (bucketParAuthCfgEC Δbucket tL par)) es0 x
        return (.inl (inl (inl (inr out))), (es', winEp0))
      | .inl (.inr x) =>
        let wasWin := cGsWin (esG es0)
        (out, es') ← injectEC (raw (hooksCKABucketParC B Δcka Δbucket tL par)) L (raw (2 + Δcka)) qep
          (raw (bucketParAuthCfgEC Δbucket tL par)) es0 x
        let winEp' := if !wasWin && cGsWin (esG es') then some x.2.1.1 else winEp0
        return (.inl (inl (inr out)), (es', winEp'))
      | .inr p0 =>
        let s0 := esG es0
        if orE (esAbort es0) (orE (cGsWin s0) (!(cCorrAllowedE (raw L) s0 p0))) then
          return (.inl (inr none), (es0, winEp0))
        else
          let s1 := cAfterCorrE (raw L) s0 p0
          (res, h') ← ckaRevealC (esH es0) s0 p0 (pGet (cGsSt s0) p0)
          match res with
          | none => return (.inl (inr none), (esMk s0 h' true, winEp0))
          | some stOut =>
            return (.inl (inr (some stOut)), (esMk s1 h' (esAbort es0), winEp0))
    | .inr x =>
      let wasWin := cGsWin (esG es0)
      (out, es') ← deliverForgeEC (raw (hooksCKABucketParC B Δcka Δbucket tL par)) L (raw (2 + Δcka)) qep
        (raw (bucketParAuthCfgEC Δbucket tL par)) es0 x
      let winEp' := if !wasWin && cGsWin (esG es') then some x.2.2.1.1 else winEp0
      return (.inr out, (es', winEp'))
  finish := rdsl [st, _] do
    (es0, winEp0) ← return (st.1, st.2)
    match winEp0 with
    | none => return false
    | some tWin =>
      return ((!(esAbort es0) && cGsWin (esG es0)) &&
        cAuthOKE (raw L) (raw (2 + Δcka)) (optNatLit (raw tL)) tWin (esG es0))

/-- Costed Stage-2 `(tL, par)`-bucket `redCKAAuthDF` program (`B_cka_u` over `SM.specDF`)
at `Δbucket := 3 + Δcka` (`4` when `Δcka = 1`). -/
abbrev redCKAAuthDFBucketProg (L B Δcka qep maxSkip : ℕ) (tL : Option ℕ) (par : Bool) :=
  withAll redCKAAuthDFBucketProgGen L B Δcka (3 + Δcka) qep maxSkip tL par

@[simp] theorem deliverForgeEC_hooksCKABucketParC_queries (L B Δcka Δbucket qep : ℕ)
    (tL : Option ℕ) (par : Bool) {Γ'}
    (es : Ex Γ' ckaEsTy) (arg : Ex Γ' (.prod .bool (.prod hdrCtTy hdrCtTy))) :
    (deliverForgeEC (withAll hooksCKABucketParC B Δcka Δbucket tL par) L (2 + Δcka) qep
      (bucketParAuthCfgEC Δbucket tL par) es arg).queries (fun _ => 1) (fun _ => 0) = 2 := by
  simp [deliverForgeEC, vRecvC, vRecvStep1C, commitEC, hooksCKABucketParC, Comp.queries]

@[simp] theorem redCKAAuthDFBucketProgGen_totalQueries (L B Δcka Δbucket qep maxSkip : ℕ)
    (tL : Option ℕ) (par : Bool) (q : ℕ) :
    (withAll redCKAAuthDFBucketProgGen L B Δcka Δbucket qep maxSkip tL par).totalQueries
      (fun _ => 1) (fun _ => 0) q = q * 2 := by
  simp [CostedReduction.totalQueries, redCKAAuthDFBucketProgGen, deliverEC, injectEC,
    deliverForgeEC, vSendC, vSendStep1C, vRecvC, vRecvStep1C, commitEC,
    hooksCKABucketParC, Comp.queries]

@[simp] theorem redCKAAuthDFBucketProg_totalQueries (L B Δcka qep maxSkip : ℕ)
    (tL : Option ℕ) (par : Bool) (q : ℕ) :
    (withAll redCKAAuthDFBucketProg L B Δcka qep maxSkip tL par).totalQueries
      (fun _ => 1) (fun _ => 0) q = q * 2 :=
  redCKAAuthDFBucketProgGen_totalQueries L B Δcka (3 + Δcka) qep maxSkip tL par q

end HooksCKABucketParDF

/-! ### 3.5 Stage-2 Multi-Session `redFSAuthDFMultiProg` & `redFSAuthDFMultiBucketProg` (`[B7]`×`[B8]`) -/

section HooksFSMultiDF

/-- Multi-session target interface into
`unifSpec + OracleSpec.sigma (fun _ : ℕ => FSAEAD.spec SS RS (Header T) M E)` over `prngSig`:
each `FSHdrTag` oracle carries `(sIdx : ℕ, payload)` at `qCost = 1`, `uCost = 1`.
Judgmentally equal (`rfl`) to `RedFS.fsaeadMultiHeaderAdIface`. -/
@[expose, reducible] def fsaeadMultiHeaderAdDFIface (KC Γ CCoins T I KR RSt K SS RS M E : Type)
    (sampKR : ProbComp KR)
    (sampKC : ProbComp KC)
    (sampCCoins : ProbComp CCoins)
    (sampI : ProbComp I)
    (sampK : ProbComp K) :
    Iface (prngSig KC Γ CCoins T I KR RSt K SS RS M E)
      (unifSpec + OracleSpec.sigma (fun _ : ℕ => FSAEAD.spec SS RS (Header T) M E)) where
  fwdU n :=
    query (spec := unifSpec + OracleSpec.sigma (fun _ : ℕ => FSAEAD.spec SS RS (Header T) M E))
      (.inl n)
  uCost := 1
  Tag := FSHdrTag
  dom := fun g =>
    .prod .nat ((fsaeadHeaderAdIface KC Γ CCoins T I KR RSt K SS RS M E
      sampKR sampKC sampCCoins sampI sampK).dom g)
  cod := fun g =>
    (fsaeadHeaderAdIface KC Γ CCoins T I KR RSt K SS RS M E
      sampKR sampKC sampCCoins sampI sampK).cod g
  enc := fun
    | .tr, (sIdx, x) => .inr ⟨sIdx, .inl (.inl (.inl (.inl (.inl x))))⟩
    | .ch, (sIdx, x) => .inr ⟨sIdx, .inl (.inl (.inl (.inl (.inr x))))⟩
    | .cs, (sIdx, x) => .inr ⟨sIdx, .inl (.inl (.inl (.inr x)))⟩
    | .cr, (sIdx, x) => .inr ⟨sIdx, .inl (.inl (.inr x))⟩
    | .dl, (sIdx, x) => .inr ⟨sIdx, .inl (.inr x)⟩
    | .ij, (sIdx, x) => .inr ⟨sIdx, .inr x⟩
  dec := fun
    | .tr, _, u => u
    | .ch, _, u => u
    | .cs, _, u => u
    | .cr, _, u => u
    | .dl, _, u => Option.map fsHdrRrEnc u
    | .ij, _, u => Option.map fsHdrRrEnc u
  qCost := fun _ => 1
  smp := prngSamplers sampKR sampKC sampCCoins sampI sampK

@[expose, reducible] def fsMultiDFCacheEntryTy (KC Γ CCoins T I KR RSt K SS RS M E : Type) :
    Ty (prngSig KC Γ CCoins T I KR RSt K SS RS M E) :=
  .prod (.base .t) (.prod (.base .sig) (.prod (.base .k) (.opt .nat)))

@[expose, reducible] def fsMultiDFSessBookTy (KC Γ CCoins T I KR RSt K SS RS M E : Type) :
    Ty (prngSig KC Γ CCoins T I KR RSt K SS RS M E) :=
  .prod .bool (.prod .nat (.list (fsTransEntryTy KC Γ CCoins T I KR RSt K SS RS M E)))

@[expose, reducible] def fsMultiDFHsTy (KC Γ CCoins T I KR RSt K SS RS M E : Type) :
    Ty (prngSig KC Γ CCoins T I KR RSt K SS RS M E) :=
  .prod (.tbl (.opt (fsMultiDFCacheEntryTy KC Γ CCoins T I KR RSt K SS RS M E)))
    (.prod (.list (fsTableEntryTy KC Γ CCoins T I KR RSt K SS RS M E))
      (.prod (.list (.base .i))
        (.prod (.tbl (.opt (fsMultiDFSessBookTy KC Γ CCoins T I KR RSt K SS RS M E))) .bool)))

@[expose, reducible] def fsMultiDFVpTy (KC Γ CCoins T I KR RSt K SS RS M E : Type) :
    Ty (prngSig KC Γ CCoins T I KR RSt K SS RS M E) :=
  @vpTblTy KC Γ CCoins T I KR RSt K SS RS M E
    (.base .γ) (.base .sig) (.sum (.base .ss) .nat) (.sum (.base .rs) .nat)

@[expose, reducible] def fsMultiDFEsTy (KC Γ CCoins T I KR RSt K SS RS M E : Type) :
    Ty (prngSig KC Γ CCoins T I KR RSt K SS RS M E) :=
  esTy (fsMultiDFVpTy KC Γ CCoins T I KR RSt K SS RS M E)
    (fsMultiDFHsTy KC Γ CCoins T I KR RSt K SS RS M E)

/-- Hook state type for `(tL, par)`-bucket `hooksFSMultiDFBucketC`:
`cache × tableTbl × sessionsTbl × book × lfWin` (per-epoch `sessionsTbl : .tbl (.list (.base .i))`
mapping `(t0, localIdx)` to `sIdx := (L - 1) * (t0 - healEpoch tL) + localIdx`, matching
`∑ t ∈ Ico (healEpoch tL) ((qep + 1) + 2), ∑ j ∈ range q` at `L = q + 1`). -/
@[expose, reducible] def fsMultiDFBucketHsTy (KC Γ CCoins T I KR RSt K SS RS M E : Type) :
    Ty (prngSig KC Γ CCoins T I KR RSt K SS RS M E) :=
  .prod (.tbl (.opt (fsMultiDFCacheEntryTy KC Γ CCoins T I KR RSt K SS RS M E)))
    (.prod (.tbl (.list (fsTableEntryTy KC Γ CCoins T I KR RSt K SS RS M E)))
      (.prod (.tbl (.list (.base .i)))
        (.prod (.tbl (.opt (fsMultiDFSessBookTy KC Γ CCoins T I KR RSt K SS RS M E))) .bool)))

@[expose, reducible] def fsMultiDFBucketEsTy (KC Γ CCoins T I KR RSt K SS RS M E : Type) :
    Ty (prngSig KC Γ CCoins T I KR RSt K SS RS M E) :=
  esTy (fsMultiDFVpTy KC Γ CCoins T I KR RSt K SS RS M E)
    (fsMultiDFBucketHsTy KC Γ CCoins T I KR RSt K SS RS M E)

@[expose, reducible] def fsMultiDFBucketRedEsTy (KC Γ CCoins T I KR RSt K SS RS M E : Type) :
    Ty (prngSig KC Γ CCoins T I KR RSt K SS RS M E) :=
  .prod (fsMultiDFBucketEsTy KC Γ CCoins T I KR RSt K SS RS M E) (.opt .nat)

local notation "SP" => prngSig KC Γ CCoins T I KR RSt K SS RS M E
local notation "OO" =>
  prngOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE
local notation "IIM" =>
  fsaeadMultiHeaderAdDFIface KC Γ CCoins T I KR RSt K SS RS M E
    sampKR sampKC sampCCoins sampI sampK
local notation "mCacheTy" => fsMultiDFCacheEntryTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "mTblTy" => fsTableEntryTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "mHsTy" => fsMultiDFHsTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "mVpTy" => fsMultiDFVpTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "mEsTy" => fsMultiDFEsTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "mBookTy" => fsMultiDFSessBookTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "mbHsTy" => fsMultiDFBucketHsTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "mbEsTy" => fsMultiDFBucketEsTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "CGM" => cGsTy mVpTy
local notation "SMQDF" => ckaSMQDF KC Γ CCoins T I KR RSt K SS RS M E
local macro "Ex" g:term:max t:term:max : term => `(Expr OO $g $t)
local notation "opO" => Expr.op (O := OO)

section FsMultiHs

variable {O : Ops (prngSig KC Γ CCoins T I KR RSt K SS RS M E)}
  {Γ' : List (Ty (prngSig KC Γ CCoins T I KR RSt K SS RS M E))}
local notation "E'" => Expr O Γ'

@[expose] def fsMultiDFHsCache (h : E' mHsTy) : E' (.tbl (.opt mCacheTy)) := .fst h
@[expose] def fsMultiDFHsTable (h : E' mHsTy) : E' (.list mTblTy) := .fst (.snd h)
@[expose] def fsMultiDFHsSessions (h : E' mHsTy) : E' (.list (.base .i)) := .fst (.snd (.snd h))
@[expose] def fsMultiDFHsBook (h : E' mHsTy) : E' (.tbl (.opt mBookTy)) := .fst (.snd (.snd (.snd h)))
@[expose] def fsMultiDFHsLfWin (h : E' mHsTy) : E' .bool := .snd (.snd (.snd (.snd h)))
@[expose] def fsMultiDFHsMk (ca : E' (.tbl (.opt mCacheTy))) (tb : E' (.list mTblTy))
    (se : E' (.list (.base .i))) (bk : E' (.tbl (.opt mBookTy))) (lw : E' .bool) : E' mHsTy :=
  .pair ca (.pair tb (.pair se (.pair bk lw)))
@[expose] def fsMultiDFHsSetCache (h : E' mHsTy) (ca : E' (.tbl (.opt mCacheTy))) : E' mHsTy :=
  fsMultiDFHsMk ca (fsMultiDFHsTable h) (fsMultiDFHsSessions h) (fsMultiDFHsBook h) (fsMultiDFHsLfWin h)
@[expose] def fsMultiDFHsSetTable (h : E' mHsTy) (tb : E' (.list mTblTy)) : E' mHsTy :=
  fsMultiDFHsMk (fsMultiDFHsCache h) tb (fsMultiDFHsSessions h) (fsMultiDFHsBook h) (fsMultiDFHsLfWin h)
@[expose] def fsMultiDFHsSetSessions (h : E' mHsTy) (se : E' (.list (.base .i))) : E' mHsTy :=
  fsMultiDFHsMk (fsMultiDFHsCache h) (fsMultiDFHsTable h) se (fsMultiDFHsBook h) (fsMultiDFHsLfWin h)
@[expose] def fsMultiDFHsSetBookAt (h : E' mHsTy) (sIdx : E' .nat) (entry : E' mBookTy) : E' mHsTy :=
  fsMultiDFHsMk (fsMultiDFHsCache h) (fsMultiDFHsTable h) (fsMultiDFHsSessions h)
    (.tset (fsMultiDFHsBook h) sIdx (.some entry)) (fsMultiDFHsLfWin h)
@[expose] def fsMultiDFHsGetBookAt (h : E' mHsTy) (sIdx : E' .nat) : E' mBookTy :=
  rdslExpr => match tget (fsMultiDFHsBook h) sIdx with | none => (false, (0, [])) | some b => b
@[expose] def fsMultiDFHsSetLfWin (h : E' mHsTy) (lw : E' .bool) : E' mHsTy :=
  fsMultiDFHsMk (fsMultiDFHsCache h) (fsMultiDFHsTable h) (fsMultiDFHsSessions h) (fsMultiDFHsBook h) lw
@[expose] def fsMultiDFHsEmptyE : E' mHsTy :=
  fsMultiDFHsMk (.tconst .none) .nil .nil (.tconst .none) (.bool false)

end FsMultiHs

@[expose] def lookupMultiDFFC (L : ℕ) {Γ'} (hE : Ex Γ' mHsTy) (ikE : Ex Γ' (.base .i)) :
    Comp OO IIM Γ' (.prod (.base .k) mHsTy) :=
  rdsl do
    (h0, ik0) ← return (hE, ikE)
    match tableLookupE L (fsMultiDFHsTable h0) ik0 with
    | none =>
      kNew ← sample (O := OO) (I := IIM) CKASamp.k ()
      return (kNew, fsMultiDFHsSetTable h0 ((ik0, kNew) :: fsMultiDFHsTable h0))
    | some kFound => return (kFound, h0)

@[expose] def regSessMultiDFE (L : ℕ) {Γ'} (hE : Ex Γ' mHsTy) (ikE : Ex Γ' (.base .i)) :
    Ex Γ' (.prod .nat mHsTy) :=
  rdslExpr =>
    letE (hE, ikE) fun (h0, ik0) =>
      let ses0 := fsMultiDFHsSessions h0
      if sessionsMemE L ses0 ik0 then (sessionsIdxOfE L ses0 ik0, h0)
      else (sessionsLenE L ses0, fsMultiDFHsSetSessions h0 (sessionsAppendOneE L ses0 ik0))

@[expose] def regSessOptMultiDFE (L : ℕ) {Γ'} (hE : Ex Γ' mHsTy) (sidE : Ex Γ' (.opt (.base .i))) :
    Ex Γ' (.prod (.opt .nat) mHsTy) :=
  rdslExpr =>
    letE (hE, sidE) fun (h0, sid0) =>
      match sid0 with
      | none => (none, h0)
      | some ik => let p := regSessMultiDFE L h0 ik; (some p.1, p.2)

@[expose] def rootFSMultiDFC (L : ℕ) (mo : Mode) {Γ'} (hE : Ex Γ' mHsTy) (tE : Ex Γ' .nat)
    (ikE : Ex Γ' (.base .i)) (σE : Ex Γ' (.base .sig)) :
    Comp OO IIM Γ' (.prod (.prod (.base .sig) (.prod (.base .k) (.opt (.base .i)))) mHsTy) :=
  rdsl do
    (h0, t0, ik0, σ0) ← return (hE, tE, ikE, σE)
    let pIk := opO CKAOp.prngUp (σ0, ik0)
    if nat mo.tStar < t0 then return ((pIk.1, pIk.2, none), h0)
    else if t0 == nat mo.tStar then
      if bool mo.tL.isSome && (t0 == nat mo.tH) then
        ir ← sample (O := OO) (I := IIM) CKASamp.i ()
        kSample ← sample (O := OO) (I := IIM) CKASamp.k ()
        let pIr := opO CKAOp.prngUp (σ0, ir)
        return ((pIr.1, kSample, some ir), h0)
      else
        (kLookup, h1) ← lookupMultiDFFC L h0 ik0
        return ((pIk.1, kLookup, some ik0), h1)
    else if bool mo.tL.isSome && (t0 == nat mo.tH) then
      ir ← sample (O := OO) (I := IIM) CKASamp.i ()
      let pIr := opO CKAOp.prngUp (σ0, ir)
      return ((pIr.1, pIr.2, none), h0)
    else return ((pIk.1, pIk.2, none), h0)

@[expose] def fsMultiDFStartSendC (L : ℕ) (mo : Mode) {Γ'} (hE : Ex Γ' mHsTy) (_ctxE : Ex Γ' CGM)
    (_pE : Ex Γ' .bool) (tE : Ex Γ' .nat) (γE : Ex Γ' (.base .γ)) (σE : Ex Γ' (.base .sig))
    (rE : Ex Γ' (.opt (.base .ccoins))) :
    Comp OO IIM Γ' (.prod (.opt (.prod (.base .γ) (.prod (.base .t) (.prod (.base .sig) (.sum (.base .ss) .nat))))) mHsTy) :=
  rdsl do
    (h0, t0, γ0, σ0, r0) ← return (hE, tE, γE, σE, rE)
    coins ← match r0 with | none => sample (O := OO) (I := IIM) CKASamp.ccoins () | some c => return c
    let cOut := opO CKAOp.ckaSend (γ0, coins)
    ((σ', kVal, sid), h1) ← rootFSMultiDFC L mo h0 t0 cOut.2.2 σ0
    let regP := regSessOptMultiDFE L h1 sid
    let optIdx := regP.1
    let h2 := regP.2
    let tMsg := cOut.2.1
    let cache' := tset (fsMultiDFHsCache h2) t0 (some (tMsg, σ', kVal, optIdx))
    let h3 := fsMultiDFHsSetCache h2 cache'
    let ssv : Expr OO _ (.sum (.base .ss) .nat) :=
      match optIdx with | none => .inl (opO CKAOp.fsInitSender kVal) | some sIdx => .inr sIdx
    return (some (cOut.1, tMsg, σ', ssv), h3)

@[expose] def fsMultiDFStartRecvC (L : ℕ) (mo : Mode) {Γ'} (hE : Ex Γ' mHsTy) (_ctxE : Ex Γ' CGM)
    (_pE : Ex Γ' .bool) (tE : Ex Γ' .nat) (γE : Ex Γ' (.base .γ)) (σE : Ex Γ' (.base .sig))
    (tnE : Ex Γ' (.base .t)) :
    Comp OO IIM Γ' (.prod (.opt (.opt (.prod (.base .γ) (.prod (.base .sig) (.sum (.base .rs) .nat))))) mHsTy) :=
  rdsl do
    (h0, t0, γ0, σ0, tn0) ← return (hE, tE, γE, σE, tnE)
    let honest :=
      match tget (fsMultiDFHsCache h0) t0 with
      | none => none
      | some (tCached, entry) => if opO CKAOp.eqT (tCached, tn0) then some entry else none
    match honest with
    | none =>
      if bool mo.auth && (t0 == nat mo.tStar) then
        if bool (mo.tL.isSome && decide (mo.tStar = mo.tH)) then return (none, h0)
        else
          let kk := opO CKAOp.ckaReceive (γ0, tn0)
          (k', h1) ← lookupMultiDFFC L h0 kk.2
          let regP := regSessMultiDFE L h1 kk.2
          let sIdx := regP.1
          let h2 := regP.2
          let σ' := (opO CKAOp.prngUp (σ0, kk.2)).1
          return (some (some (kk.1, σ', .inr sIdx)), h2)
      else return (some none, h0)
    | some (σc, kVal, optIdx) =>
      let γ' := (opO CKAOp.ckaReceive (γ0, tn0)).1
      let rsv : Expr OO _ (.sum (.base .rs) .nat) :=
        match optIdx with | none => .inl (opO CKAOp.fsInitReceiver kVal) | some sIdx => .inr sIdx
      return (some (some (γ', σc, rsv)), h0)

@[expose] def fsMultiDFFsSendC (Δcka : ℕ) (la : Bool) {Γ'} (hE : Ex Γ' mHsTy) (ctxE : Ex Γ' CGM)
    (pE : Ex Γ' .bool) (_tE : Ex Γ' .nat) (ssvE : Ex Γ' (.sum (.base .ss) .nat))
    (hdrE : Ex Γ' hdrTy) (mE : Ex Γ' (.base .msg)) (pairE : Ex Γ' (.opt (.prod (.base .msg) (.base .msg)))) :
    Comp OO IIM Γ' (.prod (.opt (.prod (.sum (.base .ss) .nat) (.base .ct))) mHsTy) :=
  rdsl do
    (h0, ctx0, p0, ssv0, hdr0, m0, pair0) ← return (hE, ctxE, pE, ssvE, hdrE, mE, pairE)
    match ssv0 with
    | .inl ss =>
      let o := opO CKAOp.fsSend (ss, hdr0, m0)
      return (some (.inl o.1, o.2), h0)
    | .inr sIdx =>
      let bk := fsMultiDFHsGetBookAt h0 sIdx
      let sCorr := bk.1
      let cnt := bk.2.1
      let trs := bk.2.2
      (ok, h1) ←
        if !(cSafeChE (raw (2 + Δcka)) ctx0 p0) && !sCorr then
          if bool la then return (false, h0)
          else
            csOpt ← query (O := OO) (I := IIM) FSHdrTag.cs (sIdx, ())
            match csOpt with
            | none => return (false, h0)
            | some _ => return (true, fsMultiDFHsSetBookAt h0 sIdx (true, (cnt, trs)))
        else return (true, h0)
      if !ok then return (none, h1)
      else
        ctOpt ← match pair0 with
          | none => query (O := OO) (I := IIM) FSHdrTag.tr (sIdx, (hdr0, m0))
          | some mPair => query (O := OO) (I := IIM) FSHdrTag.ch (sIdx, (hdr0, mPair))
        match ctOpt with
        | none => return (none, h1)
        | some ct =>
          let bk1 := fsMultiDFHsGetBookAt h1 sIdx
          let cnt' := bk1.2.1 + 1
          let tr' := (cnt', hdr0, ct) :: bk1.2.2
          return (some (.inr sIdx, ct), fsMultiDFHsSetBookAt h1 sIdx (bk1.1, (cnt', tr')))

@[expose] def fsMultiDFFsRecvC (L B : ℕ) (la : Bool) {Γ'} (hE : Ex Γ' mHsTy) (_ctxE : Ex Γ' CGM)
    (_pE : Ex Γ' .bool) (_tE : Ex Γ' .nat) (rsvE : Ex Γ' (.sum (.base .rs) .nat))
    (hdrE : Ex Γ' hdrTy) (eE : Ex Γ' (.base .ct)) (recE : Ex Γ' (.opt cRecTy)) :
    Comp OO IIM Γ' (.prod (.opt (.opt (.prod (.sum (.base .rs) .nat) (.prod .nat (.base .msg))))) mHsTy) :=
  rdsl do
    (h0, rsv0, hdr0, e0, rec0) ← return (hE, rsvE, hdrE, eE, recE)
    match rsv0 with
    | .inl rs =>
      match opO (CKAOp.fsReceive B) (rs, hdr0, e0) with
      | none => return (some none, h0)
      | some (rs', idxMsg) => return (some (some (.inl rs', idxMsg)), h0)
    | .inr sIdx =>
      let bk0 := fsMultiDFHsGetBookAt h0 sIdx
      let sCorr0 := bk0.1
      let cnt0 := bk0.2.1
      let trs0 := bk0.2.2
      let matched := fsTransFindE L trs0 (hdr0, e0)
      resOpt ← match matched with
        | none => query (O := OO) (I := IIM) FSHdrTag.ij (sIdx, (hdr0, e0))
        | some _ => query (O := OO) (I := IIM) FSHdrTag.dl (sIdx, (hdr0, e0))
      match resOpt with
      | none => return (none, h0)
      | some resSum =>
        match resSum with
        | .inl _ => return (some none, h0)
        | .inr (msgIdx, mo') =>
          let isLookaheadInj := match matched with | none => (!sCorr0) && (cnt0 < msgIdx) | some _ => false
          if bool la && isLookaheadInj then return (none, fsMultiDFHsSetLfWin h0 true)
          else
            let drop := match matched with | none => msgIdx | some entry => entry.1
            let trs' := fsTransFilterE L trs0 drop
            let h4 := fsMultiDFHsSetBookAt h0 sIdx (sCorr0, (cnt0, trs'))
            let outE := match mo' with
              | none => match rec0 with | none => none | some r => some (some (.inr sIdx, msgIdx, cRecMsg r))
              | some msg => some (some (.inr sIdx, msgIdx, msg))
            return (outE, h4)

@[expose] def fsMultiDFCommitC {Γ'} (hE : Ex Γ' mHsTy) (_ctxE : Ex Γ' CGM) (_pE : Ex Γ' .bool)
    (_oldE newE : Ex Γ' mVpTy) : Comp OO IIM Γ' (.prod (.opt mVpTy) mHsTy) :=
  rdsl do return (some newE, hE)

@[expose] def unliftMultiDFEntryE {Γ'} (entryE : Ex Γ' (.opt (.sum (.base .rs) .nat))) :
    Ex Γ' (.opt (.base .rs)) :=
  rdslExpr => match entryE with | none => none | some sumV => match sumV with | .inl rs => some rs | .inr _ => none

@[expose] def unliftMultiDFVRE (L : ℕ) {Γ'} (vRE : Ex Γ' (.tbl (.opt (.sum (.base .rs) .nat))))
    (rngE : Ex Γ' (.list .nat)) : Ex Γ' (.tbl (.opt (.base .rs))) :=
  rdslExpr =>
    letE (vRE, rngE) fun (vR0, rng0) =>
      foldrB L rng0 (tconst none) fun t acc => tset acc t (unliftMultiDFEntryE (tget vR0 t))

@[expose] def fsMultiDFRevealC (L : ℕ) (mo : Mode) (la : Bool) {Γ'} (hE : Ex Γ' mHsTy)
    (_ctxE : Ex Γ' CGM) (_pE : Ex Γ' .bool) (vpE : Ex Γ' mVpTy) : Comp OO IIM Γ' (.prod (.opt psTy) mHsTy) :=
  rdsl do
    (h0, vp0) ← return (hE, vpE)
    (ssOptOpt, h1) ←
      match vpVS vp0 with
      | none => return (some none, h0)
      | some ssv =>
        match ssv with
        | .inl ss => return (some (some ss), h0)
        | .inr sIdx =>
          if bool la then return (none, h0)
          else
            csOpt ← query (O := OO) (I := IIM) FSHdrTag.cs (sIdx, ())
            match csOpt with
            | none => return (none, h0)
            | some ss =>
              let bk0 := fsMultiDFHsGetBookAt h0 sIdx
              return (some (some ss), fsMultiDFHsSetBookAt h0 sIdx (true, bk0.2))
    match ssOptOpt with
    | none => return (none, h1)
    | some ssReal =>
      let rStarAbort :=
        match tget (vpVR vp0) (nat mo.tStar) with
        | none => false
        | some rsv => match rsv with | .inl _ => false | .inr _ => true
      if rStarAbort then return (none, h1)
      else
        rng ← rangeListC (O' := OO) (I' := IIM) L
        let vR' := unliftMultiDFVRE L (vpVR vp0) rng
        return (some (realPartyE vp0 (vpΓ vp0) (vpRoot vp0) ssReal vR'), h1)

/-- Costed multi-session `HooksC` bundle for Stage-2 `redFSAuthDF*`. -/
@[expose] def hooksFSMultiDFC (L B Δcka : ℕ) (mo : Mode) (la : Bool) :
    HooksC OO IIM (.base .γ) (.base .sig) (.sum (.base .ss) .nat) (.sum (.base .rs) .nat) mHsTy where
  startSend := fsMultiDFStartSendC L mo
  startRecv := fsMultiDFStartRecvC L mo
  fsSend := fsMultiDFFsSendC Δcka la
  fsRecv := fsMultiDFFsRecvC L B la
  commit := fsMultiDFCommitC
  reveal := fsMultiDFRevealC L mo la

/-- Costed initialization of `mEsTy` for multi-session `redFSAuthDF*`. -/
@[expose] def initFSMultiDFEStateC (L : ℕ) (mo : Mode) {Γ'} (bE : Ex Γ' .bool) : Comp OO IIM Γ' mEsTy :=
  rdsl do
    b0 ← return bE
    kr ← sample (O := OO) (I := IIM) CKASamp.kr ()
    kc ← sample (O := OO) (I := IIM) CKASamp.kc ()
    ((σ, kVal, sid), h1) ← rootFSMultiDFC L mo fsMultiDFHsEmptyE 0 (opO CKAOp.lamI ()) (opO CKAOp.prngInit kr)
    let regP := regSessOptMultiDFE L h1 sid
    let optIdx := regP.1
    let h2 := regP.2
    let ssv0 : Expr OO _ (.sum (.base .ss) .nat) :=
      match optIdx with | none => .inl (opO CKAOp.fsInitSender kVal) | some sIdx => .inr sIdx
    let rsv0 : Expr OO _ (.sum (.base .rs) .nat) :=
      match optIdx with | none => .inl (opO CKAOp.fsInitReceiver kVal) | some sIdx => .inr sIdx
    let pAB := mkPartiesE (opO CKAOp.ckaInitA kc) (opO CKAOp.ckaInitB kc) σ ssv0 rsv0
    return (esMk (cGsInitE (vpT := mVpTy) pAB.1 pAB.2 b0) h2 false)

/-- Stage-2 direct boolean output expression for `redFSAuthDF*`:
returns `lfWin` when `la = true`, and `authOutE L Δ pol es` when `la = false`. -/
@[expose] def finishFSMultiDFE (L Δ : ℕ) (pol : Policy) (la : Bool) {Γ'} (es : Ex Γ' mEsTy) : Ex Γ' .bool :=
  if la then fsMultiDFHsLfWin (esH es) else authOutE L Δ pol es

/-- Stage-2 multi-session `redFSAuthDF` program (`[B7]`, single target epoch `t`) over `SM.specDF`,
`prngOps`, `fsaeadMultiHeaderAdDFIface`, and `prngSMCodecDF`. -/
@[expose] def redFSAuthDFMultiProg (L B Δcka qep maxSkip : ℕ) (la : Bool) (tL : Option ℕ) (t : ℕ) :
    CostedReduction OO IIM (SM.specDF (PartyState Γ T RSt SS RS) M CCoins (Header T × E))
      (prngSMCodecDF KC Γ CCoins T I KR RSt K SS RS M E) .unit .unit .bool .bool where
  σ := mEsTy
  init := rdsl [_] do es ← initFSMultiDFEStateC L (raw ⟨true, tL, t⟩) false; return ((), es)
  handle := rdsl [st, q] do
    implECDF (raw (hooksFSMultiDFC L B Δcka ⟨true, tL, t⟩ la)) L (raw (2 + Δcka)) qep maxSkip
      (raw (modeCfgEC OO ⟨true, tL, t⟩)) (raw (⟨true, tL, t⟩ : Mode).policy) st q
  finish := rdsl [st, _] do
    return (finishFSMultiDFE L (raw (2 + Δcka)) (raw (⟨true, tL, t⟩ : Mode).policy) la st)

/-! ### `(tL, par)`-bucket multi-session `hooksFSMultiDFBucketC` and `redFSAuthDFMultiBucketProg` -/

section FsMultiBucketHs

variable {O : Ops (prngSig KC Γ CCoins T I KR RSt K SS RS M E)}
  {Γ' : List (Ty (prngSig KC Γ CCoins T I KR RSt K SS RS M E))}
local notation "E'" => Expr O Γ'

@[expose] def fsMultiDFBucketHsCache (h : E' mbHsTy) : E' (.tbl (.opt mCacheTy)) := .fst h
@[expose] def fsMultiDFBucketHsTableTbl (h : E' mbHsTy) : E' (.tbl (.list mTblTy)) := .fst (.snd h)
@[expose] def fsMultiDFBucketHsSessionsTbl (h : E' mbHsTy) : E' (.tbl (.list (.base .i))) := .fst (.snd (.snd h))
@[expose] def fsMultiDFBucketHsBook (h : E' mbHsTy) : E' (.tbl (.opt mBookTy)) := .fst (.snd (.snd (.snd h)))
@[expose] def fsMultiDFBucketHsLfWin (h : E' mbHsTy) : E' .bool := .snd (.snd (.snd (.snd h)))
@[expose] def fsMultiDFBucketHsMk (ca : E' (.tbl (.opt mCacheTy))) (tb : E' (.tbl (.list mTblTy)))
    (se : E' (.tbl (.list (.base .i)))) (bk : E' (.tbl (.opt mBookTy))) (lw : E' .bool) : E' mbHsTy :=
  .pair ca (.pair tb (.pair se (.pair bk lw)))
@[expose] def fsMultiDFBucketHsSetCache (h : E' mbHsTy) (ca : E' (.tbl (.opt mCacheTy))) : E' mbHsTy :=
  fsMultiDFBucketHsMk ca (fsMultiDFBucketHsTableTbl h) (fsMultiDFBucketHsSessionsTbl h)
    (fsMultiDFBucketHsBook h) (fsMultiDFBucketHsLfWin h)
@[expose] def fsMultiDFBucketHsSetTableAt (h : E' mbHsTy) (t0 : E' .nat) (tb : E' (.list mTblTy)) : E' mbHsTy :=
  fsMultiDFBucketHsMk (fsMultiDFBucketHsCache h) (.tset (fsMultiDFBucketHsTableTbl h) t0 tb)
    (fsMultiDFBucketHsSessionsTbl h) (fsMultiDFBucketHsBook h) (fsMultiDFBucketHsLfWin h)
@[expose] def fsMultiDFBucketHsSetSessionsAt (h : E' mbHsTy) (t0 : E' .nat) (se : E' (.list (.base .i))) : E' mbHsTy :=
  fsMultiDFBucketHsMk (fsMultiDFBucketHsCache h) (fsMultiDFBucketHsTableTbl h)
    (.tset (fsMultiDFBucketHsSessionsTbl h) t0 se) (fsMultiDFBucketHsBook h) (fsMultiDFBucketHsLfWin h)
@[expose] def fsMultiDFBucketHsSetBookAt (h : E' mbHsTy) (sIdx : E' .nat) (entry : E' mBookTy) : E' mbHsTy :=
  fsMultiDFBucketHsMk (fsMultiDFBucketHsCache h) (fsMultiDFBucketHsTableTbl h)
    (fsMultiDFBucketHsSessionsTbl h) (.tset (fsMultiDFBucketHsBook h) sIdx (.some entry))
    (fsMultiDFBucketHsLfWin h)
@[expose] def fsMultiDFBucketHsGetBookAt (h : E' mbHsTy) (sIdx : E' .nat) : E' mBookTy :=
  rdslExpr => match tget (fsMultiDFBucketHsBook h) sIdx with | none => (false, (0, [])) | some b => b
@[expose] def fsMultiDFBucketHsSetLfWin (h : E' mbHsTy) (lw : E' .bool) : E' mbHsTy :=
  fsMultiDFBucketHsMk (fsMultiDFBucketHsCache h) (fsMultiDFBucketHsTableTbl h)
    (fsMultiDFBucketHsSessionsTbl h) (fsMultiDFBucketHsBook h) lw
@[expose] def fsMultiDFBucketHsEmptyE : E' mbHsTy :=
  fsMultiDFBucketHsMk (.tconst .none) (.tconst .nil) (.tconst .nil) (.tconst .none) (.bool false)

end FsMultiBucketHs

@[expose] def lookupMultiDFBucketFC (L : ℕ) {Γ'} (hE : Ex Γ' mbHsTy) (tE : Ex Γ' .nat)
    (ikE : Ex Γ' (.base .i)) : Comp OO IIM Γ' (.prod (.base .k) mbHsTy) :=
  rdsl do
    (h0, t0, ik0) ← return (hE, tE, ikE)
    let tb0 := tget (fsMultiDFBucketHsTableTbl h0) t0
    match tableLookupE L tb0 ik0 with
    | none =>
      kNew ← sample (O := OO) (I := IIM) CKASamp.k ()
      return (kNew, fsMultiDFBucketHsSetTableAt h0 t0 ((ik0, kNew) :: tb0))
    | some kFound => return (kFound, h0)

@[expose] def regSessMultiDFBucketE (L : ℕ) (tL : Option ℕ) {Γ'} (hE : Ex Γ' mbHsTy) (tE : Ex Γ' .nat)
    (ikE : Ex Γ' (.base .i)) : Ex Γ' (.prod .nat mbHsTy) :=
  let tH : ℕ := healEpoch tL
  let qSess : ℕ := L - 1
  rdslExpr =>
    letE (hE, tE, ikE) fun (h0, t0, ik0) =>
      let ses0 := tget (fsMultiDFBucketHsSessionsTbl h0) t0
      if sessionsMemE L ses0 ik0 then (qSess * (t0 - nat tH) + sessionsIdxOfE L ses0 ik0, h0)
      else (qSess * (t0 - nat tH) + sessionsLenE L ses0,
        fsMultiDFBucketHsSetSessionsAt h0 t0 (sessionsAppendOneE L ses0 ik0))

@[expose] def regSessOptMultiDFBucketE (L : ℕ) (tL : Option ℕ) {Γ'} (hE : Ex Γ' mbHsTy) (tE : Ex Γ' .nat)
    (sidE : Ex Γ' (.opt (.base .i))) : Ex Γ' (.prod (.opt .nat) mbHsTy) :=
  rdslExpr =>
    letE (hE, tE, sidE) fun (h0, t0, sid0) =>
      match sid0 with
      | none => (none, h0)
      | some ik => let p := regSessMultiDFBucketE L tL h0 t0 ik; (some p.1, p.2)

@[expose] def rootFSMultiDFBucketC (L Δbucket qep : ℕ) (tL : Option ℕ) (par : Bool) {Γ'}
    (hE : Ex Γ' mbHsTy) (tE : Ex Γ' .nat) (ikE : Ex Γ' (.base .i)) (σE : Ex Γ' (.base .sig)) :
    Comp OO IIM Γ' (.prod (.prod (.base .sig) (.prod (.base .k) (.opt (.base .i)))) mbHsTy) :=
  let tH : ℕ := healEpoch tL
  rdsl do
    (h0, t0, ik0, σ0) ← return (hE, tE, ikE, σE)
    let pIk := opO CKAOp.prngUp (σ0, ik0)
    if nat (qep + 1) < t0 then return ((pIk.1, pIk.2, none), h0)
    else if validGuessBucketParE (raw Δbucket) (raw tL) (raw par) t0 then
      if bool tL.isSome && (t0 == nat tH) then
        ir ← sample (O := OO) (I := IIM) CKASamp.i ()
        kSample ← sample (O := OO) (I := IIM) CKASamp.k ()
        let pIr := opO CKAOp.prngUp (σ0, ir)
        return ((pIr.1, kSample, some ir), h0)
      else
        (kLookup, h1) ← lookupMultiDFBucketFC L h0 t0 ik0
        return ((pIk.1, kLookup, some ik0), h1)
    else if bool tL.isSome && (t0 == nat tH) then
      ir ← sample (O := OO) (I := IIM) CKASamp.i ()
      kSample ← sample (O := OO) (I := IIM) CKASamp.k ()
      let pIr := opO CKAOp.prngUp (σ0, ir)
      return ((pIr.1, kSample, none), h0)
    else if !(t0 < nat tH) then
      (kLookup, h1) ← lookupMultiDFBucketFC L h0 t0 ik0
      return ((pIk.1, kLookup, none), h1)
    else return ((pIk.1, pIk.2, none), h0)

@[expose] def fsMultiDFBucketStartSendC (L Δbucket qep : ℕ) (tL : Option ℕ) (par : Bool) {Γ'}
    (hE : Ex Γ' mbHsTy) (_ctxE : Ex Γ' CGM) (_pE : Ex Γ' .bool) (tE : Ex Γ' .nat)
    (γE : Ex Γ' (.base .γ)) (σE : Ex Γ' (.base .sig)) (rE : Ex Γ' (.opt (.base .ccoins))) :
    Comp OO IIM Γ' (.prod (.opt (.prod (.base .γ) (.prod (.base .t) (.prod (.base .sig) (.sum (.base .ss) .nat))))) mbHsTy) :=
  rdsl do
    (h0, t0, γ0, σ0, r0) ← return (hE, tE, γE, σE, rE)
    coins ← match r0 with | none => sample (O := OO) (I := IIM) CKASamp.ccoins () | some c => return c
    let cOut := opO CKAOp.ckaSend (γ0, coins)
    ((σ', kVal, sid), h1) ← rootFSMultiDFBucketC L Δbucket qep tL par h0 t0 cOut.2.2 σ0
    let regP := regSessOptMultiDFBucketE L (raw tL) h1 t0 sid
    let optIdx := regP.1
    let h2 := regP.2
    let tMsg := cOut.2.1
    let cache' := tset (fsMultiDFBucketHsCache h2) t0 (some (tMsg, σ', kVal, optIdx))
    let h3 := fsMultiDFBucketHsSetCache h2 cache'
    let ssv : Expr OO _ (.sum (.base .ss) .nat) :=
      match optIdx with | none => .inl (opO CKAOp.fsInitSender kVal) | some sIdx => .inr sIdx
    return (some (cOut.1, tMsg, σ', ssv), h3)

@[expose] def fsMultiDFBucketStartRecvC (L Δbucket qep : ℕ) (tL : Option ℕ) (par : Bool) {Γ'}
    (hE : Ex Γ' mbHsTy) (_ctxE : Ex Γ' CGM) (_pE : Ex Γ' .bool) (tE : Ex Γ' .nat)
    (γE : Ex Γ' (.base .γ)) (σE : Ex Γ' (.base .sig)) (tnE : Ex Γ' (.base .t)) :
    Comp OO IIM Γ' (.prod (.opt (.opt (.prod (.base .γ) (.prod (.base .sig) (.sum (.base .rs) .nat))))) mbHsTy) :=
  rdsl do
    (h0, t0, γ0, σ0, tn0) ← return (hE, tE, γE, σE, tnE)
    let honest :=
      match tget (fsMultiDFBucketHsCache h0) t0 with
      | none => none
      | some (tCached, entry) => if opO CKAOp.eqT (tCached, tn0) then some entry else none
    match honest with
    | none =>
      if !(nat (qep + 1) < t0) && validGuessBucketParE (raw Δbucket) (raw tL) (raw par) t0 then
        if bool tL.isSome && (t0 == nat (healEpoch tL)) then return (none, h0)
        else
          let kk := opO CKAOp.ckaReceive (γ0, tn0)
          (k', h1) ← lookupMultiDFBucketFC L h0 t0 kk.2
          let regP := regSessMultiDFBucketE L (raw tL) h1 t0 kk.2
          let sIdx := regP.1
          let h2 := regP.2
          let σ' := (opO CKAOp.prngUp (σ0, kk.2)).1
          return (some (some (kk.1, σ', .inr sIdx)), h2)
      else return (some none, h0)
    | some (σc, kVal, optIdx) =>
      let γ' := (opO CKAOp.ckaReceive (γ0, tn0)).1
      let rsv : Expr OO _ (.sum (.base .rs) .nat) :=
        match optIdx with | none => .inl (opO CKAOp.fsInitReceiver kVal) | some sIdx => .inr sIdx
      return (some (some (γ', σc, rsv)), h0)

@[expose] def fsMultiDFBucketFsSendC (Δcka : ℕ) (_la : Bool) {Γ'} (hE : Ex Γ' mbHsTy) (ctxE : Ex Γ' CGM)
    (pE : Ex Γ' .bool) (_tE : Ex Γ' .nat) (ssvE : Ex Γ' (.sum (.base .ss) .nat))
    (hdrE : Ex Γ' hdrTy) (mE : Ex Γ' (.base .msg)) (pairE : Ex Γ' (.opt (.prod (.base .msg) (.base .msg)))) :
    Comp OO IIM Γ' (.prod (.opt (.prod (.sum (.base .ss) .nat) (.base .ct))) mbHsTy) :=
  rdsl do
    (h0, ctx0, p0, ssv0, hdr0, m0, pair0) ← return (hE, ctxE, pE, ssvE, hdrE, mE, pairE)
    match ssv0 with
    | .inl ss =>
      let o := opO CKAOp.fsSend (ss, hdr0, m0)
      return (some (.inl o.1, o.2), h0)
    | .inr sIdx =>
      let bk := fsMultiDFBucketHsGetBookAt h0 sIdx
      let sCorr := bk.1
      let cnt := bk.2.1
      let trs := bk.2.2
      (ok, h1) ←
        if !(cSafeChE (raw (2 + Δcka)) ctx0 p0) && !sCorr then
          csOpt ← query (O := OO) (I := IIM) FSHdrTag.cs (sIdx, ())
          match csOpt with
          | none => return (false, h0)
          | some _ => return (true, fsMultiDFBucketHsSetBookAt h0 sIdx (true, (cnt, trs)))
        else return (true, h0)
      if !ok then return (none, h1)
      else
        ctOpt ← match pair0 with
          | none => query (O := OO) (I := IIM) FSHdrTag.tr (sIdx, (hdr0, m0))
          | some mPair => query (O := OO) (I := IIM) FSHdrTag.ch (sIdx, (hdr0, mPair))
        match ctOpt with
        | none => return (none, h1)
        | some ct =>
          let bk1 := fsMultiDFBucketHsGetBookAt h1 sIdx
          let cnt' := bk1.2.1 + 1
          let tr' := (cnt', hdr0, ct) :: bk1.2.2
          return (some (.inr sIdx, ct), fsMultiDFBucketHsSetBookAt h1 sIdx (bk1.1, (cnt', tr')))

@[expose] def fsMultiDFBucketFsRecvC (L B : ℕ) (la : Bool) {Γ'} (hE : Ex Γ' mbHsTy) (_ctxE : Ex Γ' CGM)
    (_pE : Ex Γ' .bool) (_tE : Ex Γ' .nat) (rsvE : Ex Γ' (.sum (.base .rs) .nat))
    (hdrE : Ex Γ' hdrTy) (eE : Ex Γ' (.base .ct)) (recE : Ex Γ' (.opt cRecTy)) :
    Comp OO IIM Γ' (.prod (.opt (.opt (.prod (.sum (.base .rs) .nat) (.prod .nat (.base .msg))))) mbHsTy) :=
  rdsl do
    (h0, rsv0, hdr0, e0, rec0) ← return (hE, rsvE, hdrE, eE, recE)
    match rsv0 with
    | .inl rs =>
      match opO (CKAOp.fsReceive B) (rs, hdr0, e0) with
      | none => return (some none, h0)
      | some (rs', idxMsg) => return (some (some (.inl rs', idxMsg)), h0)
    | .inr sIdx =>
      let bk0 := fsMultiDFBucketHsGetBookAt h0 sIdx
      let sCorr0 := bk0.1
      let cnt0 := bk0.2.1
      let trs0 := bk0.2.2
      let matched := fsTransFindE L trs0 (hdr0, e0)
      resOpt ← match matched with
        | none => query (O := OO) (I := IIM) FSHdrTag.ij (sIdx, (hdr0, e0))
        | some _ => query (O := OO) (I := IIM) FSHdrTag.dl (sIdx, (hdr0, e0))
      match resOpt with
      | none => return (none, h0)
      | some resSum =>
        match resSum with
        | .inl _ => return (some none, h0)
        | .inr (msgIdx, mo') =>
          let isLookaheadInj := match matched with | none => (!sCorr0) && (cnt0 < msgIdx) | some _ => false
          if bool la && isLookaheadInj then return (none, fsMultiDFBucketHsSetLfWin h0 true)
          else
            let drop := match matched with | none => msgIdx | some entry => entry.1
            let trs' := fsTransFilterE L trs0 drop
            let h4 := fsMultiDFBucketHsSetBookAt h0 sIdx (sCorr0, (cnt0, trs'))
            let outE := match mo' with
              | none => match rec0 with | none => none | some r => some (some (.inr sIdx, msgIdx, cRecMsg r))
              | some msg => some (some (.inr sIdx, msgIdx, msg))
            return (outE, h4)

@[expose] def fsMultiDFBucketCommitC {Γ'} (hE : Ex Γ' mbHsTy) (_ctxE : Ex Γ' CGM) (_pE : Ex Γ' .bool)
    (_oldE newE : Ex Γ' mVpTy) : Comp OO IIM Γ' (.prod (.opt mVpTy) mbHsTy) :=
  rdsl do return (some newE, hE)

@[expose] def isExtMultiDFEntryE {Γ'} (entryE : Ex Γ' (.opt (.sum (.base .rs) .nat))) : Ex Γ' .bool :=
  rdslExpr => match entryE with | none => false | some sumV => match sumV with | .inl _ => false | .inr _ => true

@[expose] def anyExtMultiDFVRE (L : ℕ) {Γ'} (vRE : Ex Γ' (.tbl (.opt (.sum (.base .rs) .nat))))
    (rngE : Ex Γ' (.list .nat)) : Ex Γ' .bool :=
  rdslExpr =>
    letE (vRE, rngE) fun (vR0, rng0) =>
      foldrB L rng0 false fun t acc => if isExtMultiDFEntryE (tget vR0 t) then true else acc

@[expose] def fsMultiDFBucketRevealC (L : ℕ) (_la : Bool) {Γ'} (hE : Ex Γ' mbHsTy) (_ctxE : Ex Γ' CGM)
    (_pE : Ex Γ' .bool) (vpE : Ex Γ' mVpTy) : Comp OO IIM Γ' (.prod (.opt psTy) mbHsTy) :=
  rdsl do
    (h0, vp0) ← return (hE, vpE)
    (ssOptOpt, h1) ←
      match vpVS vp0 with
      | none => return (some none, h0)
      | some ssv =>
        match ssv with
        | .inl ss => return (some (some ss), h0)
        | .inr sIdx =>
          csOpt ← query (O := OO) (I := IIM) FSHdrTag.cs (sIdx, ())
          match csOpt with
          | none => return (none, h0)
          | some ss =>
            let bk0 := fsMultiDFBucketHsGetBookAt h0 sIdx
            return (some (some ss), fsMultiDFBucketHsSetBookAt h0 sIdx (true, bk0.2))
    match ssOptOpt with
    | none => return (none, h1)
    | some ssReal =>
      rng ← rangeListC (O' := OO) (I' := IIM) L
      if anyExtMultiDFVRE L (vpVR vp0) rng then return (none, h1)
      else
        let vR' := unliftMultiDFVRE L (vpVR vp0) rng
        return (some (realPartyE vp0 (vpΓ vp0) (vpRoot vp0) ssReal vR'), h1)

/-- Costed multi-session `(tL, par)`-bucket `HooksC` bundle for `redFSAuthDFMultiBucketProg`. -/
@[expose] def hooksFSMultiDFBucketC (L B Δcka Δbucket qep : ℕ) (tL : Option ℕ) (par la : Bool) :
    HooksC OO IIM (.base .γ) (.base .sig) (.sum (.base .ss) .nat) (.sum (.base .rs) .nat) mbHsTy where
  startSend := fsMultiDFBucketStartSendC L Δbucket qep tL par
  startRecv := fsMultiDFBucketStartRecvC L Δbucket qep tL par
  fsSend := fsMultiDFBucketFsSendC Δcka la
  fsRecv := fsMultiDFBucketFsRecvC L B la
  commit := fsMultiDFBucketCommitC
  reveal := fsMultiDFBucketRevealC L la

/-- Costed initialization of `mbEsTy` for `(tL, par)`-bucket `redFSAuthDFMultiBucketProg`. -/
@[expose] def initFSMultiDFBucketEStateC (L Δbucket qep : ℕ) (tL : Option ℕ) (par : Bool)
    {Γ'} (bE : Ex Γ' .bool) : Comp OO IIM Γ' mbEsTy :=
  rdsl do
    b0 ← return bE
    kr ← sample (O := OO) (I := IIM) CKASamp.kr ()
    kc ← sample (O := OO) (I := IIM) CKASamp.kc ()
    ((σ, kVal, sid), h1) ←
      rootFSMultiDFBucketC L Δbucket qep tL par fsMultiDFBucketHsEmptyE 0 (opO CKAOp.lamI ()) (opO CKAOp.prngInit kr)
    let regP := regSessOptMultiDFBucketE L (raw tL) h1 0 sid
    let optIdx := regP.1
    let h2 := regP.2
    let ssv0 : Expr OO _ (.sum (.base .ss) .nat) :=
      match optIdx with | none => .inl (opO CKAOp.fsInitSender kVal) | some sIdx => .inr sIdx
    let rsv0 : Expr OO _ (.sum (.base .rs) .nat) :=
      match optIdx with | none => .inl (opO CKAOp.fsInitReceiver kVal) | some sIdx => .inr sIdx
    let pAB := mkPartiesE (opO CKAOp.ckaInitA kc) (opO CKAOp.ckaInitB kc) σ ssv0 rsv0
    return (esMk (cGsInitE (vpT := mVpTy) pAB.1 pAB.2 b0) h2 false)

/-- Stage-2 `(tL, par)`-bucket multi-session `redFSAuthDF` program (`[B7]`, `B_fs_u`) over
`SM.specDF`, `prngOps`, `fsaeadMultiHeaderAdDFIface`, and `prngSMCodecDF`. -/
@[expose] def redFSAuthDFMultiBucketProg (L B Δcka Δbucket qep maxSkip : ℕ) (la : Bool)
    (tL : Option ℕ) (par : Bool) :
    CostedReduction OO IIM (SM.specDF (PartyState Γ T RSt SS RS) M CCoins (Header T × E))
      (prngSMCodecDF KC Γ CCoins T I KR RSt K SS RS M E) .unit .unit .bool .bool where
  σ := fsMultiDFBucketRedEsTy KC Γ CCoins T I KR RSt K SS RS M E
  init := rdsl [_] do es ← initFSMultiDFBucketEStateC L Δbucket qep tL par false; return ((), (es, none))
  handle := rdsl [st, qArg] do
    (es0, winEp0, q0) ← return (st.1, st.2, qArg)
    match q0 with
    | .inl qBase =>
      match qBase with
      | .inl (.inl (.inl (.inl x))) =>
        (p0, m0, r0) ← return x
        if orE (esAbort es0) (cGsWin (esG es0)) then
          return (.inl (inl (inl (inl (inl none)))), (es0, winEp0))
        else
          match cEpMgmtE (raw (2 + Δcka)) (raw qep) (esG es0) p0 (isSomeE r0) with
          | none => return (.inl (inl (inl (inl (inl none)))), (es0, winEp0))
          | some s1 =>
            (res, h') ← vSendC (raw (hooksFSMultiDFBucketC L B Δcka Δbucket qep tL par la))
              (esH es0) s1 p0 (pGet (cGsSt s1) p0) m0 none r0
            match res with
            | none => return (.inl (inl (inl (inl (inl none)))), (esMk (esG es0) h' true, winEp0))
            | some (st', ct) =>
              let recE := ((p0, pGet (cGsEpoch s1) p0, pGet (cGsIdx s1) p0 + 1), m0, ct)
              let g' := cRecordE (raw L) (raw (2 + Δcka)) s1 p0 st' recE false
              return (.inl (inl (inl (inl (inl (some ct))))), (esMk g' h' (esAbort es0), winEp0))
      | .inl (.inl (.inl (.inr _))) => return (.inl (inl (inl (inl (inr none)))), (es0, winEp0))
      | .inl (.inl (.inr x)) =>
        (out, es') ← deliverEC (raw (hooksFSMultiDFBucketC L B Δcka Δbucket qep tL par la))
          L maxSkip (raw (bucketParAuthCfgEC Δbucket tL par)) es0 x
        return (.inl (inl (inl (inr out))), (es', winEp0))
      | .inl (.inr x) =>
        let wasWin := cGsWin (esG es0)
        (out, es') ← injectEC (raw (hooksFSMultiDFBucketC L B Δcka Δbucket qep tL par la))
          L (raw (2 + Δcka)) qep (raw (bucketParAuthCfgEC Δbucket tL par)) es0 x
        let winEp' := if !wasWin && cGsWin (esG es') then some x.2.1.1 else winEp0
        return (.inl (inl (inr out)), (es', winEp'))
      | .inr p0 =>
        let s0 := esG es0
        if orE (esAbort es0) (orE (cGsWin s0) (!(cCorrAllowedE (raw L) s0 p0))) then
          return (.inl (inr none), (es0, winEp0))
        else
          let s1 := cAfterCorrE (raw L) s0 p0
          (res, h') ← fsMultiDFBucketRevealC L la (esH es0) s0 p0 (pGet (cGsSt s0) p0)
          match res with
          | none => return (.inl (inr none), (esMk s0 h' true, winEp0))
          | some stOut => return (.inl (inr (some stOut)), (esMk s1 h' (esAbort es0), winEp0))
    | .inr x =>
      let wasWin := cGsWin (esG es0)
      (out, es') ← deliverForgeEC (raw (hooksFSMultiDFBucketC L B Δcka Δbucket qep tL par la))
        L (raw (2 + Δcka)) qep (raw (bucketParAuthCfgEC Δbucket tL par)) es0 x
      let winEp' := if !wasWin && cGsWin (esG es') then some x.2.2.1.1 else winEp0
      return (.inr out, (es', winEp'))
  finish := rdsl [st, _] do
    (es0, winEp0) ← return (st.1, st.2)
    if bool la then return (fsMultiDFBucketHsLfWin (esH es0))
    else match winEp0 with
      | none => return false
      | some tWin =>
        return ((!(esAbort es0) && cGsWin (esG es0)) &&
          cAuthOKE (raw L) (raw (2 + Δcka)) (optNatLit (raw tL)) tWin (esG es0))

/-! ### Query Bounds for `redFSAuthDFMultiProg` and `redFSAuthDFMultiBucketProg` -/

@[simp] theorem lookupMultiDFFC_queries (L : ℕ) (w : FSHdrTag → ℕ) {Γ'} (hE : Ex Γ' mHsTy) (ikE : Ex Γ' (.base .i)) :
    (withSmps lookupMultiDFFC L hE ikE).queries w (fun _ => 0) = 0 := by simp [lookupMultiDFFC, Comp.queries]

@[simp] theorem rootFSMultiDFC_queries (L : ℕ) (mo : Mode) (w : FSHdrTag → ℕ) {Γ'}
    (hE : Ex Γ' mHsTy) (tE : Ex Γ' .nat) (ikE : Ex Γ' (.base .i)) (σE : Ex Γ' (.base .sig)) :
    (withSmps rootFSMultiDFC L mo hE tE ikE σE).queries w (fun _ => 0) = 0 := by simp [rootFSMultiDFC, Comp.queries]

@[simp] theorem fsMultiDFStartSendC_queries (L : ℕ) (mo : Mode) (w : FSHdrTag → ℕ) {Γ'}
    (hE : Ex Γ' mHsTy) (ctxE : Ex Γ' CGM) (pE : Ex Γ' .bool) (tE : Ex Γ' .nat)
    (γE : Ex Γ' (.base .γ)) (σE : Ex Γ' (.base .sig)) (rE : Ex Γ' (.opt (.base .ccoins))) :
    (withSmps fsMultiDFStartSendC L mo hE ctxE pE tE γE σE rE).queries w (fun _ => 0) = 0 := by
  simp [fsMultiDFStartSendC, Comp.queries]

@[simp] theorem fsMultiDFStartRecvC_queries (L : ℕ) (mo : Mode) (w : FSHdrTag → ℕ) {Γ'}
    (hE : Ex Γ' mHsTy) (ctxE : Ex Γ' CGM) (pE : Ex Γ' .bool) (tE : Ex Γ' .nat)
    (γE : Ex Γ' (.base .γ)) (σE : Ex Γ' (.base .sig)) (tnE : Ex Γ' (.base .t)) :
    (withSmps fsMultiDFStartRecvC L mo hE ctxE pE tE γE σE tnE).queries w (fun _ => 0) = 0 := by
  simp [fsMultiDFStartRecvC, Comp.queries]

@[simp] theorem fsMultiDFFsSendC_decQueries (Δcka : ℕ) (la : Bool) {Γ'}
    (hE : Ex Γ' mHsTy) (ctxE : Ex Γ' CGM) (pE : Ex Γ' .bool) (tE : Ex Γ' .nat)
    (ssvE : Ex Γ' (.sum (.base .ss) .nat)) (hdrE : Ex Γ' hdrTy) (mE : Ex Γ' (.base .msg))
    (pairE : Ex Γ' (.opt (.prod (.base .msg) (.base .msg)))) :
    (withSmps fsMultiDFFsSendC Δcka la hE ctxE pE tE ssvE hdrE mE pairE).queries fsHdrDecWt (fun _ => 0) = 0 := by
  cases la <;> simp [fsMultiDFFsSendC, fsHdrDecWt, Comp.queries]

@[simp] theorem fsMultiDFFsRecvC_queries (L B : ℕ) (la : Bool) {Γ'}
    (hE : Ex Γ' mHsTy) (ctxE : Ex Γ' CGM) (pE : Ex Γ' .bool) (tE : Ex Γ' .nat)
    (rsvE : Ex Γ' (.sum (.base .rs) .nat)) (hdrE : Ex Γ' hdrTy) (eE : Ex Γ' (.base .ct)) (recE : Ex Γ' (.opt cRecTy)) :
    (withSmps fsMultiDFFsRecvC L B la hE ctxE pE tE rsvE hdrE eE recE).queries (fun _ => 1) (fun _ => 0) = 1 := by
  cases la <;> simp [fsMultiDFFsRecvC, Comp.queries]

@[simp] theorem fsMultiDFFsRecvC_decQueries (L B : ℕ) (la : Bool) {Γ'}
    (hE : Ex Γ' mHsTy) (ctxE : Ex Γ' CGM) (pE : Ex Γ' .bool) (tE : Ex Γ' .nat)
    (rsvE : Ex Γ' (.sum (.base .rs) .nat)) (hdrE : Ex Γ' hdrTy) (eE : Ex Γ' (.base .ct)) (recE : Ex Γ' (.opt cRecTy)) :
    (withSmps fsMultiDFFsRecvC L B la hE ctxE pE tE rsvE hdrE eE recE).queries fsHdrDecWt (fun _ => 0) = 1 := by
  cases la <;> simp [fsMultiDFFsRecvC, fsHdrDecWt, Comp.queries]

@[simp] theorem fsMultiDFCommitC_queries (w : FSHdrTag → ℕ) {Γ'} (hE : Ex Γ' mHsTy) (ctxE : Ex Γ' CGM)
    (pE : Ex Γ' .bool) (oldE newE : Ex Γ' mVpTy) :
    (withSmps fsMultiDFCommitC hE ctxE pE oldE newE).queries w (fun _ => 0) = 0 := by
  simp [fsMultiDFCommitC, Comp.queries]

@[simp] theorem rangeListC_multiDF_queries (L : ℕ) (w : FSHdrTag → ℕ) {Γ'} :
    (rangeListC (O' := OO) (I' := IIM) (Γ' := Γ') L).queries w (fun _ => 0) = 0 := by
  induction L <;> simp [rangeListC, Comp.queries, *]

@[simp] theorem fsMultiDFRevealC_decQueries (L : ℕ) (mo : Mode) (la : Bool) {Γ'}
    (hE : Ex Γ' mHsTy) (ctxE : Ex Γ' CGM) (pE : Ex Γ' .bool) (vpE : Ex Γ' mVpTy) :
    (withSmps fsMultiDFRevealC L mo la hE ctxE pE vpE).queries fsHdrDecWt (fun _ => 0) = 0 := by
  cases la <;> simp [fsMultiDFRevealC, fsHdrDecWt, Comp.queries]

@[simp] theorem deliverForgeEC_hooksFSMultiDFC_queries (L B Δcka qep : ℕ) (mo : Mode) (la : Bool) {Γ'}
    (es : Ex Γ' mEsTy) (arg : Ex Γ' (.prod .bool (.prod hdrCtTy hdrCtTy))) :
    (deliverForgeEC (withSmps hooksFSMultiDFC L B Δcka mo la) L (2 + Δcka) qep (modeCfgEC OO mo) es arg).queries
      (fun _ => 1) (fun _ => 0) = 1 := by
  simp [deliverForgeEC, vRecvC, vRecvStep1C, commitEC, hooksFSMultiDFC, Comp.queries]

@[simp] theorem deliverForgeEC_hooksFSMultiDFC_decQueries (L B Δcka qep : ℕ) (mo : Mode) (la : Bool) {Γ'}
    (es : Ex Γ' mEsTy) (arg : Ex Γ' (.prod .bool (.prod hdrCtTy hdrCtTy))) :
    (deliverForgeEC (withSmps hooksFSMultiDFC L B Δcka mo la) L (2 + Δcka) qep (modeCfgEC OO mo) es arg).queries
      fsHdrDecWt (fun _ => 0) = 1 := by
  simp [deliverForgeEC, vRecvC, vRecvStep1C, commitEC, hooksFSMultiDFC, Comp.queries]

@[simp] theorem implECDF_hooksFSMultiDFC_decQueries (L B Δcka qep maxSkip : ℕ) (mo : Mode) (la : Bool) {Γ'}
    (es : Ex Γ' mEsTy) (q : Ex Γ' SMQDF) :
    (implECDF (withSmps hooksFSMultiDFC L B Δcka mo la) L (2 + Δcka) qep maxSkip (modeCfgEC OO mo) mo.policy es q).queries
      fsHdrDecWt (fun _ => 0) = 1 := by
  simp [implECDF, implEC, transmitEC, challEC, deliverEC, injectEC, corrEC, deliverForgeEC,
    vSendC, vSendStep1C, vRecvC, vRecvStep1C, commitEC, hooksFSMultiDFC, Comp.queries]

@[simp] theorem initFSMultiDFEStateC_queries (L : ℕ) (mo : Mode) (w : FSHdrTag → ℕ) {Γ'} (bE : Ex Γ' .bool) :
    (withSmps initFSMultiDFEStateC L mo bE).queries w (fun _ => 0) = 0 := by simp [initFSMultiDFEStateC, Comp.queries]

theorem redFSAuthDFMultiProg_totalQueries (L B Δcka qep maxSkip : ℕ) (la : Bool) (tL : Option ℕ) (t q : ℕ) :
    (withAll redFSAuthDFMultiProg L B Δcka qep maxSkip la tL t).totalQueries (fun _ => 1) (fun _ => 0) q ≤ q * 2 := by
  simp only [CostedReduction.totalQueries, redFSAuthDFMultiProg, initFSMultiDFEStateC_queries, Comp.queries, zero_add, add_zero]
  apply Nat.mul_le_mul_left q
  cases la <;> simp [implECDF, implEC, transmitEC, challEC, deliverEC, injectEC, corrEC, deliverForgeEC,
    vSendC, vSendStep1C, vRecvC, vRecvStep1C, commitEC, hooksFSMultiDFC, fsMultiDFFsSendC, fsMultiDFRevealC, Comp.queries]

@[simp] theorem redFSAuthDFMultiProg_totalDecQueries (L B Δcka qep maxSkip : ℕ) (la : Bool) (tL : Option ℕ) (t q : ℕ) :
    (withAll redFSAuthDFMultiProg L B Δcka qep maxSkip la tL t).totalQueries fsHdrDecWt (fun _ => 0) q = q := by
  cases la <;> simp [CostedReduction.totalQueries, redFSAuthDFMultiProg, finishFSMultiDFE, Comp.queries]

@[simp] theorem lookupMultiDFBucketFC_queries (L : ℕ) (w : FSHdrTag → ℕ) {Γ'}
    (hE : Ex Γ' mbHsTy) (tE : Ex Γ' .nat) (ikE : Ex Γ' (.base .i)) :
    (withSmps lookupMultiDFBucketFC L hE tE ikE).queries w (fun _ => 0) = 0 := by simp [lookupMultiDFBucketFC, Comp.queries]

@[simp] theorem rootFSMultiDFBucketC_queries (L Δbucket qep : ℕ) (tL : Option ℕ) (par : Bool) (w : FSHdrTag → ℕ) {Γ'}
    (hE : Ex Γ' mbHsTy) (tE : Ex Γ' .nat) (ikE : Ex Γ' (.base .i)) (σE : Ex Γ' (.base .sig)) :
    (withSmps rootFSMultiDFBucketC L Δbucket qep tL par hE tE ikE σE).queries w (fun _ => 0) = 0 := by
  simp [rootFSMultiDFBucketC, Comp.queries]

@[simp] theorem fsMultiDFBucketStartSendC_queries (L Δbucket qep : ℕ) (tL : Option ℕ) (par : Bool) (w : FSHdrTag → ℕ) {Γ'}
    (hE : Ex Γ' mbHsTy) (ctxE : Ex Γ' CGM) (pE : Ex Γ' .bool) (tE : Ex Γ' .nat)
    (γE : Ex Γ' (.base .γ)) (σE : Ex Γ' (.base .sig)) (rE : Ex Γ' (.opt (.base .ccoins))) :
    (withSmps fsMultiDFBucketStartSendC L Δbucket qep tL par hE ctxE pE tE γE σE rE).queries w (fun _ => 0) = 0 := by
  simp [fsMultiDFBucketStartSendC, Comp.queries]

@[simp] theorem fsMultiDFBucketStartRecvC_queries (L Δbucket qep : ℕ) (tL : Option ℕ) (par : Bool) (w : FSHdrTag → ℕ) {Γ'}
    (hE : Ex Γ' mbHsTy) (ctxE : Ex Γ' CGM) (pE : Ex Γ' .bool) (tE : Ex Γ' .nat)
    (γE : Ex Γ' (.base .γ)) (σE : Ex Γ' (.base .sig)) (tnE : Ex Γ' (.base .t)) :
    (withSmps fsMultiDFBucketStartRecvC L Δbucket qep tL par hE ctxE pE tE γE σE tnE).queries w (fun _ => 0) = 0 := by
  simp [fsMultiDFBucketStartRecvC, Comp.queries]

@[simp] theorem fsMultiDFBucketFsRecvC_queries (L B : ℕ) (la : Bool) {Γ'}
    (hE : Ex Γ' mbHsTy) (ctxE : Ex Γ' CGM) (pE : Ex Γ' .bool) (tE : Ex Γ' .nat)
    (rsvE : Ex Γ' (.sum (.base .rs) .nat)) (hdrE : Ex Γ' hdrTy) (eE : Ex Γ' (.base .ct)) (recE : Ex Γ' (.opt cRecTy)) :
    (withSmps fsMultiDFBucketFsRecvC L B la hE ctxE pE tE rsvE hdrE eE recE).queries (fun _ => 1) (fun _ => 0) = 1 := by
  cases la <;> simp [fsMultiDFBucketFsRecvC, Comp.queries]

@[simp] theorem fsMultiDFBucketFsRecvC_decQueries (L B : ℕ) (la : Bool) {Γ'}
    (hE : Ex Γ' mbHsTy) (ctxE : Ex Γ' CGM) (pE : Ex Γ' .bool) (tE : Ex Γ' .nat)
    (rsvE : Ex Γ' (.sum (.base .rs) .nat)) (hdrE : Ex Γ' hdrTy) (eE : Ex Γ' (.base .ct)) (recE : Ex Γ' (.opt cRecTy)) :
    (withSmps fsMultiDFBucketFsRecvC L B la hE ctxE pE tE rsvE hdrE eE recE).queries fsHdrDecWt (fun _ => 0) = 1 := by
  cases la <;> simp [fsMultiDFBucketFsRecvC, fsHdrDecWt, Comp.queries]

@[simp] theorem fsMultiDFBucketCommitC_queries (w : FSHdrTag → ℕ) {Γ'} (hE : Ex Γ' mbHsTy) (ctxE : Ex Γ' CGM)
    (pE : Ex Γ' .bool) (oldE newE : Ex Γ' mVpTy) :
    (withSmps fsMultiDFBucketCommitC hE ctxE pE oldE newE).queries w (fun _ => 0) = 0 := by
  simp [fsMultiDFBucketCommitC, Comp.queries]

@[simp] theorem initFSMultiDFBucketEStateC_queries (L Δbucket qep : ℕ) (tL : Option ℕ) (par : Bool)
    (w : FSHdrTag → ℕ) {Γ'} (bE : Ex Γ' .bool) :
    (withSmps initFSMultiDFBucketEStateC L Δbucket qep tL par bE).queries w (fun _ => 0) = 0 := by
  simp [initFSMultiDFBucketEStateC, Comp.queries]

theorem redFSAuthDFMultiBucketProg_totalQueries (L B Δcka Δbucket qep maxSkip : ℕ) (la : Bool)
    (tL : Option ℕ) (par : Bool) (qAdv : ℕ) :
    (withAll redFSAuthDFMultiBucketProg L B Δcka Δbucket qep maxSkip la tL par).totalQueries
      (fun _ => 1) (fun _ => 0) qAdv ≤ qAdv * 2 := by
  simp only [CostedReduction.totalQueries, redFSAuthDFMultiBucketProg,
    initFSMultiDFBucketEStateC_queries, Comp.queries, zero_add, add_zero]
  apply Nat.mul_le_mul_left qAdv
  cases la <;> simp [deliverEC, injectEC, deliverForgeEC, vSendC, vSendStep1C, vRecvC, vRecvStep1C,
    commitEC, hooksFSMultiDFBucketC, fsMultiDFBucketFsSendC, fsMultiDFBucketRevealC, Comp.queries]

@[simp] theorem redFSAuthDFMultiBucketProg_totalDecQueries (L B Δcka Δbucket qep maxSkip : ℕ)
    (la : Bool) (tL : Option ℕ) (par : Bool) (qAdv : ℕ) :
    (withAll redFSAuthDFMultiBucketProg L B Δcka Δbucket qep maxSkip la tL par).totalQueries
      fsHdrDecWt (fun _ => 0) qAdv = qAdv := by
  cases la <;> simp [CostedReduction.totalQueries, redFSAuthDFMultiBucketProg, deliverEC, injectEC,
    deliverForgeEC, vSendC, vSendStep1C, vRecvC, vRecvStep1C, commitEC,
    hooksFSMultiDFBucketC, fsMultiDFBucketFsSendC, fsMultiDFBucketRevealC, fsHdrDecWt, Comp.queries]

end HooksFSMultiDF

end CryptoGames.SM.Construction
