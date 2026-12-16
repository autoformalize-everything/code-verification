/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.Assembly  -- proof-setup: allow-public-import MapsCongr/DslMaps/v1SessionRedsHaltedClamped appear in public signatures
public import Computational.Proofs.WordRAM.Session.NatFieldsFit  -- proof-setup: allow-public-import natFieldsFit appears in public theorem signatures
public import Computational.Proofs.IntermediateSpecs.ReductionDsl.TargetCodecs
import Computational.Proofs.E2E.RefuseCorrB0Core
import Computational.Proofs.ReductionDsl.Soundness
import LibsignalBinary.Specifications.CryptoGames.FSAEAD.Defs
import LibsignalBinary.Specifications.CryptoGames.SM.Game
import ProofLib.Solvers

/-!
# Concrete adversary classes `qbClasses` and unconditional `adv` / `refuse` / `pres` proofs

Instantiates `MapsCongr.Classes Pt ℓ` with `qbClasses Pt ℓ n q`, together with `Classes.inter`,
`SessPres.inter`, `refuseCorrB0` preservation, and `qbClasses_{adv,refuse,sessPres}`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.SM (Adversary AdversaryComp MakesAtMostQueries RecvResult challQuery corrQuery
  deliverQuery injectQuery spec transmitQuery)
open CryptoVerification.E2E (SessAdv SessionMaps refuseCorrB0_eq v1SessionRedsHaltedClamped
  v1SessionRedsHaltedClamped_bounded)
open CryptoVerification.E2E.RefuseB0 (RefuseM RefuseState refuseChall refuseCorr refuseCorrB0
  refuseCorrB0Impl refuseDeliver refuseInject refuseTransmit)
open CryptoVerification.E2E.RefuseCorrB0 (refuseCorrB0_queries)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSession (GRedBounded GTwoStageBounded evalTwoStage1)
open MainSecurity (AllGameQueriesFit BitCodec)
open ReductionDsl (Comp CostedReduction GameCodec Iface Mid Ops Sig TwoStageCostedReduction Ty
  isGameQuery runFuel)
open Computational.Proofs.WordRAM.Session.DslMaps (dslMaps fig8DslMaps fsDslMaps)
open Computational.Proofs.WordRAM.Session.MapsCongr (Classes Fig8Pres FsPres SessPres)

namespace Computational.Proofs.WordRAM.Session.ClassesInst

/-! ## 1. `IsQueryBoundP` helpers and `TwoStageCostedReduction` total-query soundness -/

private theorem isQueryBoundP_congr_pred {ι α : Type} {sp : OracleSpec ι}
    {p₁ p₂ : sp.Domain → Prop} [DecidablePred p₁] [DecidablePred p₂]
    (hp : ∀ i : sp.Domain, p₁ i ↔ p₂ i) {oa : OracleComp sp α} {n : ℕ} :
    oa.IsQueryBoundP p₁ n ↔ oa.IsQueryBoundP p₂ n :=
  isQueryBound_congr (fun t _ => by simp only [hp t]) fun t _ => by
    by_cases h : p₁ t
    · simp [h, (hp t).mp h]
    · simp [h, mt (hp t).mpr h]

/-- `GRedBounded` at uniform tag weight `1` and sampler weight `0` bounds `.inr` target queries of
`R.eval (fun _ => X) x` by `qOut` whenever `X` makes at most `q` `.inr` game queries. -/
theorem gRedBounded_eval_inr {S : Sig} {O : Ops S} {ιW κ : Type}
    {W : OracleSpec ιW} {I : Iface S (unifSpec + W)} {G : OracleSpec κ}
    {Cd : GameCodec S G} {rIn aOut out : Ty S}
    {R : CostedReduction O I G Cd rIn .unit aOut out} {q qOut B : ℕ}
    {pIn : (unifSpec + G).Domain → Prop} [DecidablePred pIn]
    {pOut : (unifSpec + W).Domain → Prop} [DecidablePred pOut]
    (hR : GRedBounded R (fun _ => 1) (fun _ => 0) q qOut B)
    {X : OracleComp (unifSpec + G) aOut.denote}
    (hX : X.IsQueryBoundP pIn q)
    (hpIn : ∀ t : (unifSpec + G).Domain, isGameQuery t ↔ pIn t)
    (hU : ∀ u, (I.fwdU u).IsQueryBoundP pOut 0) (x : rIn.denote) :
    (R.eval (fun _ => X) x).IsQueryBoundP pOut qOut :=
  (R.queryBound_eval pOut (fun _ => 1) (fun _ => 0) (fun _ _ _ => le_rfl) hU (fun _ => X) q
    (fun _ => (isQueryBoundP_congr_pred hpIn).mpr hX) x).mono hR.2.2.1

private theorem runFuel_queryBound_of_adv {S : Sig} {O : Ops S} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface S T} {G : OracleSpec κ} {Cd : GameCodec S G} {σ : Ty S}
    (h : Comp O I [σ, Cd.Q] (.prod Cd.R σ)) (P : ι → Prop) [DecidablePred P]
    (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) (hw : ∀ g x, P (I.enc g x) → 1 ≤ w g)
    (hU : ∀ n, (I.fwdU n).IsQueryBoundP P 0) {α : Type} (dflt : α)
    {oa : OracleComp (unifSpec + G) α} :
    ∀ {q : ℕ}, oa.IsQueryBoundP (isGameQuery (G := G)) q →
      ∀ (fuel : ℕ) (s : σ.denote),
        (runFuel h dflt oa fuel s).IsQueryBoundP P (q * h.queries w ws) := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _ _ _ _; simp [runFuel]
  | query_bind qy _ ih =>
    intro q hq fuel s; rw [isQueryBoundP_query_bind_iff] at hq
    rcases qy with n | t
    · simp only [isGameQuery, not_false_eq_true, true_or, ↓reduceIte] at hq
      simpa [runFuel] using isQueryBoundP_bind (hU n) (fun u _ => ih u (hq.2 u) fuel s)
    · simp only [isGameQuery, not_true_eq_false, false_or, ↓reduceIte] at hq
      rcases fuel with _ | f
      · simp [runFuel]
      · obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by bound_solve⟩
        simp only [Nat.add_sub_cancel] at hq; simp only [runFuel, construct_query_bind]
        exact (isQueryBoundP_bind (Comp.queryBound_eval P w ws hw hU h (.cons s (.cons (Cd.qenc t) .nil)))
          fun p _ => ih (Cd.rdec t p.1) (hq.2 _) f p.2).mono (by rw [Nat.succ_mul]; bound_solve)

private theorem run1_fin_queryBound {S : Sig} {O : Ops S} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface S T} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut ch rIn2 out : Ty S}
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (P : ι → Prop) [DecidablePred P] (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ)
    (hw : ∀ g x, P (I.enc g x) → 1 ≤ w g) (hU : ∀ n, (I.fwdU n).IsQueryBoundP P 0)
    (dflt : aOut.denote)
    (fin : Mid G aOut.denote R.π.denote R.σ.denote ch.denote → OracleComp T out.denote)
    (hDone : ∀ b s', (fin (.done b s')).IsQueryBoundP P
      (max (R.chDone.queries w ws) (R.resume.queries w ws) + R.finish.queries w ws))
    (hPaused : ∀ {q' : ℕ} (t : κ) (c : ch.denote) (p : R.π.denote) (s' : R.σ.denote)
      (mx : (unifSpec + G).Range (.inr t) → OracleComp (unifSpec + G) aOut.denote),
      (∀ u, (mx u).IsQueryBoundP (isGameQuery (G := G)) q') →
      (fin (.paused t c p s' mx)).IsQueryBoundP P
        (q' * max (R.handlePre.queries w ws) (R.handlePost.queries w ws) +
          max (R.chDone.queries w ws) (R.resume.queries w ws) + R.finish.queries w ws))
    {oa : OracleComp (unifSpec + G) aOut.denote} :
    ∀ {q : ℕ}, oa.IsQueryBoundP (isGameQuery (G := G)) q →
      ∀ (f1 : ℕ) (s : R.σ.denote),
        (R.run1 dflt oa f1 s >>= fin).IsQueryBoundP P
          (q * max (R.handlePre.queries w ws) (R.handlePost.queries w ws) +
            max (R.chDone.queries w ws) (R.resume.queries w ws) + R.finish.queries w ws) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro _ _ _ s
    simp only [TwoStageCostedReduction.run1, construct_pure, pure_bind]
    exact (hDone a s).mono (by bound_solve)
  | query_bind qy mx ih =>
    intro q hq f1 s; rw [isQueryBoundP_query_bind_iff] at hq
    rcases qy with n | t
    · simp only [isGameQuery, not_false_eq_true, true_or, ↓reduceIte] at hq
      have hL : R.run1 dflt (liftM ((unifSpec + G).query (.inl n)) >>= mx) f1 s =
          (I.fwdU n >>= fun u => R.run1 dflt (mx u) f1 s) := by
        simp only [TwoStageCostedReduction.run1, construct_query_bind]
      rw [hL, bind_assoc]
      simpa only [Nat.zero_add] using isQueryBoundP_bind (hU n) fun u _ => ih u (hq.2 u) f1 s
    · simp only [isGameQuery, not_true_eq_false, false_or, ↓reduceIte] at hq
      rcases f1 with _ | f
      · simp only [TwoStageCostedReduction.run1, construct_query_bind, pure_bind]
        exact (hDone dflt s).mono (by bound_solve)
      · obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by bound_solve⟩
        simp only [Nat.add_sub_cancel] at hq
        have hL : R.run1 dflt (liftM ((unifSpec + G).query (.inr t)) >>= mx) (f + 1) s =
            (R.handlePre.eval (.cons s (.cons (Cd.qenc t) .nil)) >>= fun res =>
              match res with
              | .inl (v, s') => R.run1 dflt (mx (Cd.rdec t v)) f s'
              | .inr (c, p, s') => pure (.paused t c p s' mx)) := by
          simp only [TwoStageCostedReduction.run1, construct_query_bind]
          exact bind_congr fun | .inl (_, _) | .inr (_, _, _) => rfl
        rw [hL, bind_assoc]
        refine (isQueryBoundP_bind
          (Comp.queryBound_eval P w ws hw hU R.handlePre (.cons s (.cons (Cd.qenc t) .nil)))
          (m := q' * max (R.handlePre.queries w ws) (R.handlePost.queries w ws) +
            max (R.chDone.queries w ws) (R.resume.queries w ws) + R.finish.queries w ws)
          fun res _ => ?_).mono (by rw [Nat.succ_mul]; bound_solve)
        rcases res with ⟨v, s'⟩ | ⟨c, p, s'⟩
        · exact ih (Cd.rdec t v) (hq.2 _) f s'
        · simp only [pure_bind]; exact hPaused t c p s' mx hq.2

private theorem twoStage_queryBound_eval12 {S : Sig} {O : Ops S} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface S T} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut ch rIn2 out : Ty S}
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (P : ι → Prop) [DecidablePred P] (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ)
    (hw : ∀ g x, P (I.enc g x) → 1 ≤ w g) (hU : ∀ n, (I.fwdU n).IsQueryBoundP P 0)
    (A : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (q : ℕ)
    (hA : ∀ a, (A a).IsQueryBoundP (isGameQuery (G := G)) q)
    (x : rIn.denote) (y : rIn2.denote) (f1 f2 : ℕ) (dflt : aOut.denote) :
    ((R.eval1 A x f1 dflt) >>= fun cm => R.eval2 cm.2 y f2 dflt).IsQueryBoundP P
      (R.totalQueries w ws q) := by
  unfold TwoStageCostedReduction.eval1 TwoStageCostedReduction.totalQueries
  simp only [bind_assoc]
  refine IsQueryBoundP.mono
    (isQueryBoundP_bind (Comp.queryBound_eval P w ws hw hU R.init (.cons x .nil))
      (m := q * max (R.handlePre.queries w ws) (R.handlePost.queries w ws) +
        max (R.chDone.queries w ws) (R.resume.queries w ws) + R.finish.queries w ws)
      fun ⟨a, s⟩ _ => run1_fin_queryBound R P w ws hw hU dflt _ (fun b s' => by
        simp only [bind_assoc, pure_bind, TwoStageCostedReduction.eval2]
        exact (isQueryBoundP_bind
          (Comp.queryBound_eval P w ws hw hU R.chDone (.cons s' (.cons b .nil)))
          fun _ _ => Comp.queryBound_eval P w ws hw hU R.finish
            (.cons s' (.cons b (.cons y .nil)))).mono (by bound_solve))
        (fun {q'} t _ p s' _ hmx => by
          simp only [pure_bind, TwoStageCostedReduction.eval2]
          exact (isQueryBoundP_bind
            (Comp.queryBound_eval P w ws hw hU R.resume (.cons s' (.cons p (.cons y .nil))))
            (m := q' * R.handlePost.queries w ws + R.finish.queries w ws)
            fun vs _ => isQueryBoundP_bind
              (runFuel_queryBound_of_adv R.handlePost P w ws hw hU dflt (hmx (Cd.rdec t vs.1)) f2 vs.2)
              fun bs _ => Comp.queryBound_eval P w ws hw hU R.finish
                (.cons bs.2 (.cons bs.1 (.cons y .nil)))).mono (by
            have := Nat.mul_le_mul_left q'
              (le_max_right (R.handlePre.queries w ws) (R.handlePost.queries w ws))
            bound_solve))
        (hA a) f1 s) (by bound_solve)

private theorem gTwoStageBounded_evalTwoStage1_inr {S : Sig} {O : Ops S} {ιW κ : Type}
    {W : OracleSpec ιW} {I : Iface S (unifSpec + W)} {G : OracleSpec κ}
    {Cd : GameCodec S G} {rIn aOut out : Ty S}
    {R : TwoStageCostedReduction O I G Cd rIn .unit aOut .unit .unit out} {q qOut B : ℕ}
    {pIn : (unifSpec + G).Domain → Prop} [DecidablePred pIn]
    {pOut : (unifSpec + W).Domain → Prop} [DecidablePred pOut]
    (hR : GTwoStageBounded R (fun _ => 1) (fun _ => 0) q qOut B)
    {X : OracleComp (unifSpec + G) aOut.denote} (hX : X.IsQueryBoundP pIn q)
    (hpIn : ∀ t : (unifSpec + G).Domain, isGameQuery t ↔ pIn t)
    (hU : ∀ u, (I.fwdU u).IsQueryBoundP pOut 0)
    (fuel : ℕ) (dflt : aOut.denote) (x : rIn.denote) :
    (evalTwoStage1 R fuel dflt (fun _ => X) x).IsQueryBoundP pOut qOut :=
  (twoStage_queryBound_eval12 R pOut (fun _ => 1) (fun _ => 0) (fun _ _ _ => le_rfl) hU
    (fun _ => X) q (fun _ => (isQueryBoundP_congr_pred hpIn).mpr hX) x () fuel fuel dflt).mono
    hR.2.2.1

/-! ## 2. `RefuseB0.refuseCorrB0` query-count and wire-fit preservation -/

section Refuse

variable {St Msg Coins C : Type}

/-- `RefuseB0.refuseCorrB0` preserves `SM.MakesAtMostQueries`. -/
theorem refuseCorrB0_makesAtMostQueries [DecidableEq C]
    (A : Adversary St Msg Coins C) (q : ℕ) (hq : MakesAtMostQueries A q) :
    MakesAtMostQueries (refuseCorrB0 A) q := by
  rw [refuseCorrB0_eq]; exact refuseCorrB0_queries A q hq

private theorem allGameQueriesFit_map {ι α β : Type} {G : OracleSpec ι} [BitCodec G.Domain]
    (n : ℕ) (f : α → β) :
    ∀ (oa : OracleComp (unifSpec + G) α), AllGameQueriesFit n oa → AllGameQueriesFit n (f <$> oa) := by
  intro oa; induction oa using OracleComp.inductionOn with
  | pure _ => intro _; trivial
  | query_bind qy _ ih =>
    rcases qy with _ | _
    · simp only [AllGameQueriesFit, map_bind, construct_query_bind] at ih ⊢; exact fun h v => ih v (h v)
    · simp only [AllGameQueriesFit, map_bind, construct_query_bind] at ih ⊢; exact fun h => ⟨h.1, fun v => ih v (h.2 v)⟩

private theorem stateT_lift_run {m : Type → Type} [Monad m] {σ α : Type} (x : m α) (s : σ) :
    (StateT.lift x : StateT σ m α).run s = (x >>= fun a => pure (a, s)) := rfl

private theorem query_eq_liftM (t : (unifSpec + spec St Msg Coins C).Domain) :
    (query (spec := unifSpec + spec St Msg Coins C) t : AdversaryComp St Msg Coins C _) =
      liftM ((unifSpec + spec St Msg Coins C).query t) := rfl

private theorem allGameQueriesFit_bind {ι α β : Type} {G : OracleSpec ι} [BitCodec G.Domain]
    (n : ℕ) {x : OracleComp (unifSpec + G) α} {k : α → OracleComp (unifSpec + G) β}
    (hx : AllGameQueriesFit n x) (hk : ∀ a, AllGameQueriesFit n (k a)) :
    AllGameQueriesFit n (x >>= k) := by
  induction x using OracleComp.inductionOn with
  | pure a => simpa only [pure_bind] using hk a
  | query_bind qy _ ih =>
    rcases qy with _ | _
    · simp only [AllGameQueriesFit, bind_assoc, construct_query_bind] at hx ih ⊢; exact fun v => ih v (hx v)
    · simp only [AllGameQueriesFit, bind_assoc, construct_query_bind] at hx ih ⊢; exact ⟨hx.1, fun v => ih v (hx.2 v)⟩

private theorem allGameQueriesFit_refuseStep [DecidableEq C]
    [BitCodec (spec St Msg Coins C).Domain] (n : ℕ)
    (o : (spec St Msg Coins C).Domain) (ho : (BitCodec.encode o).length ≤ n)
    (rs : RefuseState C) :
    AllGameQueriesFit n
      ((refuseCorrB0Impl (St := St) (Msg := Msg) (Coins := Coins) (C := C) (.inr o)).run rs) := by
  rcases o with ((((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P)
  · change AllGameQueriesFit n
      ((refuseTransmit (St := St) (Msg := Msg) (Coins := Coins) (C := C) (P, m, r)).run rs)
    unfold refuseTransmit transmitQuery
    simp only [StateT.run_bind, stateT_lift_run, bind_assoc, pure_bind, query_eq_liftM]
    exact ⟨ho, fun | none | some _ => trivial⟩
  · change AllGameQueriesFit n
      ((refuseChall (St := St) (Msg := Msg) (Coins := Coins) (C := C) (P, m₀, m₁, r)).run rs)
    unfold refuseChall challQuery
    simp only [StateT.run_bind, stateT_lift_run, bind_assoc, pure_bind, query_eq_liftM]
    exact ⟨ho, fun | none | some _ => trivial⟩
  · change AllGameQueriesFit n
      ((refuseDeliver (St := St) (Msg := Msg) (Coins := Coins) (C := C) (P, c)).run rs)
    unfold refuseDeliver deliverQuery
    simp only [StateT.run_bind, stateT_lift_run, bind_assoc, pure_bind, query_eq_liftM]
    exact ⟨ho, fun | none | some (.accepted _ _ _) | some .rejected => trivial⟩
  · change AllGameQueriesFit n
      ((refuseInject (St := St) (Msg := Msg) (Coins := Coins) (C := C) (P, c)).run rs)
    unfold refuseInject injectQuery
    simp only [StateT.run_bind, stateT_lift_run, bind_assoc, pure_bind, query_eq_liftM]
    exact ⟨ho, fun | none | some (.accepted _ _ _) | some .rejected => trivial⟩
  · change AllGameQueriesFit n
      ((refuseCorr (St := St) (Msg := Msg) (Coins := Coins) (C := C) P).run rs)
    unfold refuseCorr corrQuery
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs
    · simp [StateT.run_pure, AllGameQueriesFit]
    · simp only [stateT_lift_run, query_eq_liftM]; exact ⟨ho, fun _ => trivial⟩

private theorem allGameQueriesFit_simulateQ_refuse [DecidableEq C]
    [BitCodec (spec St Msg Coins C).Domain] (n : ℕ) {α : Type}
    (oa : AdversaryComp St Msg Coins C α) (h : AllGameQueriesFit n oa) :
    ∀ rs : RefuseState C,
      AllGameQueriesFit n
        ((simulateQ (refuseCorrB0Impl (St := St) (Msg := Msg) (Coins := Coins) (C := C)) oa).run rs) := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _; trivial
  | query_bind qy mx ih =>
    intro rs; rcases qy with u | o
    · simp only [AllGameQueriesFit, construct_query_bind] at h
      rw [simulateQ_query_bind, StateT.run_bind]
      change AllGameQueriesFit n
        (((StateT.lift (query (spec := unifSpec + spec St Msg Coins C) (.inl u)) :
            RefuseM St Msg Coins C _).run rs) >>=
          fun p => (simulateQ refuseCorrB0Impl (mx p.1)).run p.2)
      simp only [stateT_lift_run, bind_assoc, pure_bind, query_eq_liftM]
      exact fun v => ih v (h v) rs
    · simp only [AllGameQueriesFit, construct_query_bind] at h
      rw [simulateQ_query_bind, StateT.run_bind]
      exact allGameQueriesFit_bind n (allGameQueriesFit_refuseStep n o h.1 rs)
        fun p => ih p.1 (h.2 p.1) p.2

private theorem refuseCorrB0_allGameQueriesFit [DecidableEq C]
    [BitCodec (spec St Msg Coins C).Domain] (n : ℕ)
    (A : Adversary St Msg Coins C) (h : AllGameQueriesFit n A) :
    AllGameQueriesFit n (refuseCorrB0 A) := by
  unfold refuseCorrB0; rw [StateT.run'_eq]
  exact allGameQueriesFit_map n Prod.fst _ (allGameQueriesFit_simulateQ_refuse n A h {})

end Refuse

/-! ## 3. `Classes.inter` / `SessPres.inter` & concrete `qbClasses` -/

/-- Pointwise conjunction of two `MapsCongr.Classes` bundles. -/
@[expose] def Classes.inter {Pt : Type} {ℓ : ℕ} (K₁ K₂ : Classes Pt ℓ) : Classes Pt ℓ where
  sess X := K₁.sess X ∧ K₂.sess X; f8 X := K₁.f8 X ∧ K₂.f8 X; df X := K₁.df X ∧ K₂.df X
  fs X := K₁.fs X ∧ K₂.fs X; pub X := K₁.pub X ∧ K₂.pub X; slot X := K₁.slot X ∧ K₂.slot X
  prfFam F := K₁.prfFam F ∧ K₂.prfFam F

/-- `SessPres` distributes over `Classes.inter`. -/
theorem SessPres.inter {Pt : Type} {ℓ qep q : ℕ} {K₁ K₂ : Classes Pt ℓ} {M' : SessionMaps Pt ℓ}
    (h₁ : SessPres K₁ qep q M') (h₂ : SessPres K₂ qep q M') :
    SessPres (Classes.inter K₁ K₂) qep q M' where
  fs := {
    pubRed := fun X h => ⟨h₁.fs.pubRed X h.1, h₂.fs.pubRed X h.2⟩
    multiRed := fun la X h => ⟨h₁.fs.multiRed la X h.1, h₂.fs.multiRed la X h.2⟩
    multiRedAuth := fun la X h => ⟨h₁.fs.multiRedAuth la X h.1, h₂.fs.multiRedAuth la X h.2⟩
    slotSaltRed := fun j hj X h => ⟨h₁.fs.slotSaltRed j hj X h.1, h₂.fs.slotSaltRed j hj X h.2⟩
    slotWireRed := fun j hj X h => ⟨h₁.fs.slotWireRed j hj X h.1, h₂.fs.slotWireRed j hj X h.2⟩ }
  fig8 := {
    challSim := fun X h => ⟨h₁.fig8.challSim X h.1, h₂.fig8.challSim X h.2⟩
    privRedB := fun i hi X h => ⟨h₁.fig8.privRedB i hi X h.1, h₂.fig8.privRedB i hi X h.2⟩
    redFSAuth := fun tL htL t ht j hj st la X h =>
      ⟨h₁.fig8.redFSAuth tL htL t ht j hj st la X h.1,
        h₂.fig8.redFSAuth tL htL t ht j hj st la X h.2⟩
    redFSPriv := fun i hi X h => ⟨h₁.fig8.redFSPriv i hi X h.1, h₂.fig8.redFSPriv i hi X h.2⟩
    redFSPrivCoin := fun i hi X h =>
      ⟨h₁.fig8.redFSPrivCoin i hi X h.1, h₂.fig8.redFSPrivCoin i hi X h.2⟩ }
  spkLeakRed X h := ⟨h₁.spkLeakRed X h.1, h₂.spkLeakRed X h.2⟩
  simFig8 X h := ⟨h₁.simFig8 X h.1, h₂.simFig8 X h.2⟩
  simDeliverForge X h := ⟨h₁.simDeliverForge X h.1, h₂.simDeliverForge X h.2⟩
  challSimDF X h := ⟨h₁.challSimDF X h.1, h₂.challSimDF X h.2⟩
  B_fs2 t ht j hj st la X h := ⟨h₁.B_fs2 t ht j hj st la X h.1, h₂.B_fs2 t ht j hj st la X h.2⟩
  B_fs3 t ht j hj st la X h := ⟨h₁.B_fs3 t ht j hj st la X h.1, h₂.B_fs3 t ht j hj st la X h.2⟩
  B_fs_u tL htL par t ht j hj st la X h :=
    ⟨h₁.B_fs_u tL htL par t ht j hj st la X h.1, h₂.B_fs_u tL htL par t ht j hj st la X h.2⟩

/-- Concrete adversary classes at wire bit bound `n` and session query fuel `q`. -/
@[expose] def qbClasses (Pt : Type) (ℓ n q : ℕ) : Classes Pt ℓ where
  sess X := MakesAtMostQueries X q ∧ AllGameQueriesFit n X
  f8 X := MakesAtMostQueries X q
  df X := X.IsQueryBoundP (· matches Sum.inr _) q
  fs X := CryptoGames.FSAEAD.MakesAtMostQueries X (min (2 * q) (q + 2))
  pub X := CryptoGames.FSAEAD.MakesAtMostQueries X (min (2 * q) (q + 2))
  slot X := X.IsQueryBoundP (· matches Sum.inr _) (min (2 * q) (q + 2))
  prfFam F := ∀ s : BitVec 256, (F s).IsQueryBoundP (· matches Sum.inr _) (q + 1)

/-- Discharges `SessionRAMLink.adv` for `qbClasses`. -/
theorem qbClasses_adv (Pt : Type) (ℓ n q : ℕ) (X : SessAdv ℓ)
    (hq : MakesAtMostQueries X q) (hfit : AllGameQueriesFit n X) :
    (qbClasses Pt ℓ n q).sess X := ⟨hq, hfit⟩

/-- Discharges `SessionRAMLink.refuse` for `qbClasses`. -/
theorem qbClasses_refuse (Pt : Type) (ℓ n q : ℕ) (X : SessAdv ℓ)
    (h : (qbClasses Pt ℓ n q).sess X) :
    (qbClasses Pt ℓ n q).sess (refuseCorrB0 X) :=
  ⟨refuseCorrB0_makesAtMostQueries X q h.1, refuseCorrB0_allGameQueriesFit n X h.2⟩

private theorem fwdU_inr_zero {ιW : Type} {W : OracleSpec ιW}
    {pOut : (unifSpec + W).Domain → Prop} [DecidablePred pOut]
    (hp0 : ∀ u, ¬ pOut (.inl u)) (u : unifSpec.Domain) :
    (query (spec := unifSpec + W) (.inl u) :
      OracleComp (unifSpec + W) (unifSpec.Range u)).IsQueryBoundP pOut 0 := by
  change (liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) _).IsQueryBoundP pOut 0
  rw [isQueryBoundP_query_iff]; exact fun h => absurd h (hp0 u)

private theorem gRed_inr {S : Sig} {O : Ops S} {ιW κ : Type}
    {W : OracleSpec ιW} {I : Iface S (unifSpec + W)} {G : OracleSpec κ}
    {Cd : GameCodec S G} {rIn aOut out : Ty S}
    {R : CostedReduction O I G Cd rIn .unit aOut out} {q qOut B : ℕ}
    {pIn : (unifSpec + G).Domain → Prop} [DecidablePred pIn]
    {pOut : (unifSpec + W).Domain → Prop} [DecidablePred pOut]
    (hR : GRedBounded R (fun _ => 1) (fun _ => 0) q qOut B)
    {X : OracleComp (unifSpec + G) aOut.denote} (hX : X.IsQueryBoundP pIn q) (x : rIn.denote)
    (hpIn : ∀ t : (unifSpec + G).Domain, isGameQuery t ↔ pIn t := by
      intro t; cases t <;> simp [isGameQuery])
    (hp0 : ∀ u, ¬ pOut (.inl u) := by intro _ h; cases h)
    (hU : ∀ u, I.fwdU u = query (spec := unifSpec + W) (.inl u) := by intro _; rfl) :
    (R.eval (fun _ => X) x).IsQueryBoundP pOut qOut :=
  gRedBounded_eval_inr hR hX hpIn (fun u => by rw [hU u]; exact fwdU_inr_zero hp0 u) x

private theorem gTwo_inr {S : Sig} {O : Ops S} {ιW κ : Type}
    {W : OracleSpec ιW} {I : Iface S (unifSpec + W)} {G : OracleSpec κ}
    {Cd : GameCodec S G} {rIn aOut out : Ty S}
    {R : TwoStageCostedReduction O I G Cd rIn .unit aOut .unit .unit out} {q qOut B : ℕ}
    {pIn : (unifSpec + G).Domain → Prop} [DecidablePred pIn]
    {pOut : (unifSpec + W).Domain → Prop} [DecidablePred pOut]
    (hR : GTwoStageBounded R (fun _ => 1) (fun _ => 0) q qOut B)
    {X : OracleComp (unifSpec + G) aOut.denote} (hX : X.IsQueryBoundP pIn q)
    (fuel : ℕ) (dflt : aOut.denote) (x : rIn.denote)
    (hpIn : ∀ t : (unifSpec + G).Domain, isGameQuery t ↔ pIn t := by
      intro t; cases t <;> simp [isGameQuery])
    (hp0 : ∀ u, ¬ pOut (.inl u) := by intro _ h; cases h)
    (hU : ∀ u, I.fwdU u = query (spec := unifSpec + W) (.inl u) := by intro _; rfl) :
    (evalTwoStage1 R fuel dflt (fun _ => X) x).IsQueryBoundP pOut qOut :=
  gTwoStageBounded_evalTwoStage1_inr hR hX hpIn (fun u => by rw [hU u]; exact fwdU_inr_zero hp0 u)
    fuel dflt x

/-- **Unconditional `SessionRAMLink.pres` for `qbClasses`** on `v1SessionRedsHaltedClamped`. -/
theorem qbClasses_sessPres {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (ℓ n : ℕ) (C : Crypto) (K : CryptoVerification.LibsignalSpqrV1.MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → CryptoVerification.E2E.Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (qep q : ℕ) :
    SessPres (qbClasses Pt ℓ n q) qep q
      (dslMaps q (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q)) := by
  have hB := v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q
  have hFs := hB.2.2.1; have hF8 := hB.2.1
  exact
    { fs :=
        { pubRed := fun X hX => gRed_inr hFs.1 (hX : X.IsQueryBoundP _ _) ()
          multiRed := fun la X hX => gTwo_inr (hFs.2.2.1 la) (hX : X.IsQueryBoundP _ _) _ false ()
          multiRedAuth := fun la X hX =>
            gTwo_inr (hFs.2.2.2.2.2.2.2.2 la) (hX : X.IsQueryBoundP _ _) _ false ()
          slotSaltRed := fun _ hj _ hX => gRed_inr (hFs.2.2.2.1 _ hj) hX ()
          slotWireRed := fun _ hj _ hX => gRed_inr (hFs.2.2.2.2.2.1 _ hj) hX () }
      fig8 :=
        { challSim := fun X hX => gRed_inr hF8.1 (hX : X.IsQueryBoundP _ _) ()
          privRedB := fun i hi X hX => gRed_inr (hF8.2.1 i hi) (hX : X.IsQueryBoundP _ _) ()
          redFSAuth := fun tL htL t ht j hj st la X hX =>
            hF8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 tL htL t ht j hj st la X hX
          redFSPriv := fun i hi X hX =>
            hF8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i hi X hX
          redFSPrivCoin := fun i hi X hX =>
            hF8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 i hi X hX }
      spkLeakRed := fun X hX s => gRed_inr hB.1.1 (hX.1 : X.IsQueryBoundP _ _) s
      simFig8 := fun X hX => gRed_inr hB.2.2.2.1 (hX.1 : X.IsQueryBoundP _ _) ()
      simDeliverForge := fun X hX => gRed_inr hB.2.2.2.2.1 (hX.1 : X.IsQueryBoundP _ _) ()
      challSimDF := fun _ hX => gRed_inr hB.2.2.2.2.2.2.2.1 hX ()
      B_fs2 := fun t ht j hj st la X hX => (hB.2.2.2.2.2.2.2.2.2.2.2.1 t ht X hX).2 j hj st la
      B_fs3 := fun t ht j hj st la X hX => (hB.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht X hX).2 j hj st la
      B_fs_u := fun tL htL par t ht j hj st la X hX =>
        (hB.2.2.2.2.2.2.2.2.2.2.2.2.2 tL htL par t ht X hX).2 j hj st la }

end Computational.Proofs.WordRAM.Session.ClassesInst
