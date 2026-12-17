/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgeBucketPRNGDefs -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperFS -- proof-setup: allow-public-import
import Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGCommon
import VCVio.OracleComp.EvalDist.Measure

public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open OracleComp OracleSpec ENNReal MeasureTheory
open CryptoGames CryptoGames.CKA CryptoGames.PRFPRNG CryptoGames.FSAEAD CryptoGames.SM
open CryptoGames.SM.Engine CryptoGames.SM.Construction
open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGCommon
open _root_.CryptoGames.SM.Construction.AuthL11 (LeComp pImpl lImpl run_liftH eraseSt)

namespace CryptoGames.SM.Construction.DeliverForge

local macro "run_simp" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [StateT.run_bind, StateT.run_pure, StateT.run_get, StateT.run_modify,
    StateT.run_set, simulateQ_bind, simulateQ_pure, pure_bind, bind_assoc,
    Bool.false_eq_true, ↓reduceIte] $(loc)?)
local macro "run_simp" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [StateT.run_bind, StateT.run_pure, StateT.run_get, StateT.run_modify,
    StateT.run_set, simulateQ_bind, simulateQ_pure, pure_bind, bind_assoc,
    Bool.false_eq_true, ↓reduceIte, $xs,*] $(loc)?)
local macro "supp_simp" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [StateT.run_bind, StateT.run_pure, StateT.run_get, StateT.run_modify,
    StateT.run_set, simulateQ_bind, simulateQ_pure, pure_bind, bind_assoc,
    Bool.false_eq_true, ↓reduceIte, support_pure, Set.mem_singleton_iff,
    MonadAttach.mem_support_bind, mem_support_bind_iff] $(loc)?)
local macro "supp_simp" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [StateT.run_bind, StateT.run_pure, StateT.run_get, StateT.run_modify,
    StateT.run_set, simulateQ_bind, simulateQ_pure, pure_bind, bind_assoc,
    Bool.false_eq_true, ↓reduceIte, support_pure, Set.mem_singleton_iff,
    MonadAttach.mem_support_bind, mem_support_bind_iff, $xs,*] $(loc)?)

-- Unified postLeak + corrRoot Hop-2 top / lc-slice coupling hooks (parameterized by epoch `t`),
-- together with the `ForgedHdr` top-step coupling (`t = qep + 1`).

section TopHooks

variable {KC Γ CCoins T I : Type} {KR Sig K : Type} {SS RS M E : Type}

abbrev EsP (Γ T Sig SS RS M E I K : Type) :=
  EState (VP Γ T (Option Sig) SS RS) M (Header T × E) (PRNGBucketState T Sig K I)

abbrev EsL (Γ T Sig SS RS M E I K : Type) :=
  EState (VP Γ T Sig SS RS) M (Header T × E) (LocalBucketState T Sig K I)

local notation "EsP'" => EsP Γ T Sig SS RS M E I K
local notation "EsL'" => EsL Γ T Sig SS RS M E I K
local notation "PBSt" => PRNGBucketState T Sig K I
local notation "LBSt" => LocalBucketState T Sig K I
local notation "PRNGGs" => PRFPRNG.GameState Sig I K
local notation "VPP'" => VP Γ T (Option Sig) SS RS
local notation "VPL'" => VP Γ T Sig SS RS
local notation "CtxP'" => Ctx Γ T (Option Sig) SS RS M E
local notation "CtxL'" => Ctx Γ T Sig SS RS M E
local notation "HooksP'" => Hooks (PRFPRNG.spec Sig I K) (PBSt) Γ T Sig SS RS M E CCoins Γ (Option Sig) SS RS
local notation "HooksL'" => Hooks AuthL11.nilSpec (LBSt) Γ T Sig SS RS M E CCoins Γ Sig SS RS
local notation "SMSpDF" => AuthL11.SMSpecDF Γ T Sig SS RS M CCoins E

@[simp]
theorem simulateQ_pImpl_liftPBucket [DecidableEq I] [SampleableType I] [SampleableType K]
    (prng : PRFPRNG KR Sig I K) {α : Type}
    (q : PRFPRNG.AdversaryComp Sig I K α) (s : PBSt) :
    simulateQ (pImpl prng) ((liftPBucket q).run s) =
      (simulateQ (pImpl prng) q >>= fun a => pure (a, s)) := by
  simp [liftPBucket, StateT.run_lift, simulateQ_bind, map_eq_bind_pure_comp]

@[expose] def RelCacheBucket
    (cp : Option (T × Option Sig × K)) (cl : Option (T × Sig × K)) : Prop :=
  (cp = none ∧ cl = none) ∨
  ∃ Tc σp σl k, cp = some (Tc, σp, k) ∧ cl = some (Tc, σl, k) ∧ (∀ s, σp = some s → s = σl)

structure RelVPBucket (ep : ℕ) (P : Party)
    (vpP : VPP') (vpL : VPL') : Prop where
  id_P : vpP.id = P
  tcur_P : vpP.tcur = ep
  id_L : vpL.id = P
  tcur_L : vpL.tcur = ep
  γ_eq : vpP.γ = vpL.γ
  Tcur_eq : vpP.curCkaMsg = vpL.curCkaMsg
  vS_eq : vpP.vS = vpL.vS
  vR_eq : ∀ t', vpP.vR t' = vpL.vR t'
  root_eq : ∀ s, vpP.root = some s → s = vpL.root

theorem eraseSt_postLeak {St1 St2 Msg C : Type} {tL : Option ℕ}
    {g1 : SM.GameState St1 Msg C} {g2 : SM.GameState St2 Msg C}
    (hg : eraseSt g1 = eraseSt g2) :
    postLeak tL g1 = postLeak tL g2 :=
  postLeak_eraseSt hg tL

theorem postLeak_epMgmt {St Msg C : Type} {tL : Option ℕ} {Δ qep : ℕ} {P : Party} {bad : Bool}
    {g s₁ : SM.GameState St Msg C} (hpl : postLeak tL g = true)
    (hep : g.epMgmt Δ qep P bad = some s₁) : postLeak tL s₁ = true :=
  postLeak_epMgmt_of_true hpl hep

theorem postLeak_afterCorr_of_ge_healEpoch {St Msg C : Type} {tL : Option ℕ}
    {g : SM.GameState St Msg C} {P : Party} (hge : healEpoch tL ≤ g.epoch P) :
    postLeak tL (g.afterCorr P) = true := by
  have hle_max : g.epoch P ≤ max (g.epoch .A) (g.epoch .B) := by cases P <;> simp
  have hlt_max : ltOpt tL (max (g.epoch .A) (g.epoch .B)) = true := by
    cases tL with
    | none => rfl
    | some l => simp only [healEpoch, ltOpt, decide_eq_true_eq] at hge ⊢; omega
  cases htl : g.tL with
  | none => simp [GameState.afterCorr, GameState.leak, postLeak, htl, SM.maxOpt, hlt_max]
  | some cur =>
    simp only [GameState.afterCorr, GameState.leak, postLeak, htl, SM.maxOpt]
    exact ltOpt_mono_right (Nat.le_max_right cur _) hlt_max

theorem postLeak_afterCorr_mono {St Msg C : Type} {tL : Option ℕ}
    {g : SM.GameState St Msg C} {P : Party} (hpl : postLeak tL g = true) :
    postLeak tL (g.afterCorr P) = true :=
  postLeak_afterCorr_of_true P hpl

private theorem party_eq_other_of_ne {P Q : Party} (hQ : Q ≠ P) : Q = P.other := by
  cases Q <;> cases P <;> first | rfl | contradiction

private theorem leComp_lookupBucketF_ne [DecidableEq I] [SampleableType KR]
    [SampleableType I] [SampleableType K]
    (prng : PRFPRNG KR Sig I K) (t t0 : ℕ) (ik : I)
    (hP : PBSt) (sp : PRNGGs)
    (hL : LBSt)
    (hft : ∀ t', t' ≠ t → hP.fTable t' = hL.fTable t') (hne : t0 ≠ t) :
    LeComp (fun rP rL =>
        rP.1.1 = rL.1 ∧ rP.2 = sp ∧
        rP.1.2.cache = hP.cache ∧ rP.1.2.corrRoot = hP.corrRoot ∧ rP.1.2.lc = hP.lc ∧
        rL.2.cache = hL.cache ∧ rL.2.lc = hL.lc ∧
        (∀ t', t' ≠ t → rP.1.2.fTable t' = rL.2.fTable t') ∧ rL.2.fTable t = hL.fTable t)
      ((simulateQ (pImpl prng)
        ((lookupPRNGBucketF (T := T) (Sig := Sig) t0 ik).run hP)).run sp)
      (simulateQ lImpl
        ((lookupLocalBucketF (T := T) (Sig := Sig) t0 ik).run hL)) := by
  unfold lookupPRNGBucketF lookupLocalBucketF
  run_simp; rw [hft t0 hne]
  cases hlk : (hL.fTable t0).lookup ik with
  | some k =>
    run_simp
    exact LeComp.pure ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hft, rfl⟩
  | none =>
    run_simp [AuthL11.simulateQ_pImpl_run_lift_sampleT, AuthL11.simulateQ_lImpl_run_lift_sampleT]
    refine LeComp.sample_bind ($ᵗ K) fun k _ => ?_
    refine LeComp.pure ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun t' ht' => ?_, by simp [hne.symm]⟩
    by_cases heq : t' = t0
    · subst heq; simp
    · simp [heq, hft t' ht']

private theorem leComp_challPrf_lookupLocalBucketF [DecidableEq I] [SampleableType KR]
    [SampleableType I] [SampleableType K]
    (prng : PRFPRNG KR Sig I K) (t : ℕ) (ik : I)
    (sp : PRNGGs) (hL : LBSt)
    (hb : sp.b = true) (htab : sp.table = hL.fTable t) :
    LeComp
      (fun (r1 : Option (Sig × K) × PRNGGs)
           (r2 : K × LBSt) =>
        r1.1 = none ∨
        (r1.1 = some ((prng.up sp.σ ik).1, r2.1) ∧
          r2.2.cache = hL.cache ∧ r2.2.lc = hL.lc ∧ r1.2.σ = sp.σ ∧ r1.2.b = true ∧
          (∀ t', t' ≠ t → r2.2.fTable t' = hL.fTable t') ∧ r1.2.table = r2.2.fTable t))
      ((PRFPRNG.challPrfImpl prng ik).run sp)
      (simulateQ lImpl ((lookupLocalBucketF (T := T) (Sig := Sig) t ik).run hL)) := by
  rw [AuthL11.run_challPrfImpl]
  by_cases hbad : (sp.corr || sp.prng) = true
  · simp only [hbad, ↓reduceIte]; exact LeComp.pure_left _ _ fun _ _ => Or.inl rfl
  · unfold lookupLocalBucketF
    run_simp [hbad, hb, htab]
    cases hlk : (hL.fTable t).lookup ik with
    | some k =>
      run_simp
      exact LeComp.pure (Or.inr ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, rfl⟩)
    | none =>
      run_simp [AuthL11.simulateQ_lImpl_run_lift_sampleT]
      refine LeComp.sample_bind ($ᵗ K) fun k _ => ?_
      exact LeComp.pure (Or.inr ⟨rfl, rfl, rfl, rfl, rfl, fun t' ht' => by simp [ht'], by simp⟩)

abbrev RootBucketPost (t t0 : ℕ) (tL : Option ℕ) (pl : Bool) (σ0 : Sig)
    (hP : PBSt) (hL : LBSt)
    (rP : (Option (Option Sig × K) × PBSt) × PRNGGs)
    (rL : (Sig × K) × LBSt) : Prop :=
  rP.1.1 = none ∨
  ∃ σP σL k, rP.1.1 = some (σP, k) ∧ rL.1 = (σL, k) ∧ (∀ s, σP = some s → s = σL) ∧
    (t ≤ t0 → σP = some σL) ∧
    (pl = false → rP.1.2.corrRoot = none ∧
      (t0 < t → σP = (if t0 < healEpoch tL then some σL else none) ∧ rP.2.σ = σL)) ∧
    (pl = true → σP = some σL ∧ (rP.1.2.corrRoot = hP.corrRoot ∨
      (hP.corrRoot = none ∧ rP.1.2.corrRoot = some (t0 - 1, σ0)))) ∧
    rP.2.b = true ∧ rP.1.2.cache = hP.cache ∧ rP.1.2.lc = hP.lc ∧
    rL.2.cache = hL.cache ∧ rL.2.lc = hL.lc ∧
    (∀ t', t' ≠ t → rP.1.2.fTable t' = rL.2.fTable t') ∧ rP.2.table = rL.2.fTable t

theorem leComp_rootBucketGen
    [DecidableEq I] [SampleableType KR] [SampleableType I] [SampleableType K]
    (prng : PRFPRNG KR Sig I K) (Δbucket qep : ℕ) (tL : Option ℕ) (par : Bool) (t t0 : ℕ) (pl : Bool)
    (ik0 : I) (σv0 : Option Sig) (σ0 : Sig) (hP : PBSt)
    (sp : PRNGGs) (hL : LBSt)
    (hΔ : 2 ≤ Δbucket) (htH : healEpoch tL ≤ t) (ht0 : t0 < qep + 1) (hb : sp.b = true)
    (hft : ∀ t', t' ≠ t → hP.fTable t' = hL.fTable t') (htab : sp.table = hL.fTable t)
    (hpl_cr : hP.corrRoot.isSome = true → pl = true)
    (hσ_res : ∀ s, resolveCorrRoot hP (t0 - 1) σv0 = some s → s = σ0)
    (hge_t_some : t < t0 → σv0 = some σ0)
    (hgt_t_mode : t < t0 → pl = true ∨
      (t0 = t + 1 ∧ (partyPar (Party.senderOf (t + 1)) == par) = false))
    (hσ_sp : t0 ≤ t → (pl = false ∨ resolveCorrRoot hP (t0 - 1) σv0 = none) →
      hP.corrRoot = none ∧ sp.σ = σ0) :
    LeComp (RootBucketPost t t0 tL pl σ0 hP hL)
      ((simulateQ (pImpl prng)
        ((rootPRNGBucketHybrid (T := T) prng Δbucket tL par t t0 pl ik0 σv0).run hP)).run sp)
      (simulateQ lImpl
        ((rootLocalBucket (T := T) prng Δbucket qep tL par t0 pl ik0 σ0).run hL)) := by
  unfold rootPRNGBucketHybrid rootLocalBucket
  rcases sp with ⟨σ_sp, b_sp, corr_sp, prng_sp, prf_sp, table_sp⟩
  dsimp only at hb htab hσ_sp; subst hb
  have hnot_qep_lt : ¬ (qep + 1 < t0) := by omega
  have hpure_pl : pl = true → ∀ {sp' : PRNGGs}, sp'.b = true → sp'.table = table_sp →
      ∀ hP' : PBSt, hP'.cache = hP.cache → hP'.lc = hP.lc → hP'.fTable = hP.fTable →
      (hP'.corrRoot = hP.corrRoot ∨ (hP.corrRoot = none ∧ hP'.corrRoot = some (t0 - 1, σ0))) →
      LeComp (RootBucketPost t t0 tL pl σ0 hP hL)
        (pure ((some (some (prng.up σ0 ik0).1, (prng.up σ0 ik0).2), hP'), sp'))
        (pure (((prng.up σ0 ik0).1, (prng.up σ0 ik0).2), hL)) := fun hpl_t _ hb' htab' _ hc' hlc' hft' hcr' =>
    LeComp.pure (Or.inr ⟨_, _, _, rfl, rfl, (fun _ h => (Option.some.inj h).symm), (fun _ => rfl),
      (fun h => by rw [hpl_t] at h; cases h), (fun _ => ⟨rfl, hcr'⟩),
      hb', hc', hlc', rfl, rfl, (fun t' ht' => hft' ▸ hft t' ht'), htab'.trans htab⟩)
  have hpure_pf : pl = false → ∀ (σP : Option Sig) (σL : Sig) (k : K)
      (hP' : PBSt) (sp' : PRNGGs) (hL' : LBSt),
      (∀ s, σP = some s → s = σL) → (t ≤ t0 → σP = some σL) →
      hP'.corrRoot = none → (t0 < t → σP = (if t0 < healEpoch tL then some σL else none) ∧ sp'.σ = σL) →
      sp'.b = true → hP'.cache = hP.cache → hP'.lc = hP.lc → hL'.cache = hL.cache → hL'.lc = hL.lc →
      (∀ t', t' ≠ t → hP'.fTable t' = hL'.fTable t') → sp'.table = hL'.fTable t →
      LeComp (RootBucketPost t t0 tL pl σ0 hP hL)
        (pure ((some (σP, k), hP'), sp')) (pure ((σL, k), hL')) :=
    fun hpl_f σP σL k _ _ _ hr hge hcr hlt hb' hcP hlcP hcL hlcL hft' htab' =>
      LeComp.pure (Or.inr ⟨σP, σL, k, rfl, rfl, hr, hge, (fun _ => ⟨hcr, hlt⟩),
        (fun h => by rw [hpl_f] at h; cases h), hb', hcP, hlcP, hcL, hlcL, hft', htab'⟩)
  have hpure_none : ∀ {pL} {hP' : PBSt} {sp' : PRNGGs},
      LeComp (RootBucketPost t t0 tL pl σ0 hP hL) (pure ((none, hP'), sp')) pL :=
    fun {_ _ _} => LeComp.pure_left _ _ fun _ _ => Or.inl rfl
  by_cases ht_lt : t < t0
  · have hσv0 : σv0 = some σ0 := hge_t_some ht_lt; subst hσv0
    have hres_eq : resolveCorrRoot hP (t0 - 1) (some σ0) = some σ0 := rfl
    run_simp [ht_lt, hnot_qep_lt, decide_false, Bool.or_false, hres_eq]
    rcases hgt_t_mode ht_lt with rfl | ⟨ht0_eq, hpar_f⟩
    · run_simp; exact hpure_pl rfl rfl rfl hP rfl rfl rfl (Or.inl rfl)
    · subst ht0_eq
      cases pl
      · have hcr_none : hP.corrRoot = none :=
          Option.not_isSome_iff_eq_none.mp fun hcr => by cases hpl_cr hcr
        have his_tH : (tL.isSome && decide (t + 1 = healEpoch tL)) = false := by
          simp [show t + 1 ≠ healEpoch tL by omega]
        have hin_f : inStage2BucketGen Δbucket tL par (t + 1) = false := by simp [inStage2BucketGen, hpar_f]
        run_simp [his_tH, hin_f]
        exact hpure_pf rfl _ _ _ hP _ hL (fun _ h => (Option.some.inj h).symm) (fun _ => rfl)
          hcr_none (fun h => by omega) rfl rfl rfl rfl rfl hft htab
      · run_simp; exact hpure_pl rfl rfl rfl hP rfl rfl rfl (Or.inl rfl)
  · have ht0_le : t0 ≤ t := Nat.le_of_not_lt ht_lt
    run_simp [ht_lt, hnot_qep_lt, decide_false, Bool.or_false]
    cases pl
    · obtain ⟨hcr_none, hσ0⟩ := hσ_sp ht0_le (Or.inl rfl); subst hσ0
      simp only [hcr_none, Option.isSome_none, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      by_cases ht0_eq : t0 = t
      · subst ht0_eq; simp only [↓reduceIte]
        by_cases his_tH : (tL.isSome && decide (t0 = healEpoch tL)) = true
        · run_simp [his_tH, simulateQ_pImpl_liftPBucket, AuthL11.simulateQ_pImpl_challPrngQuery, AuthL11.run_challPrngImpl_none, AuthL11.simulateQ_lImpl_run_lift_sampleT]
          refine LeComp.sample_bind ($ᵗ I) fun ir _ => ?_
          cases prf_sp
          · run_simp
            refine LeComp.sample_bind ($ᵗ K) fun kOut _ => ?_
            run_simp [simulateQ_pImpl_liftPBucket, AuthL11.simulateQ_pImpl_corrQuery, AuthL11.run_corrImpl]
            exact hpure_pf rfl _ _ kOut hP _ hL (fun _ h => (Option.some.inj h).symm) (fun _ => rfl)
              hcr_none (fun h => by omega) rfl rfl rfl rfl rfl hft htab
          · run_simp; exact hpure_none
        · simp only [his_tH, Bool.false_eq_true, ↓reduceIte]
          by_cases hin : inStage2BucketGen Δbucket tL par t0 = true
          · run_simp [hin, simulateQ_pImpl_liftPBucket, AuthL11.simulateQ_pImpl_challPrfQuery]
            refine (leComp_challPrf_lookupLocalBucketF prng t0 ik0
              { σ := σ_sp, b := true, corr := corr_sp, prng := prng_sp, prf := prf_sp, table := table_sp }
              hL rfl htab).bind ?_
            rintro ⟨res_prf, sp1⟩ ⟨kL, hL1⟩ (hnone | ⟨hres_eq, hcL1, hlcL1, _, hb1, hft1, htab1⟩)
            · dsimp only at hnone; subst hnone; run_simp; exact hpure_none
            · dsimp only at hres_eq; subst hres_eq; run_simp
              exact hpure_pf rfl _ _ kL hP sp1 hL1 (fun _ h => (Option.some.inj h).symm) (fun _ => rfl)
                hcr_none (fun h => by omega) hb1 rfl rfl hcL1 hlcL1
                (fun t' ht' => (hft t' ht').trans (hft1 t' ht').symm) htab1
          · run_simp [hin, simulateQ_pImpl_liftPBucket, AuthL11.simulateQ_pImpl_processQuery, AuthL11.run_processImpl_some]
            cases prf_sp
            · run_simp [simulateQ_pImpl_liftPBucket, AuthL11.simulateQ_pImpl_corrQuery, AuthL11.run_corrImpl]
              exact hpure_pf rfl _ _ _ hP _ hL (fun _ h => (Option.some.inj h).symm) (fun _ => rfl)
                hcr_none (fun h => by omega) rfl rfl rfl rfl rfl hft htab
            · run_simp; exact hpure_none
      · have ht0_lt : t0 < t := Nat.lt_of_le_of_ne ht0_le ht0_eq
        simp only [ht0_eq, ↓reduceIte]
        by_cases hge_tH : (!(t0 < healEpoch tL)) = true
        · have hnot_lt_tH : ¬ (t0 < healEpoch tL) := by simpa using hge_tH
          simp only [hge_tH, ↓reduceIte]
          by_cases his_tH : (tL.isSome && decide (t0 = healEpoch tL)) = true
          · run_simp [his_tH, simulateQ_pImpl_liftPBucket, AuthL11.simulateQ_pImpl_processQuery, AuthL11.run_processImpl_none]
            cases prf_sp
            · run_simp [AuthL11.simulateQ_lImpl_run_lift_sampleT]
              refine LeComp.sample_bind ($ᵗ I) fun ir _ => ?_
              run_simp [AuthL11.simulateQ_pImpl_run_lift_sampleT]
              refine LeComp.sample_bind ($ᵗ K) fun kRand _ => ?_
              exact hpure_pf rfl none _ kRand hP _ hL (fun _ h => by cases h) (fun h => by omega)
                hcr_none (fun _ => ⟨by simp [hnot_lt_tH], rfl⟩) rfl rfl rfl rfl rfl hft htab
            · run_simp; exact hpure_none
          · simp only [his_tH, Bool.false_eq_true, ↓reduceIte]
            by_cases hin : inStage2BucketGen Δbucket tL par t0 = true
            · run_simp [hin, simulateQ_pImpl_liftPBucket, AuthL11.simulateQ_pImpl_processQuery, AuthL11.run_processImpl_some]
              cases prf_sp
              · run_simp
                refine (leComp_lookupBucketF_ne prng t t0 ik0 hP
                  { σ := (prng.up σ_sp ik0).1, b := true, corr := corr_sp, prng := prng_sp,
                    prf := false, table := table_sp } hL hft ht0_eq).bind ?_
                rintro ⟨⟨kP, hP1⟩, sp1⟩ ⟨kL, hL1⟩ ⟨hk, hsp1, hcP1, hcr1, hlcP1, hcL1, hlcL1, hft1, htab1⟩
                subst hk hsp1; run_simp
                exact hpure_pf rfl none _ kP hP1 _ hL1 (fun _ h => by cases h) (fun h => by omega)
                  (hcr1.trans hcr_none) (fun _ => ⟨by simp [hnot_lt_tH], rfl⟩)
                  rfl hcP1 hlcP1 hcL1 hlcL1 hft1 (by rw [htab1, ← htab])
              · run_simp; exact hpure_none
            · run_simp [hin, simulateQ_pImpl_liftPBucket, AuthL11.simulateQ_pImpl_processQuery, AuthL11.run_processImpl_some]
              cases prf_sp
              · run_simp
                exact hpure_pf rfl none _ _ hP _ hL (fun _ h => by cases h) (fun h => by omega)
                  hcr_none (fun _ => ⟨by simp [hnot_lt_tH], rfl⟩) rfl rfl rfl rfl rfl hft htab
              · run_simp; exact hpure_none
        · have hlt_tH : t0 < healEpoch tL := by simp at hge_tH; exact hge_tH
          have his_tH : (tL.isSome && decide (t0 = healEpoch tL)) = false := by simp [Nat.ne_of_lt hlt_tH]
          have hin_false : inStage2BucketGen Δbucket tL par t0 = false := by
            cases tL with
            | none => simp [healEpoch] at hlt_tH
            | some l => simp [healEpoch] at hlt_tH; simp [inStage2BucketGen, lastLeakGuessAdmissible]; omega
          run_simp [hge_tH, his_tH, hin_false, simulateQ_pImpl_liftPBucket, AuthL11.simulateQ_pImpl_processQuery, AuthL11.run_processImpl_some]
          cases prf_sp
          · run_simp [simulateQ_pImpl_liftPBucket, AuthL11.simulateQ_pImpl_corrQuery, AuthL11.run_corrImpl]
            exact hpure_pf rfl _ _ _ hP _ hL (fun _ h => (Option.some.inj h).symm) (fun h => by omega)
              hcr_none (fun _ => ⟨by simp [hlt_tH], rfl⟩) rfl rfl rfl rfl rfl hft htab
          · run_simp; exact hpure_none
    · simp only [Bool.true_or, ↓reduceIte]
      cases hres : resolveCorrRoot hP (t0 - 1) σv0 with
      | some σ =>
        have hσ_eq : σ = σ0 := hσ_res σ hres; subst hσ_eq
        run_simp; exact hpure_pl rfl rfl rfl hP rfl rfl rfl (Or.inl rfl)
      | none =>
        obtain ⟨hcr_none, hσ0⟩ := hσ_sp ht0_le (Or.inr hres); subst hσ0
        run_simp [simulateQ_pImpl_liftPBucket, AuthL11.simulateQ_pImpl_corrQuery, AuthL11.run_corrImpl]
        cases prf_sp
        · run_simp
          exact hpure_pl rfl rfl rfl { hP with corrRoot := some (t0 - 1, σ_sp) } rfl rfl rfl (Or.inr ⟨hcr_none, rfl⟩)
        · run_simp; exact hpure_none

private def StartSendPostBucketGen
    (fs : FSAEADScheme K SS RS (Header T) M E) (t : ℕ) (tL : Option ℕ) (pl : Bool) (e : ℕ)
    (σ0 : Sig) (hP : PBSt) (hL : LBSt)
    (rP : (Option (Γ × T × Option Sig × SS) × PBSt) × PRNGGs)
    (rL : Option (Γ × T × Sig × SS) × LBSt) : Prop :=
  rP.1.1 = none ∨
  ∃ γ' T' σP σL k,
    rP.1.1 = some (γ', T', σP, fs.initSender k) ∧ rL.1 = some (γ', T', σL, fs.initSender k) ∧
    (∀ s, σP = some s → s = σL) ∧ (t ≤ e + 1 → σP = some σL) ∧
    (pl = false → rP.1.2.corrRoot = none ∧
      (e + 1 < t → σP = (if e + 1 < healEpoch tL then some σL else none) ∧ rP.2.σ = σL)) ∧
    (pl = true → σP = some σL ∧ (rP.1.2.corrRoot = hP.corrRoot ∨
      (hP.corrRoot = none ∧ rP.1.2.corrRoot = some (e, σ0)))) ∧
    rP.2.b = true ∧ (∀ t', RelCacheBucket (rP.1.2.cache t') (rL.2.cache t')) ∧
    rP.1.2.cache (e + 1) = some (T', σP, k) ∧ (∀ t', t' ≠ e + 1 → rP.1.2.cache t' = hP.cache t') ∧
    rL.2.cache (e + 1) = some (T', σL, k) ∧ (∀ t', t' ≠ e + 1 → rL.2.cache t' = hL.cache t') ∧
    rP.1.2.lc = (if pl && hP.lc.isNone && decide (healEpoch tL < e + 1) then some e else hP.lc) ∧
    rL.2.lc = (if pl && hL.lc.isNone && decide (healEpoch tL < e + 1) then some e else hL.lc) ∧
    (∀ t', t' ≠ t → rP.1.2.fTable t' = rL.2.fTable t') ∧ rP.2.table = rL.2.fTable t

private theorem leComp_startSendBucketGen [DecidableEq T] [DecidableEq I]
    [SampleableType KR] [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ)
    {e : ℕ} {P : Party}
    {gP : CtxP'} {gL : CtxL'}
    {vpP : VPP'} {vpL : VPL'} {r_coins : Option CCoins}
    {hP : PBSt} {sp : PRNGGs} {hL : LBSt}
    (htH : healEpoch tL ≤ t) (hg_pl : postLeak tL gP = postLeak tL gL) (hvp : RelVPBucket e P vpP vpL)
    (hcache : ∀ t', RelCacheBucket (hP.cache t') (hL.cache t'))
    (hft : ∀ t', t' ≠ t → hP.fTable t' = hL.fTable t') (htab : sp.table = hL.fTable t)
    (hb : sp.b = true) (he_lt : e + 1 < qep + 1)
    (hpl_cr : hP.corrRoot.isSome = true → postLeak tL gL = true)
    (hσ_res : ∀ s, resolveCorrRoot hP e vpP.root = some s → s = vpL.root)
    (hge_t_some : t < e + 1 → vpP.root = some vpL.root)
    (hgt_t_mode : t < e + 1 → postLeak tL gL = true ∨
      (e + 1 = t + 1 ∧ (partyPar (Party.senderOf (t + 1)) == par) = false))
    (hσ_sp : e + 1 ≤ t → (postLeak tL gL = false ∨ resolveCorrRoot hP e vpP.root = none) →
      hP.corrRoot = none ∧ sp.σ = vpL.root) :
    LeComp (StartSendPostBucketGen fs t tL (postLeak tL gL) e vpL.root hP hL)
      ((simulateQ (pImpl prng)
        (((hooksPRNGBucketHybrid cka prng fs Δcka qep tL par t).startSend
          gP P (e + 1) vpP.γ vpP.root r_coins).run hP)).run sp)
      (simulateQ lImpl
        (((hooksLocalBucket cka prng fs Δcka qep tL par).startSend
          gL P (e + 1) vpL.γ vpL.root r_coins).run hL)) := by
  let hP0 : PBSt :=
    if postLeak tL gL && hP.lc.isNone && decide (healEpoch tL < e + 1) then { hP with lc := some e } else hP
  let hL0 : LBSt :=
    if postLeak tL gL && hL.lc.isNone && decide (healEpoch tL < e + 1) then { hL with lc := some e } else hL
  have hcP0 : hP0.cache = hP.cache := by dsimp only [hP0]; split_ifs <;> rfl
  have hcr0 : hP0.corrRoot = hP.corrRoot := by dsimp only [hP0]; split_ifs <;> rfl
  have hft0 : ∀ t', t' ≠ t → hP0.fTable t' = hL0.fTable t' := fun t' ht' => by
    dsimp only [hP0, hL0]; split_ifs <;> exact hft t' ht'
  have htab0 : sp.table = hL0.fTable t := by dsimp only [hL0]; split_ifs <;> exact htab
  have hcL0 : hL0.cache = hL.cache := by dsimp only [hL0]; split_ifs <;> rfl
  have hres0 : resolveCorrRoot hP0 = resolveCorrRoot hP := funext fun _ => funext fun _ => by simp [resolveCorrRoot, hcr0]
  have hlcP0 : hP0.lc = (if postLeak tL gL && hP.lc.isNone && decide (healEpoch tL < e + 1) then some e else hP.lc) := by
    dsimp only [hP0]; split_ifs <;> rfl
  have hlcL0 : hL0.lc = (if postLeak tL gL && hL.lc.isNone && decide (healEpoch tL < e + 1) then some e else hL.lc) := by
    dsimp only [hL0]; split_ifs <;> rfl
  have hbody : ∀ coins : CCoins,
      LeComp (StartSendPostBucketGen fs t tL (postLeak tL gL) e vpL.root hP hL)
        ((simulateQ (pImpl prng)
          ((do
            let c := cka.send vpP.γ coins
            match ← rootPRNGBucketHybrid prng (3 + Δcka) tL par t (e + 1) (postLeak tL gL) c.2.2 vpP.root with
            | none => return none
            | some (σ', kVal) =>
              modify fun s : PBSt =>
                { s with cache := Function.update s.cache (e + 1) (some (c.2.1, σ', kVal)) }
              return some (c.1, c.2.1, σ', fs.initSender kVal)).run hP0)).run sp)
        (simulateQ lImpl
          ((do
            let c := cka.send vpL.γ coins
            let (σ', kVal) ← rootLocalBucket prng (3 + Δcka) qep tL par (e + 1) (postLeak tL gL) c.2.2 vpL.root
            modify fun s : LBSt =>
              { s with cache := Function.update s.cache (e + 1) (some (c.2.1, σ', kVal)) }
            return some (c.1, c.2.1, σ', fs.initSender kVal)).run hL0)) := by
    intro coins; rw [hvp.γ_eq]; run_simp
    refine (leComp_rootBucketGen prng (3 + Δcka) qep tL par t (e + 1) (postLeak tL gL)
      (cka.send vpL.γ coins).2.2 vpP.root vpL.root hP0 sp hL0 (by omega) htH he_lt hb hft0 htab0
      (fun h => hpl_cr (hcr0 ▸ h)) (fun s hs => hσ_res s (hres0 ▸ hs)) hge_t_some hgt_t_mode
      (fun hle h => by obtain ⟨h1, h2⟩ := hσ_sp hle (hres0 ▸ h); exact ⟨hcr0.trans h1, h2⟩)).bind ?_
    rintro ⟨⟨res_root, hP1⟩, sp1⟩ ⟨⟨σL, kL⟩, hL1⟩ hroot
    rcases hroot with hnone | ⟨σP, σL', k, hres_P, hres_L, hσ_rel, hge_some, hpl_f, hpl_t,
      hb1, hcP1, hlcP1, hcL1, hlcL1, hft1, htab1⟩
    · dsimp only at hnone; subst hnone; run_simp
      exact LeComp.pure_left _ _ fun _ _ => Or.inl rfl
    · dsimp only at hres_P hres_L; cases hres_L; subst hres_P
      run_simp
      refine LeComp.pure (Or.inr ⟨(cka.send vpL.γ coins).1, (cka.send vpL.γ coins).2.1,
        σP, σL, kL, rfl, rfl, hσ_rel, hge_some, hpl_f,
        (fun hpl => ⟨(hpl_t hpl).1, by rw [hcr0] at hpl_t; exact (hpl_t hpl).2⟩),
        hb1, fun t' => ?_, by simp, fun t' ht' => by dsimp only; rw [Function.update_of_ne ht', hcP1, hcP0],
        by simp, fun t' ht' => by dsimp only; rw [Function.update_of_ne ht', hcL1, hcL0],
        hlcP1.trans hlcP0, hlcL1.trans hlcL0, hft1, htab1⟩)
      dsimp only; by_cases ht' : t' = e + 1
      · subst ht'; simp only [Function.update_self]; exact Or.inr ⟨_, σP, σL, kL, rfl, rfl, hσ_rel⟩
      · rw [Function.update_of_ne ht', Function.update_of_ne ht', hcP1, hcL1, hcP0, hcL0]; exact hcache t'
  have hrunP : ∀ {α} (k : HM (PRFPRNG.spec Sig I K) (PBSt) α),
      ((do if (postLeak tL gL && hP.lc.isNone && decide (healEpoch tL < e + 1)) = true then
             modify fun s : PBSt => { s with lc := some ((e + 1) - 1) }
           k).run hP) = k.run hP0 := fun k => by
    dsimp only [hP0]; split_ifs <;> run_simp [Nat.add_sub_cancel]
  have hrunL : ∀ {α} (k : HM AuthL11.nilSpec (LBSt) α),
      ((do if (postLeak tL gL && hL.lc.isNone && decide (healEpoch tL < e + 1)) = true then
             modify fun s : LBSt => { s with lc := some ((e + 1) - 1) }
           k).run hL) = k.run hL0 := fun k => by
    dsimp only [hL0]; split_ifs <;> run_simp [Nat.add_sub_cancel]
  cases r_coins with
  | some coins =>
    unfold hooksPRNGBucketHybrid hooksPRNGBucketHybridGen hooksLocalBucket; dsimp only
    run_simp [hg_pl]; rw [hrunP, hrunL]; exact hbody coins
  | none =>
    unfold hooksPRNGBucketHybrid hooksPRNGBucketHybridGen hooksLocalBucket; dsimp only
    run_simp [hg_pl]
    rw [hrunP, hrunL, StateT.run_bind, simulateQ_bind, StateT.run_bind, StateT.run_bind,
      simulateQ_bind, AuthL11.simulateQ_pImpl_run_lift_sampleT,
      AuthL11.simulateQ_lImpl_run_lift_sampleT, bind_assoc, bind_assoc]
    exact LeComp.sample_bind ($ᵗ CCoins) fun coins _ => by simp only [pure_bind]; exact hbody coins

private def VSendRelBucketGen (t : ℕ) (tL : Option ℕ) (pl : Bool) (e : ℕ) (P : Party)
    (vpP : VPP') (vpL : VPL')
    (hP : PBSt) (sp : PRNGGs) (hL : LBSt)
    (rP : (Option (VPP' × (Header T × E)) × PBSt) ×
      PRNGGs)
    (rL : Option (VPL' × (Header T × E)) × LBSt) : Prop :=
  let e' := if P.sendsIn (e + 1) then e + 1 else e
  rP.1.1 = none ∨
  ∃ vpP' vpL' c,
    rP.1.1 = some (vpP', c) ∧ rL.1 = some (vpL', c) ∧ c.1 = (e', vpL'.curCkaMsg) ∧
    RelVPBucket e' P vpP' vpL' ∧ (∀ t', RelCacheBucket (rP.1.2.cache t') (rL.2.cache t')) ∧
    rP.2.b = true ∧ (∀ t', t' ≠ t → rP.1.2.fTable t' = rL.2.fTable t') ∧ rP.2.table = rL.2.fTable t ∧
    (P.sendsIn (e + 1) = true →
      (t ≤ e + 1 → vpP'.root = some vpL'.root) ∧
      (pl = false → rP.1.2.corrRoot = none ∧
        (e + 1 < t → vpP'.root = (if e + 1 < healEpoch tL then some vpL'.root else none) ∧ rP.2.σ = vpL'.root)) ∧
      (pl = true → vpP'.root = some vpL'.root ∧ (rP.1.2.corrRoot = hP.corrRoot ∨
        (hP.corrRoot = none ∧ rP.1.2.corrRoot = some (e, vpL.root)))) ∧
      (∃ T' k, vpL'.curCkaMsg = some T' ∧ rP.1.2.cache (e + 1) = some (T', vpP'.root, k) ∧
        rL.2.cache (e + 1) = some (T', vpL'.root, k)) ∧
      (∀ t', t' ≠ e + 1 → rP.1.2.cache t' = hP.cache t') ∧
      (∀ t', t' ≠ e + 1 → rL.2.cache t' = hL.cache t') ∧
      rP.1.2.lc = (if pl && hP.lc.isNone && decide (healEpoch tL < e + 1) then some e else hP.lc) ∧
      rL.2.lc = (if pl && hL.lc.isNone && decide (healEpoch tL < e + 1) then some e else hL.lc)) ∧
    (P.sendsIn (e + 1) = false →
      rP.1.2 = hP ∧ rP.2 = sp ∧ rL.2 = hL ∧
      vpP'.root = vpP.root ∧ vpL'.root = vpL.root ∧ vpL'.curCkaMsg = vpL.curCkaMsg)

private theorem leComp_vSendBucketGen [DecidableEq T] [DecidableEq I] [Inhabited E]
    [SampleableType KR] [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ)
    {e : ℕ} {P : Party}
    {gP : CtxP'} {gL : CtxL'}
    {vpP : VPP'} {vpL : VPL'} {m : M} {r_coins : Option CCoins}
    {hP : PBSt} {sp : PRNGGs} {hL : LBSt}
    (htH : healEpoch tL ≤ t) (hg_pl : postLeak tL gP = postLeak tL gL) (hvp : RelVPBucket e P vpP vpL)
    (hcache : ∀ t', RelCacheBucket (hP.cache t') (hL.cache t'))
    (hft : ∀ t', t' ≠ t → hP.fTable t' = hL.fTable t') (htab : sp.table = hL.fTable t) (hb : sp.b = true)
    (he_lt : P.sendsIn (e + 1) = true → e + 1 < qep + 1)
    (hpl_cr : P.sendsIn (e + 1) = true → hP.corrRoot.isSome = true → postLeak tL gL = true)
    (hσ_res : P.sendsIn (e + 1) = true → ∀ s, resolveCorrRoot hP e vpP.root = some s → s = vpL.root)
    (hge_t_some : P.sendsIn (e + 1) = true → t < e + 1 → vpP.root = some vpL.root)
    (hgt_t_mode : P.sendsIn (e + 1) = true → t < e + 1 → postLeak tL gL = true ∨
      (e + 1 = t + 1 ∧ (partyPar (Party.senderOf (t + 1)) == par) = false))
    (hσ_sp : P.sendsIn (e + 1) = true → e + 1 ≤ t →
      (postLeak tL gL = false ∨ resolveCorrRoot hP e vpP.root = none) → hP.corrRoot = none ∧ sp.σ = vpL.root) :
    LeComp (VSendRelBucketGen t tL (postLeak tL gL) e P vpP vpL hP sp hL)
      ((simulateQ (pImpl prng)
        ((vSend (hooksPRNGBucketHybrid cka prng fs Δcka qep tL par t) gP P vpP m none r_coins).run hP)).run sp)
      (simulateQ lImpl
        ((vSend (hooksLocalBucket cka prng fs Δcka qep tL par) gL P vpL m none r_coins).run hL)) := by
  unfold vSend; rw [hvp.id_P, hvp.tcur_P, hvp.id_L, hvp.tcur_L]
  by_cases hsends : P.sendsIn (e + 1) = true
  · run_simp [hsends]
    refine (leComp_startSendBucketGen cka prng fs Δcka qep tL par t htH hg_pl hvp hcache hft htab hb
      (he_lt hsends) (hpl_cr hsends) (hσ_res hsends) (hge_t_some hsends)
      (hgt_t_mode hsends) (hσ_sp hsends)).bind ?_
    rintro ⟨⟨res_ssP, hP1⟩, sp1⟩ ⟨res_ssL, hL1⟩ hss
    rcases hss with hnone | ⟨γ', T', σP, σL, k, hP_eq, hL_eq, hσ_rel, hge_some, hpl_f, hpl_t, hb1,
      hc_rel, hcP_self, hcP_other, hcL_self, hcL_other, hlcP1, hlcL1, hft1, htab1⟩
    · dsimp only at hnone; subst hnone; run_simp
      exact LeComp.pure_left _ _ fun _ _ => Or.inl rfl
    · dsimp only at hP_eq hL_eq; subst hP_eq hL_eq
      run_simp [hooksPRNGBucketHybrid, hooksPRNGBucketHybridGen, hooksLocalBucket]
      exact LeComp.pure (Or.inr ⟨_, _, _, rfl, rfl, (by simp [hsends]),
        by simp only [hsends, ↓reduceIte]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hvp.vR_eq, hσ_rel⟩,
        hc_rel, hb1, hft1, htab1,
        fun _ => ⟨hge_some, hpl_f, hpl_t, ⟨T', k, rfl, hcP_self, hcL_self⟩, hcP_other, hcL_other, hlcP1, hlcL1⟩,
        fun hns => by rw [hsends] at hns; cases hns⟩)
  · run_simp [hsends]
    have hns : P.sendsIn (e + 1) = false := Bool.eq_false_iff.mpr hsends
    rcases hvSL : vpL.vS with _ | ss
    · have hvSP : vpP.vS = none := hvp.vS_eq.trans hvSL
      run_simp [hvSP, hvp.tcur_P, hvp.tcur_L, hvp.Tcur_eq]
      exact LeComp.pure (Or.inr ⟨_, _, _, rfl, rfl, (by simp [hns]),
        by simp only [hns, Bool.false_eq_true, ↓reduceIte]; exact hvp, hcache, hb, hft, htab,
        fun hs => absurd hs hsends, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩)
    · have hvSP : vpP.vS = some ss := hvp.vS_eq.trans hvSL
      run_simp [hvSP, hooksPRNGBucketHybrid, hooksPRNGBucketHybridGen, hooksLocalBucket, hvp.tcur_P, hvp.tcur_L, hvp.Tcur_eq]
      exact LeComp.pure (Or.inr ⟨_, _, _, rfl, rfl, (by simp [hns]),
        by simp only [hns, Bool.false_eq_true, ↓reduceIte]
           exact ⟨hvp.id_P, rfl, hvp.id_L, rfl, hvp.γ_eq, rfl, rfl, hvp.vR_eq, hvp.root_eq⟩,
        hcache, hb, hft, htab, fun hs => absurd hs hsends, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩)

private theorem inStage2Bucket_gt_healEpoch (Δcka : ℕ) (tL : Option ℕ) (par : Bool) (e : ℕ)
    (hin : inStage2Bucket Δcka tL par (e + 1) = true) : healEpoch tL < e + 1 := by
  cases tL with
  | none => simp [healEpoch]
  | some l => simp [inStage2Bucket, lastLeakGuessAdmissible, healEpoch] at hin ⊢; omega

private def StartRecvPostBucketGen
    (fs : FSAEADScheme K SS RS (Header T) M E) (t e : ℕ) (tn0 : T)
    (hP : PBSt) (sp : PRNGGs) (hL : LBSt)
    (rP : (Option (Option (Γ × Option Sig × RS)) × PBSt) × PRNGGs)
    (rL : Option (Option (Γ × Sig × RS)) × LBSt) : Prop :=
  rP.1.1 = none ∨
  (rP.1.1 = some none ∧ rL.1 = some none ∧ rP.1.2 = hP ∧ rP.2 = sp ∧ rL.2 = hL) ∨
  ∃ γ' σP σL k,
    rP.1.1 = some (some (γ', σP, fs.initReceiver k)) ∧ rL.1 = some (some (γ', σL, fs.initReceiver k)) ∧
    (∀ s, σP = some s → s = σL) ∧ rP.2.σ = sp.σ ∧ rP.2.b = true ∧
    rP.1.2.cache = hP.cache ∧ rP.1.2.corrRoot = hP.corrRoot ∧ rP.1.2.lc = hP.lc ∧
    rL.2.cache = hL.cache ∧ rL.2.lc = hL.lc ∧
    (∀ t', t' ≠ t → rP.1.2.fTable t' = rL.2.fTable t') ∧ rP.2.table = rL.2.fTable t ∧
    (∀ σp σl kc, hP.cache (e + 1) = some (tn0, σp, kc) → hL.cache (e + 1) = some (tn0, σl, kc) →
      σP = resolveCorrRoot hP (e + 1) σp ∧ σL = σl)

private theorem startRecvPost_cache_hit {fs : FSAEADScheme K SS RS (Header T) M E}
    {t e : ℕ} {Tc : T} {γ' : Γ} {σp : Option Sig} {σl : Sig} {k : K}
    {hP : PBSt} {sp : PRNGGs} {hL : LBSt}
    (hcP : hP.cache (e + 1) = some (Tc, σp, k)) (hcL : hL.cache (e + 1) = some (Tc, σl, k))
    (hσ_rel : ∀ s, σp = some s → s = σl) (hft : ∀ t', t' ≠ t → hP.fTable t' = hL.fTable t')
    (htab : sp.table = hL.fTable t) (hb : sp.b = true)
    (hcr_cache : ∀ eC σC, hP.corrRoot = some (eC, σC) → ∀ Tc σl k, hL.cache eC = some (Tc, σl, k) → σC = σl) :
    StartRecvPostBucketGen fs t e Tc hP sp hL
      ((some (some (γ', resolveCorrRoot hP (e + 1) σp, fs.initReceiver k)), hP), sp)
      (some (some (γ', σl, fs.initReceiver k)), hL) := by
  refine Or.inr (Or.inr ⟨γ', resolveCorrRoot hP (e + 1) σp, σl, k, rfl, rfl, ?_, rfl, hb,
    rfl, rfl, rfl, rfl, rfl, hft, htab, fun _ _ _ hp hl => by rw [hcP] at hp; rw [hcL] at hl; cases hp; cases hl; exact ⟨rfl, rfl⟩⟩)
  intro s hs; cases σp with
  | some s0 => simp only [resolveCorrRoot, Option.some.injEq] at hs; subst s; exact hσ_rel s0 rfl
  | none =>
    cases hcr : hP.corrRoot with
    | none => simp [resolveCorrRoot, hcr] at hs
    | some ec =>
      rcases ec with ⟨eC, σC⟩; simp only [resolveCorrRoot, hcr] at hs
      by_cases heq : (e + 1 == eC) = true
      · simp only [heq, ↓reduceIte, Option.some.injEq] at hs
        have heq' := eq_of_beq heq; subst heq'; exact hs.symm.trans (hcr_cache (e + 1) σC hcr Tc σl k hcL)
      · simp [heq] at hs

private theorem leComp_startRecv_cache_split [DecidableEq T] [DecidableEq I]
    [SampleableType KR] [SampleableType I] [SampleableType K]
    (prng : PRFPRNG KR Sig I K) (fs : FSAEADScheme K SS RS (Header T) M E)
    {t e : ℕ} {tn0 : T} {γ' : Γ}
    {hP : PBSt} {sp : PRNGGs} {hL : LBSt}
    {missP : HM (PRFPRNG.spec Sig I K) (PBSt) (Option (Option (Γ × Option Sig × RS)))}
    {missL : HM AuthL11.nilSpec (LBSt) (Option (Option (Γ × Sig × RS)))}
    (hcache : RelCacheBucket (hP.cache (e + 1)) (hL.cache (e + 1)))
    (hft : ∀ t', t' ≠ t → hP.fTable t' = hL.fTable t') (htab : sp.table = hL.fTable t) (hb : sp.b = true)
    (hcr_cache : ∀ eC σC, hP.corrRoot = some (eC, σC) → ∀ Tc σl k, hL.cache eC = some (Tc, σl, k) → σC = σl)
    (hmiss : (∀ σc kc, hL.cache (e + 1) ≠ some (tn0, σc, kc)) →
      LeComp (StartRecvPostBucketGen fs t e tn0 hP sp hL)
        ((simulateQ (pImpl prng) (missP.run hP)).run sp)
        (simulateQ lImpl (missL.run hL))) :
    LeComp (StartRecvPostBucketGen fs t e tn0 hP sp hL)
      ((simulateQ (pImpl prng)
        ((match (match hP.cache (e + 1) with
            | some (tCached, σc, kVal) => if tCached = tn0 then some (σc, kVal) else none
            | none => none) with
          | some (σc, kVal) => pure (some (some (γ', resolveCorrRoot hP (e + 1) σc, fs.initReceiver kVal)))
          | none => missP).run hP)).run sp)
      (simulateQ lImpl
        ((match (match hL.cache (e + 1) with
            | some (tCached, σc, kVal) => if tCached = tn0 then some (σc, kVal) else none
            | none => none) with
          | some (σc, kVal) => pure (some (some (γ', σc, fs.initReceiver kVal)))
          | none => missL).run hL)) := by
  rcases hcache with ⟨hcP, hcL⟩ | ⟨Tc, σp, σl, k, hcP, hcL, hσ_rel⟩
  · rw [hcP, hcL]; exact hmiss (fun _ _ hc => by rw [hcL] at hc; cases hc)
  · rw [hcP, hcL]; by_cases hTc : Tc = tn0
    · subst hTc; run_simp
      exact LeComp.pure (startRecvPost_cache_hit hcP hcL hσ_rel hft htab hb hcr_cache)
    · simp only [hTc, ↓reduceIte]; exact hmiss (fun _ _ hc => by rw [hcL] at hc; cases hc; exact hTc rfl)

private theorem leComp_startRecvBucketForged [DecidableEq T] [DecidableEq I]
    [SampleableType KR] [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep : ℕ) (tL : Option ℕ) (par : Bool)
    {e : ℕ} {P : Party} {tn0 : T}
    {gP : CtxP'} {gL : CtxL'}
    {vpP : VPP'} {vpL : VPL'}
    {hP : PBSt} {sp : PRNGGs} {hL : LBSt}
    (hg_pl : postLeak tL gP = postLeak tL gL) (hvp : RelVPBucket e P vpP vpL)
    (hcache : ∀ t', RelCacheBucket (hP.cache t') (hL.cache t'))
    (hft : ∀ t', t' ≠ qep + 1 → hP.fTable t' = hL.fTable t')
    (htop : sp.table = hL.fTable (qep + 1)) (hb : sp.b = true) (he_le : e ≤ qep)
    (hpl_cr : hP.corrRoot.isSome = true → postLeak tL gL = true)
    (hcr_cache : ∀ eC σC, hP.corrRoot = some (eC, σC) → ∀ Tc σl k, hL.cache eC = some (Tc, σl, k) → σC = σl)
    (hσ_res : postLeak tL gL = true → ∀ s, resolveCorrRoot hP e vpP.root = some s → s = vpL.root)
    (hσ_qep : postLeak tL gL = false → e = qep → sp.σ = vpL.root) :
    LeComp (StartRecvPostBucketGen fs (qep + 1) e tn0 hP sp hL)
      ((simulateQ (pImpl prng)
        (((hooksPRNGBucketHybrid cka prng fs Δcka qep tL par (qep + 1)).startRecv
          gP P (e + 1) vpP.γ vpP.root tn0).run hP)).run sp)
      (simulateQ lImpl
        (((hooksLocalBucket cka prng fs Δcka qep tL par).startRecv
          gL P (e + 1) vpL.γ vpL.root tn0).run hL)) := by
  unfold hooksPRNGBucketHybrid hooksPRNGBucketHybridGen hooksLocalBucket; dsimp only
  rw [hvp.γ_eq, hg_pl]; run_simp
  refine leComp_startRecv_cache_split prng fs (hcache (e + 1)) hft htop hb hcr_cache fun hno_cache => ?_
  have hnot_gt : (!(qep + 1 < e + 1)) = true := by simp; omega
  have hin_eq : (lastLeakGuessAdmissible (3 + Δcka) tL (e + 1) &&
      (partyPar (Party.senderOf (e + 1)) == par)) = inStage2Bucket Δcka tL par (e + 1) := rfl
  rw [hin_eq, hnot_gt, Bool.true_and]
  by_cases hin : inStage2Bucket Δcka tL par (e + 1) = true
  · simp only [hin, ↓reduceIte]
    have hgt_tH := inStage2Bucket_gt_healEpoch Δcka tL par e hin
    have his_tH : (tL.isSome && decide (e + 1 = healEpoch tL)) = false := by simp [Nat.ne_of_gt hgt_tH]
    have hge_tH : (!(e + 1 < healEpoch tL)) = true := by simp; omega
    have hnot_gt_dec : decide (qep + 1 < e + 1) = false := by simp; omega
    simp only [his_tH, hnot_gt_dec, Bool.or_false, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]
    cases hpl : postLeak tL gL
    · have hcr_false : hP.corrRoot.isSome = false := by
        cases hcr_b : hP.corrRoot.isSome
        · rfl
        · exact (hpl_cr hcr_b).symm.trans hpl
      simp only [hcr_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      by_cases htop_ep : e + 1 = qep + 1
      · have hσ_eq : sp.σ = vpL.root := hσ_qep hpl (by omega)
        run_simp [htop_ep, simulateQ_pImpl_liftPBucket, AuthL11.simulateQ_pImpl_challPrfQuery]
        refine (leComp_challPrf_lookupLocalBucketF prng (qep + 1) (cka.receive vpL.γ tn0).2 sp hL hb htop).bind ?_
        rintro ⟨res_prf, sp1⟩ ⟨kL, hL1⟩ (hnone | ⟨hres_eq, hcL1, hlcL1, hσ1, hb1, hft1, htab1⟩)
        · dsimp only at hnone; subst hnone; run_simp
          exact LeComp.pure_left _ _ fun _ _ => Or.inl rfl
        · dsimp only at hres_eq; subst hres_eq; run_simp
          exact LeComp.pure (Or.inr (Or.inr ⟨(cka.receive vpL.γ tn0).1,
            some (prng.up sp.σ (cka.receive vpL.γ tn0).2).1,
            (prng.up vpL.root (cka.receive vpL.γ tn0).2).1, kL, rfl, rfl,
            (fun _ hs => by cases hs; rw [hσ_eq]), hσ1, hb1, rfl, rfl, rfl, hcL1, hlcL1,
            fun t' ht' => (hft t' ht').trans (hft1 t' ht').symm, htab1,
            fun _ σl kc _ hc => False.elim (hno_cache σl kc (htop_ep ▸ hc))⟩))
      · run_simp [htop_ep, hge_tH]
        refine (leComp_lookupBucketF_ne prng (qep + 1) (e + 1) (cka.receive vpL.γ tn0).2 hP sp hL hft htop_ep).bind ?_
        rintro ⟨⟨kOut, hP1⟩, sp1⟩ ⟨k', hL1⟩ ⟨hk, hsp1, hcP1, hcr1, hlcP1, hcL1, hlcL1, hft1, htop1⟩
        subst hk hsp1; run_simp
        exact LeComp.pure (Or.inr (Or.inr ⟨(cka.receive vpL.γ tn0).1,
          none, (prng.up vpL.root (cka.receive vpL.γ tn0).2).1, kOut, rfl, rfl,
          (fun _ hs => by cases hs), rfl, hb, hcP1, hcr1, hlcP1, hcL1, hlcL1, hft1,
          by rw [htop1, ← htop], fun _ σl kc _ hc => False.elim (hno_cache σl kc hc)⟩))
    · simp only [Bool.true_or, ↓reduceIte]
      cases hres : resolveCorrRoot hP e vpP.root with
      | none => run_simp; exact LeComp.pure_left _ _ fun _ _ => Or.inl rfl
      | some σ =>
        have hσ_eq := hσ_res hpl σ hres; subst hσ_eq; run_simp
        exact LeComp.pure (Or.inr (Or.inr ⟨(cka.receive vpL.γ tn0).1,
          some (prng.up vpL.root (cka.receive vpL.γ tn0).2).1, (prng.up vpL.root (cka.receive vpL.γ tn0).2).1,
          (prng.up vpL.root (cka.receive vpL.γ tn0).2).2, rfl, rfl, (fun _ hs => (Option.some.inj hs).symm),
          rfl, hb, rfl, rfl, rfl, rfl, rfl, hft, htop, fun _ σl kc _ hc => False.elim (hno_cache σl kc hc)⟩))
  · run_simp [hin]
    exact LeComp.pure (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩))

private theorem leComp_startRecvBucketMain [DecidableEq T] [DecidableEq I]
    [SampleableType KR] [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ)
    {e : ℕ} {P : Party} {tn0 : T}
    {gP : CtxP'} {gL : CtxL'}
    {vpP : VPP'} {vpL : VPL'}
    {hP : PBSt} {sp : PRNGGs} {hL : LBSt}
    (hvp : RelVPBucket e P vpP vpL) (hcache : ∀ t', RelCacheBucket (hP.cache t') (hL.cache t'))
    (hft : ∀ t', t' ≠ t → hP.fTable t' = hL.fTable t') (htab : sp.table = hL.fTable t) (hb : sp.b = true)
    (hcr_cache : ∀ eC σC, hP.corrRoot = some (eC, σC) → ∀ Tc σl k, hL.cache eC = some (Tc, σl, k) → σC = σl) :
    LeComp (StartRecvPostBucketGen fs t e tn0 hP sp hL)
      ((simulateQ (pImpl prng)
        (((hooksPRNGBucketMain cka prng fs Δcka qep tL par t).startRecv
          gP P (e + 1) vpP.γ vpP.root tn0).run hP)).run sp)
      (simulateQ lImpl
        (((hooksLocalBucketMain cka prng fs Δcka qep tL par).startRecv
          gL P (e + 1) vpL.γ vpL.root tn0).run hL)) := by
  unfold hooksPRNGBucketMain hooksPRNGBucketMainGen hooksLocalBucketMain; dsimp only
  rw [hvp.γ_eq]; run_simp
  refine leComp_startRecv_cache_split prng fs (hcache (e + 1)) hft htab hb hcr_cache fun _ => ?_
  have hin_eq : inStage2BucketGen (3 + Δcka) tL par (e + 1) = inStage2Bucket Δcka tL par (e + 1) := rfl
  rw [hin_eq]
  by_cases hc_abort : (!(qep + 1 < e + 1) && inStage2Bucket Δcka tL par (e + 1) &&
      (tL.isSome && decide (e + 1 = healEpoch tL))) = true
  · run_simp [hc_abort]
    exact LeComp.pure_left _ _ fun _ _ => Or.inl rfl
  · run_simp [hc_abort]
    exact LeComp.pure (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩))

@[expose] def VRecvRelBucketGen (t e : ℕ) (P : Party) (c : Header T × E)
    (vpP : VPP') (vpL : VPL')
    (hP : PBSt) (sp : PRNGGs) (hL : LBSt)
    (rP : (Option (Option (VPP' × ℕ × ℕ × M)) × PBSt) ×
      PRNGGs)
    (rL : Option (Option (VPL' × ℕ × ℕ × M)) × LBSt) : Prop :=
  let t0 := c.1.1
  rP.1.1 = none ∨
  (rP.1.1 = some none ∧ rL.1 = some none ∧
    rP.1.2.cache = hP.cache ∧ rP.1.2.corrRoot = hP.corrRoot ∧ rP.1.2.lc = hP.lc ∧
    rL.2.cache = hL.cache ∧ rL.2.lc = hL.lc ∧ rP.2.b = true ∧ rP.2.σ = sp.σ ∧
    (∀ t', t' ≠ t → rP.1.2.fTable t' = rL.2.fTable t') ∧ rP.2.table = rL.2.fTable t) ∨
  ∃ vpP' vpL' i' m',
    rP.1.1 = some (some (vpP', t0, i', m')) ∧ rL.1 = some (some (vpL', t0, i', m')) ∧
    t0 ≤ e + 1 ∧ P.sendsIn t0 = false ∧ RelVPBucket (max e t0) P vpP' vpL' ∧
    rP.1.2.cache = hP.cache ∧ rP.1.2.corrRoot = hP.corrRoot ∧ rP.1.2.lc = hP.lc ∧
    rL.2.cache = hL.cache ∧ rL.2.lc = hL.lc ∧ rP.2.b = true ∧ rP.2.σ = sp.σ ∧
    (∀ t', t' ≠ t → rP.1.2.fTable t' = rL.2.fTable t') ∧ rP.2.table = rL.2.fTable t ∧
    (t0 ≤ e → vpP'.root = vpP.root ∧ vpL'.root = vpL.root ∧ vpL'.curCkaMsg = vpL.curCkaMsg) ∧
    (t0 = e + 1 → (∃ tn0, c.1.2 = some tn0) ∧
      ∀ tn0 σp σl kc, c.1.2 = some tn0 → hP.cache (e + 1) = some (tn0, σp, kc) →
        hL.cache (e + 1) = some (tn0, σl, kc) →
        vpP'.root = resolveCorrRoot hP (e + 1) σp ∧ vpL'.root = σl)

private theorem leComp_vRecvBucketGen [DecidableEq T] [DecidableEq I]
    [SampleableType KR] [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (prng : PRFPRNG KR Sig I K) (fs : FSAEADScheme K SS RS (Header T) M E) (t : ℕ)
    {hkP : HooksP'} {hkL : HooksL'}
    {e : ℕ} {P : Party}
    {gP : CtxP'} {gL : CtxL'}
    {vpP : VPP'} {vpL : VPL'}
    {c : Header T × E} {rec : Option (SM.Record M (Header T × E))}
    {hP : PBSt} {sp : PRNGGs} {hL : LBSt}
    (hfsRecvP : ∀ rs, hkP.fsRecv gP P c.1.1 rs c.1 c.2 rec = pure (some (fs.receive rs c.1 c.2)))
    (hfsRecvL : ∀ rs, hkL.fsRecv gL P c.1.1 rs c.1 c.2 rec = pure (some (fs.receive rs c.1 c.2)))
    (hvp : RelVPBucket e P vpP vpL) (hft : ∀ t', t' ≠ t → hP.fTable t' = hL.fTable t')
    (htab : sp.table = hL.fTable t) (hb : sp.b = true)
    (hstart : ∀ tn0, c.1.1 = e + 1 → c.1.2 = some tn0 →
      LeComp (StartRecvPostBucketGen fs t e tn0 hP sp hL)
        ((simulateQ (pImpl prng) ((hkP.startRecv gP P (e + 1) vpP.γ vpP.root tn0).run hP)).run sp)
        (simulateQ lImpl ((hkL.startRecv gL P (e + 1) vpL.γ vpL.root tn0).run hL))) :
    LeComp (VRecvRelBucketGen t e P c vpP vpL hP sp hL)
      ((simulateQ (pImpl prng) ((vRecv hkP gP P vpP c rec).run hP)).run sp)
      (simulateQ lImpl ((vRecv hkL gL P vpL c rec).run hL)) := by
  have hrej0 : VRecvRelBucketGen t e P c vpP vpL hP sp hL
      ((some (none : Option (VPP' × ℕ × ℕ × M)), hP), sp)
      (some (none : Option (VPL' × ℕ × ℕ × M)), hL) :=
    Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hb, rfl, hft, htab⟩)
  unfold vRecv; dsimp only; rw [hvp.id_P, hvp.tcur_P, hvp.id_L, hvp.tcur_L]
  by_cases hguard : (P.sendsIn c.1.1 || decide (e + 1 < c.1.1)) = true
  · run_simp [hguard]; exact LeComp.pure hrej0
  · simp only [hguard, Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hguard
    have hns : P.sendsIn c.1.1 = false := Bool.eq_false_iff.mpr hguard.1
    have htle : c.1.1 ≤ e + 1 := Nat.le_of_not_lt hguard.2
    by_cases hnew : c.1.1 = e + 1
    · simp only [hnew, ↓reduceIte]
      have hmax : max e (e + 1) = e + 1 := Nat.max_eq_right (Nat.le_succ e)
      cases hTn : c.1.2 with
      | none => run_simp; exact LeComp.pure hrej0
      | some Tn =>
        run_simp
        refine (hstart Tn hnew hTn).bind ?_
        rintro ⟨⟨res_srP, hP1⟩, sp1⟩ ⟨res_srL, hL1⟩ hsr
        rcases hsr with hnone | ⟨hP_none, hL_none, rfl, rfl, rfl⟩ |
          ⟨γ', σP, σL, k, hP_some, hL_some, hσ_rel, hσ1, hb1, hcP1, hcr1, hlcP1, hcL1, hlcL1, hft1, htab1, hcache_hit⟩
        · dsimp only at hnone; subst hnone; run_simp
          exact LeComp.pure_left _ _ fun _ _ => Or.inl rfl
        · dsimp only at hP_none hL_none; subst hP_none hL_none
          run_simp; exact LeComp.pure hrej0
        · dsimp only at hP_some hL_some; subst hP_some hL_some
          simp only [Function.update_self]; rw [← hnew, hfsRecvP, hfsRecvL, hnew]
          cases hfs : fs.receive (fs.initReceiver k) c.1 c.2 with
          | none =>
            run_simp
            exact LeComp.pure (Or.inr (Or.inl ⟨rfl, rfl, hcP1, hcr1, hlcP1, hcL1, hlcL1, hb1, hσ1, hft1, htab1⟩))
          | some out =>
            rcases out with ⟨rs', i', m'⟩; run_simp
            refine LeComp.pure ?_; dsimp only [VRecvRelBucketGen]; rw [hnew, hmax]
            refine Or.inr (Or.inr ⟨_, _, i', m', rfl, rfl, le_rfl, hnew ▸ hns,
              ⟨rfl, rfl, rfl, rfl, rfl, hvp.Tcur_eq, hvp.vS_eq, fun t' => by
                dsimp only; rw [Function.update_idem, Function.update_idem]
                by_cases ht' : t' = e + 1
                · subst ht'; simp only [Function.update_self]
                · simp only [Function.update_of_ne ht', hvp.vR_eq t'], hσ_rel⟩,
              hcP1, hcr1, hlcP1, hcL1, hlcL1, hb1, hσ1, hft1, htab1, fun hle_e => by omega,
              fun _ => ⟨⟨Tn, hTn⟩, fun tn0 σp σl kc htn0 hcP_eq hcL_eq => by
                rw [hTn] at htn0; cases htn0; exact hcache_hit σp σl kc hcP_eq hcL_eq⟩⟩)
    · run_simp [hnew]
      have htle_e : c.1.1 ≤ e := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne htle hnew)
      have hmax : max e c.1.1 = e := Nat.max_eq_left htle_e
      rcases hvRL : vpL.vR c.1.1 with _ | rs
      · run_simp [hvp.vR_eq c.1.1, hvRL]; exact LeComp.pure hrej0
      · simp only [hvp.vR_eq c.1.1, hvRL]; rw [hfsRecvP, hfsRecvL]
        cases hfs : fs.receive rs c.1 c.2 with
        | none => run_simp; exact LeComp.pure hrej0
        | some out =>
          rcases out with ⟨rs', i', m'⟩; run_simp
          refine LeComp.pure (Or.inr (Or.inr ⟨_, _, i', m', rfl, rfl, htle, hns, ?_,
            rfl, rfl, rfl, rfl, rfl, hb, rfl, hft, htab,
            fun _ => ⟨rfl, rfl, rfl⟩, fun heq => False.elim (hnew heq)⟩))
          rw [hmax]
          refine ⟨hvp.id_P, hvp.tcur_P, hvp.id_L, hvp.tcur_L, hvp.γ_eq, hvp.Tcur_eq, hvp.vS_eq, fun t' => ?_, hvp.root_eq⟩
          dsimp only; by_cases ht' : t' = c.1.1
          · subst ht'; simp only [Function.update_self]
          · simp only [Function.update_of_ne ht', hvp.vR_eq t']

theorem leComp_vRecvBucketMain [DecidableEq T] [DecidableEq I]
    [SampleableType KR] [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ)
    {e : ℕ} {P : Party}
    {gP : CtxP'} {gL : CtxL'}
    {vpP : VPP'} {vpL : VPL'}
    {c : Header T × E} {rec : Option (SM.Record M (Header T × E))}
    {hP : PBSt} {sp : PRNGGs} {hL : LBSt}
    (hvp : RelVPBucket e P vpP vpL) (hcache : ∀ t', RelCacheBucket (hP.cache t') (hL.cache t'))
    (hft : ∀ t', t' ≠ t → hP.fTable t' = hL.fTable t') (htab : sp.table = hL.fTable t) (hb : sp.b = true)
    (hcr_cache : ∀ eC σC, hP.corrRoot = some (eC, σC) → ∀ Tc σl k, hL.cache eC = some (Tc, σl, k) → σC = σl) :
    LeComp (VRecvRelBucketGen t e P c vpP vpL hP sp hL)
      ((simulateQ (pImpl prng)
        ((vRecv (hooksPRNGBucketMain cka prng fs Δcka qep tL par t) gP P vpP c rec).run hP)).run sp)
      (simulateQ lImpl
        ((vRecv (hooksLocalBucketMain cka prng fs Δcka qep tL par) gL P vpL c rec).run hL)) :=
  leComp_vRecvBucketGen prng fs t (fun _ => rfl) (fun _ => rfl) hvp hft htab hb fun _ _ _ =>
    leComp_startRecvBucketMain cka prng fs Δcka qep tL par t hvp hcache hft htab hb hcr_cache

structure SyncTopRaw
    (prng : PRFPRNG KR Sig I K) (Δcka qep : ℕ) (tL : Option ℕ) (t : ℕ)
    (esP : EsP') (sp : PRNGGs) (esL : EsL') : Prop where
  abortP : esP.abort = false
  abortL : esL.abort = false
  g_eq : eraseSt esP.g = eraseSt esL.g
  vp_rel : ∀ P, RelVPBucket (esL.g.epoch P) P (esP.g.st P) (esL.g.st P)
  cache_rel : ∀ t', RelCacheBucket (esP.h.cache t') (esL.h.cache t')
  fTable_ne : ∀ t0, t0 ≠ t → esP.h.fTable t0 = esL.h.fTable t0
  table_t : sp.table = esL.h.fTable t
  sp_b : sp.b = true
  epoch_le_qep : ∀ P, esL.g.epoch P ≤ qep
  comp_inv : ∀ pos ∈ esL.g.comp, SM.healedBy esL.g.tL (2 + Δcka) pos.epoch = false
  trans_epoch : ∀ r ∈ esL.g.trans, r.pos.epoch ≤ esL.g.epoch r.pos.sender ∧ r.ct.1.1 = r.pos.epoch
  vp_curCka : ∀ P, P.sendsIn (esL.g.epoch P + 1) = false → 0 < esL.g.epoch P →
    ∀ Tc, (esL.g.st P).curCkaMsg = some Tc → ∃ σc k, esL.h.cache (esL.g.epoch P) = some (Tc, σc, k)
  trans_cache : ∀ r ∈ esL.g.trans, 0 < r.pos.epoch →
    ∀ Tc, r.ct.1.2 = some Tc → ∃ σc k, esL.h.cache r.pos.epoch = some (Tc, σc, k)
  epoch_le : ∀ P, esL.g.epoch P ≤ esL.g.epoch P.other + 1
  epoch_sends : ∀ P, esL.g.epoch P.other < esL.g.epoch P → P.sendsIn (esL.g.epoch P) = true
  same_epoch_rootL : ∀ P Q, esL.g.epoch P = esL.g.epoch Q → (esL.g.st P).root = (esL.g.st Q).root
  cache_rootL : ∀ P Tc σc k, esL.h.cache (esL.g.epoch P) = some (Tc, σc, k) → σc = (esL.g.st P).root
  cache_rootP_none : esP.h.corrRoot = none →
    ∀ P Tc σp k, esP.h.cache (esL.g.epoch P) = some (Tc, σp, k) → (esP.g.st P).root = σp
  corrRoot_pl : esP.h.corrRoot.isSome = true → postLeak tL esL.g = true
  corrRoot_rel : ∀ eC σC, esP.h.corrRoot = some (eC, σC) →
    eC ≤ max (esL.g.epoch .A) (esL.g.epoch .B) ∧
    (∀ P, esL.g.epoch P = eC → σC = (esL.g.st P).root) ∧
    (∀ Tc σl k, esL.h.cache eC = some (Tc, σl, k) → σC = σl)
  root_ge_t : ∀ P, t ≤ esL.g.epoch P → (esP.g.st P).root = some (esL.g.st P).root
  cache_ge_t : ∀ e', t ≤ e' → ∀ Tc σc k, esL.h.cache e' = some (Tc, σc, k) →
    ∃ k', esP.h.cache e' = some (Tc, some σc, k')
  root_ge_tH_lt_t_pl : ∀ P, healEpoch tL ≤ esL.g.epoch P → esL.g.epoch P < t →
    ((esP.g.st P).root).isSome = true → postLeak tL esL.g = true
  some_mono_max : esP.h.corrRoot = none →
    ∀ P, healEpoch tL ≤ esL.g.epoch P → ((esP.g.st P).root).isSome = true →
      (∀ Q, esL.g.epoch Q = max (esL.g.epoch .A) (esL.g.epoch .B) → (esP.g.st Q).root = some (esL.g.st Q).root) ∧
      (∀ Tc σl k, esL.h.cache (max (esL.g.epoch .A) (esL.g.epoch .B)) = some (Tc, σl, k) →
        ∃ k', esP.h.cache (max (esL.g.epoch .A) (esL.g.epoch .B)) = some (Tc, some σl, k'))
  root_max : ∀ P, esL.g.epoch P = max (esL.g.epoch .A) (esL.g.epoch .B) →
    (esP.g.st P).root = some (esL.g.st P).root ∨
    esP.h.corrRoot = some (max (esL.g.epoch .A) (esL.g.epoch .B), (esL.g.st P).root) ∨
    ((esP.g.st P).root = none ∧ esP.h.corrRoot = none ∧ (esL.g.st P).root = sp.σ)
  cache_max : ∀ Tc σc k,
    esL.h.cache (max (esL.g.epoch .A) (esL.g.epoch .B)) = some (Tc, σc, k) →
    (∃ k', esP.h.cache (max (esL.g.epoch .A) (esL.g.epoch .B)) = some (Tc, some σc, k')) ∨
    esP.h.corrRoot = some (max (esL.g.epoch .A) (esL.g.epoch .B), σc) ∨
    (esP.h.corrRoot = none ∧ σc = sp.σ)
  pl_false_max_lt_t : max (esL.g.epoch .A) (esL.g.epoch .B) < t → postLeak tL esL.g = false →
    (∀ P, esL.g.epoch P = max (esL.g.epoch .A) (esL.g.epoch .B) → (esL.g.st P).root = sp.σ) ∧
    (∀ Tc σc k, esL.h.cache (max (esL.g.epoch .A) (esL.g.epoch .B)) = some (Tc, σc, k) → σc = sp.σ)
  lc_eq : esP.h.lc = esL.h.lc
  pl_false_lc_none : postLeak tL esL.g = false → esP.h.lc = none
  lc_le_qep : ∀ e, esL.h.lc = some e → e ≤ qep

@[expose] def StepRelTopRaw {α : Type}
    (prng : PRFPRNG KR Sig I K) (Δcka qep : ℕ) (tL : Option ℕ) (t : ℕ)
    (rP : (α × EsP') × PRNGGs)
    (rL : α × EsL') : Prop :=
  rP.1.2.abort = true ∨ (rP.1.1 = rL.1 ∧ SyncTopRaw prng Δcka qep tL t rP.1.2 rP.2 rL.2)

theorem resolveCorrRoot_eq_of_syncTopRaw
    {prng : PRFPRNG KR Sig I K} {Δcka qep : ℕ} {tL : Option ℕ} {t : ℕ}
    {esP : EsP'} {sp : PRNGGs} {esL : EsL'}
    (hsync : SyncTopRaw prng Δcka qep tL t esP sp esL) (P : Party) (s : Sig)
    (hres : resolveCorrRoot esP.h (esL.g.epoch P) (esP.g.st P).root = some s) :
    s = (esL.g.st P).root := by
  cases hrP : (esP.g.st P).root with
  | some σ0 => rw [hrP, resolveCorrRoot] at hres; exact (hsync.vp_rel P).root_eq s (Option.some.inj hres ▸ hrP)
  | none =>
    rw [hrP, resolveCorrRoot] at hres
    cases hcr : esP.h.corrRoot with
    | none => simp [hcr] at hres
    | some p =>
      rcases p with ⟨eC, σC⟩; rw [hcr] at hres; dsimp only at hres
      split at hres
      · rename_i h_eq; rw [beq_iff_eq] at h_eq; injection hres with hs
        exact hs.symm.trans ((hsync.corrRoot_rel eC σC hcr).2.1 P h_eq)
      · cases hres

private theorem syncTopRaw_h_step {prng : PRFPRNG KR Sig I K} {Δcka qep : ℕ} {tL : Option ℕ} {t : ℕ}
    {esP : EsP'} {sp sp1 : PRNGGs} {esL : EsL'}
    {hP1 : PBSt} {hL1 : LBSt}
    (hsync : SyncTopRaw prng Δcka qep tL t esP sp esL)
    (hcP1 : hP1.cache = esP.h.cache) (hcr1 : hP1.corrRoot = esP.h.corrRoot)
    (hlcP1 : hP1.lc = esP.h.lc) (hcL1 : hL1.cache = esL.h.cache) (hlcL1 : hL1.lc = esL.h.lc)
    (hb1 : sp1.b = true) (hσ1 : sp1.σ = sp.σ)
    (hft1 : ∀ t', t' ≠ t → hP1.fTable t' = hL1.fTable t') (htab1 : sp1.table = hL1.fTable t) :
    SyncTopRaw prng Δcka qep tL t { esP with h := hP1 } sp1 { esL with h := hL1 } :=
  ⟨hsync.abortP, hsync.abortL, hsync.g_eq, hsync.vp_rel,
    fun t' => by rw [hcP1, hcL1]; exact hsync.cache_rel t', hft1, htab1, hb1,
    hsync.epoch_le_qep, hsync.comp_inv, hsync.trans_epoch,
    fun P h1 h2 Tc h3 => by rw [hcL1]; exact hsync.vp_curCka P h1 h2 Tc h3,
    fun r hr h1 Tc h2 => by rw [hcL1]; exact hsync.trans_cache r hr h1 Tc h2,
    hsync.epoch_le, hsync.epoch_sends, hsync.same_epoch_rootL,
    fun P Tc σc k hc => hsync.cache_rootL P Tc σc k (hcL1 ▸ hc),
    fun hcr P Tc σp k hc => hsync.cache_rootP_none (hcr1 ▸ hcr) P Tc σp k (hcP1 ▸ hc),
    fun hcr => hsync.corrRoot_pl (hcr1 ▸ hcr),
    fun eC σC hcr => let ⟨h1, h2, h3⟩ := hsync.corrRoot_rel eC σC (hcr1 ▸ hcr)
      ⟨h1, h2, fun Tc σl k hc => h3 Tc σl k (hcL1 ▸ hc)⟩,
    hsync.root_ge_t,
    fun e' he' Tc σc k hc => let ⟨k', hk'⟩ := hsync.cache_ge_t e' he' Tc σc k (hcL1 ▸ hc); ⟨k', hcP1.symm ▸ hk'⟩,
    hsync.root_ge_tH_lt_t_pl,
    fun hcr P hge his => let ⟨h1, h2⟩ := hsync.some_mono_max (hcr1 ▸ hcr) P hge his
      ⟨h1, fun Tc σl k hc => hcP1.symm ▸ h2 Tc σl k (hcL1 ▸ hc)⟩,
    fun P hmax => (hsync.root_max P hmax).imp_right fun h => h.imp (hcr1.trans ·) (fun ⟨h3, h4, h5⟩ => ⟨h3, hcr1.trans h4, h5.trans hσ1.symm⟩),
    fun Tc σc k hc => (hsync.cache_max Tc σc k (hcL1 ▸ hc)).imp (fun ⟨k', h1⟩ => ⟨k', hcP1.symm ▸ h1⟩)
      fun h => h.imp (hcr1.trans ·) (fun ⟨h3, h4⟩ => ⟨hcr1.trans h3, h4.trans hσ1.symm⟩),
    fun hlt hpl => ⟨fun P hmax => ((hsync.pl_false_max_lt_t hlt hpl).1 P hmax).trans hσ1.symm,
      fun Tc σc k hc => ((hsync.pl_false_max_lt_t hlt hpl).2 Tc σc k (hcL1 ▸ hc)).trans hσ1.symm⟩,
    by rw [hlcP1, hlcL1]; exact hsync.lc_eq,
    fun hpl => hlcP1.trans (hsync.pl_false_lc_none hpl),
    fun e he => hsync.lc_le_qep e (hlcL1 ▸ he)⟩

private theorem syncTopRaw_of_same_epoch_root
    {prng : PRFPRNG KR Sig I K} {Δcka qep : ℕ} {tL : Option ℕ} {t : ℕ}
    {esP : EsP'} {sp : PRNGGs}
    {esL : EsL'}
    (hsync : SyncTopRaw prng Δcka qep tL t esP sp esL)
    {gP' : CtxP'} {gL' : CtxL'}
    (hg_eq : eraseSt gP' = eraseSt gL')
    (hvp : ∀ Q, RelVPBucket (gL'.epoch Q) Q (gP'.st Q) (gL'.st Q))
    (hep : gL'.epoch = esL.g.epoch)
    (hrP : ∀ Q, (gP'.st Q).root = (esP.g.st Q).root)
    (hrL : ∀ Q, (gL'.st Q).root = (esL.g.st Q).root)
    (hcomp : ∀ pos ∈ gL'.comp, SM.healedBy gL'.tL (2 + Δcka) pos.epoch = false)
    (htr : ∀ r ∈ gL'.trans, r.pos.epoch ≤ gL'.epoch r.pos.sender ∧ r.ct.1.1 = r.pos.epoch)
    (hcur : ∀ Q, Q.sendsIn (gL'.epoch Q + 1) = false → 0 < gL'.epoch Q →
      ∀ Tc, (gL'.st Q).curCkaMsg = some Tc →
        ∃ σc k, esL.h.cache (gL'.epoch Q) = some (Tc, σc, k))
    (htrc : ∀ r ∈ gL'.trans, 0 < r.pos.epoch →
      ∀ Tc, r.ct.1.2 = some Tc → ∃ σc k, esL.h.cache r.pos.epoch = some (Tc, σc, k))
    (hpl_fwd : postLeak tL esL.g = true → postLeak tL gL' = true)
    (hpl_bwd : postLeak tL gL' = false → postLeak tL esL.g = false) :
    SyncTopRaw prng Δcka qep tL t { esP with g := gP' } sp { esL with g := gL' } :=
  ⟨hsync.abortP, hsync.abortL, hg_eq, hvp, hsync.cache_rel, hsync.fTable_ne, hsync.table_t,
    hsync.sp_b, fun Q => hep ▸ hsync.epoch_le_qep Q, hcomp, htr, hcur, htrc,
    fun Q => by rw [hep]; exact hsync.epoch_le Q,
    fun Q h => by dsimp only at h ⊢; rw [hep] at h ⊢; exact hsync.epoch_sends Q h,
    fun Q1 Q2 h => by rw [hrL Q1, hrL Q2]; exact hsync.same_epoch_rootL Q1 Q2 (hep ▸ h),
    fun Q Tc σc k hc => by rw [hrL Q]; exact hsync.cache_rootL Q Tc σc k (hep ▸ hc),
    fun hcr Q Tc σp k hc => by rw [hrP Q]; exact hsync.cache_rootP_none hcr Q Tc σp k (hep ▸ hc),
    fun hcr => hpl_fwd (hsync.corrRoot_pl hcr),
    fun eC σC hcr => let ⟨h1, h2, h3⟩ := hsync.corrRoot_rel eC σC hcr
      ⟨hep.symm ▸ h1, fun Q hQ => by rw [hrL Q]; exact h2 Q (hep ▸ hQ), h3⟩,
    fun Q hge => by rw [hrP Q, hrL Q]; exact hsync.root_ge_t Q (hep ▸ hge),
    hsync.cache_ge_t,
    fun Q hge hlt his => hpl_fwd (hsync.root_ge_tH_lt_t_pl Q (hep ▸ hge) (hep ▸ hlt) (hrP Q ▸ his)),
    fun hcr Q0 hge his => by
      dsimp only at hcr hge his ⊢; rw [hep] at hge ⊢; rw [hrP Q0] at his
      obtain ⟨hm1, hm2⟩ := hsync.some_mono_max hcr Q0 hge his
      exact ⟨fun Q hQ => by rw [hrP Q, hrL Q]; exact hm1 Q hQ, hm2⟩,
    fun Q hQ => by dsimp only at hQ ⊢; rw [hep] at hQ ⊢; rw [hrP Q, hrL Q]; exact hsync.root_max Q hQ,
    fun Tc σc k hc => by dsimp only at hc ⊢; rw [hep] at hc ⊢; exact hsync.cache_max Tc σc k hc,
    fun hlt hpl => by
      dsimp only at hlt hpl; rw [hep] at hlt
      obtain ⟨hp1, hp2⟩ := hsync.pl_false_max_lt_t hlt (hpl_bwd hpl)
      exact ⟨fun Q hQ => by dsimp only at hQ ⊢; rw [hep] at hQ; rw [hrL Q]; exact hp1 Q hQ,
        fun Tc σc k hc => by dsimp only at hc; rw [hep] at hc; exact hp2 Tc σc k hc⟩,
    hsync.lc_eq, fun hpl => hsync.pl_false_lc_none (hpl_bwd hpl), hsync.lc_le_qep⟩

private theorem syncTopRaw_set_win [DecidableEq T] [DecidableEq M] [DecidableEq E]
    {prng : PRFPRNG KR Sig I K} {Δcka qep : ℕ} {tL : Option ℕ} {t : ℕ}
    {esP : EsP'} {sp : PRNGGs}
    {esL : EsL'}
    (hsync : SyncTopRaw prng Δcka qep tL t esP sp esL) :
    SyncTopRaw prng Δcka qep tL t
      { esP with g := { esP.g with win := true } } sp
      { esL with g := { esL.g with win := true } } :=
  syncTopRaw_of_same_epoch_root hsync (by
    have hg := hsync.g_eq
    simp [AuthL11.eraseSt, AuthL11.eraseSt_epoch hg, AuthL11.eraseSt_idx hg,
      AuthL11.eraseSt_tL hg, AuthL11.eraseSt_trans hg, AuthL11.eraseSt_chall hg,
      AuthL11.eraseSt_comp hg, AuthL11.eraseSt_maxAcc hg, AuthL11.eraseSt_b hg,
      AuthL11.eraseSt_leaks hg, AuthL11.eraseSt_corrs hg])
    hsync.vp_rel rfl (fun _ => rfl) (fun _ => rfl)
    hsync.comp_inv hsync.trans_epoch hsync.vp_curCka hsync.trans_cache id id

@[simp] theorem run_commitE_PRNGBucket [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E]
    [SampleableType CCoins] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K) (fs : FSAEADScheme K SS RS (Header T) M E)
    (Δcka qep : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ)
    (s : CtxP') (P : Party) (old new : VPP') (pos : SM.Pos)
    (es : EsP') :
    (commitE (hooksPRNGBucketHybrid cka prng fs Δcka qep tL par t) s P old new pos).run es =
      pure (some (s.accept P new pos), es) := by
  simp [commitE, hooksPRNGBucketHybrid, hooksPRNGBucketHybridGen]

@[simp] theorem run_commitE_PRNGBucketMain [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E]
    [SampleableType CCoins] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K) (fs : FSAEADScheme K SS RS (Header T) M E)
    (Δcka qep : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ)
    (s : CtxP') (P : Party) (old new : VPP') (pos : SM.Pos)
    (es : EsP') :
    (commitE (hooksPRNGBucketMain cka prng fs Δcka qep tL par t) s P old new pos).run es =
      pure (some (s.accept P new pos), es) := by
  simp [commitE, hooksPRNGBucketMain, hooksPRNGBucketMainGen, hooksPRNGBucketHybridGen]

@[simp] theorem run_commitE_LocalBucketMain [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K) (fs : FSAEADScheme K SS RS (Header T) M E)
    (Δcka qep : ℕ) (tL : Option ℕ) (par : Bool)
    (s : CtxL') (P : Party) (old new : VPL') (pos : SM.Pos)
    (es : EsL') :
    (commitE (hooksLocalBucketMain cka prng fs Δcka qep tL par) s P old new pos).run es =
      pure (some (s.accept P new pos), es) := by
  simp [commitE, hooksLocalBucketMain, hooksLocalBucket]

private theorem syncTopRaw_of_vRecv_accept [DecidableEq T] [DecidableEq M] [DecidableEq E]
    {prng : PRFPRNG KR Sig I K} {Δcka qep : ℕ} {tL : Option ℕ} {t : ℕ}
    {esP : EsP'} {sp sp1 : PRNGGs} {esL : EsL'}
    {hP1 : PBSt} {hL1 : LBSt}
    {P : Party} {c : Header T × E}
    {vpP' : VPP'} {vpL' : VPL'} {pos : SM.Pos}
    (hsync : SyncTopRaw prng Δcka qep tL t esP sp esL)
    (hpos_ep : pos.epoch = c.1.1) (htle : c.1.1 ≤ esL.g.epoch P + 1) (hns : P.sendsIn c.1.1 = false)
    (hvp' : RelVPBucket (max (esL.g.epoch P) c.1.1) P vpP' vpL')
    (hcP1 : hP1.cache = esP.h.cache) (hcr1 : hP1.corrRoot = esP.h.corrRoot)
    (hlcP1 : hP1.lc = esP.h.lc) (hcL1 : hL1.cache = esL.h.cache) (hlcL1 : hL1.lc = esL.h.lc)
    (hb1 : sp1.b = true) (hσ1 : sp1.σ = sp.σ)
    (hft1 : ∀ t', t' ≠ t → hP1.fTable t' = hL1.fTable t') (htab1 : sp1.table = hL1.fTable t)
    (hroot_le : c.1.1 ≤ esL.g.epoch P →
      vpP'.root = (esP.g.st P).root ∧ vpL'.root = (esL.g.st P).root ∧ vpL'.curCkaMsg = (esL.g.st P).curCkaMsg)
    (hnew_hit : c.1.1 = esL.g.epoch P + 1 →
      (∃ tn0, c.1.2 = some tn0) ∧
        ∀ tn0 σp σl kc, c.1.2 = some tn0 → esP.h.cache (esL.g.epoch P + 1) = some (tn0, σp, kc) →
          esL.h.cache (esL.g.epoch P + 1) = some (tn0, σl, kc) →
          vpP'.root = resolveCorrRoot esP.h (esL.g.epoch P + 1) σp ∧ vpL'.root = σl)
    (hnew_other : c.1.1 = esL.g.epoch P + 1 →
      c.1.1 ≤ esL.g.epoch P.other ∧
        ∀ tn0, c.1.2 = some tn0 → ∃ σc kc, esL.h.cache (esL.g.epoch P + 1) = some (tn0, σc, kc)) :
    SyncTopRaw prng Δcka qep tL t
      { esP with g := esP.g.accept P vpP' pos, h := hP1 } sp1
      { esL with g := esL.g.accept P vpL' pos, h := hL1 } := by
  have hs1 := syncTopRaw_h_step hsync hcP1 hcr1 hlcP1 hcL1 hlcL1 hb1 hσ1 hft1 htab1
  have hacc_ep : (esL.g.accept P vpL' pos).epoch = Function.update esL.g.epoch P (max (esL.g.epoch P) c.1.1) := by
    dsimp only [GameState.accept, GameState.delete]; rw [hpos_ep]
  have hvp_acc : ∀ Q, RelVPBucket ((esL.g.accept P vpL' pos).epoch Q) Q
      ((esP.g.accept P vpP' pos).st Q) ((esL.g.accept P vpL' pos).st Q) := fun Q => by
    dsimp only [GameState.accept, GameState.delete]; rw [hpos_ep]
    by_cases hQ : Q = P
    · subst Q; simp only [Function.update_self]; exact hvp'
    · simp only [Function.update_of_ne hQ]; exact hsync.vp_rel Q
  obtain ⟨hqep_acc, htr_acc, hcur_acc, htrc_acc, hle_acc, hsends_acc⟩ :=
    accept_core_invs_gen hpos_ep htle hns hcL1 hsync.epoch_le_qep hsync.trans_epoch
      hsync.vp_curCka hsync.trans_cache hsync.epoch_le hsync.epoch_sends
      (fun hle => (hroot_le hle).2.2) (fun hnew => (hnew_other hnew).1)
  by_cases hnew : c.1.1 = esL.g.epoch P + 1
  · have hc_le := (hnew_other hnew).1
    have heq_other : esL.g.epoch P.other = esL.g.epoch P + 1 := by
      have := hsync.epoch_le P.other; rw [Party.other_other] at this; omega
    have hmax_old : max (esL.g.epoch .A) (esL.g.epoch .B) = esL.g.epoch P + 1 := by
      cases P <;> simp [Party.other] at heq_other ⊢ <;> omega
    obtain ⟨⟨tn0, htn0⟩, hhit⟩ := hnew_hit hnew
    obtain ⟨σl, kc, hcL_e1⟩ := (hnew_other hnew).2 tn0 htn0
    obtain ⟨σp0, hcP_e1, hσ_rel0⟩ : ∃ σp0,
        esP.h.cache (esL.g.epoch P + 1) = some (tn0, σp0, kc) ∧ (∀ s, σp0 = some s → s = σl) := by
      rcases hsync.cache_rel (esL.g.epoch P + 1) with ⟨_, h⟩ | ⟨_, σp, _, _, hcP_eq, hcL_eq', hr⟩
      · rw [hcL_e1] at h; cases h
      · rw [hcL_e1] at hcL_eq'; cases hcL_eq'; exact ⟨σp, hcP_eq, hr⟩
    obtain ⟨hvpP_r, hvpL_r⟩ := hhit tn0 σp0 σl kc htn0 hcP_e1 hcL_e1
    have hσl_other : σl = (esL.g.st P.other).root :=
      hsync.cache_rootL P.other tn0 σl kc (heq_other.symm ▸ hcL_e1)
    have hvpL_other : vpL'.root = (esL.g.st P.other).root := hvpL_r.trans hσl_other
    have hep_new : ∀ Q, (esL.g.accept P vpL' pos).epoch Q = esL.g.epoch P + 1 := fun Q => by
      rw [hacc_ep, show max (esL.g.epoch P) c.1.1 = esL.g.epoch P + 1 by omega]
      by_cases hQ : Q = P
      · subst Q; simp only [Function.update_self]
      · rw [Function.update_of_ne hQ, party_eq_other_of_ne hQ, heq_other]
    have hrL_new : ∀ Q, ((esL.g.accept P vpL' pos).st Q).root = (esL.g.st P.other).root := fun Q => by
      dsimp only [GameState.accept, GameState.delete]
      by_cases hQ : Q = P
      · subst Q; simp only [Function.update_self, hvpL_other]
      · rw [Function.update_of_ne hQ, party_eq_other_of_ne hQ]
    have hrP_new_none : hP1.corrRoot = none →
        ∀ Q, ((esP.g.accept P vpP' pos).st Q).root = (esP.g.st P.other).root := fun hcr Q => by
      rw [hcr1] at hcr; dsimp only [GameState.accept, GameState.delete]
      by_cases hQ : Q = P
      · subst Q; simp only [Function.update_self]
        have hres_eq : resolveCorrRoot esP.h (esL.g.epoch P + 1) σp0 = σp0 := by
          cases σp0 <;> simp [resolveCorrRoot, hcr]
        rw [hvpP_r, hres_eq, hsync.cache_rootP_none hcr P.other tn0 σp0 kc (heq_other.symm ▸ hcP_e1)]
      · rw [Function.update_of_ne hQ, party_eq_other_of_ne hQ]
    have hmax_new : max ((esL.g.accept P vpL' pos).epoch .A) ((esL.g.accept P vpL' pos).epoch .B) =
        max (esL.g.epoch .A) (esL.g.epoch .B) := by
      rw [hep_new .A, hep_new .B, Nat.max_self, hmax_old]
    refine ⟨hs1.abortP, hs1.abortL, AuthL11.eraseSt_accept hs1.g_eq P vpP' vpL' pos,
      hvp_acc, hs1.cache_rel, hs1.fTable_ne, hs1.table_t, hs1.sp_b, hqep_acc,
      AuthL11.comp_inv_accept esL.g (2 + Δcka) P vpL' pos hs1.comp_inv,
      htr_acc, hcur_acc, htrc_acc, hle_acc, hsends_acc,
      fun Q1 Q2 _ => by dsimp only; rw [hrL_new Q1, hrL_new Q2],
      fun Q Tc σc k hc => by
        dsimp only at hc ⊢; rw [hep_new Q] at hc; rw [hrL_new Q]
        exact hs1.cache_rootL P.other Tc σc k (heq_other.symm ▸ hc),
      fun hcr Q Tc σp k hc => by
        dsimp only at hcr hc ⊢; rw [hep_new Q] at hc; rw [hrP_new_none hcr Q]
        exact hs1.cache_rootP_none hcr P.other Tc σp k (heq_other.symm ▸ hc),
      hs1.corrRoot_pl,
      fun eC σC hcr => let ⟨h1, h2, h3⟩ := hs1.corrRoot_rel eC σC hcr
        ⟨hmax_new.symm ▸ h1,
          fun Q hQ => by rw [hep_new Q] at hQ; rw [hrL_new Q]; exact h2 P.other (heq_other.trans hQ), h3⟩,
      fun Q hge_t => ?_, hs1.cache_ge_t,
      fun Q hge hlt his => ?_,
      fun hcr Q0 hge his => ?_,
      fun Q hQ_max => ?_,
      fun Tc σc k hc => by dsimp only at hc ⊢; rw [hmax_new] at hc ⊢; exact hs1.cache_max Tc σc k hc,
      fun hlt_max hpl => ?_, hs1.lc_eq, hs1.pl_false_lc_none, hs1.lc_le_qep⟩
    · dsimp only at hge_t ⊢; rw [hep_new Q] at hge_t; rw [hrL_new Q]
      by_cases hQ : Q = P
      · subst Q; dsimp only [GameState.accept]; simp only [Function.update_self]
        obtain ⟨k', hcP_some⟩ := hsync.cache_ge_t (esL.g.epoch P + 1) hge_t tn0 σl kc hcL_e1
        rw [hcP_e1] at hcP_some; cases hcP_some; simp [resolveCorrRoot, hvpP_r, hσl_other]
      · dsimp only [GameState.accept, GameState.delete]
        rw [Function.update_of_ne hQ, party_eq_other_of_ne hQ]
        exact hs1.root_ge_t P.other (heq_other.symm ▸ hge_t)
    · dsimp only at hge hlt his ⊢; dsimp only [GameState.accept, postLeak]
      by_cases hcr_some : hP1.corrRoot.isSome = true
      · exact hs1.corrRoot_pl hcr_some
      · have hcr_none := Option.not_isSome_iff_eq_none.mp hcr_some
        rw [hep_new Q] at hge hlt; rw [hrP_new_none hcr_none Q] at his
        exact hs1.root_ge_tH_lt_t_pl P.other (heq_other.symm ▸ hge) (heq_other.symm ▸ hlt) his
    · dsimp only at hcr hge his ⊢; rw [hep_new Q0] at hge; rw [hrP_new_none hcr Q0] at his; rw [hmax_new]
      obtain ⟨hm1, hm2⟩ := hs1.some_mono_max hcr P.other (heq_other.symm ▸ hge) his
      exact ⟨fun Q _ => by rw [hrP_new_none hcr Q, hrL_new Q]; exact hm1 P.other (heq_other.trans hmax_old.symm), hm2⟩
    · dsimp only at hQ_max ⊢; rw [hmax_new] at hQ_max ⊢
      by_cases hQ : Q = P
      · subst Q; dsimp only [GameState.accept]; simp only [Function.update_self]
        rcases hs1.cache_max tn0 σl kc (hcL1.symm ▸ hmax_old.symm ▸ hcL_e1) with
          ⟨k', hcP_some⟩ | hcr_max | ⟨hcr_none, hσl_sp⟩
        · rw [hcP1, hmax_old, hcP_e1] at hcP_some; cases hcP_some
          exact Or.inl (by simp [resolveCorrRoot, hvpP_r, hvpL_r])
        · exact Or.inr (Or.inl (by rw [hvpL_r]; exact hcr_max))
        · cases σp0 with
          | some s0 => exact Or.inl (by simp [resolveCorrRoot, hvpP_r, hvpL_r, hσ_rel0 s0 rfl])
          | none =>
            exact Or.inr (Or.inr ⟨by simp [resolveCorrRoot, hvpP_r, hcr1.symm.trans hcr_none],
              hcr_none, hvpL_r.trans hσl_sp⟩)
      · dsimp only [GameState.accept, GameState.delete]
        rw [Function.update_of_ne hQ, Function.update_of_ne hQ, party_eq_other_of_ne hQ]
        exact hs1.root_max P.other (heq_other.trans hmax_old.symm)
    · dsimp only at hlt_max; dsimp only [GameState.accept, postLeak] at hpl; rw [hmax_new] at hlt_max
      obtain ⟨hp1, hp2⟩ := hs1.pl_false_max_lt_t hlt_max hpl
      exact ⟨fun Q _ => by rw [hrL_new Q]; exact hp1 P.other (heq_other.trans hmax_old.symm),
        fun Tc σc k hc => by dsimp only at hc; rw [hmax_new] at hc; exact hp2 Tc σc k hc⟩
  · have htle_e : c.1.1 ≤ esL.g.epoch P := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne htle hnew)
    have hep_old : (esL.g.accept P vpL' pos).epoch = esL.g.epoch := by
      rw [hacc_ep, Nat.max_eq_left htle_e, Function.update_eq_self]
    have hrP_old : ∀ Q, ((esP.g.accept P vpP' pos).st Q).root = (esP.g.st Q).root := fun Q => by
      dsimp only [GameState.accept, GameState.delete]
      by_cases hQ : Q = P <;> [subst Q; skip] <;>
        simp [Function.update_self, Function.update_of_ne, (hroot_le htle_e).1, *]
    have hrL_old : ∀ Q, ((esL.g.accept P vpL' pos).st Q).root = (esL.g.st Q).root := fun Q => by
      dsimp only [GameState.accept, GameState.delete]
      by_cases hQ : Q = P <;> [subst Q; skip] <;>
        simp [Function.update_self, Function.update_of_ne, (hroot_le htle_e).2.1, *]
    exact syncTopRaw_of_same_epoch_root hs1
      (AuthL11.eraseSt_accept hs1.g_eq P vpP' vpL' pos) hvp_acc hep_old hrP_old hrL_old
      (AuthL11.comp_inv_accept esL.g (2 + Δcka) P vpL' pos hs1.comp_inv) htr_acc hcur_acc htrc_acc id id

theorem syncTopRaw_init
    (prng : PRFPRNG KR Sig I K) (Δcka qep : ℕ) (tL : Option ℕ) (t : ℕ)
    (γA γB : Γ) (ss : SS) (rs : RS) (σP : Option Sig) (σL : Sig)
    (hP0 : PBSt) (sp0 : PRNGGs)
    (hL0 : LBSt)
    (hσ_rel : ∀ s, σP = some s → s = σL) (hge_some : t ≤ 0 → σP = some σL)
    (hlt_props : 0 < t → σP = (if 0 < healEpoch tL then some σL else none) ∧ sp0.σ = σL)
    (hcr0 : hP0.corrRoot = none) (hb0 : sp0.b = true)
    (hcP0 : hP0.cache = fun _ => none) (hlcP0 : hP0.lc = none)
    (hcL0 : hL0.cache = fun _ => none) (hlcL0 : hL0.lc = none)
    (hft0 : ∀ t', t' ≠ t → hP0.fTable t' = hL0.fTable t') (htab0 : sp0.table = hL0.fTable t) :
    SyncTopRaw (M := M) (E := E) prng Δcka qep tL t
      { g := { st := fun P => match P with | .A => (mkParties γA γB σP ss rs).1 | .B => (mkParties γA γB σP ss rs).2, b := false }, h := hP0 } sp0
      { g := { st := fun P => match P with | .A => (mkParties γA γB σL ss rs).1 | .B => (mkParties γA γB σL ss rs).2, b := false }, h := hL0 } := by
  have hnoneL : ∀ e Tc σc k, hL0.cache e = some (Tc, σc, k) → False :=
    fun _ _ _ _ hc => by rw [hcL0] at hc; cases hc
  have hnoneP : ∀ e Tc σp k, hP0.cache e = some (Tc, σp, k) → False :=
    fun _ _ _ _ hc => by rw [hcP0] at hc; cases hc
  refine ⟨rfl, rfl, rfl,
    (fun P => by cases P <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, hσ_rel⟩),
    (fun _ => by rw [hcP0, hcL0]; exact Or.inl ⟨rfl, rfl⟩),
    hft0, htab0, hb0, (fun _ => by simp),
    (fun _ h => nomatch h), (fun _ h => nomatch h),
    (fun _ _ h => by simp at h), (fun _ h => nomatch h),
    (fun _ => by simp), (fun _ h => by simp at h),
    (fun P Q _ => by cases P <;> cases Q <;> rfl),
    (fun _ _ _ _ hc => (hnoneL _ _ _ _ hc).elim),
    (fun _ _ _ _ _ hc => (hnoneP _ _ _ _ hc).elim),
    (fun hcr => by dsimp only at hcr; rw [hcr0] at hcr; cases hcr),
    (fun _ _ hcr => by dsimp only at hcr; rw [hcr0] at hcr; cases hcr),
    (fun P hge => by dsimp only at hge; cases P <;> exact hge_some hge),
    (fun _ _ _ _ _ hc => (hnoneL _ _ _ _ hc).elim),
    (fun P hge hlt his => by
      dsimp only at hge hlt; have hnlt : ¬ (0 < healEpoch tL) := by omega
      cases P <;> simp [mkParties, (hlt_props hlt).1, hnlt] at his),
    (fun _ P hge his => by
      dsimp only at hge; by_cases ht0 : t ≤ 0
      · exact ⟨fun Q _ => by cases Q <;> exact hge_some ht0, fun _ _ _ hc => (hnoneL _ _ _ _ hc).elim⟩
      · have hnlt : ¬ (0 < healEpoch tL) := by omega
        cases P <;> simp [mkParties, (hlt_props (by omega)).1, hnlt] at his),
    (fun P _ => by
      by_cases ht0 : t ≤ 0
      · exact Or.inl (by cases P <;> exact hge_some ht0)
      · obtain ⟨hσP_eq, hsp_σ⟩ := hlt_props (by omega)
        by_cases hltH : 0 < healEpoch tL
        · exact Or.inl (by cases P <;> simp [mkParties, hσP_eq, hltH])
        · exact Or.inr (Or.inr ⟨by cases P <;> simp [mkParties, hσP_eq, hltH], hcr0,
            by cases P <;> exact hsp_σ.symm⟩)),
    (fun _ _ _ hc => (hnoneL _ _ _ _ hc).elim),
    (fun hlt_max _ => ⟨fun P _ => by cases P <;> exact (hlt_props (by simpa using hlt_max)).2.symm,
      fun _ _ _ hc => (hnoneL _ _ _ _ hc).elim⟩),
    (by dsimp only; rw [hlcP0, hlcL0]), (fun _ => hlcP0),
    (fun _ he => by dsimp only at he; rw [hlcL0] at he; cases he)⟩

theorem leComp_transmitEBucket_topGen [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E]
    [Inhabited E] [SampleableType KR] [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ)
    (htH : healEpoch tL ≤ t) (P : Party) (m : M) (r_coins : Option CCoins)
    {esP : EsP'} {sp : PRNGGs} {esL : EsL'}
    (hsync : SyncTopRaw prng Δcka qep tL t esP sp esL)
    (hsync_mode : P.sendsIn (esL.g.epoch P + 1) = true → t ≤ esL.g.epoch P →
      ∀ s₁L, esL.g.epMgmt (2 + Δcka) qep P r_coins.isSome = some s₁L →
        postLeak tL s₁L = true ∨ (esL.g.epoch P = t ∧ (partyPar (Party.senderOf (t + 1)) == par) = false)) :
    LeComp (StepRelTopRaw prng Δcka qep tL t)
      ((simulateQ (pImpl prng)
        ((transmitEBucket (hooksPRNGBucketHybrid cka prng fs Δcka qep tL par t) (2 + Δcka) qep (P, m, r_coins)).run esP)).run sp)
      (simulateQ lImpl
        ((transmitEBucket (hooksLocalBucket cka prng fs Δcka qep tL par) (2 + Δcka) qep (P, m, r_coins)).run esL)) := by
  unfold transmitEBucket; run_simp
  rw [hsync.abortP, hsync.abortL, AuthL11.eraseSt_win hsync.g_eq]
  by_cases habw : (false || esL.g.win) = true
  · run_simp [habw]; exact LeComp.pure (Or.inr ⟨rfl, hsync⟩)
  · simp only [habw, Bool.false_eq_true, ↓reduceIte]
    rcases AuthL11.epMgmt_sync hsync.g_eq (2 + Δcka) qep P r_coins.isSome with ⟨h1, h2⟩ |
      ⟨s₁P, s₁L, h1, h2, hs₁_er, hs₁P_st, hs₁L_st, hs₁_trans, hs₁_ep_fn, hs₁_comp_imp⟩
    · run_simp [h1, h2]; exact LeComp.pure (Or.inr ⟨rfl, hsync⟩)
    · obtain ⟨hs₁_qep, he1_qep⟩ := epMgmt_le_qep hsync.epoch_le_qep h2
      run_simp [h1, h2, hs₁P_st, hs₁L_st, run_liftH]
      have hheq : P.sendsIn (esL.g.epoch P + 1) = true → esL.g.epoch P = esL.g.epoch P.other :=
        AuthL11.epoch_eq_other_of_sendsIn_succ hsync.epoch_le hsync.epoch_sends
      have hpl_back : postLeak tL s₁L = false → postLeak tL esL.g = false := fun hpl_s1 =>
        Bool.eq_false_iff.mpr fun ht => by rw [postLeak_epMgmt ht h2] at hpl_s1; cases hpl_s1
      have hσ_sp : P.sendsIn (esL.g.epoch P + 1) = true → esL.g.epoch P + 1 ≤ t →
          (postLeak tL s₁L = false ∨ resolveCorrRoot esP.h (esL.g.epoch P) (esP.g.st P).root = none) →
          esP.h.corrRoot = none ∧ sp.σ = (esL.g.st P).root := by
        intro hsends he1_le_t hdisj
        have hmax := (AuthL11.max_epoch_eq_of_eq (hheq hsends)).symm
        rcases hdisj with hpl_s1 | hres_none
        · have hpl0 := hpl_back hpl_s1
          have hcr0 := Option.not_isSome_iff_eq_none.mp fun hcr => by rw [hsync.corrRoot_pl hcr] at hpl0; cases hpl0
          exact ⟨hcr0, ((hsync.pl_false_max_lt_t (by omega) hpl0).1 P hmax).symm⟩
        · rcases hsync.root_max P hmax with hrP_some | hcr_max | ⟨_, hcr0, hroot_sp⟩
          · rw [hrP_some, resolveCorrRoot] at hres_none; cases hres_none
          · cases hrP : (esP.g.st P).root with
            | some _ => rw [hrP, resolveCorrRoot] at hres_none; cases hres_none
            | none => simp [hrP, resolveCorrRoot, hcr_max, ← hmax] at hres_none
          · exact ⟨hcr0, hroot_sp.symm⟩
      refine (leComp_vSendBucketGen cka prng fs Δcka qep tL par t htH (eraseSt_postLeak hs₁_er)
        (hsync.vp_rel P) hsync.cache_rel hsync.fTable_ne hsync.table_t hsync.sp_b
        (fun hs => by have := he1_qep hs; omega) (fun _ hcr => postLeak_epMgmt (hsync.corrRoot_pl hcr) h2)
        (fun _ s hres => resolveCorrRoot_eq_of_syncTopRaw hsync P s hres)
        (fun _ hlt_t => hsync.root_ge_t P (by omega))
        (fun hs hlt_t => (hsync_mode hs (by omega) s₁L h2).imp_right fun ⟨he, hp⟩ => ⟨by omega, hp⟩) hσ_sp).bind ?_
      rintro ⟨⟨res_vsP, hP1⟩, sp1⟩ ⟨res_vsL, hL1⟩ hvs
      rcases hvs with hnone | ⟨vpP', vpL', c, hP_eq, hL_eq, hc_hdr, hvp', hc_rel, hb1,
        hft1, htab1, hsends_props, hns_props⟩
      · dsimp only at hnone; subst hnone
        run_simp [abortE]
        exact LeComp.pure_left _ _ fun _ _ => Or.inl rfl
      · dsimp only at hP_eq hL_eq; subst hP_eq hL_eq
        run_simp
        refine LeComp.pure ?_
        have hrec_eq : (⟨⟨P, s₁P.epoch P, s₁P.idx P + 1⟩, m, c⟩ : Record M (Header T × E)) =
            ⟨⟨P, s₁L.epoch P, s₁L.idx P + 1⟩, m, c⟩ := by
          rw [AuthL11.eraseSt_epoch hs₁_er, AuthL11.eraseSt_idx hs₁_er]
        let recL : Record M (Header T × E) := ⟨⟨P, s₁L.epoch P, s₁L.idx P + 1⟩, m, c⟩
        rw [hrec_eq]
        have hs₁_ep : s₁L.epoch P = if P.sendsIn (esL.g.epoch P + 1) then esL.g.epoch P + 1 else esL.g.epoch P := by
          rw [hs₁_ep_fn]; split <;> simp
        have hs₁_ep_other : ∀ Q, Q ≠ P → s₁L.epoch Q = esL.g.epoch Q := fun Q hQ => by
          rw [hs₁_ep_fn]; split <;> simp [Function.update_of_ne hQ]
        have her_rec := AuthL11.eraseSt_record hs₁_er (2 + Δcka) P vpP' vpL' recL false
        have hvp_rec : ∀ Q, RelVPBucket ((s₁L.record (2 + Δcka) P vpL' recL false).epoch Q) Q
            ((s₁P.record (2 + Δcka) P vpP' recL false).st Q) ((s₁L.record (2 + Δcka) P vpL' recL false).st Q) := fun Q => by
          dsimp only [GameState.record]; by_cases hQ : Q = P
          · subst Q; simp only [Function.update_self, hs₁_ep]; exact hvp'
          · simp only [Function.update_of_ne hQ, hs₁_ep_other Q hQ, hs₁P_st, hs₁L_st]; exact hsync.vp_rel Q
        obtain ⟨htr_ep, hcur_ep, htc_ep, hle_ep, hsends_ep⟩ := record_send_core_invs_gen (Δ := 2 + Δcka) (m := m)
          hs₁_trans hs₁L_st hs₁_ep_fn hc_hdr hsync.trans_epoch hsync.vp_curCka hsync.trans_cache
          hsync.epoch_le hsync.epoch_sends
          (fun hs => let ⟨_, _, _, ⟨T', k, hT', _, hcL⟩, _, hcL_o, _, _⟩ := hsends_props hs; ⟨⟨T', k, hT', hcL⟩, hcL_o⟩)
          (fun hns => let ⟨_, _, hhL1, _, _, hcur_eq⟩ := hns_props hns; ⟨congrArg LocalBucketState.cache hhL1, hcur_eq⟩)
        by_cases hsends : P.sendsIn (esL.g.epoch P + 1) = true
        · obtain ⟨hge_some, hpl_f, hpl_t, ⟨T', k, hT', hcP_self, hcL_self⟩, hcP_other, hcL_other,
            hlcP1, hlcL1⟩ := hsends_props hsends
          have heq_other := hheq hsends
          have hmax_old := AuthL11.max_epoch_eq_of_eq heq_other
          have hs₁_ep_eq : s₁L.epoch = Function.update esL.g.epoch P (esL.g.epoch P + 1) := by rw [hs₁_ep_fn]; simp [hsends]
          have hmax_new : max (s₁L.epoch .A) (s₁L.epoch .B) = esL.g.epoch P + 1 := by
            rw [hs₁_ep_eq, AuthL11.max_epoch_update_succ heq_other]
          have hne_Q : ∀ Q, Q ≠ P → esL.g.epoch Q ≠ esL.g.epoch P + 1 := fun Q hQ => by
            rw [party_eq_other_of_ne hQ]; omega
          have hQ_e1 : ∀ Q, s₁L.epoch Q = esL.g.epoch P + 1 → Q = P := fun Q hQ => by
            by_contra hQP; rw [hs₁_ep_other Q hQP] at hQ; exact hne_Q Q hQP hQ
          have hmax_disj : vpP'.root = some vpL'.root ∨
              (hP1.corrRoot = none ∧ vpP'.root = none ∧ vpL'.root = sp1.σ) := by
            by_cases ht_le_e1 : t ≤ esL.g.epoch P + 1
            · exact Or.inl (hge_some ht_le_e1)
            · cases hpl_s1 : postLeak tL s₁L
              · obtain ⟨hcr_n, hlt_fn⟩ := hpl_f hpl_s1; obtain ⟨hvpP_r, hsp_σ⟩ := hlt_fn (by omega)
                by_cases hlt : esL.g.epoch P + 1 < healEpoch tL
                · exact Or.inl (by simp [hvpP_r, hlt])
                · exact Or.inr ⟨hcr_n, by simp [hvpP_r, hlt], hsp_σ.symm⟩
              · exact Or.inl (hpl_t hpl_s1).1
          have hpl_ge_lt : ∀ Q, healEpoch tL ≤ s₁L.epoch Q → s₁L.epoch Q < t →
              ((s₁P.record (2 + Δcka) P vpP' recL false).st Q).root.isSome = true → postLeak tL s₁L = true := by
            intro Q hge hlt his
            cases hpl_s1 : postLeak tL s₁L
            · by_cases hQ : Q = P
              · subst Q; simp only [GameState.record, Function.update_self] at his
                rw [hs₁_ep, hsends] at hge hlt; simp only [↓reduceIte] at hge hlt
                simp [((hpl_f hpl_s1).2 hlt).1, show ¬ (esL.g.epoch P + 1 < healEpoch tL) by omega] at his
              · simp only [GameState.record, Function.update_of_ne hQ, hs₁P_st] at his
                rw [hs₁_ep_other Q hQ] at hge hlt
                have := postLeak_epMgmt (hsync.root_ge_tH_lt_t_pl Q hge hlt his) h2; rw [hpl_s1] at this; cases this
            · rfl
          refine Or.inr ⟨rfl, ⟨hsync.abortP, hsync.abortL, her_rec, hvp_rec, hc_rel, hft1, htab1, hb1,
            hs₁_qep, AuthL11.comp_inv_record s₁L (2 + Δcka) P vpL' _ false rfl (hs₁_comp_imp hsync.comp_inv),
            htr_ep, hcur_ep, htc_ep, hle_ep, hsends_ep, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
            by dsimp only; rw [hlcP1, hlcL1, hsync.lc_eq],
            fun hpl_s1 => by
              dsimp only [GameState.record, postLeak] at hpl_s1 ⊢
              change postLeak tL s₁L = false at hpl_s1
              rw [hlcP1, hpl_s1]; simp only [Bool.false_and]; exact hsync.pl_false_lc_none (hpl_back hpl_s1),
            fun e he => by
              dsimp only at he; rw [hlcL1] at he; split at he
              · injection he with he; subst he; exact hsync.epoch_le_qep P
              · exact hsync.lc_le_qep e he⟩⟩
          · intro Q1 Q2 heq_ep; dsimp only [GameState.record] at heq_ep ⊢
            have : Q1 = Q2 := by
              rw [hs₁_ep_eq] at heq_ep
              cases Q1 <;> cases Q2 <;> cases P <;> simp [Party.other] at heq_other heq_ep ⊢ <;> omega
            subst this; rfl
          · intro Q Tc σc k0 hc_eq; dsimp only [GameState.record] at hc_eq ⊢
            by_cases hQ : Q = P
            · subst Q; simp only [Function.update_self]; rw [hs₁_ep, hsends] at hc_eq
              simp only [↓reduceIte] at hc_eq; rw [hcL_self] at hc_eq; cases hc_eq; rfl
            · simp only [Function.update_of_ne hQ, hs₁L_st]; rw [hs₁_ep_other Q hQ, hcL_other _ (hne_Q Q hQ)] at hc_eq
              exact hsync.cache_rootL Q Tc σc k0 hc_eq
          · intro hcr1_none Q Tc σp k0 hc_eq; dsimp only [GameState.record] at hcr1_none hc_eq ⊢
            have hcr0_none : esP.h.corrRoot = none := by
              cases hpl_s1 : postLeak tL s₁L
              · have hpl0 := hpl_back hpl_s1
                exact Option.not_isSome_iff_eq_none.mp fun hcr => by rw [hsync.corrRoot_pl hcr] at hpl0; cases hpl0
              · rcases (hpl_t hpl_s1).2 with hcr_eq | ⟨hcr0, _⟩
                · exact hcr_eq.symm.trans hcr1_none
                · exact hcr0
            by_cases hQ : Q = P
            · subst Q; simp only [Function.update_self]; rw [hs₁_ep, hsends] at hc_eq
              simp only [↓reduceIte] at hc_eq; rw [hcP_self] at hc_eq; cases hc_eq; rfl
            · simp only [Function.update_of_ne hQ, hs₁P_st]; rw [hs₁_ep_other Q hQ, hcP_other _ (hne_Q Q hQ)] at hc_eq
              exact hsync.cache_rootP_none hcr0_none Q Tc σp k0 hc_eq
          · intro hcr1_some; dsimp only [GameState.record] at hcr1_some ⊢
            cases hpl_s1 : postLeak tL s₁L
            · rw [(hpl_f hpl_s1).1] at hcr1_some; cases hcr1_some
            · exact hpl_s1
          · intro eC σC hcr1_eq; dsimp only [GameState.record] at hcr1_eq ⊢
            have hpl_s1 : postLeak tL s₁L = true := by
              cases hp : postLeak tL s₁L
              · rw [(hpl_f hp).1] at hcr1_eq; cases hcr1_eq
              · rfl
            rw [hmax_new]
            rcases (hpl_t hpl_s1).2 with hcr_eq | ⟨_, hcr_new⟩
            · rw [hcr_eq] at hcr1_eq; obtain ⟨heC_le, heC_root, heC_cache⟩ := hsync.corrRoot_rel eC σC hcr1_eq
              rw [hmax_old] at heC_le
              refine ⟨by omega, fun Q hQ_ep => ?_, fun Tc σl k0 hc => heC_cache Tc σl k0 (hcL_other eC (by omega) ▸ hc)⟩
              have hQP : Q ≠ P := by intro rfl; rw [hs₁_ep, hsends] at hQ_ep; simp at hQ_ep; omega
              simp only [Function.update_of_ne hQP, hs₁L_st]; rw [hs₁_ep_other Q hQP] at hQ_ep; exact heC_root Q hQ_ep
            · rw [hcr_new] at hcr1_eq; cases hcr1_eq
              refine ⟨by omega, fun Q hQ_ep => ?_,
                fun Tc σl k0 hc => (hsync.cache_rootL P Tc σl k0 (hcL_other (esL.g.epoch P) (by omega) ▸ hc)).symm⟩
              have hQP : Q ≠ P := by intro rfl; rw [hs₁_ep, hsends] at hQ_ep; simp at hQ_ep
              simp only [Function.update_of_ne hQP, hs₁L_st]; rw [hs₁_ep_other Q hQP] at hQ_ep; exact hsync.same_epoch_rootL P Q hQ_ep.symm
          · intro Q hge_t; dsimp only [GameState.record] at hge_t ⊢
            by_cases hQ : Q = P
            · subst Q; rw [hs₁_ep, hsends] at hge_t; simp only [↓reduceIte] at hge_t
              simp only [Function.update_self]; exact hge_some hge_t
            · simp only [Function.update_of_ne hQ, hs₁P_st, hs₁L_st]; rw [hs₁_ep_other Q hQ] at hge_t; exact hsync.root_ge_t Q hge_t
          · intro e' hge_t Tc σc k0 hc_eq; dsimp only at hc_eq ⊢
            by_cases he' : e' = esL.g.epoch P + 1
            · subst he'; rw [hcL_self] at hc_eq; cases hc_eq; exact ⟨k, by rw [hcP_self, hge_some hge_t]⟩
            · rw [hcL_other e' he'] at hc_eq; rw [hcP_other e' he']; exact hsync.cache_ge_t e' hge_t Tc σc k0 hc_eq
          · exact hpl_ge_lt
          · intro hcr1_none Q0 hge his; dsimp only [GameState.record] at hcr1_none hge his ⊢
            have hvpP_some : vpP'.root = some vpL'.root := by
              by_cases ht_le_e1 : t ≤ esL.g.epoch P + 1
              · exact hge_some ht_le_e1
              · have hQ0_lt : s₁L.epoch Q0 < t := by
                  by_cases hQ0 : Q0 = P
                  · subst Q0; rw [hs₁_ep, hsends]; simp; omega
                  · rw [hs₁_ep_other Q0 hQ0, party_eq_other_of_ne hQ0]; omega
                exact (hpl_t (hpl_ge_lt Q0 hge hQ0_lt his)).1
            rw [hmax_new]
            refine ⟨fun Q hQ => by rw [hQ_e1 Q hQ]; simp only [Function.update_self]; exact hvpP_some,
              fun Tc σl k0 hc => by rw [hcL_self] at hc; cases hc; exact ⟨k, by rw [hcP_self, hvpP_some]⟩⟩
          · intro Q hQ_max; dsimp only [GameState.record] at hQ_max ⊢
            rw [hmax_new] at hQ_max ⊢; rw [hQ_e1 Q hQ_max]; simp only [Function.update_self]
            rcases hmax_disj with h | ⟨hcr_n, hnone, hσ⟩
            · exact Or.inl h
            · exact Or.inr (Or.inr ⟨hnone, hcr_n, hσ⟩)
          · intro Tc σc k0 hc_max; dsimp only [GameState.record] at hc_max ⊢
            rw [hmax_new] at hc_max ⊢; rw [hcL_self] at hc_max; cases hc_max
            rcases hmax_disj with h | ⟨hcr_n, _, hσ⟩
            · exact Or.inl ⟨k, by rw [hcP_self, h]⟩
            · exact Or.inr (Or.inr ⟨hcr_n, hσ⟩)
          · intro hlt_max hpl_s1; dsimp only [GameState.record] at hlt_max hpl_s1; rw [hmax_new] at hlt_max
            have hsp_σ := ((hpl_f hpl_s1).2 hlt_max).2
            refine ⟨fun Q hQ => by dsimp only [GameState.record] at hQ ⊢; rw [hmax_new] at hQ; rw [hQ_e1 Q hQ]; simp only [Function.update_self]; exact hsp_σ.symm,
              fun Tc σc k0 hc => by dsimp only [GameState.record] at hc; rw [hmax_new, hcL_self] at hc; cases hc; exact hsp_σ.symm⟩
        · have hns : P.sendsIn (esL.g.epoch P + 1) = false := Bool.eq_false_iff.mpr hsends
          obtain ⟨hhP1, hsp_eq, hhL1, hvpP_r, hvpL_r, _⟩ := hns_props hns
          dsimp only at hhP1 hsp_eq hhL1; subst hhP1 hsp_eq hhL1
          have hs₁L_eq : s₁L = esL.g := epMgmt_eq_of_sendsIn_false hns h2; subst hs₁L_eq
          have hrP_rec : ∀ Q, ((s₁P.record (2 + Δcka) P vpP' recL false).st Q).root = (esP.g.st Q).root := fun Q => by
            dsimp only [GameState.record]; by_cases hQ : Q = P <;> [subst Q; skip] <;> simp [*]
          have hrL_rec : ∀ Q, ((esL.g.record (2 + Δcka) P vpL' recL false).st Q).root = (esL.g.st Q).root := fun Q => by
            dsimp only [GameState.record]; by_cases hQ : Q = P <;> [subst Q; skip] <;> simp [*]
          exact Or.inr ⟨rfl, syncTopRaw_of_same_epoch_root hsync her_rec hvp_rec rfl hrP_rec hrL_rec
            (AuthL11.comp_inv_record esL.g (2 + Δcka) P vpL' _ false rfl (hs₁_comp_imp hsync.comp_inv))
            htr_ep hcur_ep htc_ep id id⟩

private theorem inTransit_some_mem [DecidableEq T] [DecidableEq M] [DecidableEq E]
    {St : Type} {g : SM.GameState St M (Header T × E)} {P : Party} {c : Header T × E} {r : Record M (Header T × E)}
    (htr : g.inTransit P c = some r) : r ∈ g.trans ∧ r.pos.sender = P ∧ r.ct = c := by
  unfold GameState.inTransit at htr
  have hfind := List.find?_some htr
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hfind
  exact ⟨List.mem_of_find?_eq_some htr, hfind.1, hfind.2⟩

theorem leComp_deliverE_topGen [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E]
    [SampleableType KR] [SampleableType I] [SampleableType K]
    (prng : PRFPRNG KR Sig I K) (fs : FSAEADScheme K SS RS (Header T) M E)
    (Δcka qep : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ)
    {hkP : HooksP'} {hkL : HooksL'}
    (arg : Party × (Header T × E))
    {esP : EsP'} {sp : PRNGGs} {esL : EsL'}
    (hsync : SyncTopRaw prng Δcka qep tL t esP sp esL)
    (hcommitP : ∀ s P old new pos es, (commitE hkP s P old new pos).run es = pure (some (s.accept P new pos), es))
    (hcommitL : ∀ s P old new pos es, (commitE hkL s P old new pos).run es = pure (some (s.accept P new pos), es))
    (hvRecv : ∀ r, LeComp (VRecvRelBucketGen t (esL.g.epoch arg.1) arg.1 arg.2
        (esP.g.st arg.1) (esL.g.st arg.1) esP.h sp esL.h)
      ((simulateQ (pImpl prng) ((vRecv hkP esP.g arg.1 (esP.g.st arg.1) arg.2 (some r)).run esP.h)).run sp)
      (simulateQ lImpl ((vRecv hkL esL.g arg.1 (esL.g.st arg.1) arg.2 (some r)).run esL.h))) :
    LeComp (StepRelTopRaw prng Δcka qep tL t)
      ((simulateQ (pImpl prng) ((deliverE hkP fs.maxSkip (bucketAuthCfg Δcka tL par) arg).run esP)).run sp)
      (simulateQ lImpl ((deliverE hkL fs.maxSkip (bucketAuthCfg Δcka tL par) arg).run esL)) := by
  rcases arg with ⟨P, c⟩; unfold deliverE; run_simp
  rw [hsync.abortP, hsync.abortL, AuthL11.eraseSt_win hsync.g_eq, AuthL11.eraseSt_inTransit hsync.g_eq]
  by_cases habw : (false || esL.g.win) = true
  · run_simp [habw]; exact LeComp.pure (Or.inr ⟨rfl, hsync⟩)
  · simp only [habw, Bool.false_eq_true, ↓reduceIte]
    cases htr : esL.g.inTransit P.other c with
    | none => run_simp; exact LeComp.pure (Or.inr ⟨rfl, hsync⟩)
    | some r =>
      obtain ⟨hrmem, hrsender, hrct⟩ := inTransit_some_mem htr
      have hdw : (bucketAuthCfg Δcka tL par : SM.Config M).deliverWin = false := rfl
      run_simp [hdw, Bool.false_and, run_liftH]
      refine (hvRecv r).bind ?_
      rintro ⟨⟨res_vrP, hP1⟩, sp1⟩ ⟨res_vrL, hL1⟩ hvr
      rcases hvr with hnone | ⟨hP_none, hL_none, hcP1, hcr1, hlcP1, hcL1, hlcL1, hb1, hσ1, hft1, htab1⟩ |
        ⟨vpP', vpL', i', m', hP_some, hL_some, htle, hns, hvp', hcP1, hcr1, hlcP1, hcL1, hlcL1, hb1, hσ1,
          hft1, htab1, hroot_le, hnew_hit⟩
      · dsimp only at hnone; subst hnone
        run_simp [abortE]
        exact LeComp.pure_left _ _ fun _ _ => Or.inl rfl
      · dsimp only at hP_none hL_none; subst hP_none hL_none
        run_simp
        exact LeComp.pure (Or.inr ⟨rfl, syncTopRaw_h_step hsync hcP1 hcr1 hlcP1 hcL1 hlcL1 hb1 hσ1 hft1 htab1⟩)
      · dsimp only at hP_some hL_some; subst hP_some hL_some
        run_simp [hcommitP, hcommitL]
        rw [AuthL11.eraseSt_chall hsync.g_eq]
        have hr_ep := hsync.trans_epoch r hrmem
        have hr_pos_ep : r.pos.epoch = c.1.1 := by rw [← hr_ep.2, hrct]
        exact LeComp.pure (Or.inr ⟨rfl,
          syncTopRaw_of_vRecv_accept hsync hr_pos_ep htle hns hvp'
            hcP1 hcr1 hlcP1 hcL1 hlcL1 hb1 hσ1 hft1 htab1 hroot_le hnew_hit fun hnew =>
              ⟨by rw [← hr_pos_ep, ← hrsender]; exact hr_ep.1, fun tn0 htn0 => by
                rw [← hnew, ← hr_pos_ep]; exact hsync.trans_cache r hrmem (by omega) tn0 (hrct.symm ▸ htn0)⟩⟩)

private def injPostStep {ι : Type} {sp : OracleSpec ι} {HSig HSt : Type}
    [DecidableEq T] [DecidableEq M] [DecidableEq E]
    (hk : Hooks sp HSt Γ T Sig SS RS M E CCoins Γ HSig SS RS)
    (Δ : ℕ) (cfg : SM.Config M) (badEp : ℕ → Prop) [DecidablePred badEp]
    (g : Ctx Γ T HSig SS RS M E) (P : Party)
    (vp : VP Γ T HSig SS RS) (t' i' : ℕ) (m' : M) :
    EM sp Γ T HSig SS RS M E HSt (Option (RecvResult M)) :=
  if badEp t' then pure (some .rejected)
  else if g.trivial Δ ⟨P.other, t', i'⟩ then
    commitE hk g P (g.st P) vp ⟨P.other, t', i'⟩ >>= fun
      | none => pure none
      | some s₁ => do modify fun es => { es with g := s₁ }; pure (some (.accepted t' i' (some m')))
  else if cfg.injectFull t' then
    do modify fun es => { es with g := { es.g with win := true } }; pure (some .rejected)
  else pure (some .rejected)

private theorem leComp_vRecv_injPost_topGen [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E]
    [SampleableType KR] [SampleableType I] [SampleableType K]
    (prng : PRFPRNG KR Sig I K) (Δcka qep : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ)
    {hkP : HooksP'} {hkL : HooksL'}
    (P : Party) (c : Header T × E) (badEp : ℕ → Prop) [DecidablePred badEp]
    {esP : EsP'} {sp : PRNGGs} {esL : EsL'}
    {kP : Option (Option (VPP' × ℕ × ℕ × M)) →
      EM (PRFPRNG.spec Sig I K) Γ T (Option Sig) SS RS M E (PBSt) (Option (RecvResult M))}
    {kL : Option (Option (VPL' × ℕ × ℕ × M)) →
      EM AuthL11.nilSpec Γ T Sig SS RS M E (LBSt) (Option (RecvResult M))}
    (hsync : SyncTopRaw prng Δcka qep tL t esP sp esL)
    (hcommitP : ∀ s P old new pos es, (commitE hkP s P old new pos).run es = pure (some (s.accept P new pos), es))
    (hcommitL : ∀ s P old new pos es, (commitE hkL s P old new pos).run es = pure (some (s.accept P new pos), es))
    (hvRecv : LeComp (VRecvRelBucketGen t (esL.g.epoch P) P c (esP.g.st P) (esL.g.st P) esP.h sp esL.h)
      ((simulateQ (pImpl prng) ((vRecv hkP esP.g P (esP.g.st P) c none).run esP.h)).run sp)
      (simulateQ lImpl ((vRecv hkL esL.g P (esL.g.st P) c none).run esL.h)))
    (hk_none : kP none = (do abortE; pure none))
    (hk_rej : kP (some none) = pure (some .rejected) ∧ kL (some none) = pure (some .rejected))
    (hk_some : ∀ vpP vpL t' i' m',
      kP (some (some (vpP, t', i', m'))) = injPostStep hkP (2 + Δcka) (bucketAuthCfg Δcka tL par) badEp esP.g P vpP t' i' m' ∧
      kL (some (some (vpL, t', i', m'))) = injPostStep hkL (2 + Δcka) (bucketAuthCfg Δcka tL par) badEp esL.g P vpL t' i' m')
    (hnew_other : ∀ i', ¬ badEp c.1.1 → esL.g.trivial (2 + Δcka) ⟨P.other, c.1.1, i'⟩ = true →
      c.1.1 = esL.g.epoch P + 1 →
      c.1.1 ≤ esL.g.epoch P.other ∧
        ∀ tn0, c.1.2 = some tn0 → ∃ σc kc, esL.h.cache (esL.g.epoch P + 1) = some (tn0, σc, kc)) :
    LeComp (StepRelTopRaw prng Δcka qep tL t)
      ((simulateQ (pImpl prng) ((liftH (vRecv hkP esP.g P (esP.g.st P) c none) >>= kP).run esP)).run sp)
      (simulateQ lImpl ((liftH (vRecv hkL esL.g P (esL.g.st P) c none) >>= kL).run esL)) := by
  run_simp [run_liftH]
  refine hvRecv.bind ?_
  rintro ⟨⟨res_vrP, hP1⟩, sp1⟩ ⟨res_vrL, hL1⟩
    (hnone | ⟨hP_none, hL_none, hcP1, hcr1, hlcP1, hcL1, hlcL1, hb1, hσ1, hft1, htab1⟩ |
     ⟨vpP', vpL', i', m', hP_some, hL_some, htle, hns, hvp', hcP1, hcr1, hlcP1, hcL1, hlcL1, hb1, hσ1,
      hft1, htab1, hroot_le, hnew_hit⟩)
  · dsimp only at hnone; subst hnone
    run_simp [hk_none, abortE]
    exact LeComp.pure_left _ _ fun _ _ => Or.inl rfl
  · dsimp only at hP_none hL_none; subst hP_none hL_none
    run_simp [hk_rej.1, hk_rej.2]
    exact LeComp.pure (Or.inr ⟨rfl, syncTopRaw_h_step hsync hcP1 hcr1 hlcP1 hcL1 hlcL1 hb1 hσ1 hft1 htab1⟩)
  · dsimp only at hP_some hL_some; subst hP_some hL_some
    run_simp
    rw [(hk_some vpP' vpL' c.1.1 i' m').1, (hk_some vpP' vpL' c.1.1 i' m').2]
    dsimp only [injPostStep]
    have hs1 := syncTopRaw_h_step hsync hcP1 hcr1 hlcP1 hcL1 hlcL1 hb1 hσ1 hft1 htab1
    by_cases hbad : badEp c.1.1
    · run_simp [hbad]; exact LeComp.pure (Or.inr ⟨rfl, hs1⟩)
    · simp only [hbad, ↓reduceIte]; rw [AuthL11.eraseSt_trivial hsync.g_eq]
      by_cases htriv : esL.g.trivial (2 + Δcka) ⟨P.other, c.1.1, i'⟩ = true
      · run_simp [htriv, hcommitP, hcommitL]
        exact LeComp.pure (Or.inr ⟨rfl,
          syncTopRaw_of_vRecv_accept hsync rfl htle hns hvp' hcP1 hcr1 hlcP1 hcL1 hlcL1 hb1 hσ1 hft1 htab1
            hroot_le hnew_hit (hnew_other i' hbad htriv)⟩)
      · simp only [htriv, Bool.false_eq_true, ↓reduceIte]
        by_cases hfull : (bucketAuthCfg Δcka tL par : SM.Config M).injectFull c.1.1 = true
        · run_simp [hfull]
          exact LeComp.pure (Or.inr ⟨rfl, syncTopRaw_set_win hs1⟩)
        · run_simp [hfull]
          exact LeComp.pure (Or.inr ⟨rfl, hs1⟩)

theorem leComp_injectE_topGen [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E]
    [SampleableType KR] [SampleableType I] [SampleableType K]
    (prng : PRFPRNG KR Sig I K) (Δcka qep : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ)
    {hkP : HooksP'} {hkL : HooksL'}
    (arg : Party × (Header T × E))
    {esP : EsP'} {sp : PRNGGs} {esL : EsL'}
    (hsync : SyncTopRaw prng Δcka qep tL t esP sp esL)
    (hcommitP : ∀ s P old new pos es, (commitE hkP s P old new pos).run es = pure (some (s.accept P new pos), es))
    (hcommitL : ∀ s P old new pos es, (commitE hkL s P old new pos).run es = pure (some (s.accept P new pos), es))
    (hvRecv : LeComp (VRecvRelBucketGen t (esL.g.epoch arg.1) arg.1 arg.2
        (esP.g.st arg.1) (esL.g.st arg.1) esP.h sp esL.h)
      ((simulateQ (pImpl prng) ((vRecv hkP esP.g arg.1 (esP.g.st arg.1) arg.2 none).run esP.h)).run sp)
      (simulateQ lImpl ((vRecv hkL esL.g arg.1 (esL.g.st arg.1) arg.2 none).run esL.h))) :
    LeComp (StepRelTopRaw prng Δcka qep tL t)
      ((simulateQ (pImpl prng) ((injectE hkP (2 + Δcka) qep (bucketAuthCfg Δcka tL par) arg).run esP)).run sp)
      (simulateQ lImpl ((injectE hkL (2 + Δcka) qep (bucketAuthCfg Δcka tL par) arg).run esL)) := by
  rcases arg with ⟨P, c⟩; unfold injectE; dsimp only
  rw [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_bind, StateT.run_get, pure_bind]
  rw [hsync.abortP, hsync.abortL, AuthL11.eraseSt_win hsync.g_eq,
    AuthL11.eraseSt_inTransit hsync.g_eq, AuthL11.eraseSt_safeInj hsync.g_eq]
  by_cases hguard : (false || esL.g.win || (esL.g.inTransit P.other c).isSome || !esL.g.safeInj (2 + Δcka)) = true
  · run_simp [hguard]; exact LeComp.pure (Or.inr ⟨rfl, hsync⟩)
  · simp only [hguard, Bool.false_eq_true, ↓reduceIte]
    have hsafe : esL.g.safeInj (2 + Δcka) = true := by
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hguard; exact Bool.eq_true_of_not_eq_false hguard.2
    exact leComp_vRecv_injPost_topGen prng Δcka qep tL par t P c (fun t' => qep + 1 < t') hsync hcommitP hcommitL
      hvRecv rfl ⟨rfl, rfl⟩ (fun _ _ _ _ _ => ⟨by dsimp [injPostStep]; split_ifs <;> first | rfl | (congr 1; funext x; cases x <;> rfl),
       by dsimp [injPostStep]; split_ifs <;> first | rfl | (congr 1; funext x; cases x <;> rfl)⟩) fun i' _ htriv heq =>
      False.elim (by rw [heq, AuthL11.trivial_false_of_safeInj esL.g (2 + Δcka) P i' hsafe hsync.comp_inv] at htriv; cases htriv)

theorem leComp_deliverForgeE_topGen [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E]
    [Inhabited E] [SampleableType KR] [SampleableType I] [SampleableType K]
    (prng : PRFPRNG KR Sig I K) (Δcka qep : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ)
    {hkP : HooksP'} {hkL : HooksL'}
    (arg : Party × (Header T × E) × (Header T × E))
    {esP : EsP'} {sp : PRNGGs} {esL : EsL'}
    (hsync : SyncTopRaw prng Δcka qep tL t esP sp esL)
    (hcommitP : ∀ s P old new pos es, (commitE hkP s P old new pos).run es = pure (some (s.accept P new pos), es))
    (hcommitL : ∀ s P old new pos es, (commitE hkL s P old new pos).run es = pure (some (s.accept P new pos), es))
    (hvRecv : LeComp (VRecvRelBucketGen t (esL.g.epoch arg.1) arg.1 arg.2.2
        (esP.g.st arg.1) (esL.g.st arg.1) esP.h sp esL.h)
      ((simulateQ (pImpl prng) ((vRecv hkP esP.g arg.1 (esP.g.st arg.1) arg.2.2 none).run esP.h)).run sp)
      (simulateQ lImpl ((vRecv hkL esL.g arg.1 (esL.g.st arg.1) arg.2.2 none).run esL.h))) :
    LeComp (StepRelTopRaw prng Δcka qep tL t)
      ((simulateQ (pImpl prng) ((deliverForgeE hkP (2 + Δcka) qep (bucketAuthCfg Δcka tL par) arg).run esP)).run sp)
      (simulateQ lImpl ((deliverForgeE hkL (2 + Δcka) qep (bucketAuthCfg Δcka tL par) arg).run esL)) := by
  rcases arg with ⟨P, c, c'⟩; unfold deliverForgeE; dsimp only
  rw [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_bind, StateT.run_get, pure_bind]
  rw [hsync.abortP, hsync.abortL, AuthL11.eraseSt_win hsync.g_eq,
    AuthL11.eraseSt_inTransit hsync.g_eq, AuthL11.eraseSt_comp hsync.g_eq]
  by_cases habw : (false || esL.g.win) = true
  · run_simp [habw]; exact LeComp.pure (Or.inr ⟨rfl, hsync⟩)
  · simp only [habw, Bool.false_eq_true, ↓reduceIte]
    cases htr : esL.g.inTransit P.other c with
    | none => run_simp; exact LeComp.pure (Or.inr ⟨rfl, hsync⟩)
    | some r =>
      rw [AuthL11.eraseSt_inTransit hsync.g_eq]
      by_cases hrej : ((esL.g.inTransit P.other c').isSome || esL.g.comp.contains r.pos || (c.1 != c'.1)) = true
      · run_simp [hrej]; exact LeComp.pure (Or.inr ⟨rfl, hsync⟩)
      · simp only [hrej, Bool.false_eq_true, ↓reduceIte]
        have hhdr_eq : c.1 = c'.1 := by
          simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hrej; exact hrej.2
        obtain ⟨hrmem, hrsender, hrct⟩ := inTransit_some_mem htr
        exact leComp_vRecv_injPost_topGen prng Δcka qep tL par t P c'
          (fun t' => (decide (qep + 1 < t') || (t' != r.pos.epoch)) = true) hsync hcommitP hcommitL hvRecv
          rfl ⟨rfl, rfl⟩ (fun _ _ _ _ _ => ⟨by dsimp [injPostStep]; split_ifs <;> first | rfl | (congr 1; funext x; cases x <;> rfl),
       by dsimp [injPostStep]; split_ifs <;> first | rfl | (congr 1; funext x; cases x <;> rfl)⟩)
          fun _ hbad _ hnew =>
            have hr_ep := hsync.trans_epoch r hrmem
            have hc'_ep : c'.1.1 = r.pos.epoch := by
              simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hbad; exact hbad.2
            ⟨by rw [hc'_ep, ← hrsender]; exact hr_ep.1, fun tn0 htn0 => by
              rw [← hnew, hc'_ep]; exact hsync.trans_cache r hrmem (by omega) tn0 (by rw [hrct, hhdr_eq]; exact htn0)⟩

/-! ### `ForgedHdr` Top-Step Coupling (`t = qep + 1`, `b = true`) -/

private theorem isHonestHdr_eq_of_relCacheBucket [DecidableEq T]
    {hP : PBSt} {hL : LBSt}
    (hc : ∀ e, RelCacheBucket (hP.cache e) (hL.cache e)) (hdr : Header T) :
    isHonestHdrPRNGBucket hP hdr = isHonestHdrLocalBucket hL hdr := by
  unfold isHonestHdrPRNGBucket isHonestHdrLocalBucket
  rcases hc hdr.1 with ⟨hcP, hcL⟩ | ⟨_, _, _, _, hcP, hcL, _⟩ <;> cases hdr.2 <;> simp [hcP, hcL]

private theorem leComp_corrEPaperBucket_forgedTop [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E]
    [SampleableType KR] [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep : ℕ) (tL : Option ℕ) (par : Bool) (P : Party)
    {esP : EsP'} {sp : PRNGGs} {esL : EsL'}
    (hsync : SyncTopRaw prng Δcka qep tL (qep + 1) esP sp esL) :
    LeComp (StepRelTopRaw prng Δcka qep tL (qep + 1))
      ((simulateQ (pImpl prng)
        ((corrEPaperBucket (hooksPRNGBucketForgedHdr cka prng fs Δcka qep tL par (qep + 1)) P).run esP)).run sp)
      (simulateQ lImpl
        ((corrEPaperBucket (hooksLocalBucketForgedHdr cka prng fs Δcka qep tL par) P).run esL)) := by
  unfold corrEPaperBucket; run_simp
  rw [hsync.abortP, hsync.abortL, AuthL11.eraseSt_win hsync.g_eq, AuthL11.eraseSt_corrAllowedPaper hsync.g_eq P]
  by_cases hguard : (false || esL.g.win || !esL.g.corrAllowedPaper P) = true
  · run_simp [hguard]; exact LeComp.pure (Or.inr ⟨rfl, hsync⟩)
  · simp only [hguard, Bool.false_eq_true, ↓reduceIte]
    have hvp := hsync.vp_rel P
    have hps_eq : realParty (esP.g.st P) (esP.g.st P).γ (esL.g.st P).root (esP.g.st P).vS (esP.g.st P).vR =
        realParty (esL.g.st P) (esL.g.st P).γ (esL.g.st P).root (esL.g.st P).vS (esL.g.st P).vR := by
      dsimp only [realParty]
      rw [hvp.id_P, hvp.id_L, hvp.γ_eq, hvp.Tcur_eq, hvp.tcur_P, hvp.tcur_L, hvp.vS_eq, funext hvp.vR_eq]
    run_simp [run_liftH, hooksPRNGBucketForgedHdr, hooksPRNGBucketForgedHdrGen, hooksLocalBucketForgedHdr]
    rw [hvp.tcur_P, hvp.tcur_L, AuthL11.eraseSt_epoch hsync.g_eq]
    by_cases hlt_abort : (!(decide (esL.g.epoch P < healEpoch tL)) ||
        !(decide (max (esL.g.epoch .A) (esL.g.epoch .B) < healEpoch tL))) = true
    · run_simp [hlt_abort, abortE]
      exact LeComp.pure_left _ _ fun _ _ => Or.inl rfl
    · simp only [hlt_abort, Bool.false_eq_true, ↓reduceIte]
      cases hrP : (esP.g.st P).root with
      | none =>
        run_simp [abortE]
        exact LeComp.pure_left _ _ fun _ _ => Or.inl rfl
      | some σ =>
        have hσ_eq := hvp.root_eq σ hrP; subst hσ_eq
        run_simp
        have hpl_back : postLeak tL (esL.g.afterCorr P) = false → postLeak tL esL.g = false := fun hpl =>
          Bool.eq_false_iff.mpr fun ht => by rw [postLeak_afterCorr_mono ht] at hpl; cases hpl
        exact LeComp.pure (Or.inr ⟨congrArg some hps_eq,
          syncTopRaw_of_same_epoch_root hsync (AuthL11.eraseSt_afterCorr hsync.g_eq P) hsync.vp_rel
            rfl (fun _ => rfl) (fun _ => rfl)
            (AuthL11.comp_inv_afterCorr esL.g (2 + Δcka) (by omega) P
              (fun r hr => (hsync.trans_epoch r hr).1) hsync.comp_inv)
            hsync.trans_epoch hsync.vp_curCka hsync.trans_cache postLeak_afterCorr_mono hpl_back⟩)

private theorem leComp_implEDFPaperBucketRaw_forgedTop
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K) (fs : FSAEADScheme K SS RS (Header T) M E)
    (Δcka qep : ℕ) (tL : Option ℕ) (par : Bool) (htH : healEpoch tL ≤ qep + 1)
    (q : (SMSpDF).Domain)
    {esP : EsP'} {sp : PRNGGs} {esL : EsL'}
    (hsync : SyncTopRaw prng Δcka qep tL (qep + 1) esP sp esL) :
    LeComp (StepRelTopRaw prng Δcka qep tL (qep + 1))
      ((simulateQ (pImpl prng) ((implEDFPaperBucketRaw
        (hooksPRNGBucketForgedHdr cka prng fs Δcka qep tL par (qep + 1))
        (2 + Δcka) qep fs.maxSkip (bucketAuthCfg Δcka tL par) q).run esP)).run sp)
      (simulateQ lImpl ((implEDFPaperBucketRaw
        (hooksLocalBucketForgedHdr cka prng fs Δcka qep tL par)
        (2 + Δcka) qep fs.maxSkip (bucketAuthCfg Δcka tL par) q).run esL)) := by
  have hvRecv_forged : ∀ (P : Party) (c : Header T × E) (rec : Option (SM.Record M (Header T × E))),
      LeComp (VRecvRelBucketGen (qep + 1) (esL.g.epoch P) P c (esP.g.st P) (esL.g.st P) esP.h sp esL.h)
        ((simulateQ (pImpl prng) ((vRecv (hooksPRNGBucketHybrid cka prng fs Δcka qep tL par (qep + 1))
          esP.g P (esP.g.st P) c rec).run esP.h)).run sp)
        (simulateQ lImpl ((vRecv (hooksLocalBucket cka prng fs Δcka qep tL par)
          esL.g P (esL.g.st P) c rec).run esL.h)) := fun P c rec =>
    leComp_vRecvBucketGen prng fs (qep + 1) (fun _ => rfl) (fun _ => rfl)
      (hsync.vp_rel P) hsync.fTable_ne hsync.table_t hsync.sp_b fun _ _ _ =>
      leComp_startRecvBucketForged cka prng fs Δcka qep tL par (eraseSt_postLeak hsync.g_eq)
        (hsync.vp_rel P) hsync.cache_rel hsync.fTable_ne hsync.table_t hsync.sp_b (hsync.epoch_le_qep P)
        hsync.corrRoot_pl (fun eC σC hcr => (hsync.corrRoot_rel eC σC hcr).2.2)
        (fun _ s hres => resolveCorrRoot_eq_of_syncTopRaw hsync P s hres)
        (fun hpl0 heq_qep => by
          have hA := hsync.epoch_le_qep .A; have hB := hsync.epoch_le_qep .B
          have hmax : esL.g.epoch P = max (esL.g.epoch .A) (esL.g.epoch .B) := by cases P <;> omega
          exact ((hsync.pl_false_max_lt_t (by omega) hpl0).1 P hmax).symm)
  have hcomL : ∀ s P old new pos es,
      (commitE (hooksLocalBucket cka prng fs Δcka qep tL par) s P old new pos).run es =
        pure (some (s.accept P new pos), es) := fun _ _ _ _ _ _ => by simp [commitE, hooksLocalBucket]
  rcases q with n | (((((⟨P, m, r_coins⟩ | _) | arg) | arg) | P) | df)
  · simp [implEDFPaperBucketRaw, coinsE, pImpl, lImpl, StateT.run_lift,
      simulateQ_bind, simulateQ_query, map_eq_bind_pure_comp, bind_assoc]
    exact LeComp.sample_bind _ fun _ _ => LeComp.pure (Or.inr ⟨rfl, hsync⟩)
  · exact leComp_transmitEBucket_topGen cka prng fs Δcka qep tL par (qep + 1) htH P m r_coins hsync
      (fun _ hle => absurd (hsync.epoch_le_qep P) (by omega))
  · run_simp [implEDFPaperBucketRaw, QueryImpl.add_apply, challEBucket]
    exact LeComp.pure (Or.inr ⟨rfl, hsync⟩)
  · exact leComp_deliverE_topGen prng fs Δcka qep tL par (qep + 1) arg hsync
      (run_commitE_PRNGBucket cka prng fs Δcka qep tL par (qep + 1)) hcomL (fun r => hvRecv_forged arg.1 arg.2 (some r))
  · exact leComp_injectE_topGen prng Δcka qep tL par (qep + 1) arg hsync
      (run_commitE_PRNGBucket cka prng fs Δcka qep tL par (qep + 1)) hcomL (hvRecv_forged arg.1 arg.2 none)
  · exact leComp_corrEPaperBucket_forgedTop cka prng fs Δcka qep tL par P hsync
  · exact leComp_deliverForgeE_topGen prng Δcka qep tL par (qep + 1) df hsync
      (run_commitE_PRNGBucket cka prng fs Δcka qep tL par (qep + 1)) hcomL (hvRecv_forged df.1 df.2.2 none)

/-- When `es.abort = true ∨ es.g.win = true`, `implEDFPaperBucketRaw` leaves `es` unchanged. -/
theorem implEDFPaperBucketRaw_state_eq_of_abort_or_win
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType I] [SampleableType K]
    (prng : PRFPRNG KR Sig I K) {HSig HSt : Type}
    (hk : Hooks (PRFPRNG.spec Sig I K) HSt Γ T Sig SS RS M E CCoins Γ HSig SS RS)
    (Δ qep maxSkip : ℕ) (cfg : SM.Config M)
    (q : (SMSpDF).Domain)
    (es : EState (VP Γ T HSig SS RS) M (Header T × E) HSt) (sp : PRNGGs)
    (haw : es.abort = true ∨ es.g.win = true) :
    ∀ r ∈ support ((simulateQ (pImpl prng)
      ((implEDFPaperBucketRaw hk Δ qep maxSkip cfg q).run es)).run sp), r.1.2 = es := by
  intro r hr
  rcases q with n | (((((⟨P, m, rc⟩ | arg) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩)
  · simp [implEDFPaperBucketRaw, coinsE, pImpl, StateT.run_lift, simulateQ_bind,
      simulateQ_query, map_eq_bind_pure_comp, bind_assoc] at hr
    rcases hr with ⟨_, _, rfl⟩; rfl
  · rcases haw with h | h <;>
      (simp [implEDFPaperBucketRaw, QueryImpl.add_apply, transmitEBucket, h] at hr; rcases hr with rfl; rfl)
  · simp [implEDFPaperBucketRaw, QueryImpl.add_apply, challEBucket] at hr; rcases hr with rfl; rfl
  · rcases haw with h | h <;>
      (simp [implEDFPaperBucketRaw, QueryImpl.add_apply, deliverE, h] at hr; rcases hr with rfl; rfl)
  · rcases haw with h | h <;>
      (simp [implEDFPaperBucketRaw, QueryImpl.add_apply, injectE, h] at hr; rcases hr with rfl; rfl)
  · rcases haw with h | h <;>
      (simp [implEDFPaperBucketRaw, QueryImpl.add_apply, corrEPaperBucket, h] at hr; rcases hr with rfl; rfl)
  · rcases haw with h | h <;>
      (simp [implEDFPaperBucketRaw, QueryImpl.add_apply, deliverForgeE, h] at hr; rcases hr with rfl; rfl)

/-- When `st.1.abort = true ∨ st.1.g.win = true`, `implEDFPaperBucketMode` leaves `st` unchanged. -/
theorem implEDFPaperBucketMode_state_eq_of_abort_or_win
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType I] [SampleableType K]
    (prng : PRFPRNG KR Sig I K) {HSig HSt : Type}
    (hk : Hooks (PRFPRNG.spec Sig I K) HSt Γ T Sig SS RS M E CCoins Γ HSig SS RS)
    (Δ qep maxSkip : ℕ) (cfg : SM.Config M) (isMain : Bool) (isHonest : HSt → Header T → Bool)
    (q : (SMSpDF).Domain)
    (st : EState (VP Γ T HSig SS RS) M (Header T × E) HSt × Option ℕ) (sp : PRNGGs)
    (haw : st.1.abort = true ∨ st.1.g.win = true) :
    ∀ r ∈ support ((simulateQ (pImpl prng)
      ((implEDFPaperBucketMode hk Δ qep maxSkip cfg isMain isHonest q).run st)).run sp), r.1.2 = st := by
  intro r hr; rcases st with ⟨es, w⟩; dsimp only at haw
  have hno_flip : (!es.g.win && es.g.win) = false := by cases es.g.win <;> simp
  cases isMain <;>
    (supp_simp [implEDFPaperBucketMode, withWinEpDFMode, withWinEpDF, StateT.run_mk] at hr
     rcases hr with ⟨r0, hr0, hr_end⟩
     subst hr_end
     have hes := implEDFPaperBucketRaw_state_eq_of_abort_or_win prng hk Δ qep maxSkip cfg q es sp haw r0 hr0
     rw [hes]; simp [hno_flip])

/-- Generic `OracleComp` simulation coupling between `pImpl` and `lImpl` with a dead-state predicate. -/
theorem simulateQ_pImpl_le_lImpl [DecidableEq I] [SampleableType KR] [SampleableType I] [SampleableType K]
    {ι : Type} {spec : OracleSpec ι} {StP StL : Type}
    (prng : PRFPRNG KR Sig I K)
    (implP : QueryImpl spec (StateT StP (OracleComp (unifSpec + PRFPRNG.spec Sig I K))))
    (implL : QueryImpl spec (StateT StL (OracleComp (unifSpec + AuthL11.nilSpec))))
    (Dead : StP → Prop) (Inv : StP → PRNGGs → StL → Prop)
    (outP : StP → Bool) (outL : StL → Bool)
    (hdead_out : ∀ stP, Dead stP → outP stP = false)
    (hdead_step : ∀ q stP sp, Dead stP →
      ∀ r ∈ support ((simulateQ (pImpl prng) ((implP q).run stP)).run sp), Dead r.1.2)
    (hout_eq : ∀ stP sp stL, Inv stP sp stL → outP stP = outL stL)
    (hstep : ∀ q stP sp stL, Inv stP sp stL →
      LeComp (fun x y => Dead x.1.2 ∨ (x.1.1 = y.1 ∧ Inv x.1.2 x.2 y.2))
        ((simulateQ (pImpl prng) ((implP q).run stP)).run sp)
        (simulateQ lImpl ((implL q).run stL)))
    {α : Type} (oa : OracleComp spec α) (stP : StP) (sp : PRNGGs) (stL : StL)
    (hInv : Inv stP sp stL) :
    𝒟[(simulateQ (pImpl prng) ((simulateQ implP oa).run stP)).run sp >>= fun r => pure (outP r.1.2)] {true} ≤
      𝒟[simulateQ lImpl ((simulateQ implL oa).run stL) >>= fun r => pure (outL r.2)] {true} := by
  have hdead : ∀ (oa : OracleComp spec α) stP sp, Dead stP →
      𝒟[(simulateQ (pImpl prng) ((simulateQ implP oa).run stP)).run sp >>= fun r => pure (outP r.1.2)] {true} = 0 := by
    intro oa; induction oa using OracleComp.inductionOn with
    | pure _ => intro stP sp hd; simp [simulateQ_pure, StateT.run_pure, hdead_out stP hd]
    | query_bind q k ih =>
      intro stP sp hd
      run_simp [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
      exact AuthL11.evalDist_bind_eq_zero _ _ fun r hr => ih r.1.1 r.1.2 r.2 (hdead_step q stP sp hd r hr)
  induction oa using OracleComp.inductionOn generalizing stP sp stL with
  | pure _ => run_simp [hout_eq stP sp stL hInv, le_refl]
  | query_bind q k ih =>
    run_simp [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
    refine (hstep q stP sp stL hInv) _ _ ?_
    rintro ⟨⟨uP, stP'⟩, sp'⟩ ⟨uL, stL'⟩ (hd | ⟨hu, hInv'⟩)
    · rw [hdead (k uP) stP' sp' hd]; exact zero_le
    · dsimp only at hu; subst hu; exact ih uP stP' sp' stL' hInv'

/-- Hop-2c top step (`t = qep + 1`, `b = true`, `ForgedHdr`): the ideal PRF-PRNG world at the final
reachable epoch `qep + 1` is bounded by `localAuthDFPaperBucketForgedHdr`. -/
theorem prng_branch_true_redPRNGAuthDFPaperBucketForgedHdr_top_le_local_impl
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep : ℕ)
    (tL : Option ℕ) (par : Bool) (htH : healEpoch tL ≤ qep + 1)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    𝒟[PRFPRNG.branch prng true
        (redPRNGAuthDFPaperBucketForgedHdr cka prng fs lam Δcka qep tL par (qep + 1) A)] {true} ≤
      𝒟[localAuthDFPaperBucketForgedHdr cka prng fs lam Δcka qep tL par A] {true} := by
  have hpImpl : (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (PRNGGs) ProbComp) +
      prng.oracleImpl = pImpl prng := rfl
  let implP := implEDFPaperBucketMode (hooksPRNGBucketForgedHdr cka prng fs Δcka qep tL par (qep + 1))
    (2 + Δcka) qep fs.maxSkip (bucketAuthCfg Δcka tL par) false isHonestHdrPRNGBucket
  let implL := implEDFPaperBucketMode (hooksLocalBucketForgedHdr cka prng fs Δcka qep tL par)
    (2 + Δcka) qep fs.maxSkip (bucketAuthCfg Δcka tL par) false isHonestHdrLocalBucket
  let Inv (stP : EsP' × Option ℕ) (sp : PRNGGs)
      (stL : EsL' × Option ℕ) : Prop :=
    stP.2 = stL.2 ∧ SyncTopRaw prng Δcka qep tL (qep + 1) stP.1 sp stL.1
  have hstep : ∀ q (stP : EsP' × Option ℕ) sp stL, Inv stP sp stL →
      LeComp (fun x y => x.1.2.1.abort = true ∨ (x.1.1 = y.1 ∧ Inv x.1.2 x.2 y.2))
        ((simulateQ (pImpl prng) ((implP q).run stP)).run sp)
        (simulateQ lImpl ((implL q).run stL)) := by
    intro q ⟨esP, winEpP⟩ sp ⟨esL, winEpL⟩ ⟨hwinEp, hsync⟩; dsimp only at hwinEp hsync; subst hwinEp
    dsimp only [implP, implL]; unfold implEDFPaperBucketMode withWinEpDFMode
    run_simp [StateT.run_mk]
    refine (leComp_implEDFPaperBucketRaw_forgedTop cka prng fs Δcka qep tL par htH q hsync).bind ?_
    rintro ⟨⟨uP, esP'⟩, sp'⟩ ⟨uL, esL'⟩ (hab | ⟨hu, hsync'⟩)
    · exact LeComp.pure (Or.inl hab)
    · dsimp only at hu; subst hu
      refine LeComp.pure (Or.inr ⟨rfl, ?_, hsync'⟩)
      dsimp only; rw [AuthL11.eraseSt_win hsync.g_eq, AuthL11.eraseSt_win hsync'.g_eq]
      revert uP; rcases q with _ | (((((_ | _) | _) | ⟨P, c⟩) | _) | _) <;> intro uP _ <;> dsimp only
      simp only [(hsync.vp_rel P).tcur_P, (hsync.vp_rel P).tcur_L, isHonestHdr_eq_of_relCacheBucket hsync.cache_rel c.1]
  unfold PRFPRNG.branch redPRNGAuthDFPaperBucketForgedHdr localAuthDFPaperBucketForgedHdr
    engRunDFPaperBucketMode initPRNGBucketHybrid initLocalBucket
  run_simp [hpImpl, StateT.run'_eq, map_eq_bind_pure_comp, AuthL11.simulateQ_pImpl_run_lift_sampleT, AuthL11.simulateQ_lImpl_run_lift_sampleT]
  refine AuthL11.evalDist_bind_mono ($ᵗ KR) _ _ fun kr _ => AuthL11.evalDist_bind_mono ($ᵗ KC) _ _ fun kc _ => ?_
  refine (leComp_rootBucketGen (T := T) prng (3 + Δcka) qep tL par (qep + 1) 0 false lam none
    (prng.init kr) ({} : PBSt) { σ := prng.init kr, b := true }
    ({} : LBSt) (by omega) htH (Nat.zero_lt_succ qep) rfl (fun _ _ => rfl) rfl
    (by simp) (fun _ h => by simp [resolveCorrRoot] at h) (fun hlt => by omega) (fun hlt => by omega)
    (fun _ _ => ⟨rfl, rfl⟩)) _ _ ?_
  rintro ⟨⟨res0, hP0⟩, sp0⟩ ⟨⟨σL, kL⟩, hL0⟩ hrel0
  rcases hrel0 with hnone |
    ⟨σP, σL', k', hres_eq, hL_eq, hσ_rel, hge_some, hpl_f, _, hb0, hcP0, hlcP0, hcL0, hlcL0, hft0, htab0⟩
  · dsimp only at hnone; subst hnone; simp
  · dsimp only at hres_eq hL_eq; injection hL_eq with hσL_eq hk_eq; subst hres_eq hσL_eq hk_eq
    obtain ⟨hcr0, hlt_props⟩ := hpl_f rfl
    run_simp [Function.comp_apply]
    refine simulateQ_pImpl_le_lImpl prng implP implL (fun st => st.1.abort = true) Inv
      (authOutBucketPaper (2 + Δcka) tL) (authOutBucketPaper (2 + Δcka) tL)
      (fun ⟨esP, w⟩ hab => by dsimp only at hab; cases w <;> simp [authOutBucketPaper, authOutBucket, authOut, hab])
      (fun q st sp hab r hr => by rw [implEDFPaperBucketMode_state_eq_of_abort_or_win prng _ _ _ _ _ _ _ q st sp (Or.inl hab) r hr]; exact hab)
      (fun ⟨esP, wP⟩ _ ⟨esL, wL⟩ ⟨hw, hs⟩ => by
        dsimp only at hw hs; subst hw
        cases wP with
        | none => rfl
        | some tWin =>
          simp only [authOutBucketPaper, authOutBucket, authOut]
          rw [hs.abortP, hs.abortL, AuthL11.eraseSt_win hs.g_eq, AuthL11.eraseSt_authOK hs.g_eq (2 + Δcka) tL tWin])
      hstep A _ sp0 _ ⟨rfl, syncTopRaw_init (M := M) (E := E) prng Δcka qep tL (qep + 1)
        (cka.initA kc) (cka.initB kc) (fs.initSender kL) (fs.initReceiver kL) σP σL hP0 sp0 hL0
        hσ_rel hge_some hlt_props hcr0 hb0 hcP0 hlcP0 hcL0 hlcL0 hft0 htab0⟩

end TopHooks
end CryptoGames.SM.Construction.DeliverForge
