/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs
public import Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthHop2bCommon -- proof-setup: allow-public-import
import ProofLib.Solvers
import VCVio.OracleComp.EvalDist.Measure

/-!
# Shared Hop-2b `Main` Engine & `BucketPRNGAuth` Step

Provides the `HSt`-parametric Hop-2b `Main` coupling (`ModePreGen`, `ModeAllResolvedGen`,
`ModePostCorrGen`, `ModeMainGen`, `SyncStepMainGen`, `HooksMainSpec`, `run_vRecv_main_gen`,
`leComp_rootSendGen_postLeak_from_pre`, `leComp_deliverE_main_gen`, `leComp_vRecv_injPost_main_gen`,
`leComp_injectE_main_gen`, `leComp_transmitRaw_main_gen`, and `corr` step builders), reused by both
`BucketPRNGAuthHop2bMain` and `DeliverForgePaperBucketPRNG`.
-/

namespace Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthHop2bMain

public section

set_option autoImplicit false

open scoped ENNReal
open OracleComp OracleSpec
open _root_.CryptoGames (Party CKAScheme PRFPRNG FSAEADScheme)
open _root_.CryptoGames.SM
  (Config GameState Pos Record RecvResult
   authLosingConditionsAvoided healedBy lastLeakGuessAdmissible ltOpt maxOpt spec)
open _root_.CryptoGames.SM.Engine
  (VP Ctx HM EState EM Hooks abortE liftH vSend vRecv commitE deliverE injectE)
open _root_.CryptoGames.SM.Construction
  (Header PartyState healEpoch realParty sampleT SchemeAdversary)
open _root_.CryptoGames.SM.Construction.AuthL11
  (LeComp SMSpec eraseSt pImpl
   eraseSt_epoch eraseSt_idx eraseSt_chall eraseSt_comp
   eraseSt_maxAcc eraseSt_win eraseSt_corrs
   eraseSt_safeInj eraseSt_inTransit eraseSt_trivial
   eraseSt_corrAllowed eraseSt_afterCorr eraseSt_record eraseSt_accept eraseSt_authOK
   max_epoch_eq_of_eq max_epoch_update_succ
   epoch_eq_other_of_sendsIn_succ epMgmt_sync run_liftH
   simulateQ_pImpl_run_lift_sampleT simulateQ_pImpl_corrQuery run_corrImpl)
open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs
  (PRNGBucketAuthEState PRNGBucketAuthState bucketAuthCfg hooksPRNGBucketAuthHybrid
   hooksPRNGBucketAuthMain implPRNGBucketAuthGen liftPBucketAuth
   postLeak redPRNGAuthBucketHybridMain resolveCorrRoot)
open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGCommon
  (postLeak_leak_of_true postLeak_epMgmt_of_true epMgmt_eq_of_sendsIn_false)
open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthHop2bCommon
  (BucketStOps authStOps resolveCorrRootGen resolveCorrRootGen_of_none
   rootHybridGen rootHybridGen_auth simulateQ_pImpl_stateT_lift
   spPinStepGen RelStepRootOpt RelCacheStepOpt VPBaseRel
   leComp_rootSendGen_step eraseSt_postLeak safeCh_true_of_postLeak_false_admissible
   run_commitE_prngBucket support_liftH_g_eq inTransit_mem transmitRawGen
   authOutBucket stepPBucketGen stepPBucketGen_state_eq_of_abort_or_win
   runPBucketGen_le eraseSt_set_win prng_branch_true_redGen_le_succ_false)

local macro "run_simp" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [StateT.run_bind, StateT.run_pure, StateT.run_get, StateT.run_modify,
    StateT.run_set, simulateQ_bind, simulateQ_pure, pure_bind, bind_assoc,
    Bool.false_eq_true, ↓reduceIte] $(loc)?)
local macro "run_simp" "[" xs:Lean.Parser.Tactic.simpLemma,* "]"
    loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [StateT.run_bind, StateT.run_pure, StateT.run_get, StateT.run_modify,
    StateT.run_set, simulateQ_bind, simulateQ_pure, pure_bind, bind_assoc,
    Bool.false_eq_true, ↓reduceIte, $xs,*] $(loc)?)
local macro "supp_simp" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [StateT.run_bind, StateT.run_pure, StateT.run_get, StateT.run_modify,
    StateT.run_set, simulateQ_bind, simulateQ_pure, pure_bind, bind_assoc,
    Bool.false_eq_true, ↓reduceIte, support_pure, Set.mem_singleton_iff,
    MonadAttach.mem_support_bind, mem_support_bind_iff] $(loc)?)
local macro "supp_simp" "[" xs:Lean.Parser.Tactic.simpLemma,* "]"
    loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [StateT.run_bind, StateT.run_pure, StateT.run_get, StateT.run_modify,
    StateT.run_set, simulateQ_bind, simulateQ_pure, pure_bind, bind_assoc,
    Bool.false_eq_true, ↓reduceIte, support_pure, Set.mem_singleton_iff,
    MonadAttach.mem_support_bind, mem_support_bind_iff, $xs,*] $(loc)?)

section SharedHop2bMain

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

variable {KC Γ CCoins T I KR Sig K SS RS M E HSt : Type}

local notation "PRNGGs" => PRFPRNG.GameState Sig I K
local notation "VP'" => VP Γ T (Option Sig) SS RS
local notation "Ctx'" => Ctx Γ T (Option Sig) SS RS M E
local notation:max "EsPGen" hst:max => EState VP' M (Header T × E) hst
local notation:max "HkGen" hst:max => Hooks (PRFPRNG.spec Sig I K) hst Γ T Sig SS RS M E CCoins Γ (Option Sig) SS RS
local notation:max "HMGen" hst:max => HM (PRFPRNG.spec Sig I K) hst
local notation:max "EMGen" hst:max => EM (PRFPRNG.spec Sig I K) Γ T (Option Sig) SS RS M E hst

/-! ### 1. Pure `resolveCorrRootGen`, `RelStepRootOpt`, `postLeak`, and `epMgmt` Helpers -/

theorem party_eq_other_of_ne_main {P Q : Party} (h : Q ≠ P) : Q = P.other := by
  cases P <;> cases Q <;> first | exact absurd rfl h | rfl

theorem resolveCorrRootGen_eq_of_corrRoot_eq (ops : BucketStOps HSt T Sig K I)
    {h1 h2 : HSt} (hcr : ops.corrRoot h1 = ops.corrRoot h2) (ep : ℕ) (r : Option Sig) :
    resolveCorrRootGen ops h1 ep r = resolveCorrRootGen ops h2 ep r := by
  cases r <;> simp [resolveCorrRootGen, hcr]

theorem resolveCorrRootGen_set_of_isNone (ops : BucketStOps HSt T Sig K I)
    {h h' : HSt} (hnone : (ops.corrRoot h).isNone = true) {ep : ℕ} {r : Option Sig} {τ : Sig}
    (hres : resolveCorrRootGen ops h ep r = some τ) :
    resolveCorrRootGen ops h' ep r = some τ := by
  rw [resolveCorrRootGen_of_none ops (Option.isNone_iff_eq_none.mp hnone)] at hres
  subst hres; rfl

theorem RelStepRootOpt.eq_of_ne_t {tH t : ℕ} {σPin : Option Sig} {e : ℕ} {rL rR : Option Sig}
    (hne : e ≠ t) (h : RelStepRootOpt tH t σPin e rL rR) : rL = rR := by
  rcases h with ⟨_, _, hL, hR⟩ | ⟨_, _, hL, hR⟩ | ⟨heq, _⟩ | ⟨_, _, hL, hR⟩
  · rw [hL, hR]
  · rw [hL, hR]
  · exact absurd heq hne
  · rw [hL, hR]

theorem RelStepRootOpt.resolve_after_set_corrRoot_gen (ops : BucketStOps HSt T Sig K I)
    {tH t e : ℕ} {σPin : Option Sig} {σC : Sig} {rL rR : Option Sig} {hL' hR' : HSt}
    (hcrL' : ops.corrRoot hL' = some (e, σC)) (hcrR' : ops.corrRoot hR' = some (e, σC))
    (hge_tH : tH ≤ e) (hσC : e ≤ t → σPin = some σC)
    (hr : RelStepRootOpt tH t σPin e rL rR) :
    ∃ σOut, resolveCorrRootGen ops hL' e rL = some σOut ∧
      resolveCorrRootGen ops hR' e rR = some σOut := by
  rcases hr with ⟨_, _⟩ | ⟨_, _, hrL, hrR⟩ | ⟨rfl, ⟨_, hrL, hpin⟩, hrR⟩ | ⟨_, σ, hrL, hrR⟩
  · bound_solve
  · exact ⟨σC, by simp [resolveCorrRootGen, hcrL', hrL], by simp [resolveCorrRootGen, hcrR', hrR]⟩
  · rw [hσC le_rfl] at hpin; rcases hpin with h1 | h2 <;> [cases h1; cases h2]
    exact ⟨σC, by simp [resolveCorrRootGen, hrL], by simp [resolveCorrRootGen, hcrR', hrR]⟩
  · exact ⟨σ, by simp [resolveCorrRootGen, hrL], by simp [resolveCorrRootGen, hrR]⟩

theorem ltOpt_of_ge_healEpoch {tL : Option ℕ} {n : ℕ} (h : healEpoch tL ≤ n) :
    ltOpt tL n = true := by
  cases tL with
  | none => rfl
  | some l => simp only [healEpoch] at h; simp only [ltOpt, decide_eq_true_eq]; bound_solve

theorem postLeak_leak_of_ge_healEpoch {St Msg C : Type} {tL : Option ℕ}
    (g : GameState St Msg C) {l : ℕ} (hl : healEpoch tL ≤ l) :
    postLeak tL (g.leak l) = true := by
  unfold postLeak GameState.leak; dsimp only
  have hle : l ≤ maxOpt g.tL l := by cases g.tL <;> simp [maxOpt]
  exact ltOpt_of_ge_healEpoch (le_trans hl hle)

theorem postLeak_afterCorr_false_of_le {St Msg C : Type} {l : ℕ}
    {g : GameState St Msg C} (P : Party)
    (hpl0 : postLeak (some l) g = false)
    (hle : max (g.epoch .A) (g.epoch .B) ≤ l) :
    postLeak (some l) (g.afterCorr P) = false := by
  unfold postLeak at hpl0 ⊢; dsimp only [GameState.afterCorr, GameState.leak]
  cases hcur : g.tL with
  | none => simp [maxOpt, ltOpt]; bound_solve
  | some cur => rw [hcur] at hpl0; simp [ltOpt] at hpl0; simp [maxOpt, ltOpt]; bound_solve

theorem epMgmt_fields_full_of_sendsIn_true {St Msg C : Type}
    {s s₁ : GameState St Msg C} {Δ qep : ℕ} {P : Party} {bad : Bool}
    (hs : P.sendsIn (s.epoch P + 1) = true) (hep : s.epMgmt Δ qep P bad = some s₁) :
    s₁.epoch = Function.update s.epoch P (s.epoch P + 1) ∧
    s₁.idx = Function.update s.idx P 0 ∧
    s₁.st = s.st ∧ s₁.trans = s.trans ∧ s₁.comp = s.comp ∧
    s₁.corrs = s.corrs ∧ s₁.win = s.win := by
  unfold GameState.epMgmt at hep; simp only [hs, ↓reduceIte] at hep
  split_ifs at hep <;> (simp only [Option.some.injEq] at hep; subst hep; simp [GameState.leak])

theorem epMgmt_corrs_leaks_sub {St Msg C : Type}
    {s s₁ : GameState St Msg C} {Δ qep : ℕ} {P : Party} {bad : Bool}
    (hep : s.epMgmt Δ qep P bad = some s₁) :
    s.corrs ⊆ s₁.corrs ∧ s.leaks ⊆ s₁.leaks := by
  unfold GameState.epMgmt at hep
  split_ifs at hep <;> (simp only [Option.some.injEq] at hep; subst hep)
  · exact ⟨List.Subset.refl _, fun _ hx => List.mem_cons_of_mem _ hx⟩
  · exact ⟨List.Subset.refl _, List.Subset.refl _⟩
  · exact ⟨List.Subset.refl _, List.Subset.refl _⟩

/-! ### 2. Generic Coupling Relations (`ModeMainGen`, `SyncStepMainGen`) -/

structure ModePreGen (ops : BucketStOps HSt T Sig K I) (inB : ℕ → Bool)
    (extraPre : HSt → Prop) (tL : Option ℕ) (t : ℕ)
    (esL : EsPGen HSt) (spL : PRNGGs) (esR : EsPGen HSt) (spR : PRNGGs) : Prop where
  pl_false : postLeak tL esR.g = false
  corrRootL : ops.corrRoot esL.h = none
  corrRootR : ops.corrRoot esR.h = none
  extra_pre : extraPre esL.h
  vp_root : ∀ P, RelStepRootOpt (healEpoch tL) t
    (spPinStepGen inB t (max (esR.g.epoch .A) (esR.g.epoch .B)) spR.σ)
    (esR.g.epoch P) (esL.g.st P).root (esR.g.st P).root
  cache_rel : ∀ e, RelCacheStepOpt (healEpoch tL) t
    (spPinStepGen inB t (max (esR.g.epoch .A) (esR.g.epoch .B)) spR.σ)
    e (ops.cache esL.h e) (ops.cache esR.h e)
  fTable_ne : ∀ t0, t0 ≠ t → ops.fTable esL.h t0 = ops.fTable esR.h t0
  table_t : spL.table = ops.fTable esR.h t
  spL_b : spL.b = true
  spR_b : spR.b = false
  sp_σ_lt : max (esR.g.epoch .A) (esR.g.epoch .B) < t → spL.σ = spR.σ
  spR_prf_le : max (esR.g.epoch .A) (esR.g.epoch .B) ≤ t → spR.prf = false
  spR_prng : spR.prng = false
  spR_corr : healEpoch tL ≤ max (esR.g.epoch .A) (esR.g.epoch .B) →
    (max (esR.g.epoch .A) (esR.g.epoch .B) ≤ t ∨ inB (t + 1) = true) → spR.corr = false

structure ModeAllResolvedGen (ops : BucketStOps HSt T Sig K I) (tL : Option ℕ)
    (esL esR : EsPGen HSt) : Prop where
  pl_true : postLeak tL esR.g = true
  vp_res : ∀ P, ∃ σ,
    resolveCorrRootGen ops esL.h (esR.g.epoch P) (esL.g.st P).root = some σ ∧
    resolveCorrRootGen ops esR.h (esR.g.epoch P) (esR.g.st P).root = some σ
  cache_res : ∀ e, min (esR.g.epoch .A) (esR.g.epoch .B) < e →
    (ops.cache esL.h e = none ∧ ops.cache esR.h e = none) ∨
    ∃ Tc rL rR k σ,
      ops.cache esL.h e = some (Tc, rL, k) ∧ ops.cache esR.h e = some (Tc, rR, k) ∧
      resolveCorrRootGen ops esL.h e rL = some σ ∧ resolveCorrRootGen ops esR.h e rR = some σ

@[expose] def ModePostCorrGen (ops : BucketStOps HSt T Sig K I) (tL : Option ℕ) (t : ℕ)
    (esL esR : EsPGen HSt) : Prop :=
  postLeak tL esR.g = true ∧
  ∃ (Q_corr : Party) (eC : ℕ) (σC : Sig),
    healEpoch tL ≤ eC ∧ (Q_corr, eC) ∈ esR.g.corrs ∧
    ops.corrRoot esL.h = some (eC, σC) ∧ ops.corrRoot esR.h = some (eC, σC) ∧
    esR.g.epoch Q_corr = eC ∧
    (∃ σ,
      resolveCorrRootGen ops esL.h (esR.g.epoch Q_corr) (esL.g.st Q_corr).root = some σ ∧
      resolveCorrRootGen ops esR.h (esR.g.epoch Q_corr) (esR.g.st Q_corr).root = some σ) ∧
    esR.g.epoch Q_corr.other + 1 = eC ∧ Q_corr.sendsIn eC = true ∧
    (eC - 1 ≠ t → (esL.g.st Q_corr.other).root = (esR.g.st Q_corr.other).root) ∧
    (∀ e, eC ≤ e →
      (ops.cache esL.h e = none ∧ ops.cache esR.h e = none) ∨
      ∃ Tc rL rR k σ,
        ops.cache esL.h e = some (Tc, rL, k) ∧ ops.cache esR.h e = some (Tc, rR, k) ∧
        resolveCorrRootGen ops esL.h e rL = some σ ∧ resolveCorrRootGen ops esR.h e rR = some σ)

inductive ModeMainGen (ops : BucketStOps HSt T Sig K I) (inB : ℕ → Bool)
    (extraPre : HSt → Prop) (tL : Option ℕ) (t : ℕ)
    (esL : EsPGen HSt) (spL : PRNGGs) (esR : EsPGen HSt) (spR : PRNGGs) : Prop
  | pre (hm : ModePreGen ops inB extraPre tL t esL spL esR spR)
  | allResolved (hm : ModeAllResolvedGen ops tL esL esR)
  | postCorr (hm : ModePostCorrGen ops tL t esL esR)

structure SyncStepMainGen (ops : BucketStOps HSt T Sig K I) (inB : ℕ → Bool)
    (extraPre : HSt → Prop) (trackAuth : Bool) (Δcka : ℕ) (tL : Option ℕ) (t : ℕ)
    (esL : EsPGen HSt) (spL : PRNGGs) (esR : EsPGen HSt) (spR : PRNGGs) : Prop where
  abortL : esL.abort = false
  abortR : esR.abort = false
  g_eq : eraseSt esL.g = eraseSt esR.g
  extra_eq : ops.extra esL.h = ops.extra esR.h
  vp_base : ∀ P, VPBaseRel (esR.g.epoch P) P (esL.g.st P) (esR.g.st P)
  cache_gt_max : ∀ e, max (esR.g.epoch .A) (esR.g.epoch .B) < e →
    ops.cache esL.h e = none ∧ ops.cache esR.h e = none
  epoch_le : ∀ P, esR.g.epoch P ≤ esR.g.epoch P.other + 1
  epoch_sends : ∀ P, esR.g.epoch P.other < esR.g.epoch P → P.sendsIn (esR.g.epoch P) = true
  trans_epoch : ∀ r ∈ esR.g.trans,
    r.pos.epoch ≤ esR.g.epoch r.pos.sender ∧ r.ct.1.1 = r.pos.epoch
  comp_epoch : trackAuth = true → ∀ pos ∈ esR.g.comp, pos.epoch ≤ esR.g.epoch pos.sender
  ahead_in_trans : trackAuth = true → postLeak tL esR.g = false →
    ∀ Q : Party, esR.g.epoch Q.other < esR.g.epoch Q →
      lastLeakGuessAdmissible (2 + Δcka) tL (esR.g.epoch Q) = true →
      ∃ r ∈ esR.g.trans, r.pos.sender = Q ∧ r.pos.epoch = esR.g.epoch Q ∧ r.pos ∉ esR.g.comp
  mode : ModeMainGen ops inB extraPre tL t esL spL esR spR

section SyncLemmas

variable {ops : BucketStOps HSt T Sig K I} {inB : ℕ → Bool} {extraPre : HSt → Prop}
  {Δcka : ℕ} {tL : Option ℕ} {t : ℕ}

local notation "rCR" => resolveCorrRootGen ops
local notation:max "SSG" tr:max => SyncStepMainGen ops inB extraPre tr Δcka tL t

theorem ModeMainGen.of_same {esL esR esL' esR' : EsPGen HSt} {spL spR : PRNGGs}
    (hm : ModeMainGen ops inB extraPre tL t esL spL esR spR)
    (hpl : postLeak tL esR'.g = postLeak tL esR.g)
    (hhL : esL'.h = esL.h) (hhR : esR'.h = esR.h)
    (hep : esR'.g.epoch = esR.g.epoch) (hcorrs : esR.g.corrs ⊆ esR'.g.corrs)
    (hroot : ∀ Q, (esL'.g.st Q).root = (esL.g.st Q).root ∧ (esR'.g.st Q).root = (esR.g.st Q).root) :
    ModeMainGen ops inB extraPre tL t esL' spL esR' spR := by
  rcases hm with hm | hm | ⟨hpl0, Q_corr, eC, σC, htH_eC, hmem_corr, hcrL, hcrR,
      hep_Qc, hres_Qc, hep_Qo, hsends_Qc, hroot_Qo, hcache_ge⟩
  · exact .pre ⟨hpl.trans hm.pl_false, hhL ▸ hm.corrRootL, hhR ▸ hm.corrRootR, hhL ▸ hm.extra_pre,
      fun Q => by rw [hep, (hroot Q).1, (hroot Q).2]; exact hm.vp_root Q,
      fun e => by rw [hep, hhL, hhR]; exact hm.cache_rel e,
      fun t0 ht0 => by rw [hhL, hhR]; exact hm.fTable_ne t0 ht0,
      by rw [hhR]; exact hm.table_t, hm.spL_b, hm.spR_b,
      by rw [hep]; exact hm.sp_σ_lt, by rw [hep]; exact hm.spR_prf_le,
      hm.spR_prng, by rw [hep]; exact hm.spR_corr⟩
  · exact .allResolved ⟨hpl.trans hm.pl_true,
      fun Q => by rw [hhL, hhR, hep, (hroot Q).1, (hroot Q).2]; exact hm.vp_res Q,
      fun e he => by rw [hep] at he; rw [hhL, hhR]; exact hm.cache_res e he⟩
  · exact .postCorr ⟨hpl.trans hpl0, Q_corr, eC, σC, htH_eC, hcorrs hmem_corr,
      hhL ▸ hcrL, hhR ▸ hcrR, hep ▸ hep_Qc,
      by rw [hhL, hhR, hep, (hroot Q_corr).1, (hroot Q_corr).2]; exact hres_Qc,
      hep ▸ hep_Qo, hsends_Qc,
      fun hne => by rw [(hroot Q_corr.other).1, (hroot Q_corr.other).2]; exact hroot_Qo hne,
      fun e he => by rw [hhL, hhR]; exact hcache_ge e he⟩

theorem SyncStepMainGen.set_win {trackAuth : Bool} {esL esR : EsPGen HSt} {spL spR : PRNGGs}
    (hsync : SSG trackAuth esL spL esR spR) :
    SSG trackAuth { esL with g := { esL.g with win := true } } spL { esR with g := { esR.g with win := true } } spR :=
  ⟨hsync.abortL, hsync.abortR, eraseSt_set_win hsync.g_eq true, hsync.extra_eq, hsync.vp_base,
    hsync.cache_gt_max, hsync.epoch_le, hsync.epoch_sends, hsync.trans_epoch,
    hsync.comp_epoch, hsync.ahead_in_trans,
    hsync.mode.of_same rfl rfl rfl rfl (List.Subset.refl _) (fun _ => ⟨rfl, rfl⟩)⟩

theorem SyncStepMainGen.corr_epoch_dichotomy {esL esR : EsPGen HSt} {spL spR : PRNGGs}
    (hsync : SSG true esL spL esR spR)
    (hpl : postLeak tL esR.g = false) {P : Party} (hallow : esR.g.corrAllowed P = true) :
    esR.g.epoch P.other ≤ esR.g.epoch P ∨
    (esR.g.epoch P.other = esR.g.epoch P + 1 ∧
      lastLeakGuessAdmissible (2 + Δcka) tL (esR.g.epoch P + 1) = false) := by
  by_cases hle : esR.g.epoch P.other ≤ esR.g.epoch P
  · exact Or.inl hle
  · have hlt : esR.g.epoch P < esR.g.epoch P.other := Nat.lt_of_not_le hle
    have hle1 : esR.g.epoch P.other ≤ esR.g.epoch P + 1 := by simpa [Party.other_other] using hsync.epoch_le P.other
    have heq_other : esR.g.epoch P.other = esR.g.epoch P + 1 := by bound_solve
    refine Or.inr ⟨heq_other, ?_⟩
    by_contra hadm_not
    obtain ⟨r, hr_mem, hr_send, _, hr_ncomp⟩ := hsync.ahead_in_trans rfl hpl P.other
      (by simpa [Party.other_other] using hlt) (by rw [heq_other]; exact Bool.eq_true_of_not_eq_false hadm_not)
    unfold GameState.corrAllowed at hallow
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at hallow
    have hnot := hallow.2 r hr_mem; simp [hr_send, hr_ncomp] at hnot

theorem SyncStepMainGen.of_accept [DecidableEq T] [DecidableEq M] [DecidableEq E]
    {trackAuth : Bool} {esL esR : EsPGen HSt} {spL spR : PRNGGs}
    {P : Party} {c : Header T × E} {vpL' vpR' : VP'} {pos : Pos}
    (hsync : SSG trackAuth esL spL esR spR)
    (hpos_sender : pos.sender = P.other) (hpos_ep : pos.epoch = c.1.1)
    (htle : c.1.1 ≤ esR.g.epoch P + 1)
    (hvp_base' : VPBaseRel (max (esR.g.epoch P) c.1.1) P vpL' vpR')
    (hroot_le : c.1.1 ≤ esR.g.epoch P → vpL'.root = (esL.g.st P).root ∧ vpR'.root = (esR.g.st P).root)
    (hnew_cache : c.1.1 = esR.g.epoch P + 1 →
      ∃ Tc rL rR k,
        ops.cache esL.h c.1.1 = some (Tc, rL, k) ∧ ops.cache esR.h c.1.1 = some (Tc, rR, k) ∧
        vpL'.root = rCR esL.h c.1.1 rL ∧ vpR'.root = rCR esR.h c.1.1 rR) :
    SSG trackAuth { esL with g := esL.g.accept P vpL' pos } spL { esR with g := esR.g.accept P vpR' pos } spR := by
  have hacc_ep : (esR.g.accept P vpR' pos).epoch = Function.update esR.g.epoch P (max (esR.g.epoch P) c.1.1) := by
    dsimp only [GameState.accept, GameState.delete]; rw [hpos_ep]
  have hvp_all : ∀ Q, VPBaseRel ((esR.g.accept P vpR' pos).epoch Q) Q
      ((esL.g.accept P vpL' pos).st Q) ((esR.g.accept P vpR' pos).st Q) := fun Q => by
    dsimp only [GameState.accept, GameState.delete]; rw [hpos_ep]
    by_cases hQ : Q = P
    · subst Q; simpa using hvp_base'
    · simpa [hQ] using hsync.vp_base Q
  have hle_acc : ∀ Q, esR.g.epoch Q ≤ (esR.g.accept P vpR' pos).epoch Q := fun Q => by
    rw [hacc_ep]; by_cases hQ : Q = P <;> simp [hQ]
  by_cases hnew : c.1.1 = esR.g.epoch P + 1
  · obtain ⟨Tc, rL, rR, k, hcL, hcR, hrL', hrR'⟩ := hnew_cache hnew
    have hnew_le_o : c.1.1 ≤ esR.g.epoch P.other := by
      by_contra hgt_not
      have hgt : max (esR.g.epoch .A) (esR.g.epoch .B) < c.1.1 := by
        cases P <;> simp [Party.other] at hnew hgt_not ⊢ <;> bound_solve
      have hnone := (hsync.cache_gt_max c.1.1 hgt).2; rw [hcR] at hnone; cases hnone
    have ho_eq : esR.g.epoch P.other = esR.g.epoch P + 1 := by
      have := hsync.epoch_le P.other; rw [Party.other_other] at this; bound_solve
    have hacc_both : ∀ Q, (esR.g.accept P vpR' pos).epoch Q = c.1.1 := fun Q => by
      rw [hacc_ep]; cases Q <;> cases P <;> simp [Party.other, hnew] at ho_eq ⊢ <;> bound_solve
    have hmax_eq : max ((esR.g.accept P vpR' pos).epoch .A) ((esR.g.accept P vpR' pos).epoch .B) =
        max (esR.g.epoch .A) (esR.g.epoch .B) := by
      rw [hacc_both .A, hacc_both .B, max_self]; cases P <;> simp [Party.other, hnew] at ho_eq ⊢ <;> bound_solve
    have hmax_c : max (esR.g.epoch P) c.1.1 = c.1.1 := by bound_solve
    refine ⟨hsync.abortL, hsync.abortR, eraseSt_accept hsync.g_eq P vpL' vpR' pos, hsync.extra_eq, hvp_all,
      fun e hgt => hsync.cache_gt_max e (hmax_eq ▸ hgt),
      fun Q => by rw [hacc_both Q, hacc_both Q.other]; bound_solve,
      fun Q hlt => by rw [hacc_both Q, hacc_both Q.other] at hlt; bound_solve,
      fun r' hr' => let ⟨h1, h2⟩ := hsync.trans_epoch r' (List.mem_filter.mp hr').1; ⟨h1.trans (hle_acc _), h2⟩,
      fun htr pos' hpos' => (hsync.comp_epoch htr pos' (List.mem_filter.mp hpos').1).trans (hle_acc _),
      fun _ _ Q hlt => by rw [hacc_both Q, hacc_both Q.other] at hlt; bound_solve, ?_⟩
    have hres_cache {e0 : ℕ} {rL0 rR0 : Option Sig} (h1 : ops.cache esL.h e0 = some (Tc, rL0, k))
        (h2 : ops.cache esR.h e0 = some (Tc, rR0, k)) :
        ((ops.cache esL.h e0 = none ∧ ops.cache esR.h e0 = none) ∨
          ∃ Tc' rL' rR' k' σ, ops.cache esL.h e0 = some (Tc', rL', k') ∧ ops.cache esR.h e0 = some (Tc', rR', k') ∧
            rCR esL.h e0 rL' = some σ ∧ rCR esR.h e0 rR' = some σ) →
        ∃ σ, rCR esL.h e0 rL0 = some σ ∧ rCR esR.h e0 rR0 = some σ := by
      rintro (⟨hn, _⟩ | ⟨_, _, _, _, σ, h1', h2', hr1, hr2⟩)
      · rw [h1] at hn; cases hn
      · rw [h1] at h1'; rw [h2] at h2'; cases h1'; cases h2'; exact ⟨σ, hr1, hr2⟩
    rcases hsync.mode with hm | hm | ⟨hpl, Q_corr, eC, σC, htH_eC, hmem_corr, hcrL, hcrR,
        hep_Qc, hres_Qc, hep_Qo, hsends_Qc, hroot_Qo, hcache_ge⟩
    · refine .pre ⟨hm.pl_false, hm.corrRootL, hm.corrRootR, hm.extra_pre, fun Q => ?_,
        hmax_eq ▸ hm.cache_rel, hm.fTable_ne, hm.table_t, hm.spL_b, hm.spR_b,
        hmax_eq ▸ hm.sp_σ_lt, hmax_eq ▸ hm.spR_prf_le, hm.spR_prng, hmax_eq ▸ hm.spR_corr⟩
      dsimp only; rw [hmax_eq]; dsimp only [GameState.accept, GameState.delete]; rw [hpos_ep]
      by_cases hQ : Q = P
      · subst Q; simp only [Function.update_self, hmax_c, hrL', hrR',
          resolveCorrRootGen_of_none ops hm.corrRootL, resolveCorrRootGen_of_none ops hm.corrRootR]
        rcases hm.cache_rel c.1.1 with ⟨hnL, _⟩ | ⟨_, _, _, _, hcL', hcR', hrel⟩
        · rw [hcL] at hnL; cases hnL
        · rw [hcL] at hcL'; rw [hcR] at hcR'; cases hcL'; cases hcR'; exact hrel
      · simp only [Function.update_of_ne hQ]; exact hm.vp_root Q
    · refine .allResolved ⟨hm.pl_true, fun Q => ?_, fun e he => by
        dsimp only at he; rw [hacc_both .A, hacc_both .B, min_self] at he
        exact hm.cache_res e (by cases P <;> simp at hnew ⊢ <;> bound_solve)⟩
      dsimp only [GameState.accept, GameState.delete]; rw [hpos_ep]
      by_cases hQ : Q = P
      · subst Q; simp only [Function.update_self, hmax_c, hrL', hrR']
        obtain ⟨σ, h1, h2⟩ := hres_cache hcL hcR (hm.cache_res c.1.1 (by cases P <;> simp at hnew ⊢ <;> bound_solve))
        rw [h1, h2]; exact ⟨σ, rfl, rfl⟩
      · simp only [Function.update_of_ne hQ]; exact hm.vp_res Q
    · have hP_Qo := party_eq_other_of_ne_main (fun heq : P = Q_corr => by subst P; bound_solve); subst P
      have hc_eC : c.1.1 = eC := by bound_solve
      refine .allResolved ⟨hpl, fun Q => ?_, fun e he => by
        dsimp only at he; rw [hacc_both .A, hacc_both .B, min_self, hc_eC] at he; exact hcache_ge e (Nat.le_of_lt he)⟩
      dsimp only; rw [hacc_both Q, hc_eC]; dsimp only [GameState.accept, GameState.delete]
      by_cases hQ : Q = Q_corr.other
      · subst Q; simp only [Function.update_self]; rw [hc_eC] at hcL hcR hrL' hrR'
        obtain ⟨σ, h1, h2⟩ := hres_cache hcL hcR (hcache_ge eC le_rfl)
        rw [hrL', hrR', h1, h2]; exact ⟨σ, rfl, rfl⟩
      · have hQ_eq : Q = Q_corr := by have := party_eq_other_of_ne_main hQ; rw [Party.other_other] at this; exact this
        subst Q; simp only [Function.update_of_ne hQ]; simpa [hep_Qc] using hres_Qc
  · have htle_e : c.1.1 ≤ esR.g.epoch P := by bound_solve
    have hacc_ep_eq : (esR.g.accept P vpR' pos).epoch = esR.g.epoch := by
      rw [hacc_ep, Nat.max_eq_left htle_e, Function.update_eq_self]
    obtain ⟨hrL', hrR'⟩ := hroot_le htle_e
    refine ⟨hsync.abortL, hsync.abortR, eraseSt_accept hsync.g_eq P vpL' vpR' pos, hsync.extra_eq, hvp_all,
      fun e hgt => hsync.cache_gt_max e (hacc_ep_eq ▸ hgt),
      fun Q => hacc_ep_eq ▸ hsync.epoch_le Q, fun Q hlt => hacc_ep_eq ▸ hsync.epoch_sends Q (hacc_ep_eq ▸ hlt),
      fun r' hr' => let ⟨h1, h2⟩ := hsync.trans_epoch r' (List.mem_filter.mp hr').1; ⟨hacc_ep_eq ▸ h1, h2⟩,
      fun htr pos' hpos' => hacc_ep_eq ▸ hsync.comp_epoch htr pos' (List.mem_filter.mp hpos').1,
      fun htr hpl Q hlt_Q hadm_Q => ?_,
      hsync.mode.of_same rfl rfl rfl hacc_ep_eq (List.Subset.refl _) fun Q => by
        dsimp only [GameState.accept, GameState.delete]; by_cases hQ : Q = P <;> simp [hQ, hrL', hrR']⟩
    rw [hacc_ep_eq] at hlt_Q hadm_Q ⊢
    obtain ⟨r0, hr0_mem, hr0_send, hr0_ep, hr0_ncomp⟩ := hsync.ahead_in_trans htr hpl Q hlt_Q hadm_Q
    have hne_pos : r0.pos ≠ pos := fun heq_pos => by
      have hs_eq := congrArg Pos.sender heq_pos; have hep_eq := congrArg Pos.epoch heq_pos
      rw [hr0_send, hpos_sender] at hs_eq; rw [hr0_ep, hpos_ep, hs_eq] at hep_eq
      rw [hs_eq, Party.other_other] at hlt_Q; bound_solve
    exact ⟨r0, by simp [GameState.accept, GameState.delete, hr0_mem, hne_pos],
      hr0_send, hr0_ep, fun hmem => hr0_ncomp (List.mem_filter.mp hmem).1⟩

theorem cache_at_succ_main_gen {trackAuth : Bool} {esL esR : EsPGen HSt} {spL spR : PRNGGs}
    (hsync : SSG trackAuth esL spL esR spR) (P : Party) :
    let t0 := esR.g.epoch P + 1
    (ops.cache esL.h t0 = none ∧ ops.cache esR.h t0 = none) ∨
    ∃ Tc rL rR k, ops.cache esL.h t0 = some (Tc, rL, k) ∧ ops.cache esR.h t0 = some (Tc, rR, k) := by
  intro t0
  rcases hsync.mode with hm | hm | ⟨_, Q_corr, eC, _, _, _, _, _, hep_Qc, _, hep_Qo, _, _, hcache_ge⟩
  · rcases hm.cache_rel t0 with h | ⟨Tc, rL, rR, k, h1, h2, _⟩ <;> [exact Or.inl h; exact Or.inr ⟨Tc, rL, rR, k, h1, h2⟩]
  · rcases hm.cache_res t0 (by change min (esR.g.epoch .A) (esR.g.epoch .B) < esR.g.epoch P + 1; cases P <;> simp) with
      h | ⟨Tc, rL, rR, k, _, h1, h2, _, _⟩ <;> [exact Or.inl h; exact Or.inr ⟨Tc, rL, rR, k, h1, h2⟩]
  · by_cases hP : P = Q_corr
    · subst P
      exact Or.inl (hsync.cache_gt_max t0 (by change max (esR.g.epoch .A) (esR.g.epoch .B) < esR.g.epoch Q_corr + 1
                                              cases Q_corr <;> simp [Party.other] at hep_Qc hep_Qo ⊢ <;> bound_solve))
    · have hQo := party_eq_other_of_ne_main hP; subst P
      rcases hcache_ge t0 (by bound_solve) with h | ⟨Tc, rL, rR, k, _, h1, h2, _, _⟩ <;> [exact Or.inl h; exact Or.inr ⟨Tc, rL, rR, k, h1, h2⟩]

end SyncLemmas

/-! ### 3. Generic Post-Leak `rootHybridGen` Coupling & `HooksMainSpec` -/

theorem run_rootSendGen_post [DecidableEq I] [SampleableType K]
    (ops : BucketStOps HSt T Sig K I) (inB : ℕ → Bool)
    (prng : PRFPRNG KR Sig I K) (tL : Option ℕ) (m t0 : ℕ) (ik0 : I)
    (r0 : Option Sig) (h : HSt) (σ : Sig)
    (hres : resolveCorrRootGen ops h (t0 - 1) r0 = some σ) :
    (rootHybridGen ops inB prng tL m t0 true ik0 r0).run h =
      pure (some (some (prng.up σ ik0).1, (prng.up σ ik0).2), h) := by
  unfold rootHybridGen; run_simp [hres, Bool.true_or]; split_ifs <;> rfl

private abbrev RootSendPost (ops : BucketStOps HSt T Sig K I) (eMax : ℕ)
    (rOtherL rOtherR : Option Sig) (hL hR : HSt)
    (r1 r2 : (Option (Option Sig × K) × HSt) × PRNGGs) : Prop :=
  r1.1.1 = none ∨ ∃ σNew kVal σOther,
    r1.1.1 = some (some σNew, kVal) ∧ r2.1.1 = some (some σNew, kVal) ∧
    ops.cache r1.1.2 = ops.cache hL ∧ ops.cache r2.1.2 = ops.cache hR ∧
    ops.extra r1.1.2 = ops.extra hL ∧ ops.extra r2.1.2 = ops.extra hR ∧
    resolveCorrRootGen ops r1.1.2 eMax rOtherL = some σOther ∧
    resolveCorrRootGen ops r2.1.2 eMax rOtherR = some σOther

private theorem leComp_rootSendGen_postLeak_from_pre
    [DecidableEq I] [SampleableType KR] [SampleableType I] [SampleableType K]
    (ops : BucketStOps HSt T Sig K I) (inB : ℕ → Bool)
    (hcache_cr : ∀ h v, ops.cache (ops.updCorrRoot h v) = ops.cache h)
    (hcr_cr : ∀ h v, ops.corrRoot (ops.updCorrRoot h v) = v)
    (hextra_cr : ∀ h v, ops.extra (ops.updCorrRoot h v) = ops.extra h)
    (prng : PRFPRNG KR Sig I K) (tL : Option ℕ) (t eMax : ℕ) (ik0 : I)
    (rL0 rR0 rOtherL rOtherR : Option Sig) (hL hR : HSt) (spL spR : PRNGGs)
    (htLo : healEpoch tL ≤ t)
    (hcrL : ops.corrRoot hL = none) (hcrR : ops.corrRoot hR = none)
    (hr0 : RelStepRootOpt (healEpoch tL) t (spPinStepGen inB t eMax spR.σ) eMax rL0 rR0)
    (hrOther : RelStepRootOpt (healEpoch tL) t (spPinStepGen inB t eMax spR.σ) eMax rOtherL rOtherR)
    (hσ_lt : eMax < t → spL.σ = spR.σ) (hprfR_le : eMax ≤ t → spR.prf = false) :
    LeComp (RootSendPost ops eMax rOtherL rOtherR hL hR)
      ((simulateQ (pImpl prng) ((rootHybridGen ops inB prng tL t (eMax + 1) true ik0 rL0).run hL)).run spL)
      ((simulateQ (pImpl prng) ((rootHybridGen ops inB prng tL (t + 1) (eMax + 1) true ik0 rR0).run hR)).run spR) := by
  have hresL0 := resolveCorrRootGen_of_none ops hcrL eMax rL0
  have hresR0 := resolveCorrRootGen_of_none ops hcrR eMax rR0
  have hsame (σ0 σO : Sig) (hL0 : rL0 = some σ0) (hR0 : rR0 = some σ0) (hOL : rOtherL = some σO) (hOR : rOtherR = some σO) :
      LeComp (RootSendPost ops eMax rOtherL rOtherR hL hR)
        ((simulateQ (pImpl prng) ((rootHybridGen ops inB prng tL t (eMax + 1) true ik0 rL0).run hL)).run spL)
        ((simulateQ (pImpl prng) ((rootHybridGen ops inB prng tL (t + 1) (eMax + 1) true ik0 rR0).run hR)).run spR) := by
    rw [run_rootSendGen_post ops inB prng tL t (eMax + 1) ik0 rL0 hL σ0 (by simp [resolveCorrRootGen, hL0]),
      run_rootSendGen_post ops inB prng tL (t + 1) (eMax + 1) ik0 rR0 hR σ0 (by simp [resolveCorrRootGen, hR0])]
    run_simp
    exact LeComp.pure (Or.inr ⟨(prng.up σ0 ik0).1, (prng.up σ0 ik0).2, σO,
      rfl, rfl, rfl, rfl, rfl, rfl, by simp [resolveCorrRootGen, hOL], by simp [resolveCorrRootGen, hOR]⟩)
  rcases hr0 with ⟨_, σ0, hrL0, hrR0⟩ | ⟨_, hlt_t, hrL0, hrR0⟩ |
      ⟨heq_t, ⟨σ0, hrL0, hpin0⟩, hrR0⟩ | ⟨_, σ0, hrL0, hrR0⟩
  · obtain ⟨σO, hOL, hOR⟩ : ∃ σO, rOtherL = some σO ∧ rOtherR = some σO := by
      rcases hrOther with ⟨_, h1⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> first | exact h1 | bound_solve
    exact hsame σ0 σO hrL0 hrR0 hOL hOR
  · have hrOL : rOtherL = none ∧ rOtherR = none := by
      rcases hrOther with ⟨_, _⟩ | ⟨_, _, h1, h2⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> first | exact ⟨h1, h2⟩ | bound_solve
    subst hrL0 hrR0; unfold rootHybridGen; dsimp only
    run_simp [Nat.add_sub_cancel, hresL0, hresR0, show ¬ t < eMax + 1 by bound_solve,
      show ¬ t + 1 < eMax + 1 by bound_solve, Bool.true_or, simulateQ_pImpl_stateT_lift,
      simulateQ_pImpl_corrQuery, run_corrImpl, hprfR_le (Nat.le_of_lt hlt_t), hσ_lt hlt_t]
    cases hprfL : spL.prf
    · run_simp; exact LeComp.pure (Or.inr ⟨(prng.up spR.σ ik0).1, (prng.up spR.σ ik0).2, spR.σ,
        rfl, rfl, hcache_cr _ _, hcache_cr _ _, hextra_cr _ _, hextra_cr _ _,
        by simp [resolveCorrRootGen, hrOL.1, hcr_cr], by simp [resolveCorrRootGen, hrOL.2, hcr_cr]⟩)
    · run_simp; exact LeComp.pure_left _ _ fun _ _ => Or.inl rfl
  · subst eMax
    have hpin_eq : spPinStepGen inB t t spR.σ = some spR.σ := by simp [spPinStepGen]
    rw [hpin_eq] at hpin0
    have hσ0_eq : σ0 = spR.σ := by rcases hpin0 with h1 | h2 <;> [cases h1; cases h2]; rfl
    subst hσ0_eq hrL0 hrR0
    have hrOL : rOtherL = some spR.σ ∧ rOtherR = none := by
      rcases hrOther with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, ⟨_, h1, hpin'⟩, h2⟩ | ⟨_, _⟩ <;>
        first | bound_solve | (rw [hpin_eq] at hpin'; rcases hpin' with h1' | h2' <;> [cases h1'; cases h2']; exact ⟨h1, h2⟩)
    unfold rootHybridGen; dsimp only
    run_simp [Nat.add_sub_cancel, hresL0, hresR0, show t < t + 1 by bound_solve,
      show ¬ t + 1 < t + 1 by bound_solve, Bool.true_or, simulateQ_pImpl_stateT_lift,
      simulateQ_pImpl_corrQuery, run_corrImpl, hprfR_le le_rfl]
    exact LeComp.pure (Or.inr ⟨(prng.up spR.σ ik0).1, (prng.up spR.σ ik0).2, spR.σ,
      rfl, rfl, rfl, hcache_cr _ _, rfl, hextra_cr _ _,
      by simp [resolveCorrRootGen, hrOL.1], by simp [resolveCorrRootGen, hrOL.2, hcr_cr]⟩)
  · obtain ⟨σO, hOL, hOR⟩ : ∃ σO, rOtherL = some σO ∧ rOtherR = some σO := by
      rcases hrOther with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, h1⟩ <;> first | exact h1 | bound_solve
    exact hsame σ0 σO hrL0 hrR0 hOL hOR

@[expose] def startRecvMainGen [DecidableEq T]
    (ops : BucketStOps HSt T Sig K I) (cka : CKAScheme KC Γ CCoins T I)
    (fs : FSAEADScheme K SS RS (Header T) M E)
    (qep : ℕ) (tL : Option ℕ) (inRecv : ℕ → Bool) (t0 : ℕ) (γ0 : Γ) (tn0 : T) :
    HMGen HSt (Option (Option (Γ × Option Sig × RS))) := do
  let h0 ← get
  let honest := match ops.cache h0 t0 with
    | some (tCached, σc, kVal) => if tCached = tn0 then some (σc, kVal) else none
    | none => none
  match honest with
  | some (σc, kVal) =>
    let σc' := resolveCorrRootGen ops h0 t0 σc
    return some (some ((cka.receive γ0 tn0).1, σc', fs.initReceiver kVal))
  | none =>
    if !(qep + 1 < t0) && inRecv t0 && (tL.isSome && t0 = healEpoch tL) then return none
    else return some none

structure HooksMainSpec [DecidableEq T] [DecidableEq I] [SampleableType CCoins] [SampleableType K]
    (ops : BucketStOps HSt T Sig K I) (cka : CKAScheme KC Γ CCoins T I)
    (prng : PRFPRNG KR Sig I K) (fs : FSAEADScheme K SS RS (Header T) M E)
    (qep : ℕ) (tL : Option ℕ) (inB inRecv : ℕ → Bool)
    (extraPre : HSt → Prop) (preSend : Bool → ℕ → HSt → HSt) (hk : ℕ → HkGen HSt) : Prop where
  cache_updCorrRoot : ∀ h v, ops.cache (ops.updCorrRoot h v) = ops.cache h
  corrRoot_updCorrRoot : ∀ h v, ops.corrRoot (ops.updCorrRoot h v) = v
  extra_updCorrRoot : ∀ h v, ops.extra (ops.updCorrRoot h v) = ops.extra h
  preSend_false : ∀ t0 h, preSend false t0 h = h
  preSend_cache : ∀ pl t0 h, ops.cache (preSend pl t0 h) = ops.cache h
  preSend_corrRoot : ∀ pl t0 h, ops.corrRoot (preSend pl t0 h) = ops.corrRoot h
  preSend_extra_eq : ∀ pl t0 hL hR, ops.extra hL = ops.extra hR →
    ops.extra (preSend pl t0 hL) = ops.extra (preSend pl t0 hR)
  extraPre_updCache : ∀ h e v, extraPre h → extraPre (ops.updCache h e v)
  extraPre_of_extra_eq : ∀ h1 h2, ops.extra h1 = ops.extra h2 → extraPre h2 → extraPre h1
  startSend_eq : ∀ t ctx P t0 γ0 σv0 r0 h0,
    ((hk t).startSend ctx P t0 γ0 σv0 r0).run h0 =
      ((do
        let coins ← match r0 with | some c => pure c | none => StateT.lift (sampleT CCoins)
        let c := cka.send γ0 coins
        match ← rootHybridGen ops inB prng tL t t0 (postLeak tL ctx) c.2.2 σv0 with
        | none => return none
        | some (σ', kVal) =>
          modify fun s => ops.updCache s t0 (some (c.2.1, σ', kVal))
          return some (c.1, c.2.1, σ', fs.initSender kVal)).run (preSend (postLeak tL ctx) t0 h0))
  startRecv_eq : ∀ t ctx P t0 γ0 σv0 tn0 h0,
    ((hk t).startRecv ctx P t0 γ0 σv0 tn0).run h0 =
      (startRecvMainGen ops cka fs qep tL inRecv t0 γ0 tn0).run h0
  fsSend_eq : ∀ t ctx P t0 ss h m r, (hk t).fsSend ctx P t0 ss h m r = pure (some (fs.send ss h m))
  fsRecv_eq : ∀ t ctx P t0 rs h e r, (hk t).fsRecv ctx P t0 rs h e r = pure (some (fs.receive rs h e))
  commit_eq : ∀ t ctx P old new, (hk t).commit ctx P old new = pure (some new)

/-! ### 4. Unified Hook & Oracle Step Couplings (`vRecv`, `deliverE`, `injectE`, `transmitRaw`) -/

section GenericMainSteps

variable [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
  [SampleableType KR] [SampleableType CCoins] [SampleableType I] [SampleableType K]
  {ops : BucketStOps HSt T Sig K I} {cka : CKAScheme KC Γ CCoins T I}
  {prng : PRFPRNG KR Sig I K} {fs : FSAEADScheme K SS RS (Header T) M E}
  {qep : ℕ} {tL : Option ℕ} {inB inRecv : ℕ → Bool}
  {extraPre : HSt → Prop} {preSend : Bool → ℕ → HSt → HSt}
  {hk : ℕ → Hooks (PRFPRNG.spec Sig I K) HSt Γ T Sig SS RS M E CCoins Γ (Option Sig) SS RS}

local notation "HSpec" => HooksMainSpec ops cka prng fs qep tL inB inRecv extraPre preSend hk
local notation "rCR" => resolveCorrRootGen ops
local notation:max "SSG" tr:max Δ:max m:max => SyncStepMainGen ops inB extraPre tr Δ tL m

theorem run_vRecv_main_gen (hSpec : HSpec)
    {trackAuth : Bool} {Δcka t : ℕ} {esL esR : EsPGen HSt} {spL spR : PRNGGs}
    (hsync : SSG trackAuth Δcka t esL spL esR spR)
    (P : Party) (c : Header T × E) (recL recR : Option (Record M (Header T × E))) :
    let runL := (vRecv (hk t) esL.g P (esL.g.st P) c recL).run esL.h
    let runR := (vRecv (hk (t + 1)) esR.g P (esR.g.st P) c recR).run esR.h
    (runL = pure (none, esL.h) ∧ runR = pure (none, esR.h)) ∨
    (runL = pure (some none, esL.h) ∧ runR = pure (some none, esR.h)) ∨
    ∃ vpL' vpR' i' m',
      runL = pure (some (some (vpL', c.1.1, i', m')), esL.h) ∧
      runR = pure (some (some (vpR', c.1.1, i', m')), esR.h) ∧
      c.1.1 ≤ esR.g.epoch P + 1 ∧ P.sendsIn c.1.1 = false ∧
      VPBaseRel (max (esR.g.epoch P) c.1.1) P vpL' vpR' ∧
      (c.1.1 ≤ esR.g.epoch P → vpL'.root = (esL.g.st P).root ∧ vpR'.root = (esR.g.st P).root) ∧
      (c.1.1 = esR.g.epoch P + 1 →
        ∃ Tc rL rR k,
          ops.cache esL.h c.1.1 = some (Tc, rL, k) ∧ ops.cache esR.h c.1.1 = some (Tc, rR, k) ∧
          vpL'.root = rCR esL.h c.1.1 rL ∧ vpR'.root = rCR esR.h c.1.1 rR) := by
  have hvp := hsync.vp_base P; dsimp only; unfold vRecv
  rw [hvp.id_L, hvp.id_R, hvp.tcur_L, hvp.tcur_R]
  by_cases hbad : (P.sendsIn c.1.1 || decide (esR.g.epoch P + 1 < c.1.1)) = true
  · exact Or.inr (Or.inl ⟨by simp [hbad], by simp [hbad]⟩)
  · simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, decide_eq_true_eq, not_lt] at hbad
    obtain ⟨hns, htle⟩ := hbad
    have hgf : (P.sendsIn c.1.1 || decide (esR.g.epoch P + 1 < c.1.1)) = false := by
      simp [hns, decide_eq_false (show ¬ esR.g.epoch P + 1 < c.1.1 by bound_solve)]
    simp only [hgf, Bool.false_eq_true, ↓reduceIte]
    by_cases hnew : c.1.1 = esR.g.epoch P + 1
    · simp only [hnew, ↓reduceIte]
      rcases hc2 : c.1.2 with _ | tn0
      · exact Or.inr (Or.inl ⟨by simp, by simp⟩)
      · run_simp [hSpec.startRecv_eq, startRecvMainGen]
        rcases cache_at_succ_main_gen hsync P with ⟨hcL, hcR⟩ | ⟨Tc, rL, rR, k, hcL, hcR⟩
        · simp only [hcL, hcR]
          by_cases hab : (!decide (qep + 1 < esR.g.epoch P + 1) && inRecv (esR.g.epoch P + 1) &&
              (tL.isSome && decide (esR.g.epoch P + 1 = healEpoch tL))) = true
          · exact Or.inl ⟨by run_simp [hab], by run_simp [hab]⟩
          · exact Or.inr (Or.inl ⟨by run_simp [hab], by run_simp [hab]⟩)
        · simp only [hcL, hcR]
          by_cases hTc : Tc = tn0
          · subst tn0; run_simp [hvp.γ_eq, Function.update_self, hSpec.fsRecv_eq]
            rcases hfs : fs.receive (fs.initReceiver k) c.1 c.2 with _ | ⟨v', i', m'⟩
            · exact Or.inr (Or.inl ⟨by simp, by simp⟩)
            · refine Or.inr (Or.inr ⟨_, _, i', m', by simp only [StateT.run_pure]; rfl,
                by simp only [StateT.run_pure]; rfl, le_rfl, hnew ▸ hns, ?_,
                fun hle => by bound_solve, fun _ => ⟨Tc, rL, rR, k, rfl, rfl, rfl, rfl⟩⟩)
              exact ⟨rfl, by dsimp only; bound_solve, rfl, by dsimp only; bound_solve,
                rfl, hvp.Tcur_eq, hvp.vS_eq, fun t' => by by_cases ht' : t' = esR.g.epoch P + 1 <;> simp [ht', hvp.vR_eq]⟩
          · simp only [hTc, ↓reduceIte]
            by_cases hab : (!decide (qep + 1 < esR.g.epoch P + 1) && inRecv (esR.g.epoch P + 1) &&
                (tL.isSome && decide (esR.g.epoch P + 1 = healEpoch tL))) = true
            · exact Or.inl ⟨by run_simp [hab], by run_simp [hab]⟩
            · exact Or.inr (Or.inl ⟨by run_simp [hab], by run_simp [hab]⟩)
    · have htle_e : c.1.1 ≤ esR.g.epoch P := by bound_solve
      run_simp [hnew]; have hvRL := hvp.vR_eq c.1.1
      rcases hvR : (esR.g.st P).vR c.1.1 with _ | v
      · exact Or.inr (Or.inl ⟨by simp [hvRL, hvR], by simp⟩)
      · run_simp [hvRL, hvR, hSpec.fsRecv_eq]
        rcases hfs : fs.receive v c.1 c.2 with _ | ⟨v', i', m'⟩
        · exact Or.inr (Or.inl ⟨by simp [hfs], by simp [hfs]⟩)
        · refine Or.inr (Or.inr ⟨{ (esL.g.st P) with vR := Function.update (esL.g.st P).vR c.1.1 (some v') },
            { (esR.g.st P) with vR := Function.update (esR.g.st P).vR c.1.1 (some v') },
            i', m', by simp [hfs], by simp [hfs], htle, hns, ?_, fun _ => ⟨rfl, rfl⟩, False.elim⟩)
          rw [Nat.max_eq_left htle_e]
          exact ⟨hvp.id_L, hvp.tcur_L, hvp.id_R, hvp.tcur_R, hvp.γ_eq, hvp.Tcur_eq, hvp.vS_eq,
            fun t' => by by_cases ht' : t' = c.1.1 <;> simp [ht', hvp.vR_eq]⟩

theorem leComp_deliverE_main_gen (hSpec : HSpec)
    {trackAuth : Bool} {Δcka t : ℕ} (cfg : Config M) (arg : Party × (Header T × E))
    {esL esR : EsPGen HSt} {spL spR : PRNGGs}
    (hsync : SSG trackAuth Δcka t esL spL esR spR) :
    LeComp (fun rL rR => rL.1.2.abort = true ∨
        (rL.1.1 = rR.1.1 ∧ SSG trackAuth Δcka t rL.1.2 rL.2 rR.1.2 rR.2 ∧
          (cfg.deliverWin = false → esR.g.win = false → rR.1.2.g.win = false)))
      ((simulateQ (pImpl prng) ((deliverE (hk t) fs.maxSkip cfg arg).run esL)).run spL)
      ((simulateQ (pImpl prng) ((deliverE (hk (t + 1)) fs.maxSkip cfg arg).run esR)).run spR) := by
  rcases arg with ⟨P, c⟩; unfold deliverE; run_simp
  rw [hsync.abortL, hsync.abortR, eraseSt_win hsync.g_eq, eraseSt_inTransit hsync.g_eq]
  by_cases habw : (false || esR.g.win) = true
  · run_simp [habw]; exact LeComp.pure (Or.inr ⟨rfl, hsync, fun _ h => h⟩)
  · simp only [habw, Bool.false_eq_true, ↓reduceIte]
    rcases htr : esR.g.inTransit P.other c with _ | r
    · run_simp; exact LeComp.pure (Or.inr ⟨rfl, hsync, fun _ h => h⟩)
    · obtain ⟨hr_mem, hr_send, hr_ct⟩ := inTransit_mem htr
      have hmust : esL.g.mustBeCorrect fs.maxSkip P r = esR.g.mustBeCorrect fs.maxSkip P r := by
        simp [GameState.mustBeCorrect, eraseSt_comp hsync.g_eq, eraseSt_maxAcc hsync.g_eq]
      have hr_ep : r.pos.epoch = c.1.1 := by rw [← (hsync.trans_epoch r hr_mem).2, hr_ct]
      simp only [hmust, StateT.run_bind, run_liftH]
      rcases run_vRecv_main_gen hSpec hsync P c (some r) (some r) with
        ⟨hL, hR⟩ | ⟨hL, hR⟩ | ⟨vpL', vpR', i', m', hL, hR, htle, _, hvp', hrl, hnc⟩
      · rw [hL, hR]; run_simp [abortE]; exact LeComp.pure (Or.inl rfl)
      · rw [hL, hR]; run_simp
        by_cases hm : (cfg.deliverWin && esR.g.mustBeCorrect fs.maxSkip P r) = true
        · run_simp [hm]
          exact LeComp.pure (Or.inr ⟨rfl, hsync.set_win, fun hdw _ => by simp [hdw] at hm⟩)
        · run_simp [hm]; exact LeComp.pure (Or.inr ⟨rfl, hsync, fun _ h => h⟩)
      · rw [hL, hR]
        run_simp [run_commitE_prngBucket (hk _) (hSpec.commit_eq _)]
        rw [eraseSt_chall hsync.g_eq]
        have hs_acc := hsync.of_accept hr_send hr_ep htle hvp' hrl hnc
        by_cases hbad : ((cfg.deliverWin && esR.g.mustBeCorrect fs.maxSkip P r) &&
            !decide ((c.1.1, i', m') = (r.pos.epoch, r.pos.idx, r.msg))) = true
        · simp only [hbad, ↓reduceIte]
          exact LeComp.pure (Or.inr ⟨rfl, hs_acc.set_win, fun hdw _ => by simp [hdw] at hbad⟩)
        · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
          exact LeComp.pure (Or.inr ⟨rfl, hs_acc, fun _ h => h⟩)

@[expose] def postVRecvMainCont (hk : HkGen HSt) (Δcka : ℕ) (cfg : Config M) (P : Party)
    (badEp : ℕ → Prop) [DecidablePred badEp] (es : EsPGen HSt) (vp' : VP') (t' i' : ℕ) (m' : M) :
    EMGen HSt (Option (RecvResult M)) :=
  if badEp t' then pure (some .rejected)
  else if es.g.trivial (2 + Δcka) ⟨P.other, t', i'⟩ then
    (commitE hk es.g P (es.g.st P) vp' ⟨P.other, t', i'⟩ >>= fun
      | none => pure none
      | some s₁ => do modify fun es => { es with g := s₁ }; pure (some (.accepted t' i' (some m'))))
  else if cfg.injectFull t' then
    (do modify fun es => { es with g := { es.g with win := true } }; pure (some .rejected))
  else pure (some .rejected)

abbrev InjMainPost (ops : BucketStOps HSt T Sig K I) (inB : ℕ → Bool)
    (extraPre : HSt → Prop) (trackAuth : Bool) (Δcka : ℕ) (tL : Option ℕ) (t : ℕ)
    (cfg : Config M) (ep : ℕ) (win0 : Bool) (rL rR : (Option (RecvResult M) × EsPGen HSt) × PRNGGs) : Prop :=
  rL.1.2.abort = true ∨
  (rL.1.1 = rR.1.1 ∧ SyncStepMainGen ops inB extraPre trackAuth Δcka tL t rL.1.2 rL.2 rR.1.2 rR.2 ∧
    (win0 = false → rR.1.2.g.win = true → cfg.injectFull ep = true))

theorem leComp_vRecv_injPost_main_gen (hSpec : HSpec)
    {trackAuth : Bool} {Δcka t : ℕ} (cfg : Config M) (P : Party) (c : Header T × E)
    (badEp : ℕ → Prop) [DecidablePred badEp] {esL esR : EsPGen HSt} {spL spR : PRNGGs}
    {kL kR : Option (Option (VP' × ℕ × ℕ × M)) → EMGen HSt (Option (RecvResult M))}
    (hsync : SSG trackAuth Δcka t esL spL esR spR)
    (hk_none : kL none = (do abortE; pure none))
    (hk_rej : kL (some none) = pure (some .rejected) ∧ kR (some none) = pure (some .rejected))
    (hk_some : ∀ vpL vpR t' i' m',
      kL (some (some (vpL, t', i', m'))) = postVRecvMainCont (hk t) Δcka cfg P badEp esL vpL t' i' m' ∧
      kR (some (some (vpR, t', i', m'))) = postVRecvMainCont (hk (t + 1)) Δcka cfg P badEp esR vpR t' i' m') :
    LeComp (InjMainPost ops inB extraPre trackAuth Δcka tL t cfg c.1.1 esR.g.win)
      ((simulateQ (pImpl prng) ((liftH (vRecv (hk t) esL.g P (esL.g.st P) c none) >>= kL).run esL)).run spL)
      ((simulateQ (pImpl prng) ((liftH (vRecv (hk (t + 1)) esR.g P (esR.g.st P) c none) >>= kR).run esR)).run spR) := by
  simp only [StateT.run_bind, run_liftH]
  have hnoop : ∀ out : Option (RecvResult M),
      LeComp (InjMainPost ops inB extraPre trackAuth Δcka tL t cfg c.1.1 esR.g.win)
        (pure ((out, esL), spL)) (pure ((out, esR), spR)) :=
    fun _ => LeComp.pure (Or.inr ⟨rfl, hsync, fun h0 h1 => by rw [h0] at h1; cases h1⟩)
  rcases run_vRecv_main_gen hSpec hsync P c none none with
    ⟨hL, hR⟩ | ⟨hL, hR⟩ | ⟨vpL', vpR', i', m', hL, hR, htle, _, hvp', hrl, hnc⟩
  · rw [hL, hR]; run_simp [hk_none, abortE]; exact LeComp.pure_left _ _ fun _ _ => Or.inl rfl
  · rw [hL, hR]; run_simp [hk_rej.1, hk_rej.2]; exact hnoop (some .rejected)
  · rw [hL, hR]; simp only [pure_bind]
    rw [(hk_some vpL' vpR' c.1.1 i' m').1, (hk_some vpL' vpR' c.1.1 i' m').2]; unfold postVRecvMainCont
    by_cases hbad : badEp c.1.1
    · run_simp [hbad]; exact hnoop (some .rejected)
    · simp only [hbad, ↓reduceIte]; rw [eraseSt_trivial hsync.g_eq]
      by_cases htriv : esR.g.trivial (2 + Δcka) ⟨P.other, c.1.1, i'⟩ = true
      · run_simp [htriv, run_commitE_prngBucket (hk _) (hSpec.commit_eq _)]
        exact LeComp.pure (Or.inr ⟨rfl, hsync.of_accept rfl rfl htle hvp' hrl hnc,
          fun h0 h1 => by dsimp [GameState.accept, GameState.delete] at h1; rw [h0] at h1; cases h1⟩)
      · simp only [htriv, Bool.false_eq_true, ↓reduceIte]
        by_cases hfull : cfg.injectFull c.1.1 = true
        · run_simp [hfull]; exact LeComp.pure (Or.inr ⟨rfl, hsync.set_win, fun _ _ => hfull⟩)
        · run_simp [hfull]; exact hnoop (some .rejected)

theorem leComp_injectE_main_gen (hSpec : HSpec)
    {trackAuth : Bool} {Δcka t : ℕ} (cfg : Config M) (arg : Party × (Header T × E))
    {esL esR : EsPGen HSt} {spL spR : PRNGGs}
    (hsync : SSG trackAuth Δcka t esL spL esR spR) :
    LeComp (InjMainPost ops inB extraPre trackAuth Δcka tL t cfg arg.2.1.1 esR.g.win)
      ((simulateQ (pImpl prng) ((injectE (hk t) (2 + Δcka) qep cfg arg).run esL)).run spL)
      ((simulateQ (pImpl prng) ((injectE (hk (t + 1)) (2 + Δcka) qep cfg arg).run esR)).run spR) := by
  rcases arg with ⟨P, c⟩; unfold injectE; dsimp only
  rw [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_bind, StateT.run_get, pure_bind]
  rw [hsync.abortL, hsync.abortR, eraseSt_win hsync.g_eq,
    eraseSt_inTransit hsync.g_eq, eraseSt_safeInj hsync.g_eq]
  by_cases hguard : (false || esR.g.win || (esR.g.inTransit P.other c).isSome || !esR.g.safeInj (2 + Δcka)) = true
  · run_simp [hguard]; exact LeComp.pure (Or.inr ⟨rfl, hsync, fun h0 h1 => by rw [h0] at h1; cases h1⟩)
  · simp only [hguard, Bool.false_eq_true, ↓reduceIte]
    exact leComp_vRecv_injPost_main_gen hSpec cfg P c (fun t' => qep + 1 < t') hsync
      rfl ⟨rfl, rfl⟩ fun _ _ _ _ _ =>
        ⟨by dsimp [postVRecvMainCont]; split_ifs; all_goals first | rfl | (congr 1; funext x; cases x <;> rfl),
         by dsimp [postVRecvMainCont]; split_ifs; all_goals first | rfl | (congr 1; funext x; cases x <;> rfl)⟩

theorem leComp_transmitRaw_main_gen (hSpec : HSpec)
    {trackAuth : Bool} {Δcka t : ℕ} (htLo : healEpoch tL ≤ t)
    (arg : Party × M × Option CCoins) {esL esR : EsPGen HSt} {spL spR : PRNGGs}
    (hsync : SSG trackAuth Δcka t esL spL esR spR) :
    LeComp (fun rL rR => rL.1.2.abort = true ∨
        (rL.1.1 = rR.1.1 ∧ SSG trackAuth Δcka t rL.1.2 rL.2 rR.1.2 rR.2 ∧
          (esR.g.win = false → rR.1.2.g.win = false)))
      ((simulateQ (pImpl prng) ((transmitRawGen Δcka qep (hk t) arg).run esL)).run spL)
      ((simulateQ (pImpl prng) ((transmitRawGen Δcka qep (hk (t + 1)) arg).run esR)).run spR) := by
  rcases arg with ⟨P, msg, r_coins⟩; unfold transmitRawGen; run_simp
  rw [hsync.abortL, hsync.abortR, eraseSt_win hsync.g_eq]
  by_cases habw : (false || esR.g.win) = true
  · run_simp [habw]; exact LeComp.pure (Or.inr ⟨rfl, hsync, id⟩)
  · simp only [habw, Bool.false_eq_true, ↓reduceIte]
    rcases epMgmt_sync hsync.g_eq (2 + Δcka) qep P r_coins.isSome with ⟨h1, h2⟩ |
      ⟨s₁L, s₁R, h1, h2, hs₁_er, hs₁L_st, hs₁R_st, hs₁_trans, _, _⟩
    · run_simp [h1, h2]; exact LeComp.pure (Or.inr ⟨rfl, hsync, id⟩)
    · have hvp := hsync.vp_base P
      by_cases hsends : P.sendsIn (esR.g.epoch P + 1) = true
      · obtain ⟨hs₁R_ep, _, _, _, hs₁R_comp, _, hs₁R_win⟩ := epMgmt_fields_full_of_sendsIn_true hsends h2
        have heq_other := epoch_eq_other_of_sendsIn_succ hsync.epoch_le hsync.epoch_sends hsends
        let eMax := max (esR.g.epoch .A) (esR.g.epoch .B)
        have he_max : esR.g.epoch P = eMax := (max_epoch_eq_of_eq heq_other).symm
        have ho_max : esR.g.epoch P.other = eMax := heq_other.symm.trans he_max
        have hs₁_pl : postLeak tL s₁L = postLeak tL s₁R := eraseSt_postLeak hs₁_er tL
        have hs₁R_ep_P : s₁R.epoch P = eMax + 1 := by simp [hs₁R_ep, he_max]
        have hs₁R_ep_o : s₁R.epoch P.other = eMax := by rw [hs₁R_ep, Function.update_of_ne (Party.other_ne P), ho_max]
        have hs₁R_max : max (s₁R.epoch .A) (s₁R.epoch .B) = eMax + 1 := by rw [hs₁R_ep, max_epoch_update_succ heq_other, he_max]
        have hs₁R_min : min (s₁R.epoch .A) (s₁R.epoch .B) = eMax := by
          rw [hs₁R_ep]; cases P <;> simp [Party.other] at he_max ho_max ⊢ <;> bound_solve
        have hle_ep : ∀ Q, esR.g.epoch Q ≤ s₁R.epoch Q := fun Q => by rw [hs₁R_ep]; by_cases hQ : Q = P <;> simp [hQ]
        have hres_uc : ∀ h v ep r, rCR (ops.updCache h (eMax + 1) v) ep r = rCR h ep r :=
          fun h v => resolveCorrRootGen_eq_of_corrRoot_eq ops (ops.corrRoot_updCache h (eMax + 1) v)
        have hcache_gt : ∀ {hL1 hR1 : HSt} {vL vR}, ops.cache hL1 = ops.cache esL.h → ops.cache hR1 = ops.cache esR.h →
            ∀ e', eMax + 1 < e' → ops.cache (ops.updCache hL1 (eMax + 1) vL) e' = none ∧
              ops.cache (ops.updCache hR1 (eMax + 1) vR) e' = none := fun hcL1 hcR1 e' hgt => by
          rw [ops.cache_updCache, ops.cache_updCache, Function.update_of_ne (by bound_solve),
            Function.update_of_ne (by bound_solve), hcL1, hcR1]
          exact hsync.cache_gt_max e' (by bound_solve)
        let Post (rL rR : (Option (Γ × T × Option Sig × SS) × HSt) × PRNGGs) : Prop :=
          rL.1.1 = none ∨ ∃ γ' tn rL' rR' kVal,
            rL.1.1 = some (γ', tn, rL', fs.initSender kVal) ∧ rR.1.1 = some (γ', tn, rR', fs.initSender kVal) ∧
            ops.extra rL.1.2 = ops.extra rR.1.2 ∧
            (∀ e', eMax + 1 < e' → ops.cache rL.1.2 e' = none ∧ ops.cache rR.1.2 e' = none) ∧
            (∀ (vpL' vpR' : VP') (ct : Header T × E), vpL'.root = rL' → vpR'.root = rR' →
              ModeMainGen ops inB extraPre tL t
                { g := s₁L.record (2 + Δcka) P vpL' ⟨⟨P, s₁L.epoch P, s₁L.idx P + 1⟩, msg, ct⟩ false, h := rL.1.2 } rL.2
                { g := s₁R.record (2 + Δcka) P vpR' ⟨⟨P, s₁R.epoch P, s₁R.idx P + 1⟩, msg, ct⟩ false, h := rR.1.2 } rR.2)
        have hstart : LeComp Post
            ((simulateQ (pImpl prng) (((hk t).startSend s₁L P (eMax + 1) (esR.g.st P).γ (esL.g.st P).root r_coins).run esL.h)).run spL)
            ((simulateQ (pImpl prng) (((hk (t + 1)).startSend s₁R P (eMax + 1) (esR.g.st P).γ (esR.g.st P).root r_coins).run esR.h)).run spR) := by
          let sendBody (m : ℕ) (ck : Γ × T × I) (r0 : Option Sig) (h0 : HSt) (sp : PRNGGs) :=
            (simulateQ (pImpl prng) ((do match ← rootHybridGen ops inB prng tL m (eMax + 1) (postLeak tL s₁R) ck.2.2 r0 with
              | none => pure none
              | some (σ', kVal) => do modify fun s => ops.updCache s (eMax + 1) (some (ck.2.1, σ', kVal)); pure (some (ck.1, ck.2.1, σ', fs.initSender kVal))).run h0)).run sp
          have hbody (c0 : CCoins) : let ck := cka.send (esR.g.st P).γ c0
              LeComp Post (sendBody t ck (esL.g.st P).root (preSend (postLeak tL s₁R) (eMax + 1) esL.h) spL)
                (sendBody (t + 1) ck (esR.g.st P).root (preSend (postLeak tL s₁R) (eMax + 1) esR.h) spR) := by
            dsimp only [sendBody]; let ck := cka.send (esR.g.st P).γ c0; run_simp
            have mkAllRes {hL1 hR1 : HSt} {spL1 spR1 : PRNGGs} {σNew σOther : Sig} {kVal : K}
                (hpl1 : postLeak tL s₁R = true) (hex1 : ops.extra hL1 = ops.extra hR1)
                (hcL1 : ops.cache hL1 = ops.cache esL.h) (hcR1 : ops.cache hR1 = ops.cache esR.h)
                (hOL : rCR hL1 eMax (esL.g.st P.other).root = some σOther)
                (hOR : rCR hR1 eMax (esR.g.st P.other).root = some σOther)
                (hcache_tail : ∀ e', eMax < e' → e' ≠ eMax + 1 →
                  (ops.cache esL.h e' = none ∧ ops.cache esR.h e' = none) ∨
                  ∃ Tc rL rR k τ, ops.cache esL.h e' = some (Tc, rL, k) ∧ ops.cache esR.h e' = some (Tc, rR, k) ∧
                    rCR hL1 e' rL = some τ ∧ rCR hR1 e' rR = some τ) :
                Post ((some (ck.1, ck.2.1, some σNew, fs.initSender kVal), ops.updCache hL1 (eMax + 1) (some (ck.2.1, some σNew, kVal))), spL1)
                  ((some (ck.1, ck.2.1, some σNew, fs.initSender kVal), ops.updCache hR1 (eMax + 1) (some (ck.2.1, some σNew, kVal))), spR1) := by
              refine Or.inr ⟨ck.1, ck.2.1, some σNew, some σNew, kVal, rfl, rfl,
                by rw [ops.extra_updCache, ops.extra_updCache]; exact hex1, hcache_gt hcL1 hcR1,
                fun vpL' vpR' ct hvpL hvpR => .allResolved ⟨hpl1, fun Q => ?_, fun e' he' => ?_⟩⟩
              · dsimp only [GameState.record]
                by_cases hQ : Q = P
                · subst Q; simp only [Function.update_self, hs₁R_ep_P, hvpL, hvpR]; exact ⟨σNew, rfl, rfl⟩
                · rw [party_eq_other_of_ne_main hQ]; simp only [Function.update_of_ne (Party.other_ne P), hs₁R_ep_o, hs₁L_st, hs₁R_st]
                  exact ⟨σOther, (hres_uc ..).trans hOL, (hres_uc ..).trans hOR⟩
              · dsimp only [GameState.record] at he' ⊢; rw [hs₁R_min] at he'; rw [ops.cache_updCache, ops.cache_updCache]
                by_cases heq : e' = eMax + 1
                · subst e'; simp only [Function.update_self]; exact Or.inr ⟨ck.2.1, some σNew, some σNew, kVal, σNew, rfl, rfl, rfl, rfl⟩
                · rw [Function.update_of_ne heq, Function.update_of_ne heq, hcL1, hcR1]
                  rcases hcache_tail e' he' heq with h | ⟨Tc, rL, rR, k, τ, h1, h2, hr1, hr2⟩
                  · exact Or.inl h
                  · exact Or.inr ⟨Tc, rL, rR, k, τ, h1, h2, (hres_uc ..).trans hr1, (hres_uc ..).trans hr2⟩
            rcases hsync.mode with hm | hm | hm
            · by_cases hpl1 : postLeak tL s₁R = true
              · simp only [hpl1]
                let hL0 := preSend true (eMax + 1) esL.h; let hR0 := preSend true (eMax + 1) esR.h
                refine (leComp_rootSendGen_postLeak_from_pre ops inB
                  hSpec.cache_updCorrRoot hSpec.corrRoot_updCorrRoot hSpec.extra_updCorrRoot
                  prng tL t eMax ck.2.2 (esL.g.st P).root (esR.g.st P).root
                  (esL.g.st P.other).root (esR.g.st P.other).root hL0 hR0 spL spR htLo
                  ((hSpec.preSend_corrRoot ..).trans hm.corrRootL) ((hSpec.preSend_corrRoot ..).trans hm.corrRootR)
                  (by simpa [he_max] using hm.vp_root P) (by simpa [ho_max] using hm.vp_root P.other)
                  hm.sp_σ_lt hm.spR_prf_le).bind ?_
                rintro ⟨⟨resL, hL1⟩, spL1⟩ ⟨⟨resR, hR1⟩, spR1⟩
                  (hnone | ⟨σNew, kVal, σOther, hresL, hresR, hcL1, hcR1, hexL1, hexR1, hOL, hOR⟩)
                · dsimp only at hnone; subst hnone; run_simp; exact LeComp.pure_left _ _ fun _ _ => Or.inl rfl
                · dsimp only at hresL hresR hcL1 hcR1 hexL1 hexR1 hOL hOR; subst hresL hresR; run_simp
                  exact LeComp.pure (mkAllRes hpl1
                    (by rw [hexL1, hexR1]; exact hSpec.preSend_extra_eq true (eMax + 1) esL.h esR.h hsync.extra_eq)
                    (hcL1.trans (hSpec.preSend_cache true (eMax + 1) esL.h))
                    (hcR1.trans (hSpec.preSend_cache true (eMax + 1) esR.h))
                    hOL hOR fun e' he' _ => Or.inl (hsync.cache_gt_max e' he'))
              · have hpl1_f := Bool.eq_false_iff.mpr hpl1; simp only [hpl1_f, hSpec.preSend_false]
                refine (leComp_rootSendGen_step ops inB prng tL t eMax ck.2.2
                  (esL.g.st P).root (esR.g.st P).root esL.h esR.h spL spR htLo
                  (by simpa [he_max] using hm.vp_root P) hm.corrRootL hm.corrRootR hm.fTable_ne hm.table_t
                  hm.spL_b hm.spR_b hm.sp_σ_lt
                  (fun h => hm.spR_prf_le (by rcases h with h1 | ⟨h1, _⟩ <;> bound_solve))
                  hm.spR_prng hm.spR_corr).bind ?_
                rintro ⟨⟨resL, hL1⟩, spL1⟩ ⟨⟨resR, hR1⟩, spR1⟩
                  (hnone | ⟨rL', rR', kVal, hresL, hresR, hr_new, hpin_ge, _, hcL1, hcR1, hcrL1, hcrR1,
                    hexL1, hexR1, hft1, htab1, hbL1, hbR1, hσ_lt1, _, hprfR1, hprng1, hcorr1⟩)
                · dsimp only at hnone; subst hnone; run_simp; exact LeComp.pure_left _ _ fun _ _ => Or.inl rfl
                · dsimp only at hresL hresR hcL1 hcR1 hcrL1 hcrR1 hexL1 hexR1; subst hresL hresR; run_simp
                  refine LeComp.pure (Or.inr ⟨ck.1, ck.2.1, rL', rR', kVal, rfl, rfl,
                    by rw [ops.extra_updCache, ops.extra_updCache, hexL1, hexR1]; exact hsync.extra_eq,
                    hcache_gt hcL1 hcR1,
                    fun vpL' vpR' ct hvpL hvpR => .pre ⟨hpl1_f, (ops.corrRoot_updCache ..).trans hcrL1,
                      (ops.corrRoot_updCache ..).trans hcrR1,
                      hSpec.extraPre_updCache _ _ _ (hSpec.extraPre_of_extra_eq _ _ hexL1 hm.extra_pre),
                      fun Q => ?_, fun e' => ?_,
                      fun t0 ht0 => by rw [ops.fTable_updCache, ops.fTable_updCache]; exact hft1 t0 ht0,
                      by rw [ops.fTable_updCache]; exact htab1, hbL1, hbR1,
                      by simpa [GameState.record, hs₁R_max] using hσ_lt1,
                      by simpa [GameState.record, hs₁R_max] using hprfR1, hprng1,
                      by simpa [GameState.record, hs₁R_max] using hcorr1⟩⟩)
                  · dsimp only [GameState.record]; rw [hs₁R_max]
                    by_cases hQ : Q = P
                    · subst Q; simp only [Function.update_self, hs₁R_ep_P, hvpL, hvpR]; exact hr_new
                    · rw [party_eq_other_of_ne_main hQ]; simp only [Function.update_of_ne (Party.other_ne P), hs₁R_ep_o, hs₁L_st, hs₁R_st]
                      have hrO : RelStepRootOpt (healEpoch tL) t (spPinStepGen inB t eMax spR.σ) eMax
                          (esL.g.st P.other).root (esR.g.st P.other).root := by simpa [ho_max] using hm.vp_root P.other
                      by_cases het : eMax = t
                      · rcases hpin_ge (by bound_solve) with heq_p | hnone_p
                        · rw [heq_p]; exact hrO
                        · exact hrO.change_σ (Or.inr hnone_p)
                      · exact hrO.change_σ (Or.inl het)
                  · dsimp only [GameState.record]; rw [hs₁R_max, ops.cache_updCache, ops.cache_updCache]
                    by_cases heq : e' = eMax + 1
                    · subst e'; simp only [Function.update_self]; exact Or.inr ⟨ck.2.1, rL', rR', kVal, rfl, rfl, hr_new⟩
                    · simp only [Function.update_of_ne heq, hcL1, hcR1]
                      by_cases het : e' = t
                      · subst e'
                        by_cases hle : t ≤ eMax
                        · rcases hpin_ge hle with heq_p | hnone_p
                          · rw [heq_p]; exact hm.cache_rel t
                          · exact (hm.cache_rel t).change_σ (Or.inr (Or.inl hnone_p))
                        · exact (hm.cache_rel t).change_σ (Or.inr (Or.inr (hsync.cache_gt_max t (by bound_solve))))
                      · exact (hm.cache_rel e').change_σ (Or.inl het)
            · have hpl1 := postLeak_epMgmt_of_true hm.pl_true h2; simp only [hpl1]
              have hres_ps : ∀ h ep r, rCR (preSend true (eMax + 1) h) ep r = rCR h ep r :=
                fun h => resolveCorrRootGen_eq_of_corrRoot_eq ops (hSpec.preSend_corrRoot true (eMax + 1) h)
              obtain ⟨σ, hresL, hresR⟩ := hm.vp_res P; rw [he_max] at hresL hresR
              obtain ⟨σO, hOL, hOR⟩ := hm.vp_res P.other; rw [ho_max] at hOL hOR
              rw [run_rootSendGen_post ops inB prng tL t (eMax + 1) ck.2.2 (esL.g.st P).root _ σ
                  (by simpa only [Nat.add_sub_cancel] using (hres_ps ..).trans hresL),
                run_rootSendGen_post ops inB prng tL (t + 1) (eMax + 1) ck.2.2 (esR.g.st P).root _ σ
                  (by simpa only [Nat.add_sub_cancel] using (hres_ps ..).trans hresR)]
              run_simp
              exact LeComp.pure (mkAllRes hpl1 (hSpec.preSend_extra_eq true (eMax + 1) esL.h esR.h hsync.extra_eq)
                (hSpec.preSend_cache true (eMax + 1) esL.h) (hSpec.preSend_cache true (eMax + 1) esR.h)
                ((hres_ps ..).trans hOL) ((hres_ps ..).trans hOR) fun e' he' _ => by
                  rcases hm.cache_res e' (by dsimp only [eMax] at he'; bound_solve) with h | ⟨Tc, rL, rR, k, τ, hc1, hc2, hr1, hr2⟩
                  · exact Or.inl h
                  · exact Or.inr ⟨Tc, rL, rR, k, τ, hc1, hc2, (hres_ps ..).trans hr1, (hres_ps ..).trans hr2⟩)
            · exfalso; rcases hm with ⟨_, Q_corr, eC, _, _, _, _, _, hep_Qc, _, hep_Qo, _, _, _⟩
              cases Q_corr <;> cases P <;> simp [Party.other] at heq_other hep_Qc hep_Qo <;> bound_solve
          rw [hSpec.startSend_eq, hSpec.startSend_eq, hs₁_pl]
          rcases r_coins with _ | c0
          · run_simp [simulateQ_pImpl_run_lift_sampleT]
            exact LeComp.sample_bind ($ᵗ CCoins) fun c0 _ => by
              have h := hbody c0; run_simp [sendBody] at h; simpa only [pure_bind] using h
          · run_simp; have h := hbody c0; run_simp [sendBody] at h; exact h
        run_simp [h1, h2, hs₁L_st, hs₁R_st, run_liftH, hsync.abortL, hsync.abortR]
        unfold vSend; rw [hvp.id_L, hvp.id_R, hvp.tcur_L, hvp.tcur_R, hvp.γ_eq]; run_simp [hsends]; rw [he_max]
        refine hstart.bind ?_
        rintro ⟨⟨resL, hL1⟩, spL1⟩ ⟨⟨resR, hR1⟩, spR1⟩
          (hnone | ⟨γ', tn, rL', rR', kVal, hresL, hresR, hex1, hc_gt1, hmode1⟩)
        · dsimp only at hnone; subst hnone; run_simp [abortE]; exact LeComp.pure_left _ _ fun _ _ => Or.inl rfl
        · dsimp only at hresL hresR; subst hresL hresR; run_simp [hSpec.fsSend_eq]
          refine LeComp.pure (Or.inr ⟨rfl, ⟨rfl, rfl, ?_, hex1, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
            hmode1 _ _ _ rfl rfl⟩, fun h0 => by dsimp [GameState.record]; rw [hs₁R_win, h0]⟩)
          · rw [eraseSt_epoch hs₁_er, eraseSt_idx hs₁_er]; exact eraseSt_record hs₁_er (2 + Δcka) P _ _ _ false
          · intro Q; dsimp only [GameState.record]
            by_cases hQ : Q = P
            · subst Q; simp only [Function.update_self, hs₁R_ep_P]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hvp.vR_eq⟩
            · rw [party_eq_other_of_ne_main hQ]; simp only [Function.update_of_ne (Party.other_ne P), hs₁R_ep_o, hs₁L_st, hs₁R_st]
              simpa [ho_max] using hsync.vp_base P.other
          · intro e' hgt; dsimp only [GameState.record] at hgt; rw [hs₁R_max] at hgt; exact hc_gt1 e' hgt
          · intro Q; dsimp only [GameState.record]; rw [hs₁R_ep]; cases Q <;> cases P <;> simp [Party.other] at heq_other ⊢ <;> bound_solve
          · intro Q hlt_Q; dsimp only [GameState.record] at hlt_Q ⊢; rw [hs₁R_ep] at hlt_Q ⊢
            by_cases hQ : Q = P
            · subst Q; simp only [Function.update_self]; exact hsends
            · cases Q <;> cases P <;> simp [Party.other] at hQ heq_other hlt_Q <;> bound_solve
          · intro r hr; dsimp only [GameState.record] at hr ⊢
            rcases List.mem_cons.mp hr with rfl | hr'
            · exact ⟨le_rfl, hs₁R_ep_P.symm⟩
            · let ⟨h1, h2⟩ := hsync.trans_epoch r (hs₁_trans ▸ hr'); exact ⟨h1.trans (hle_ep _), h2⟩
          · intro htr pos' hpos'; dsimp only [GameState.record] at hpos' ⊢; rw [hs₁R_comp] at hpos'
            have hmem_or : pos' = ⟨P, s₁R.epoch P, s₁R.idx P + 1⟩ ∨ pos' ∈ esR.g.comp := by
              split_ifs at hpos'; exact Or.inr hpos'; exact List.mem_cons.mp hpos'
            rcases hmem_or with rfl | hmem
            · exact le_rfl
            · exact (hsync.comp_epoch htr pos' hmem).trans (hle_ep _)
          · intro htr hpl1 Q hlt_Q hadm_Q; dsimp only [GameState.record] at hpl1 hlt_Q hadm_Q ⊢
            have hQ_eq : Q = P := by
              by_contra hQ; rw [hs₁R_ep] at hlt_Q; cases Q <;> cases P <;> simp [Party.other] at hQ heq_other hlt_Q <;> bound_solve
            subst Q
            have hsc : s₁R.safeCh (2 + Δcka) P = true := safeCh_true_of_postLeak_false_admissible (g := s₁R) hpl1 hadm_Q
            refine ⟨⟨⟨P, s₁R.epoch P, s₁R.idx P + 1⟩, msg, _⟩, List.mem_cons_self, rfl, rfl, ?_⟩
            dsimp only [GameState.record]; rw [hs₁R_comp]; simp only [hsc, ↓reduceIte]; intro hm
            have h_le := hsync.comp_epoch htr _ hm; dsimp only at h_le; rw [hs₁R_ep_P, he_max] at h_le; bound_solve
      · have hns := Bool.eq_false_iff.mpr hsends
        have hs₁L_eq := epMgmt_eq_of_sendsIn_false (by rw [eraseSt_epoch hsync.g_eq]; exact hns) h1
        have hs₁R_eq := epMgmt_eq_of_sendsIn_false hns h2; subst hs₁L_eq hs₁R_eq
        run_simp [h1, h2, run_liftH, hsync.abortL, hsync.abortR]
        unfold vSend; rw [hvp.id_L, hvp.id_R, hvp.tcur_L, hvp.tcur_R]; run_simp [hns]
        rw [hvp.tcur_L, hvp.tcur_R, hvp.Tcur_eq, hvp.vS_eq]
        have hrec_sync {vpL' vpR' : VP'} {ct : Header T × E}
            (hct : ct.1.1 = esR.g.epoch P) (hvp' : VPBaseRel (esR.g.epoch P) P vpL' vpR')
            (hrL' : vpL'.root = (esL.g.st P).root) (hrR' : vpR'.root = (esR.g.st P).root) :
            SyncStepMainGen ops inB extraPre trackAuth Δcka tL t
              { g := esL.g.record (2 + Δcka) P vpL' ⟨⟨P, esL.g.epoch P, esL.g.idx P + 1⟩, msg, ct⟩ false, h := esL.h } spL
              { g := esR.g.record (2 + Δcka) P vpR' ⟨⟨P, esR.g.epoch P, esR.g.idx P + 1⟩, msg, ct⟩ false, h := esR.h } spR :=
          ⟨rfl, rfl, by rw [eraseSt_epoch hsync.g_eq, eraseSt_idx hsync.g_eq]; exact eraseSt_record hsync.g_eq (2 + Δcka) P vpL' vpR' _ false,
            hsync.extra_eq,
            fun Q => by
              dsimp only [GameState.record]; by_cases hQ : Q = P
              · subst Q; simpa using hvp'
              · simpa [hQ] using hsync.vp_base Q,
            hsync.cache_gt_max, hsync.epoch_le, hsync.epoch_sends,
            fun r hr => by rcases List.mem_cons.mp hr with rfl | hr' <;> [exact ⟨le_rfl, hct⟩; exact hsync.trans_epoch r hr'],
            fun htr pos' hpos' => by
              dsimp only [GameState.record] at hpos' ⊢; split_ifs at hpos'
              · exact hsync.comp_epoch htr pos' hpos'
              · rcases List.mem_cons.mp hpos' with rfl | hmem <;> [exact le_rfl; exact hsync.comp_epoch htr pos' hmem],
            fun htr hpl Q hlt_Q hadm_Q => by
              dsimp only [GameState.record] at hpl hlt_Q hadm_Q ⊢
              obtain ⟨r0, hr0_mem, hr0_send, hr0_ep, hr0_ncomp⟩ := hsync.ahead_in_trans htr hpl Q hlt_Q hadm_Q
              refine ⟨r0, List.mem_cons_of_mem _ hr0_mem, hr0_send, hr0_ep, ?_⟩
              split_ifs with hsc
              · exact hr0_ncomp
              · simp only [List.mem_cons, not_or]; refine ⟨fun heq_pos => ?_, hr0_ncomp⟩
                have hs_eq : Q = P := hr0_send.symm.trans (congrArg Pos.sender heq_pos); subst hs_eq
                exact hsc (safeCh_true_of_postLeak_false_admissible hpl hadm_Q),
            hsync.mode.of_same rfl rfl rfl rfl (List.Subset.refl _) fun Q => by
              dsimp only [GameState.record]; by_cases hQ : Q = P <;> simp [hQ, hrL', hrR']⟩
        rcases hvS : (esR.g.st P).vS with _ | v
        · run_simp; exact LeComp.pure (Or.inr ⟨rfl, hrec_sync rfl hvp rfl rfl, fun h0 => by dsimp [GameState.record]; rw [h0]⟩)
        · run_simp [hSpec.fsSend_eq]
          exact LeComp.pure (Or.inr ⟨rfl, hrec_sync rfl ⟨hvp.id_L, rfl, hvp.id_R, rfl, hvp.γ_eq, rfl, rfl, hvp.vR_eq⟩ rfl rfl,
            fun h0 => by dsimp [GameState.record]; rw [h0]⟩)

end GenericMainSteps

/-! ### 5. Shared `afterCorr` Builders (`pre_ge`, `allResolved`, `postCorr`) -/

section AfterCorrBuilders

variable [DecidableEq T] [DecidableEq M] [DecidableEq E]
  {ops : BucketStOps HSt T Sig K I} {inB : ℕ → Bool} {extraPre : HSt → Prop}
  {trackAuth : Bool} {Δcka : ℕ} {tL : Option ℕ} {t : ℕ}

local notation "SSG" => SyncStepMainGen ops inB extraPre trackAuth Δcka tL t
local notation "rCR" => resolveCorrRootGen ops

theorem SyncStepMainGen.mk_afterCorr_core
    {esL esR : EsPGen HSt} {spL spR spL1 spR1 : PRNGGs} {hL' hR' : HSt} (P : Party)
    (hsync : SSG esL spL esR spR) (hex : ops.extra hL' = ops.extra hR')
    (hcL : ops.cache hL' = ops.cache esL.h) (hcR : ops.cache hR' = ops.cache esR.h)
    (hahead : trackAuth = true → postLeak tL (esR.g.afterCorr P) = false →
      ∀ Q, (esR.g.afterCorr P).epoch Q.other < (esR.g.afterCorr P).epoch Q →
        lastLeakGuessAdmissible (2 + Δcka) tL ((esR.g.afterCorr P).epoch Q) = true →
        ∃ r ∈ (esR.g.afterCorr P).trans, r.pos.sender = Q ∧ r.pos.epoch = (esR.g.afterCorr P).epoch Q ∧
          r.pos ∉ (esR.g.afterCorr P).comp)
    (hmode : ModeMainGen ops inB extraPre tL t
      { g := esL.g.afterCorr P, h := hL' } spL1 { g := esR.g.afterCorr P, h := hR' } spR1) :
    SSG { g := esL.g.afterCorr P, h := hL' } spL1 { g := esR.g.afterCorr P, h := hR' } spR1 := by
  refine ⟨rfl, rfl, eraseSt_afterCorr hsync.g_eq P, hex, hsync.vp_base,
    fun e' hgt => by rw [hcL, hcR]; exact hsync.cache_gt_max e' hgt,
    hsync.epoch_le, hsync.epoch_sends, hsync.trans_epoch, fun htr pos' hpos' => ?_, hahead, hmode⟩
  dsimp only [GameState.afterCorr, GameState.leak] at hpos' ⊢
  rcases List.mem_append.mp hpos' with hmap | hmem
  · obtain ⟨r, hr_filt, rfl⟩ := List.mem_map.mp hmap
    exact (hsync.trans_epoch r (List.mem_filter.mp hr_filt).1).1
  · exact hsync.comp_epoch htr pos' hmem

theorem SyncStepMainGen.mk_afterCorr
    {esL esR : EsPGen HSt} {spL spR spL1 spR1 : PRNGGs} {hL' hR' : HSt} (P : Party)
    (hsync : SSG esL spL esR spR) (hex : ops.extra hL' = ops.extra hR')
    (hcL : ops.cache hL' = ops.cache esL.h) (hcR : ops.cache hR' = ops.cache esR.h)
    (hpl_ac : postLeak tL (esR.g.afterCorr P) = true)
    (hmode : ModeMainGen ops inB extraPre tL t
      { g := esL.g.afterCorr P, h := hL' } spL1 { g := esR.g.afterCorr P, h := hR' } spR1) :
    SSG { g := esL.g.afterCorr P, h := hL' } spL1 { g := esR.g.afterCorr P, h := hR' } spR1 :=
  hsync.mk_afterCorr_core P hex hcL hcR (fun _ h => by rw [hpl_ac] at h; cases h) hmode

theorem SyncStepMainGen.of_afterCorr_pre_ge
    {esL esR : EsPGen HSt} {spL spR spL1 spR1 : PRNGGs} {hL' hR' : HSt} (P : Party) (σC : Sig)
    (hsync : SSG esL spL esR spR) (hm : ModePreGen ops inB extraPre tL t esL spL esR spR)
    (hle_other : esR.g.epoch P.other ≤ esR.g.epoch P) (hge_tH : healEpoch tL ≤ esR.g.epoch P)
    (hσC : esR.g.epoch P ≤ t → spPinStepGen inB t (max (esR.g.epoch .A) (esR.g.epoch .B)) spR.σ = some σC)
    (hex : ops.extra hL' = ops.extra hR')
    (hcL : ops.cache hL' = ops.cache esL.h) (hcR : ops.cache hR' = ops.cache esR.h)
    (hcrL' : ops.corrRoot hL' = some (esR.g.epoch P, σC))
    (hcrR' : ops.corrRoot hR' = some (esR.g.epoch P, σC)) :
    SSG { g := esL.g.afterCorr P, h := hL' } spL1 { g := esR.g.afterCorr P, h := hR' } spR1 := by
  have he_max : esR.g.epoch P = max (esR.g.epoch .A) (esR.g.epoch .B) := by
    cases P <;> simp [Party.other] at hle_other ⊢ <;> bound_solve
  have hpl_ac : postLeak tL (esR.g.afterCorr P) = true := postLeak_leak_of_ge_healEpoch esR.g (he_max ▸ hge_tH)
  have hres_P := RelStepRootOpt.resolve_after_set_corrRoot_gen ops hcrL' hcrR' hge_tH hσC (hm.vp_root P)
  refine hsync.mk_afterCorr P hex hcL hcR hpl_ac ?_
  by_cases heq_o : esR.g.epoch P.other = esR.g.epoch P
  · refine .allResolved ⟨hpl_ac, fun Q => ?_, fun e' he' => ?_⟩
    · dsimp only [GameState.afterCorr, GameState.leak]
      by_cases hQ : Q = P
      · subst Q; exact hres_P
      · rw [party_eq_other_of_ne_main hQ, heq_o]
        exact RelStepRootOpt.resolve_after_set_corrRoot_gen ops hcrL' hcrR' hge_tH hσC
          (show RelStepRootOpt (healEpoch tL) t _ (esR.g.epoch P) _ _ by simpa [heq_o] using hm.vp_root P.other)
    · dsimp only [GameState.afterCorr, GameState.leak] at he' ⊢
      have hmin_e : min (esR.g.epoch .A) (esR.g.epoch .B) = esR.g.epoch P := by
        cases P <;> simp [Party.other] at heq_o ⊢ <;> bound_solve
      rw [hmin_e, he_max] at he'; rw [hcL, hcR]; exact Or.inl (hsync.cache_gt_max e' he')
  · have hlt_o : esR.g.epoch P.other < esR.g.epoch P := Nat.lt_of_le_of_ne hle_other heq_o
    have hle_1 := hsync.epoch_le P
    refine .postCorr ⟨hpl_ac, P, esR.g.epoch P, σC, hge_tH, by simp [GameState.afterCorr],
      hcrL', hcrR', rfl, hres_P, by dsimp only [GameState.afterCorr, GameState.leak]; bound_solve,
      hsync.epoch_sends P hlt_o, fun hne => RelStepRootOpt.eq_of_ne_t (by bound_solve) (hm.vp_root P.other), fun e' he' => ?_⟩
    rw [hcL, hcR]
    by_cases heq_e : e' = esR.g.epoch P
    · subst e'
      rcases hm.cache_rel (esR.g.epoch P) with hnone | ⟨Tc, rL, rR, k, hc1, hc2, hr_c⟩
      · exact Or.inl hnone
      · let ⟨σOut, h1, h2⟩ := RelStepRootOpt.resolve_after_set_corrRoot_gen ops hcrL' hcrR' hge_tH hσC hr_c
        exact Or.inr ⟨Tc, rL, rR, k, σOut, hc1, hc2, h1, h2⟩
    · exact Or.inl (hsync.cache_gt_max e' (by rw [← he_max]; bound_solve))

theorem SyncStepMainGen.of_afterCorr_allResolved
    {esL esR : EsPGen HSt} {spL spR : PRNGGs} {hL' hR' : HSt} (P : Party)
    (hsync : SSG esL spL esR spR) (hm : ModeAllResolvedGen ops tL esL esR)
    (hex : ops.extra hL' = ops.extra hR')
    (hcL : ops.cache hL' = ops.cache esL.h) (hcR : ops.cache hR' = ops.cache esR.h)
    (hpresL : ∀ {ep r τ}, rCR esL.h ep r = some τ → rCR hL' ep r = some τ)
    (hpresR : ∀ {ep r τ}, rCR esR.h ep r = some τ → rCR hR' ep r = some τ) :
    SSG { g := esL.g.afterCorr P, h := hL' } spL { g := esR.g.afterCorr P, h := hR' } spR := by
  have hpl_ac : postLeak tL (esR.g.afterCorr P) = true := postLeak_leak_of_true _ hm.pl_true
  refine hsync.mk_afterCorr P hex hcL hcR hpl_ac
    (.allResolved ⟨hpl_ac, fun Q => let ⟨τ, h1, h2⟩ := hm.vp_res Q; ⟨τ, hpresL h1, hpresR h2⟩, fun e' he' => ?_⟩)
  rcases hm.cache_res e' he' with ⟨hn1, hn2⟩ | ⟨Tc, rL, rR, k, τ, hc1, hc2, hr1, hr2⟩
  · exact Or.inl ⟨hcL ▸ hn1, hcR ▸ hn2⟩
  · exact Or.inr ⟨Tc, rL, rR, k, τ, hcL ▸ hc1, hcR ▸ hc2, hpresL hr1, hpresR hr2⟩

theorem SyncStepMainGen.of_afterCorr_postCorr
    {esL esR : EsPGen HSt} {spL spR : PRNGGs} (P : Party)
    (hsync : SSG esL spL esR spR) (hm : ModePostCorrGen ops tL t esL esR) :
    SSG { g := esL.g.afterCorr P, h := esL.h } spL { g := esR.g.afterCorr P, h := esR.h } spR := by
  rcases hm with ⟨hpl, Q_corr, eC, σC, htH_eC, hmem_corr, hcrL, hcrR, hep_Qc, hres_Qc, hep_Qo, hsends_Qc, hroot_Qo, hcache_ge⟩
  have hpl_ac : postLeak tL (esR.g.afterCorr P) = true := postLeak_leak_of_true _ hpl
  exact hsync.mk_afterCorr P hsync.extra_eq rfl rfl hpl_ac
    (.postCorr ⟨hpl_ac, Q_corr, eC, σC, htH_eC, by simp [GameState.afterCorr, hmem_corr],
      hcrL, hcrR, hep_Qc, hres_Qc, hep_Qo, hsends_Qc, hroot_Qo, hcache_ge⟩)

theorem both_corrs_of_postCorr_eq_t
    {esL esR : EsPGen HSt} {spL spR : PRNGGs} (hsync : SSG esL spL esR spR)
    (htLo : healEpoch tL ≤ t) {Q_corr : Party} {eC : ℕ}
    (htH_eC : healEpoch tL ≤ eC) (hmem_corr : (Q_corr, eC) ∈ esR.g.corrs)
    (hep_Qo : esR.g.epoch Q_corr.other + 1 = eC) (heC1 : eC - 1 = t) :
    ∀ P' : Party, ∃ e, (P', e) ∈ (esL.g.afterCorr Q_corr.other).corrs ∧ ltOpt tL e = true := by
  intro P'; dsimp only [GameState.afterCorr, GameState.leak]
  by_cases hP' : P' = Q_corr.other
  · subst P'; exact ⟨esL.g.epoch Q_corr.other, List.mem_cons_self, by
      rw [eraseSt_epoch hsync.g_eq]; exact ltOpt_of_ge_healEpoch (by bound_solve)⟩
  · have hP'_Qc : P' = Q_corr := by have := party_eq_other_of_ne_main hP'; rw [Party.other_other] at this; exact this
    subst P'
    exact ⟨eC, List.mem_cons_of_mem _ (by rw [eraseSt_corrs hsync.g_eq]; exact hmem_corr), ltOpt_of_ge_healEpoch htH_eC⟩

end AfterCorrBuilders

@[expose] def revealMainGen (ops : BucketStOps HSt T Sig K I) (setExtraCorr : HSt → ℕ → HSt)
    (tL : Option ℕ) (ctx : Ctx') (vp : VP') : HMGen HSt (Option (PartyState Γ T Sig SS RS)) := do
  let tH := healEpoch tL; let e := vp.tcur; let eMax := max (ctx.epoch .A) (ctx.epoch .B)
  let pl := postLeak tL ctx; let h0 ← get
  match resolveCorrRootGen ops h0 e vp.root with
  | some σ =>
    if !(e < tH) && (ops.corrRoot h0).isNone then modify fun s => ops.updCorrRoot s (some (e, σ))
    if !pl && !(e < tH) then modify fun s => setExtraCorr s e
    return some (realParty vp vp.γ σ vp.vS vp.vR)
  | none =>
    if !pl && (ops.corrRoot h0).isNone && !(e < tH) && (e == eMax) then
      match ← StateT.lift (PRFPRNG.corrQuery (State := Sig) (Input := I) (Output := K)) with
      | none => return none
      | some σOut =>
        modify fun s => ops.updCorrRoot s (some (e, σOut))
        modify fun s => setExtraCorr s e
        return some (realParty vp vp.γ σOut vp.vS vp.vR)
    else return none

@[expose] def corrRawMainGen (ops : BucketStOps HSt T Sig K I) (setExtraCorr : HSt → ℕ → HSt)
    (allow : Ctx' → Party → Bool) (tL : Option ℕ) (P : Party) : EMGen HSt (Option (PartyState Γ T Sig SS RS)) := do
  let es ← get
  if es.abort || es.g.win || !allow es.g P then return none
  match ← liftH (revealMainGen ops setExtraCorr tL es.g (es.g.st P)) with
  | none => abortE; return none
  | some stOut => modify fun es => { es with g := es.g.afterCorr P }; return some stOut

abbrev CorrRawPost (ops : BucketStOps HSt T Sig K I) (inB : ℕ → Bool)
    (extraPre : HSt → Prop) (trackAuth : Bool) (Δcka t : ℕ) (tL : Option ℕ)
    (Doom : EsPGen HSt → Prop) (win0 : Bool)
    (rL rR : (Option (PartyState Γ T Sig SS RS) × EsPGen HSt) × PRNGGs) : Prop :=
  Doom rL.1.2 ∨
  (rL.1.1 = rR.1.1 ∧ SyncStepMainGen ops inB extraPre trackAuth Δcka tL t rL.1.2 rL.2 rR.1.2 rR.2 ∧
    (win0 = false → rR.1.2.g.win = false))

theorem leComp_corrRaw_main_gen [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E]
    [SampleableType KR] [SampleableType I] [SampleableType K]
    (ops : BucketStOps HSt T Sig K I) (setExtraCorr : HSt → ℕ → HSt)
    (hcache_cr : ∀ h v, ops.cache (ops.updCorrRoot h v) = ops.cache h)
    (hcr_cr : ∀ h v, ops.corrRoot (ops.updCorrRoot h v) = v)
    (hextra_cr : ∀ h v, ops.extra (ops.updCorrRoot h v) = ops.extra h)
    (hse_cache : ∀ h e, ops.cache (setExtraCorr h e) = ops.cache h)
    (hse_cr : ∀ h e, ops.corrRoot (setExtraCorr h e) = ops.corrRoot h)
    (hse_extra : ∀ hL hR e, ops.extra hL = ops.extra hR →
      ops.extra (setExtraCorr hL e) = ops.extra (setExtraCorr hR e))
    (inB : ℕ → Bool) (extraPre : HSt → Prop) (trackAuth : Bool)
    (allow : Ctx' → Party → Bool) (hallow_er : ∀ {gL gR : Ctx'}, eraseSt gL = eraseSt gR → ∀ P, allow gL P = allow gR P)
    (prng : PRFPRNG KR Sig I K) (Δcka t : ℕ) (tL : Option ℕ) (htLo : healEpoch tL ≤ t)
    (Doom : EsPGen HSt → Prop) (hDoom_abort : ∀ es, es.abort = true → Doom es)
    (hDoom_bothCorrs : ∀ es, (∀ P' : Party, ∃ e, (P', e) ∈ es.g.corrs ∧ ltOpt tL e = true) → Doom es)
    (P : Party) {esL esR : EsPGen HSt} {spL spR : PRNGGs}
    (hsync : SyncStepMainGen ops inB extraPre trackAuth Δcka tL t esL spL esR spR)
    (hPreDoomLeak : ∀ l, tL = some l → allow esR.g P = true → esR.g.win = false →
      ModePreGen ops inB extraPre (some l) t esL spL esR spR →
      esR.g.epoch P < l + 2 → l < max (esR.g.epoch .A) (esR.g.epoch .B) →
      Doom { g := esL.g.afterCorr P, h := esL.h })
    (hPreGeLtOther : allow esR.g P = true → esR.g.win = false →
      ModePreGen ops inB extraPre tL t esL spL esR spR →
      healEpoch tL ≤ esR.g.epoch P → esR.g.epoch P < esR.g.epoch P.other →
      LeComp (CorrRawPost ops inB extraPre trackAuth Δcka t tL Doom esR.g.win)
        ((simulateQ (pImpl prng) ((corrRawMainGen ops setExtraCorr allow tL P).run esL)).run spL)
        ((simulateQ (pImpl prng) ((corrRawMainGen ops setExtraCorr allow tL P).run esR)).run spR)) :
    LeComp (CorrRawPost ops inB extraPre trackAuth Δcka t tL Doom esR.g.win)
      ((simulateQ (pImpl prng) ((corrRawMainGen ops setExtraCorr allow tL P).run esL)).run spL)
      ((simulateQ (pImpl prng) ((corrRawMainGen ops setExtraCorr allow tL P).run esR)).run spR) := by
  by_cases hguard : (false || esR.g.win || !allow esR.g P) = true
  · unfold corrRawMainGen; run_simp [hsync.abortL, hsync.abortR, eraseSt_win hsync.g_eq, hallow_er hsync.g_eq P, hguard]
    exact LeComp.pure (Or.inr ⟨rfl, hsync, id⟩)
  · have hwinR0 : esR.g.win = false := by
      simp only [Bool.false_or, Bool.or_eq_true, not_or, Bool.not_eq_true] at hguard; exact hguard.1
    have hallow : allow esR.g P = true := by cases h : allow esR.g P <;> simp [h, hwinR0] at hguard ⊢
    set eMax := max (esR.g.epoch .A) (esR.g.epoch .B)
    have hvp := hsync.vp_base P; have hpl_eq := eraseSt_postLeak (tL := tL) hsync.g_eq; have hep_eq := eraseSt_epoch hsync.g_eq
    have hreal_eq : ∀ σ : Sig,
        realParty (esL.g.st P) (esL.g.st P).γ σ (esL.g.st P).vS (esL.g.st P).vR =
        realParty (esR.g.st P) (esR.g.st P).γ σ (esR.g.st P).vS (esR.g.st P).vR := fun σ => by
      dsimp only [realParty]
      rw [hvp.id_L, hvp.id_R, hvp.γ_eq, hvp.Tcur_eq, hvp.tcur_L, hvp.tcur_R, hvp.vS_eq, funext hvp.vR_eq]
    have hstep_run (es : EsPGen HSt) (ha : es.abort = false) (hw : es.g.win = false) (hal : allow es.g P = true) :
        (corrRawMainGen ops setExtraCorr allow tL P).run es =
        ((revealMainGen ops setExtraCorr tL es.g (es.g.st P)).run es.h >>= fun r => match r.1 with
          | none => pure (none, { g := es.g, h := r.2, abort := true })
          | some stOut => pure (some stOut, { g := es.g.afterCorr P, h := r.2 })) := by
      unfold corrRawMainGen; run_simp [ha, hw, hal, Bool.false_or, Bool.not_true, Bool.or_self, run_liftH]
      congr 1; funext ⟨o, _⟩; cases o <;> simp [abortE, ha]
    have hwinL0 := (eraseSt_win hsync.g_eq).trans hwinR0; have hallowL := (hallow_er hsync.g_eq P).trans hallow
    rcases hsync.mode with hm | hm | hm
    · by_cases hlt_tH : esR.g.epoch P < healEpoch tL
      · obtain ⟨l, rfl, hlt_l2⟩ : ∃ l, tL = some l ∧ esR.g.epoch P < l + 2 := by
          cases tL with | none => simp [healEpoch] at hlt_tH | some l => exact ⟨l, rfl, by simpa [healEpoch] using hlt_tH⟩
        obtain ⟨σ, hrL, hrR⟩ := (hm.vp_root P).some_of_lt_tH htLo hlt_tH
        rw [hstep_run esL hsync.abortL hwinL0 hallowL, hstep_run esR hsync.abortR hwinR0 hallow]
        unfold revealMainGen; run_simp [hvp.tcur_L, hvp.tcur_R, resolveCorrRootGen_of_none ops hm.corrRootL,
          resolveCorrRootGen_of_none ops hm.corrRootR, hrL, hrR, hlt_tH, decide_true, Bool.not_true, Bool.false_and, Bool.and_false]
        by_cases hmax_le : eMax ≤ l
        · refine LeComp.pure (Or.inr ⟨congrArg some (hreal_eq σ),
            hsync.mk_afterCorr_core P hsync.extra_eq rfl rfl (fun _ _ Q _ hadm_Q => by
              dsimp only [GameState.afterCorr, GameState.leak] at hadm_Q
              simp [lastLeakGuessAdmissible, healedBy] at hadm_Q
              have : esR.g.epoch Q ≤ eMax := by cases Q <;> simp [eMax]
              bound_solve)
              (.pre ⟨postLeak_afterCorr_false_of_le P hm.pl_false hmax_le, hm.corrRootL, hm.corrRootR,
                hm.extra_pre, hm.vp_root, hm.cache_rel, hm.fTable_ne, hm.table_t, hm.spL_b, hm.spR_b,
                hm.sp_σ_lt, hm.spR_prf_le, hm.spR_prng, hm.spR_corr⟩), id⟩)
        · exact LeComp.pure (Or.inl (hPreDoomLeak l rfl hallow hwinR0 hm hlt_l2 (Nat.lt_of_not_le hmax_le)))
      · have hge_tH : healEpoch tL ≤ esR.g.epoch P := Nat.le_of_not_lt hlt_tH
        by_cases hle_other : esR.g.epoch P.other ≤ esR.g.epoch P
        · have he_max : esR.g.epoch P = max (esR.g.epoch .A) (esR.g.epoch .B) := by
            cases P <;> simp [Party.other] at hle_other ⊢ <;> bound_solve
          have hfin (σC : Sig) (spL1 spR1 : PRNGGs) (hσC : esR.g.epoch P ≤ t → spPinStepGen inB t eMax spR.σ = some σC) :=
            hsync.of_afterCorr_pre_ge (hL' := setExtraCorr (ops.updCorrRoot esL.h (some (esR.g.epoch P, σC))) (esR.g.epoch P))
              (hR' := setExtraCorr (ops.updCorrRoot esR.h (some (esR.g.epoch P, σC))) (esR.g.epoch P))
              (spL1 := spL1) (spR1 := spR1) P σC hm hle_other hge_tH hσC
              (hse_extra _ _ _ (by rw [hextra_cr, hextra_cr]; exact hsync.extra_eq))
              ((hse_cache ..).trans (hcache_cr ..)) ((hse_cache ..).trans (hcache_cr ..))
              ((hse_cr ..).trans (hcr_cr ..)) ((hse_cr ..).trans (hcr_cr ..))
          rw [hstep_run esL hsync.abortL hwinL0 hallowL, hstep_run esR hsync.abortR hwinR0 hallow]
          unfold revealMainGen; run_simp [hvp.tcur_L, hvp.tcur_R, hep_eq, hpl_eq, hm.pl_false,
            resolveCorrRootGen_of_none ops hm.corrRootL, resolveCorrRootGen_of_none ops hm.corrRootR,
            hm.corrRootL, hm.corrRootR, Option.isNone_none, hlt_tH, decide_false, Bool.not_false, Bool.and_self]
          rcases hm.vp_root P with ⟨_, _⟩ | ⟨_, hlt_t, hrL, hrR⟩ | ⟨heq_t, ⟨σ0, hrL, hpin0⟩, hrR⟩ | ⟨_, σ, hrL, hrR⟩
          · bound_solve
          · run_simp [hrL, hrR, ← he_max, beq_self_eq_true, Bool.and_self, simulateQ_pImpl_stateT_lift,
              simulateQ_pImpl_corrQuery, run_corrImpl, hm.spR_prf_le (by rw [← he_max]; bound_solve),
              hm.sp_σ_lt (by rw [← he_max]; exact hlt_t)]
            cases hprfL : spL.prf
            · run_simp; exact LeComp.pure (Or.inr ⟨congrArg some (hreal_eq spR.σ),
                hfin spR.σ _ _ (fun hle => by dsimp only [eMax]; rw [← he_max]; simp [spPinStepGen, hle]), id⟩)
            · run_simp; exact LeComp.pure_left _ _ fun _ _ => Or.inl (hDoom_abort _ rfl)
          · have hpin_eq : spPinStepGen inB t (max (esR.g.epoch .A) (esR.g.epoch .B)) spR.σ = some spR.σ := by
              rw [← he_max, heq_t]; simp [spPinStepGen]
            have hσ0_eq : σ0 = spR.σ := by rw [hpin_eq] at hpin0; rcases hpin0 with h1 | h2 <;> [cases h1; cases h2]; rfl
            subst hσ0_eq
            run_simp [hrL, hrR, ← he_max, beq_self_eq_true, Bool.and_self, simulateQ_pImpl_stateT_lift,
              simulateQ_pImpl_corrQuery, run_corrImpl, hm.spR_prf_le (by rw [← he_max]; bound_solve)]
            exact LeComp.pure (Or.inr ⟨congrArg some (hreal_eq spR.σ), hfin spR.σ _ _ (fun _ => hpin_eq), id⟩)
          · run_simp [hrL, hrR]
            exact LeComp.pure (Or.inr ⟨congrArg some (hreal_eq σ), hfin σ _ _ (fun _ => by bound_solve), id⟩)
        · exact hPreGeLtOther hallow hwinR0 hm hge_tH (Nat.lt_of_not_le hle_other)
    · obtain ⟨σ, hresL, hresR⟩ := hm.vp_res P
      let mkH (h : HSt) := if !(decide (esR.g.epoch P < healEpoch tL)) && (ops.corrRoot h).isNone
        then ops.updCorrRoot h (some (esR.g.epoch P, σ)) else h
      have hpres {h : HSt} {ep r τ} (hr : resolveCorrRootGen ops h ep r = some τ) : resolveCorrRootGen ops (mkH h) ep r = some τ := by
        dsimp only [mkH]; split_ifs with hc
        · exact resolveCorrRootGen_set_of_isNone ops (by simp at hc; simp [hc.2]) hr
        · exact hr
      have hsync_out := hsync.of_afterCorr_allResolved P hm (hL' := mkH esL.h) (hR' := mkH esR.h)
        (by dsimp only [mkH]; split_ifs <;> simp [hextra_cr, hsync.extra_eq])
        (by dsimp only [mkH]; split_ifs <;> [exact hcache_cr ..; rfl])
        (by dsimp only [mkH]; split_ifs <;> [exact hcache_cr ..; rfl]) hpres hpres
      rw [hstep_run esL hsync.abortL hwinL0 hallowL, hstep_run esR hsync.abortR hwinR0 hallow]
      unfold revealMainGen; run_simp [hvp.tcur_L, hvp.tcur_R, hpl_eq, hm.pl_true, hresL, hresR, Bool.not_true, Bool.false_and]
      by_cases hL : (!(decide (esR.g.epoch P < healEpoch tL)) && (ops.corrRoot esL.h).isNone) = true <;>
        by_cases hR : (!(decide (esR.g.epoch P < healEpoch tL)) && (ops.corrRoot esR.h).isNone) = true <;>
        run_simp [hL, hR] <;>
        exact LeComp.pure (Or.inr ⟨congrArg some (hreal_eq σ), by simpa only [mkH, hL, hR, Bool.false_eq_true, ↓reduceIte] using hsync_out, id⟩)
    · have hsync_pc := hsync.of_afterCorr_postCorr P hm
      rcases hm with ⟨hpl, Q_corr, eC, σC, htH_eC, hmem_corr, hcrL, hcrR, hep_Qc, hres_Qc, hep_Qo, hsends_Qc, hroot_Qo, _⟩
      have hisL : (ops.corrRoot esL.h).isNone = false := by simp [hcrL]
      have hisR : (ops.corrRoot esR.h).isNone = false := by simp [hcrR]
      rw [hstep_run esL hsync.abortL hwinL0 hallowL, hstep_run esR hsync.abortR hwinR0 hallow]
      unfold revealMainGen; run_simp [hvp.tcur_L, hvp.tcur_R, hpl_eq, hpl, Bool.not_true, Bool.false_and]
      by_cases hP_Qc : P = Q_corr
      · subst P; obtain ⟨σ, hresL, hresR⟩ := hres_Qc
        run_simp [hresL, hresR, hisL, hisR, Bool.and_false]
        exact LeComp.pure (Or.inr ⟨congrArg some (hreal_eq σ), hsync_pc, id⟩)
      · have hP_Qo := party_eq_other_of_ne_main hP_Qc; subst P
        by_cases hne_t : eC - 1 ≠ t
        · have hres_eq : resolveCorrRootGen ops esL.h (esR.g.epoch Q_corr.other) (esL.g.st Q_corr.other).root =
              resolveCorrRootGen ops esR.h (esR.g.epoch Q_corr.other) (esR.g.st Q_corr.other).root := by
            rw [hroot_Qo hne_t]; exact resolveCorrRootGen_eq_of_corrRoot_eq ops (hcrL.trans hcrR.symm) _ _
          rw [hres_eq]
          cases resolveCorrRootGen ops esR.h (esR.g.epoch Q_corr.other) (esR.g.st Q_corr.other).root with
          | none => run_simp; exact LeComp.pure (Or.inl (hDoom_abort _ rfl))
          | some σ => run_simp [hisL, hisR, Bool.and_false]; exact LeComp.pure (Or.inr ⟨congrArg some (hreal_eq σ), hsync_pc, id⟩)
        · cases resolveCorrRootGen ops esL.h (esR.g.epoch Q_corr.other) (esL.g.st Q_corr.other).root with
          | none => run_simp; exact LeComp.pure_left _ _ fun _ _ => Or.inl (hDoom_abort _ rfl)
          | some _ =>
            run_simp [hisL, Bool.and_false]
            exact LeComp.pure_left _ _ fun _ _ =>
              Or.inl (hDoom_bothCorrs _ (both_corrs_of_postCorr_eq_t hsync htLo htH_eC hmem_corr hep_Qo (Decidable.of_not_not hne_t)))

end SharedHop2bMain

/-! ### 6. `BucketPRNGAuth` Hop-2b `Main` Instantiation & Public Bridge -/

section Hop2bMainAuth

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

variable {KC Γ CCoins T I KR Sig K SS RS M E : Type}

local notation "EsP" =>
  EState (VP Γ T (Option Sig) SS RS) M (Header T × E) (PRNGBucketAuthState T Sig K I)
local notation "EsPw" => PRNGBucketAuthEState Γ T Sig SS RS M E K I
local notation "PRNGGs" => PRFPRNG.GameState Sig I K
local notation "VP'" => VP Γ T (Option Sig) SS RS
local notation "Ctx'" => Ctx Γ T (Option Sig) SS RS M E

private def DoomedMain (Δcka : ℕ) (tL : Option ℕ) (st : EsPw) : Prop :=
  st.1.abort = true ∨
  (∀ P : Party, ∃ e, (P, e) ∈ st.1.g.corrs ∧ ltOpt tL e = true) ∨
  (∃ l ∈ st.1.g.leaks, ltOpt tL l = true ∧
    ∀ tWin, lastLeakGuessAdmissible (2 + Δcka) tL tWin = true → l < tWin)

private theorem authOutBucket_eq_false_of_doomedMain [DecidableEq T] [DecidableEq M] [DecidableEq E]
    {Δcka : ℕ} {tL : Option ℕ} {st : EsPw} (hd : DoomedMain Δcka tL st) :
    authOutBucket Δcka tL st = false := by
  rcases st with ⟨es, winEp⟩
  rcases hd with hab | hcorrs | ⟨l_bad, hmem_l, hlt_l, hgt_l⟩
  · dsimp only at hab; cases winEp <;> simp [authOutBucket, hab]
  · cases winEp with
    | none => rfl
    | some tWin =>
      obtain ⟨e, hmem, hlt⟩ := hcorrs (Party.receiverOf tWin); dsimp only at hmem
      have hall : es.g.corrs.all (fun pe => !(pe.1 == Party.receiverOf tWin && ltOpt tL pe.2)) = false :=
        List.all_eq_false.mpr ⟨(Party.receiverOf tWin, e), hmem, by simp [hlt]⟩
      dsimp only [authOutBucket, authLosingConditionsAvoided]; rw [hall]; simp
  · cases winEp with
    | none => rfl
    | some tWin =>
      dsimp only [authOutBucket, authLosingConditionsAvoided] at hmem_l ⊢
      by_cases hadm : lastLeakGuessAdmissible (2 + Δcka) tL tWin = true
      · have hleaks : es.g.leaks.all (fun l => !(ltOpt tL l && decide (l < tWin))) = false :=
          List.all_eq_false.mpr ⟨l_bad, hmem_l, by simp [hlt_l, hgt_l tWin hadm]⟩
        rw [hleaks]; simp
      · simp [Bool.eq_false_iff.mpr hadm]

private theorem doomedMain_of_afterCorr_leak {Δcka l eBad : ℕ} {P : Party}
    {g : Ctx Γ T (Option Sig) SS RS M E} {h' : PRNGBucketAuthState T Sig K I} {winEp : Option ℕ}
    (hpl0 : postLeak (some l) g = false) (heMax : max (g.epoch .A) (g.epoch .B) = eBad)
    (hl_lt : l < eBad) (hlt_adm : eBad < l + (2 + Δcka)) :
    DoomedMain Δcka (some l) ({ g := g.afterCorr P, h := h' }, winEp) := by
  refine Or.inr (Or.inr ⟨eBad, ?_, by simp [ltOpt, hl_lt], fun tWin hadm => by
    simp [lastLeakGuessAdmissible, healedBy] at hadm; bound_solve⟩)
  dsimp only [GameState.afterCorr, GameState.leak]; unfold postLeak at hpl0; rw [heMax]
  cases hcur : g.tL with
  | none => simp [maxOpt]
  | some cur =>
    rw [hcur] at hpl0; simp [ltOpt] at hpl0
    simp [maxOpt, show max cur eBad = eBad by bound_solve]

private abbrev SyncAuth (Δcka : ℕ) (tL : Option ℕ) (t : ℕ)
    (esL : EsP) (spL : PRNGGs) (esR : EsP) (spR : PRNGGs) : Prop :=
  SyncStepMainGen (authStOps (T := T)) (fun _ => true) (fun _ => True) true Δcka tL t esL spL esR spR

private def StepRelMain (Δcka : ℕ) (tL : Option ℕ) (t : ℕ) {α : Type}
    (rL rR : (α × EsPw) × PRNGGs) : Prop :=
  DoomedMain Δcka tL rL.1.2 ∨
  (rL.1.1 = rR.1.1 ∧ rL.1.2.2 = rR.1.2.2 ∧
    SyncAuth Δcka tL t rL.1.2.1 rL.2 rR.1.2.1 rR.2)

section MainStepsAuth

variable [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
  [SampleableType KR] [SampleableType CCoins] [SampleableType I] [SampleableType K]
  {cka : CKAScheme KC Γ CCoins T I} {prng : PRFPRNG KR Sig I K}
  {fs : FSAEADScheme K SS RS (Header T) M E} {Δcka qep : ℕ} {tL : Option ℕ}

local notation "hkM" => hooksPRNGBucketAuthMain cka prng fs Δcka qep tL
local notation "opsA" => authStOps (T := T)
local notation "DM" => DoomedMain Δcka tL
local notation "SA" => SyncAuth Δcka tL
local notation "stepM" => fun m => stepPBucketGen prng (hkM m) Δcka qep fs.maxSkip tL false

private theorem authHooksMainSpec :
    HooksMainSpec opsA cka prng fs qep tL (fun _ => true)
      (lastLeakGuessAdmissible (2 + Δcka) tL) (fun _ => True) (fun _ _ h => h) hkM where
  cache_updCorrRoot _ _ := rfl; corrRoot_updCorrRoot _ _ := rfl; extra_updCorrRoot _ _ := rfl
  preSend_false _ _ := rfl; preSend_cache _ _ _ := rfl; preSend_corrRoot _ _ _ := rfl
  preSend_extra_eq _ _ _ _ _ := rfl; extraPre_updCache _ _ _ _ := trivial; extraPre_of_extra_eq _ _ _ _ := trivial
  startSend_eq _ _ _ _ _ _ _ _ := by simp only [hooksPRNGBucketAuthMain, hooksPRNGBucketAuthHybrid, rootHybridGen_auth]; rfl
  startRecv_eq _ _ _ t0 _ _ tn0 h0 := by
    dsimp only [hooksPRNGBucketAuthMain, startRecvMainGen, authStOps]; run_simp
    rcases h0.cache t0 with _ | ⟨Tc, σc, _⟩
    · rfl
    · by_cases h : Tc = tn0
      · simp only [h, ↓reduceIte, StateT.run_pure]; cases σc <;> [cases h0.corrRoot <;> rfl; rfl]
      · simp only [h, ↓reduceIte]
  fsSend_eq _ _ _ _ _ _ _ _ := rfl; fsRecv_eq _ _ _ _ _ _ _ _ := rfl; commit_eq _ _ _ _ _ := rfl

private theorem leComp_corr_main_auth (t : ℕ) (htLo : healEpoch tL ≤ t) (P : Party)
    {esL esR : EsP} {winEp : Option ℕ} {spL spR : PRNGGs} (hsync : SA t esL spL esR spR) :
    LeComp (StepRelMain Δcka tL t) (stepM t (.inr (.inr P)) (esL, winEp) spL)
      (stepM (t + 1) (.inr (.inr P)) (esR, winEp) spR) := by
  have hrev_eq (m : ℕ) (ctx : Ctx') (vp : VP') (h : PRNGBucketAuthState T Sig K I) :
      ((hkM m).reveal ctx P vp).run h = (revealMainGen opsA (fun s _ => s) tL ctx vp).run h := by
    have hres : resolveCorrRoot h vp.tcur vp.root = resolveCorrRootGen opsA h vp.tcur vp.root := by
      cases vp.root <;> [cases h.corrRoot <;> rfl; rfl]
    dsimp only [hooksPRNGBucketAuthMain, hooksPRNGBucketAuthHybrid, revealMainGen]; run_simp; rw [← hres]
    cases resolveCorrRoot h vp.tcur vp.root with
    | some σ =>
      dsimp only [authStOps]
      by_cases hc1 : (!decide (vp.tcur < healEpoch tL) && h.corrRoot.isNone) = true <;>
        by_cases hc2 : (!postLeak tL ctx && !decide (vp.tcur < healEpoch tL)) = true <;>
        simp [hc1, hc2, StateT.run_bind, StateT.run_modify, StateT.run_pure, map_eq_bind_pure_comp]
    | none =>
      dsimp only [authStOps]
      by_cases hc : (!postLeak tL ctx && h.corrRoot.isNone && !decide (vp.tcur < healEpoch tL) &&
          (vp.tcur == max (ctx.epoch .A) (ctx.epoch .B))) = true
      · simp only [hc, ↓reduceIte, liftPBucketAuth, StateT.run_bind, StateT.run_lift,
          map_eq_bind_pure_comp, Function.comp_apply, pure_bind, bind_assoc]; congr 1
      · simp [hc]
  have hcorr_eq (m : ℕ) (es : EsP) (sp : PRNGGs) :
      stepM m (.inr (.inr P)) (es, winEp) sp =
      ((simulateQ (pImpl prng) ((corrRawMainGen opsA (fun s _ => s) GameState.corrAllowed tL P).run es)).run sp >>=
        fun r => pure ((r.1.1, (r.1.2, winEp)), r.2)) := by
    unfold stepPBucketGen implPRNGBucketAuthGen corrRawMainGen; run_simp [QueryImpl.add_apply]; split_ifs
    · rfl
    · simp only [StateT.run_bind, StateT.run_lift, run_liftH, hrev_eq, simulateQ_bind,
        map_eq_bind_pure_comp, Function.comp_apply, pure_bind, bind_assoc]
      congr 1; funext ⟨⟨o, _⟩, _⟩; cases o <;> simp [abortE, StateT.run_bind, StateT.run_set, StateT.run_modify, StateT.run_pure, simulateQ_pure]
  rw [hcorr_eq t esL spL, hcorr_eq (t + 1) esR spR]
  refine (leComp_corrRaw_main_gen opsA (fun s _ => s)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ h => h)
    (fun _ => true) (fun _ => True) true GameState.corrAllowed (fun hg Q => eraseSt_corrAllowed hg Q)
    prng Δcka t tL htLo (fun es => DM (es, winEp)) (fun _ h => Or.inl h)
    (fun _ h => Or.inr (Or.inl h)) P hsync ?_ ?_).bind ?_
  · intro l htL_l hallow _ hm hlt_l2 hlt_max; subst htL_l
    have hlt_adm : max (esR.g.epoch .A) (esR.g.epoch .B) < l + (2 + Δcka) := by
      rcases hsync.corr_epoch_dichotomy hm.pl_false hallow with hle | ⟨heq_o, hadm_f⟩
      · cases P <;> simp [Party.other] at hle hlt_l2 ⊢ <;> bound_solve
      · simp [lastLeakGuessAdmissible, healedBy] at hadm_f; cases P <;> simp [Party.other] at heq_o ⊢ <;> bound_solve
    exact doomedMain_of_afterCorr_leak (by rw [eraseSt_postLeak hsync.g_eq]; exact hm.pl_false)
      (by rw [eraseSt_epoch hsync.g_eq]) hlt_max hlt_adm
  · intro hallow hwinR0 hm hge_tH hlt_other
    rcases hsync.corr_epoch_dichotomy hm.pl_false hallow with hle | ⟨heq_other, hadm_f⟩
    · bound_solve
    · obtain ⟨l, rfl, hadm_lt⟩ : ∃ l, tL = some l ∧ esR.g.epoch P + 1 < l + (2 + Δcka) := by
        cases tL with | none => simp [lastLeakGuessAdmissible, healedBy] at hadm_f | some l => simp [lastLeakGuessAdmissible, healedBy] at hadm_f; exact ⟨l, rfl, hadm_f⟩
      have heMax_eq : max (esR.g.epoch .A) (esR.g.epoch .B) = esR.g.epoch P + 1 := by
        cases P <;> simp [Party.other] at heq_other ⊢ <;> bound_solve
      have hne_max : (esR.g.epoch P == max (esR.g.epoch .A) (esR.g.epoch .B)) = false := by
        rw [heMax_eq]; simp only [beq_eq_false_iff_ne, ne_eq]; bound_solve
      have hvp := hsync.vp_base P; unfold corrRawMainGen revealMainGen
      run_simp [hsync.abortL, (eraseSt_win hsync.g_eq).trans hwinR0, (eraseSt_corrAllowed hsync.g_eq P).trans hallow,
        Bool.false_or, Bool.not_true, Bool.or_self, run_liftH, hvp.tcur_L, eraseSt_epoch hsync.g_eq, resolveCorrRootGen_of_none _ hm.corrRootL]
      rcases hrL_opt : (esL.g.st P).root with _ | _
      · run_simp [hne_max, Bool.and_false, abortE]; exact LeComp.pure_left _ _ fun _ _ => Or.inl (Or.inl rfl)
      · have hdoom (h' : PRNGBucketAuthState T Sig K I) : DoomedMain Δcka (some l) ({ g := esL.g.afterCorr P, h := h' }, winEp) :=
          doomedMain_of_afterCorr_leak (by rw [eraseSt_postLeak hsync.g_eq]; exact hm.pl_false)
            (by rw [eraseSt_epoch hsync.g_eq]; exact heMax_eq) (by simp [healEpoch] at hge_tH; bound_solve) hadm_lt
        have hlt_f := decide_eq_false (Nat.not_lt.mpr hge_tH)
        by_cases hc : (!(decide (esR.g.epoch P < healEpoch (some l))) && ((opsA).corrRoot esL.h).isNone) = true <;>
          (run_simp [hc, hlt_f, Bool.not_false, Bool.and_self]; split_ifs <;> (run_simp; exact LeComp.pure_left _ _ fun _ _ => Or.inl (hdoom _)))
  · rintro ⟨⟨outL, esL'⟩, spL'⟩ ⟨⟨outR, esR'⟩, spR'⟩ (hd | ⟨hout, hsync', _⟩)
    · exact LeComp.pure (Or.inl hd)
    · dsimp only at hout; subst hout; exact LeComp.pure (Or.inr ⟨rfl, rfl, hsync'⟩)

private theorem leComp_stepPMain_auth (t : ℕ) (htLo : healEpoch tL ≤ t)
    (q : (SMSpec Γ T Sig SS RS M CCoins E).Domain) {stL stR : EsPw} {spL spR : PRNGGs}
    (hwinEp : stL.2 = stR.2) (hsync : SA t stL.1 spL stR.1 spR) :
    LeComp (StepRelMain Δcka tL t) (stepM t q stL spL) (stepM (t + 1) q stR spR) := by
  have hSpec : HooksMainSpec opsA cka prng fs qep tL (fun _ => true)
      (lastLeakGuessAdmissible (2 + Δcka) tL) (fun _ => True) (fun _ _ h => h) hkM := authHooksMainSpec
  rcases stL with ⟨esL, winEpL⟩; rcases stR with ⟨esR, winEpR⟩; dsimp only at hwinEp hsync; subst hwinEp
  have hlift : ∀ {α : Type} {P0 : (α × EsP) × PRNGGs → (α × EsP) × PRNGGs → Prop}
      {cL cR : ProbComp ((α × EsP) × PRNGGs)} {f : EsP → Option ℕ},
      (∀ rL rR, P0 rL rR → rL.1.2.abort = true ∨ (rL.1.1 = rR.1.1 ∧ SA t rL.1.2 rL.2 rR.1.2 rR.2 ∧ f rL.1.2 = f rR.1.2)) →
      LeComp P0 cL cR →
      LeComp (StepRelMain Δcka tL t)
        (cL >>= fun r => pure ((r.1.1, (r.1.2, f r.1.2)), r.2))
        (cR >>= fun r => pure ((r.1.1, (r.1.2, f r.1.2)), r.2)) := fun himp h =>
    h.bind fun rL rR hr => by
      rcases himp rL rR hr with hab | ⟨hout, hs', hfeq⟩
      · exact LeComp.pure (Or.inl (Or.inl hab))
      · exact LeComp.pure (Or.inr ⟨hout, hfeq, hs'⟩)
  rcases q with n | ((((arg | arg) | arg) | arg) | P)
  · simp [stepPBucketGen, implPRNGBucketAuthGen, pImpl, StateT.run_lift, simulateQ_bind,
      simulateQ_query, map_eq_bind_pure_comp, bind_assoc]
    exact LeComp.sample_bind _ fun _ _ => LeComp.pure (Or.inr ⟨rfl, rfl, hsync⟩)
  · have htr_eq (m : ℕ) (es : EsP) (sp : PRNGGs) :
        stepM m (.inr (.inl (.inl (.inl (.inl arg))))) (es, winEpL) sp =
        ((simulateQ (pImpl prng) ((transmitRawGen Δcka qep (hkM m) arg).run es)).run sp >>=
          fun r => pure ((r.1.1, (r.1.2, winEpL)), r.2)) := by
      simp only [stepPBucketGen, implPRNGBucketAuthGen, QueryImpl.add_apply, transmitRawGen,
        StateT.run_bind, StateT.run_get, simulateQ_bind, simulateQ_pure, pure_bind, bind_assoc]
      split_ifs
      · simp [StateT.run_pure, simulateQ_pure]
      · cases es.g.epMgmt (2 + Δcka) qep arg.1 arg.2.2.isSome
        · simp [StateT.run_pure, simulateQ_pure]
        · simp only [StateT.run_bind, StateT.run_lift, run_liftH, simulateQ_bind, map_eq_bind_pure_comp,
            Function.comp_apply, pure_bind, bind_assoc]
          congr 1; funext ⟨⟨res, _⟩, _⟩
          rcases res with _ | ⟨_, _⟩ <;> simp [abortE, StateT.run_bind, StateT.run_set, StateT.run_modify, StateT.run_pure, simulateQ_pure]
    rw [htr_eq t esL spL, htr_eq (t + 1) esR spR]
    exact hlift (f := fun _ => winEpL) (fun _ _ h => h.imp id fun ⟨h1, h2, _⟩ => ⟨h1, h2, rfl⟩)
      (leComp_transmitRaw_main_gen hSpec htLo arg hsync)
  · run_simp [stepPBucketGen, implPRNGBucketAuthGen, QueryImpl.add_apply]
    exact LeComp.pure (Or.inr ⟨rfl, rfl, hsync⟩)
  · run_simp [stepPBucketGen, implPRNGBucketAuthGen, QueryImpl.add_apply, StateT.run_lift]
    exact hlift (f := fun _ => winEpL) (fun _ _ h => h.imp id fun ⟨h1, h2, _⟩ => ⟨h1, h2, rfl⟩)
      (leComp_deliverE_main_gen hSpec (bucketAuthCfg Δcka tL) arg hsync)
  · run_simp [stepPBucketGen, implPRNGBucketAuthGen, QueryImpl.add_apply, StateT.run_lift,
      Bool.not_false, Bool.true_or, Bool.and_true]
    rw [eraseSt_win hsync.g_eq]
    exact hlift (f := fun es' => if (!esR.g.win && es'.g.win) = true then some arg.2.1.1 else winEpL)
      (fun _ _ h => h.imp id fun ⟨h1, h2, _⟩ => ⟨h1, h2, by rw [eraseSt_win h2.g_eq]⟩)
      (leComp_injectE_main_gen hSpec (bucketAuthCfg Δcka tL) arg hsync)
  · exact leComp_corr_main_auth t htLo P hsync

private theorem stepPMain_monotone (m : ℕ) (q : (SMSpec Γ T Sig SS RS M CCoins E).Domain)
    (st : EsPw) (sp : PRNGGs) :
    ∀ r ∈ support (stepM m q st sp),
      (st.1.abort = true → r.1.2.1.abort = true) ∧
      (r.1.2.1.abort = false → st.1.g.corrs ⊆ r.1.2.1.g.corrs ∧ st.1.g.leaks ⊆ r.1.2.1.g.leaks) := by
  intro r hr; rcases st with ⟨es, winEp⟩
  have hrefl : es.g.corrs ⊆ es.g.corrs ∧ es.g.leaks ⊆ es.g.leaks := ⟨List.Subset.refl _, List.Subset.refl _⟩
  by_cases haw : es.abort = true ∨ es.g.win = true
  · rw [stepPBucketGen_state_eq_of_abort_or_win prng (hkM m) Δcka qep fs.maxSkip tL false q es winEp sp haw r hr]
    exact ⟨id, fun _ => hrefl⟩
  · have hab_f : es.abort = false := Bool.eq_false_iff.mpr fun h => haw (Or.inl h)
    have hwin_f : es.g.win = false := Bool.eq_false_iff.mpr fun h => haw (Or.inr h)
    have hor_f : (es.abort || es.g.win) = false := by simp [hab_f, hwin_f]
    have hab_abs : ∀ {P : Prop}, es.abort = true → P := fun h => absurd h (by simp [hab_f])
    have hvRecv_ok {P : Party} {c : Header T × E} {rec : Option (Record M (Header T × E))}
        {k : Option (Option (VP' × ℕ × ℕ × M)) → EM (PRFPRNG.spec Sig I K) Γ T (Option Sig) SS RS M E (PRNGBucketAuthState T Sig K I) (Option (RecvResult M))}
        {r1 : (Option (RecvResult M) × EsP) × PRNGGs}
        (hmem : r1 ∈ support ((simulateQ (pImpl prng) ((liftH (vRecv (hkM m) es.g P (es.g.st P) c rec) >>= k).run es)).run sp))
        (hk_none : ∀ es1 sp1, r1 ∈ support ((simulateQ (pImpl prng) ((k none).run es1)).run sp1) → r1.1.2.abort = true)
        (hk_some : ∀ o es1 sp1, es1.g = es.g → r1 ∈ support ((simulateQ (pImpl prng) ((k (some o)).run es1)).run sp1) →
          r1.1.2.g.corrs = es.g.corrs ∧ r1.1.2.g.leaks = es.g.leaks) :
        (es.abort = true → r1.1.2.abort = true) ∧
        (r1.1.2.abort = false → es.g.corrs ⊆ r1.1.2.g.corrs ∧ es.g.leaks ⊆ r1.1.2.g.leaks) := by
      supp_simp at hmem; rcases hmem with ⟨⟨⟨res_vr, es1⟩, sp1⟩, hr_vr, hr2⟩
      obtain ⟨hg1, _⟩ := support_liftH_g_eq prng _ es sp hr_vr; dsimp only at hg1
      cases res_vr with
      | none => exact ⟨fun _ => hk_none es1 sp1 hr2, fun h => by rw [hk_none es1 sp1 hr2] at h; cases h⟩
      | some o => obtain ⟨h1, h2⟩ := hk_some o es1 sp1 hg1 hr2; exact ⟨hab_abs, fun _ => by rw [h1, h2]; exact hrefl⟩
    unfold stepPBucketGen at hr
    rcases q with n | ((((⟨P, msg, r_coins⟩ | arg) | ⟨P, c⟩) | ⟨P, c⟩) | P)
    · simp [implPRNGBucketAuthGen, pImpl, StateT.run_lift, simulateQ_bind,
        simulateQ_query, map_eq_bind_pure_comp, bind_assoc] at hr
      rcases hr with ⟨_, _, rfl⟩; exact ⟨id, fun _ => hrefl⟩
    · run_simp [implPRNGBucketAuthGen, QueryImpl.add_apply, hor_f] at hr
      rcases hep : es.g.epMgmt (2 + Δcka) qep P r_coins.isSome with _ | s₁
      · supp_simp [hep] at hr; subst hr; exact ⟨id, fun _ => hrefl⟩
      · obtain ⟨hsub_c, hsub_l⟩ := epMgmt_corrs_leaks_sub hep
        supp_simp [hep, StateT.run_lift] at hr; rcases hr with ⟨⟨⟨res_vs, _⟩, _⟩, _, hr_rest⟩
        rcases res_vs with _ | ⟨_, _⟩ <;> (supp_simp at hr_rest; subst hr_rest)
        · exact ⟨fun _ => rfl, fun h => by simp at h⟩
        · exact ⟨hab_abs, fun _ => ⟨hsub_c, hsub_l⟩⟩
    · supp_simp [implPRNGBucketAuthGen, QueryImpl.add_apply] at hr; subst hr; exact ⟨id, fun _ => hrefl⟩
    · supp_simp [implPRNGBucketAuthGen, QueryImpl.add_apply, StateT.run_lift] at hr
      rcases hr with ⟨⟨⟨_, _⟩, _⟩, hr_d, rfl⟩; unfold deliverE at hr_d; run_simp [hor_f] at hr_d
      rcases htr : es.g.inTransit P.other c with _ | rec
      · supp_simp [htr] at hr_d; cases hr_d; exact ⟨id, fun _ => hrefl⟩
      · simp only [htr] at hr_d
        exact hvRecv_ok hr_d (fun _ _ h => by supp_simp [abortE] at h; cases h; rfl) fun o _ _ hg1 h => by
          rcases o with _ | ⟨_, _, _, _⟩
          · split_ifs at h <;> (supp_simp at h; cases h; simp [hg1])
          · supp_simp [run_commitE_prngBucket (hkM m) (fun _ _ _ _ => rfl)] at h; cases h; split_ifs <;> exact ⟨rfl, rfl⟩
    · supp_simp [implPRNGBucketAuthGen, QueryImpl.add_apply, StateT.run_lift] at hr
      rcases hr with ⟨⟨⟨_, _⟩, _⟩, hr_i, rfl⟩; unfold injectE at hr_i; run_simp at hr_i
      by_cases hguard : (es.abort || es.g.win || (es.g.inTransit P.other c).isSome || !es.g.safeInj (2 + Δcka)) = true
      · supp_simp [hguard] at hr_i; cases hr_i; exact ⟨id, fun _ => hrefl⟩
      · simp only [hguard, Bool.false_eq_true, ↓reduceIte] at hr_i
        exact hvRecv_ok hr_i (fun _ _ h => by supp_simp [abortE] at h; cases h; rfl) fun o _ _ hg1 h => by
          rcases o with _ | ⟨_, _, _, _⟩
          · supp_simp at h; cases h; simp [hg1]
          · dsimp only at h; split_ifs at h <;>
              (supp_simp [run_commitE_prngBucket (hkM m) (fun _ _ _ _ => rfl)] at h; cases h;
               simp [GameState.accept, GameState.delete, hg1])
    · run_simp [implPRNGBucketAuthGen, QueryImpl.add_apply] at hr
      by_cases hguard : (es.abort || es.g.win || !es.g.corrAllowed P) = true
      · supp_simp [hguard] at hr; subst hr; exact ⟨id, fun _ => hrefl⟩
      · supp_simp [hguard, StateT.run_lift] at hr; rcases hr with ⟨⟨⟨res_rv, _⟩, _⟩, _, hr_rest⟩
        rcases res_rv with _ | _ <;> (supp_simp at hr_rest; subst hr_rest)
        · exact ⟨fun _ => rfl, fun h => by simp at h⟩
        · exact ⟨hab_abs, fun _ => ⟨fun _ hx => List.mem_cons_of_mem _ hx, fun _ hx => List.mem_cons_of_mem _ hx⟩⟩

private theorem stepPMain_doomed (m : ℕ) (q : (SMSpec Γ T Sig SS RS M CCoins E).Domain)
    (st : EsPw) (sp : PRNGGs) (hd : DM st) :
    ∀ r ∈ support (stepM m q st sp), DM r.1.2 := by
  intro r hr
  obtain ⟨hab_imp, hsub_imp⟩ := stepPMain_monotone m q st sp r hr
  by_cases hab' : r.1.2.1.abort = true
  · exact Or.inl hab'
  · obtain ⟨hsub_c, hsub_l⟩ := hsub_imp (Bool.eq_false_iff.mpr hab')
    rcases hd with hab0 | hcorrs0 | ⟨l, hl_mem, hlt, hlt_win⟩
    · exact Or.inl (hab_imp hab0)
    · exact Or.inr (Or.inl fun P => let ⟨e, he_mem, he_lt⟩ := hcorrs0 P; ⟨e, hsub_c he_mem, he_lt⟩)
    · exact Or.inr (Or.inr ⟨l, hsub_l hl_mem, hlt, hlt_win⟩)

end MainStepsAuth

/-- Hop 2b (`Main` adjacent-epoch step): ideal PRNG (`b = true`) on `Main` at epoch `t` is
bounded by real PRNG (`b = false`) on `Main` at epoch `t + 1` for `healEpoch tL ≤ t < qep + 1`. -/
theorem prng_branch_true_redPRNGAuthBucketHybridMain_le_succ_false_impl
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep : ℕ)
    (tL : Option ℕ) (t : ℕ) (htLo : healEpoch tL ≤ t) (htHi : t < qep + 1)
    (A : SchemeAdversary Γ T Sig SS RS M CCoins E) :
    𝒟[PRFPRNG.branch prng true
        (redPRNGAuthBucketHybridMain cka prng fs lam Δcka qep tL t A)] {true} ≤
      𝒟[PRFPRNG.branch prng false
        (redPRNGAuthBucketHybridMain cka prng fs lam Δcka qep tL (t + 1) A)] {true} := by
  let _ := htHi; let hk := hooksPRNGBucketAuthMain cka prng fs Δcka qep tL
  refine prng_branch_true_redGen_le_succ_false cka prng fs lam Δcka qep tL t false (hk t) (hk (t + 1)) htLo A
    fun kc rL0 rR0 kVal hL0 hR0 spL0 spR0 hr0 hcL0 hcR0 hcrL0 hcrR0 hft0 htab0
      hbL0 hbR0 hσ0 _ hprfR0 hprng0 hcorr0 => ?_
  have hr0_opt : RelStepRootOpt (healEpoch tL) t (spPinStepGen (fun _ => true) t 0 spR0.σ) 0 rL0 rR0 := by
    rcases hr0 with h | h | ⟨heq, h1, h2⟩ | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨heq, ⟨spR0.σ, h1, Or.inl (by simp [spPinStepGen])⟩, h2⟩))
    · exact Or.inr (Or.inr (Or.inr h))
  refine runPBucketGen_le prng (hk t) (hk (t + 1)) Δcka qep fs.maxSkip tL false
    (DoomedMain Δcka tL) (fun stL spL stR spR => stL.2 = stR.2 ∧ SyncAuth Δcka tL t stL.1 spL stR.1 spR)
    (fun _ hd => authOutBucket_eq_false_of_doomedMain hd) (stepPMain_doomed t)
    (fun ⟨esL, wL⟩ _ ⟨esR, wR⟩ _ ⟨hwinEp, hsync⟩ => by
      dsimp only at hwinEp hsync; subst hwinEp
      cases wL with
      | none => rfl
      | some tWin => simp only [authOutBucket, hsync.abortL, hsync.abortR, eraseSt_win hsync.g_eq, eraseSt_authOK hsync.g_eq (2 + Δcka) tL tWin])
    (fun q _ _ _ _ ⟨hwinEp, hsync⟩ => leComp_stepPMain_auth t htLo q hwinEp hsync)
    A ⟨rfl, ⟨rfl, rfl, rfl, rfl,
      (fun P => by cases P <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩),
      (fun _ _ => by simp only [authStOps]; rw [hcL0, hcR0]; exact ⟨rfl, rfl⟩),
      (fun _ => by simp), (fun _ h => by simp at h), (fun _ h => by cases h),
      (fun _ _ h => by cases h), (fun _ _ _ h => by simp at h),
      .pre ⟨rfl, hcrL0, hcrR0, trivial, (fun P => by cases P <;> exact hr0_opt),
        (fun _ => by simp only [authStOps]; rw [hcL0, hcR0]; exact Or.inl ⟨rfl, rfl⟩),
        hft0, htab0, hbL0, hbR0, hσ0, (fun _ => hprfR0), hprng0, fun hle _ => hcorr0 hle⟩⟩⟩

end Hop2bMainAuth

end

end Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthHop2bMain
