/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs
public import Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGCommon -- proof-setup: allow-public-import
import ProofLib.Solvers
import VCVio.OracleComp.EvalDist.Measure

/-!
# Shared Hop 2b / Hop 2c Coupling & Unified `ForgedHdr` Step Engine

Unifies the `PRFPRNG` root/cache/VP step couplings, hook-level couplings (`startSend`, `vSend`,
`vRecv`, `startRecv`), oracle-level couplings (`transmit`, `deliverE`, `injectE`, `corr`),
and `Doomed` preservation across both `BucketPRNGAuthHop2b*` and `DeliverForgeBucketPRNGHop2Step`.
-/

namespace Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthHop2bCommon

public section

set_option autoImplicit false

open scoped ENNReal MeasureTheory
open OracleComp OracleSpec
open _root_.CryptoGames (Party CKAScheme PRFPRNG FSAEADScheme)
open _root_.CryptoGames.SM
  (Config GameState Pos Record RecvResult authLosingConditionsAvoided healedBy
   lastLeakGuessAdmissible ltOpt maxOpt spec)
open _root_.CryptoGames.SM.Engine
  (VP Ctx HM EState EM Hooks abortE commitE deliverE injectE liftH vSend vRecv)
open _root_.CryptoGames.SM.Construction
  (Header PartyState healEpoch realParty mkParties sampleT SchemeAdversary)
open _root_.CryptoGames.SM.Construction.AuthL11
  (LeComp eraseSt pImpl eraseSt_win eraseSt_epoch eraseSt_idx eraseSt_inTransit
   eraseSt_chall eraseSt_safeInj eraseSt_trivial eraseSt_corrAllowed eraseSt_afterCorr
   eraseSt_record eraseSt_accept eraseSt_authOK comp_inv_accept comp_inv_record
   comp_inv_afterCorr trivial_false_of_safeInj epoch_eq_other_of_sendsIn_succ
   max_epoch_eq_of_eq max_epoch_update_succ epMgmt_sync run_liftH
   simulateQ_pImpl_sampleT simulateQ_pImpl_run_lift_sampleT simulateQ_pImpl_processQuery
   simulateQ_pImpl_challPrngQuery simulateQ_pImpl_challPrfQuery simulateQ_pImpl_corrQuery
   run_processImpl_some run_processImpl_none run_challPrngImpl_none run_challPrfImpl run_corrImpl
   evalDist_bind_mono evalDist_bind_eq_zero)
open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs
  (postLeak bucketAuthCfg PRNGBucketAuthState resolveCorrRoot liftPBucketAuth
   lookupPRNGBucketAuthF rootPRNGBucketAuthHybrid initPRNGBucketAuthHybrid
   PRNGBucketAuthEState isHonestHdrPRNGBucket implPRNGBucketAuthGen runPRNGAuthBucketHybridGen)
open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGCommon
  (leComp_of_support_left resolveCorrRoot_of_none simulateQ_pImpl_liftPBucketAuth
   ltOpt_mono_right healedBy_some_le epMgmt_some_cases epMgmt_win_st_trans_epoch
   accept_core_invs_gen record_send_core_invs_gen)

section Common

set_option linter.unusedSectionVars false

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

variable {KC Γ CCoins T I KR Sig K SS RS M E : Type}

local notation "EsP" =>
  EState (VP Γ T (Option Sig) SS RS) M (Header T × E) (PRNGBucketAuthState T Sig K I)
local notation "EsPw" => PRNGBucketAuthEState Γ T Sig SS RS M E K I
local notation "PRNGGs" => PRFPRNG.GameState Sig I K
local notation "SMQ" => spec (PartyState Γ T Sig SS RS) M CCoins (Header T × E)
local notation "PBAHk" =>
  Hooks (PRFPRNG.spec Sig I K) (PRNGBucketAuthState T Sig K I)
    Γ T Sig SS RS M E CCoins Γ (Option Sig) SS RS

/-! ### 1. Generic Bucket-State Operations & Optional-Pin Step Relations -/

structure BucketStOps (HSt T Sig K I : Type) where
  Extra : Type
  cache : HSt → ℕ → Option (T × Option Sig × K)
  fTable : HSt → ℕ → List (I × K)
  corrRoot : HSt → Option (ℕ × Sig)
  extra : HSt → Extra
  updCache : HSt → ℕ → Option (T × Option Sig × K) → HSt
  updFTable : HSt → ℕ → List (I × K) → HSt
  updCorrRoot : HSt → Option (ℕ × Sig) → HSt
  cache_updCache : ∀ h e v, cache (updCache h e v) = Function.update (cache h) e v
  fTable_updCache : ∀ h e v, fTable (updCache h e v) = fTable h
  corrRoot_updCache : ∀ h e v, corrRoot (updCache h e v) = corrRoot h
  extra_updCache : ∀ h e v, extra (updCache h e v) = extra h
  cache_updFTable : ∀ h e v, cache (updFTable h e v) = cache h
  fTable_updFTable : ∀ h e v, fTable (updFTable h e v) = Function.update (fTable h) e v
  corrRoot_updFTable : ∀ h e v, corrRoot (updFTable h e v) = corrRoot h
  extra_updFTable : ∀ h e v, extra (updFTable h e v) = extra h

@[expose] def authStOps : BucketStOps (PRNGBucketAuthState T Sig K I) T Sig K I where
  Extra := Unit
  cache := PRNGBucketAuthState.cache
  fTable := PRNGBucketAuthState.fTable
  corrRoot := PRNGBucketAuthState.corrRoot
  extra := fun _ => ()
  updCache h e v := { h with cache := Function.update h.cache e v }
  updFTable h e v := { h with fTable := Function.update h.fTable e v }
  updCorrRoot h v := { h with corrRoot := v }
  cache_updCache _ _ _ := rfl
  fTable_updCache _ _ _ := rfl
  corrRoot_updCache _ _ _ := rfl
  extra_updCache _ _ _ := rfl
  cache_updFTable _ _ _ := rfl
  fTable_updFTable _ _ _ := rfl
  corrRoot_updFTable _ _ _ := rfl
  extra_updFTable _ _ _ := rfl

@[expose] def resolveCorrRootGen {HSt : Type} (ops : BucketStOps HSt T Sig K I)
    (h : HSt) (ep : ℕ) (σv : Option Sig) : Option Sig :=
  match σv with
  | some σ => some σ
  | none =>
    match ops.corrRoot h with
    | some (eC, σC) => if ep == eC then some σC else none
    | none => none

theorem resolveCorrRootGen_of_none {HSt : Type} (ops : BucketStOps HSt T Sig K I)
    {h : HSt} (hcr : ops.corrRoot h = none) (ep : ℕ) (σv : Option Sig) :
    resolveCorrRootGen ops h ep σv = σv := by
  cases σv <;> simp [resolveCorrRootGen, hcr]

@[expose] def isHonestHdrGen {HSt : Type} [DecidableEq T]
    (ops : BucketStOps HSt T Sig K I) (h : HSt) (hdr : Header T) : Bool :=
  match ops.cache h hdr.1, hdr.2 with
  | some (Tc, _, _), some Tn => Tc == Tn
  | _, _ => false

@[expose] def lookupFGen {HSt : Type} [DecidableEq I] [SampleableType K]
    (ops : BucketStOps HSt T Sig K I) (t0 : ℕ) (ik : I) :
    HM (PRFPRNG.spec Sig I K) HSt K := do
  let tb0 := ops.fTable (← get) t0
  match tb0.lookup ik with
  | some k => return k
  | none =>
    let k ← StateT.lift (sampleT K)
    modify fun s => ops.updFTable s t0 ((ik, k) :: tb0)
    return k

@[expose] def rootHybridGen {HSt : Type} [DecidableEq I] [SampleableType K]
    (ops : BucketStOps HSt T Sig K I) (inB : ℕ → Bool)
    (prng : PRFPRNG KR Sig I K) (tL : Option ℕ) (t t0 : ℕ) (pl : Bool)
    (ik0 : I) (σv0 : Option Sig) :
    HM (PRFPRNG.spec Sig I K) HSt (Option (Option Sig × K)) := do
  let h0 ← get
  let tH := healEpoch tL
  let σv := resolveCorrRootGen ops h0 (t0 - 1) σv0
  if t < t0 then
    match σv with
    | none => return none
    | some σ => let p := prng.up σ ik0; return some (some p.1, p.2)
  else if pl || (ops.corrRoot h0).isSome then
    match σv with
    | some σ => let p := prng.up σ ik0; return some (some p.1, p.2)
    | none =>
      match ← StateT.lift (PRFPRNG.corrQuery (State := Sig) (Input := I) (Output := K)) with
      | none => return none
      | some σOut =>
        modify fun s => ops.updCorrRoot s (some (t0 - 1, σOut))
        let p := prng.up σOut ik0; return some (some p.1, p.2)
  else if t0 = t then
    if tL.isSome && t0 = tH then
      match ← StateT.lift (PRFPRNG.challPrngQuery (State := Sig) (Input := I) (Output := K) none) with
      | none => return none
      | some kOut =>
        match ← StateT.lift (PRFPRNG.corrQuery (State := Sig) (Input := I) (Output := K)) with
        | none => return none
        | some σOut => return some (some σOut, kOut)
    else if inB t0 then
      match ← StateT.lift (PRFPRNG.challPrfQuery (State := Sig) (Input := I) (Output := K) ik0) with
      | none => return none
      | some (σOut, kOut) => return some (some σOut, kOut)
    else
      match ← StateT.lift (PRFPRNG.processQuery (State := Sig) (Input := I) (Output := K) (some ik0)) with
      | none => return none
      | some kOut =>
        match ← StateT.lift (PRFPRNG.corrQuery (State := Sig) (Input := I) (Output := K)) with
        | none => return none
        | some σOut => return some (some σOut, kOut)
  else if !(t0 < tH) then
    if tL.isSome && t0 = tH then
      match ← StateT.lift (PRFPRNG.processQuery (State := Sig) (Input := I) (Output := K) none) with
      | none => return none
      | some _ => let kRand ← StateT.lift (sampleT K); return some (none, kRand)
    else if inB t0 then
      match ← StateT.lift (PRFPRNG.processQuery (State := Sig) (Input := I) (Output := K) (some ik0)) with
      | none => return none
      | some _ => let kRand ← lookupFGen ops t0 ik0; return some (none, kRand)
    else
      match ← StateT.lift (PRFPRNG.processQuery (State := Sig) (Input := I) (Output := K) (some ik0)) with
      | none => return none
      | some kOut => return some (none, kOut)
  else
    match ← StateT.lift (PRFPRNG.processQuery (State := Sig) (Input := I) (Output := K) (some ik0)) with
    | none => return none
    | some kOut =>
      match ← StateT.lift (PRFPRNG.corrQuery (State := Sig) (Input := I) (Output := K)) with
      | none => return none
      | some σOut => return some (some σOut, kOut)

theorem rootHybridGen_auth [DecidableEq I] [SampleableType K]
    (prng : PRFPRNG KR Sig I K) (tL : Option ℕ) (t t0 : ℕ) (pl : Bool)
    (ik0 : I) (σv0 : Option Sig) :
    rootHybridGen (authStOps (T := T)) (fun _ => true) prng tL t t0 pl ik0 σv0 =
      rootPRNGBucketAuthHybrid (T := T) prng tL t t0 pl ik0 σv0 := by
  simp only [rootHybridGen, rootPRNGBucketAuthHybrid, ↓reduceIte]; rfl

theorem simulateQ_pImpl_stateT_lift {HSt α : Type} [DecidableEq I] [SampleableType I]
    [SampleableType K] (prng : PRFPRNG KR Sig I K)
    (q : PRFPRNG.AdversaryComp Sig I K α) (s : HSt) :
    simulateQ (pImpl prng) ((StateT.lift q : HM (PRFPRNG.spec Sig I K) HSt α).run s) =
      (simulateQ (pImpl prng) q >>= fun a => pure (a, s)) := by
  simp [StateT.run_lift, simulateQ_bind, map_eq_bind_pure_comp]

local macro "prng_simp" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| run_simp [simulateQ_pImpl_stateT_lift, simulateQ_pImpl_processQuery,
    simulateQ_pImpl_challPrfQuery, simulateQ_pImpl_challPrngQuery, simulateQ_pImpl_corrQuery,
    run_processImpl_some, run_processImpl_none, run_challPrfImpl, run_challPrngImpl_none,
    run_corrImpl, $xs,*])

@[expose] def spPinStepGen (inB : ℕ → Bool) (t eMax : ℕ) (σ : Sig) : Option Sig :=
  if decide (eMax ≤ t) || inB (t + 1) then some σ else none

@[expose] def RelStepRootOpt (tH t : ℕ) (σPin : Option Sig) (e : ℕ)
    (rL rR : Option Sig) : Prop :=
  (e < tH ∧ ∃ σ, rL = some σ ∧ rR = some σ) ∨
  (tH ≤ e ∧ e < t ∧ rL = none ∧ rR = none) ∨
  (e = t ∧ (∃ σ, rL = some σ ∧ (σPin = some σ ∨ σPin = none)) ∧ rR = none) ∨
  (t < e ∧ ∃ σ, rL = some σ ∧ rR = some σ)

theorem RelStepRootOpt.change_σ {tH t : ℕ} {σ₁ σ₂ : Option Sig} {e : ℕ} {rL rR : Option Sig}
    (hcond : e ≠ t ∨ σ₂ = none) (h : RelStepRootOpt tH t σ₁ e rL rR) :
    RelStepRootOpt tH t σ₂ e rL rR := by
  rcases h with h1 | h2 | ⟨heq, ⟨σ, hrL, _⟩, hrR⟩ | h4
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · rcases hcond with hne | hnone
    · exact (hne heq).elim
    · exact Or.inr (Or.inr (Or.inl ⟨heq, ⟨σ, hrL, Or.inr hnone⟩, hrR⟩))
  · exact Or.inr (Or.inr (Or.inr h4))

theorem RelStepRootOpt.some_of_lt_tH {tH t : ℕ} {σPin : Option Sig} {e : ℕ}
    {rL rR : Option Sig} (htLo : tH ≤ t) (hlt : e < tH)
    (h : RelStepRootOpt tH t σPin e rL rR) : ∃ σ, rL = some σ ∧ rR = some σ := by
  rcases h with ⟨_, h1⟩ | ⟨hle, _⟩ | ⟨heq, _⟩ | ⟨hgt, _⟩
  · exact h1
  · bound_solve
  · bound_solve
  · bound_solve

@[expose] def RelCacheStepOpt (tH t : ℕ) (σPin : Option Sig) (e : ℕ)
    (cL cR : Option (T × Option Sig × K)) : Prop :=
  (cL = none ∧ cR = none) ∨
  ∃ Tc rL rR k, cL = some (Tc, rL, k) ∧ cR = some (Tc, rR, k) ∧
    RelStepRootOpt tH t σPin e rL rR

theorem RelCacheStepOpt.change_σ {tH t : ℕ} {σ₁ σ₂ : Option Sig} {e : ℕ}
    {cL cR : Option (T × Option Sig × K)}
    (hcond : e ≠ t ∨ σ₂ = none ∨ (cL = none ∧ cR = none))
    (h : RelCacheStepOpt tH t σ₁ e cL cR) : RelCacheStepOpt tH t σ₂ e cL cR := by
  rcases h with h0 | ⟨Tc, rL, rR, k, hcL, hcR, hr⟩
  · exact Or.inl h0
  · rcases hcond with hne | hnone | ⟨hnL, _⟩
    · exact Or.inr ⟨Tc, rL, rR, k, hcL, hcR, hr.change_σ (Or.inl hne)⟩
    · exact Or.inr ⟨Tc, rL, rR, k, hcL, hcR, hr.change_σ (Or.inr hnone)⟩
    · rw [hcL] at hnL; cases hnL

theorem isHonestHdrGen_eq_of_relCacheStepOpt {HSt : Type} [DecidableEq T]
    (ops : BucketStOps HSt T Sig K I) {tH t : ℕ} {σPin : Option Sig} {hL hR : HSt}
    (hdr : Header T) (hc : RelCacheStepOpt tH t σPin hdr.1 (ops.cache hL hdr.1) (ops.cache hR hdr.1)) :
    isHonestHdrGen ops hL hdr = isHonestHdrGen ops hR hdr := by
  rcases hdr with ⟨ep, _ | Tn⟩ <;>
    (rcases hc with ⟨hcL, hcR⟩ | ⟨Tc, rL, rR, k, hcL, hcR, _⟩ <;>
      simp [isHonestHdrGen, hcL, hcR])

structure RelVPStepOpt (tH t : ℕ) (σPin : Option Sig) (e : ℕ) (P : Party)
    (vpL vpR : VP Γ T (Option Sig) SS RS) : Prop where
  id_L : vpL.id = P
  tcur_L : vpL.tcur = e
  id_R : vpR.id = P
  tcur_R : vpR.tcur = e
  γ_eq : vpL.γ = vpR.γ
  Tcur_eq : vpL.curCkaMsg = vpR.curCkaMsg
  vS_eq : vpL.vS = vpR.vS
  vR_eq : ∀ t', vpL.vR t' = vpR.vR t'
  root_rel : RelStepRootOpt tH t σPin e vpL.root vpR.root

theorem RelVPStepOpt.change_σ {tH t : ℕ} {σ₁ σ₂ : Option Sig} {e : ℕ} {P : Party}
    {vpL vpR : VP Γ T (Option Sig) SS RS}
    (hcond : e ≠ t ∨ σ₂ = none) (h : RelVPStepOpt tH t σ₁ e P vpL vpR) :
    RelVPStepOpt tH t σ₂ e P vpL vpR :=
  ⟨h.id_L, h.tcur_L, h.id_R, h.tcur_R, h.γ_eq, h.Tcur_eq, h.vS_eq, h.vR_eq,
    h.root_rel.change_σ hcond⟩

/-! ### 2. Unified `lookupFGen`, `challPrf`, `rootInitGen`, and `rootSendGen` Couplings -/

theorem leComp_lookupFGen_step {HSt : Type}
    [DecidableEq I] [SampleableType KR] [SampleableType I] [SampleableType K]
    (ops : BucketStOps HSt T Sig K I) (prng : PRFPRNG KR Sig I K) (t t0 : ℕ) (ik : I)
    (hL hR : HSt) (spL spR : PRNGGs)
    (hne : t0 ≠ t) (hft : ∀ t', t' ≠ t → ops.fTable hL t' = ops.fTable hR t') :
    LeComp
      (fun (r1 r2 : (K × HSt) × PRNGGs) =>
        r1.1.1 = r2.1.1 ∧ ops.cache r1.1.2 = ops.cache hL ∧ ops.cache r2.1.2 = ops.cache hR ∧
        ops.corrRoot r1.1.2 = ops.corrRoot hL ∧ ops.corrRoot r2.1.2 = ops.corrRoot hR ∧
        ops.extra r1.1.2 = ops.extra hL ∧ ops.extra r2.1.2 = ops.extra hR ∧
        r1.2 = spL ∧ r2.2 = spR ∧
        (∀ t', t' ≠ t → ops.fTable r1.1.2 t' = ops.fTable r2.1.2 t') ∧
        ops.fTable r2.1.2 t = ops.fTable hR t)
      ((simulateQ (pImpl prng) ((lookupFGen ops t0 ik).run hL)).run spL)
      ((simulateQ (pImpl prng) ((lookupFGen ops t0 ik).run hR)).run spR) := by
  unfold lookupFGen; run_simp [hft t0 hne]
  cases hlk : (ops.fTable hR t0).lookup ik with
  | some k =>
    run_simp
    exact LeComp.pure ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hft, rfl⟩
  | none =>
    run_simp [simulateQ_pImpl_run_lift_sampleT]
    refine LeComp.sample_bind ($ᵗ K) fun k _ => LeComp.pure
      ⟨rfl, ops.cache_updFTable .., ops.cache_updFTable ..,
        ops.corrRoot_updFTable .., ops.corrRoot_updFTable ..,
        ops.extra_updFTable .., ops.extra_updFTable .., rfl, rfl, fun t' ht' => ?_, ?_⟩
    · rw [ops.fTable_updFTable, ops.fTable_updFTable]
      by_cases heq : t' = t0 <;> simp [heq, hft t' ht']
    · rw [ops.fTable_updFTable]; simp [hne.symm]

theorem leComp_challPrf_lookupFGen {HSt : Type}
    [DecidableEq I] [SampleableType KR] [SampleableType I] [SampleableType K]
    (ops : BucketStOps HSt T Sig K I) (prng : PRFPRNG KR Sig I K) (t : ℕ) (ik : I)
    (hR : HSt) (spL spR : PRNGGs)
    (hbL : spL.b = true) (htab : spL.table = ops.fTable hR t) :
    LeComp
      (fun (r1 : Option (Sig × K) × PRNGGs) (r2 : (K × HSt) × PRNGGs) =>
        r1.1 = none ∨
        (r1.1 = some ((prng.up spL.σ ik).1, r2.1.1) ∧
          ops.cache r2.1.2 = ops.cache hR ∧ ops.corrRoot r2.1.2 = ops.corrRoot hR ∧
          ops.extra r2.1.2 = ops.extra hR ∧ r2.2 = spR ∧ r1.2.σ = spL.σ ∧ r1.2.b = true ∧
          (∀ t', t' ≠ t → ops.fTable r2.1.2 t' = ops.fTable hR t') ∧
          r1.2.table = ops.fTable r2.1.2 t))
      ((PRFPRNG.challPrfImpl prng ik).run spL)
      ((simulateQ (pImpl prng) ((lookupFGen ops t ik).run hR)).run spR) := by
  rw [run_challPrfImpl]
  by_cases hbadL : (spL.corr || spL.prng) = true
  · simp only [hbadL, ↓reduceIte]; exact LeComp.pure_left _ _ fun _ _ => Or.inl rfl
  · unfold lookupFGen; run_simp [hbadL, hbL, htab]
    cases hlk : (ops.fTable hR t).lookup ik with
    | some k =>
      run_simp; exact LeComp.pure (Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, rfl⟩)
    | none =>
      run_simp [simulateQ_pImpl_run_lift_sampleT]
      refine LeComp.sample_bind ($ᵗ K) fun k _ => LeComp.pure (Or.inr
        ⟨rfl, ops.cache_updFTable .., ops.corrRoot_updFTable .., ops.extra_updFTable ..,
          rfl, rfl, rfl, fun t' ht' => by rw [ops.fTable_updFTable]; simp [ht'],
          by rw [ops.fTable_updFTable]; simp⟩)

@[expose] def RootInitPostGen {HSt : Type} (ops : BucketStOps HSt T Sig K I)
    (inB : ℕ → Bool) (tL : Option ℕ) (t : ℕ)
    (r1 r2 : (Option (Option Sig × K) × HSt) × PRNGGs) : Prop :=
  r1.1.1 = none ∨
  ∃ rL rR kVal,
    r1.1.1 = some (rL, kVal) ∧ r2.1.1 = some (rR, kVal) ∧
    RelStepRootOpt (healEpoch tL) t (spPinStepGen inB t 0 r2.2.σ) 0 rL rR ∧
    ops.cache r1.1.2 = (fun _ => none) ∧ ops.cache r2.1.2 = (fun _ => none) ∧
    ops.corrRoot r1.1.2 = none ∧ ops.corrRoot r2.1.2 = none ∧
    (∀ t0, t0 ≠ t → ops.fTable r1.1.2 t0 = ops.fTable r2.1.2 t0) ∧
    r1.2.table = ops.fTable r2.1.2 t ∧ r1.2.b = true ∧ r2.2.b = false ∧
    (0 < t → r1.2.σ = r2.2.σ) ∧ (0 < t → r1.2.prf = false) ∧
    r2.2.prf = false ∧ r2.2.prng = false ∧ (healEpoch tL ≤ 0 → r2.2.corr = false)

theorem leComp_rootInitGen_step {HSt : Type}
    [DecidableEq I] [SampleableType KR] [SampleableType I] [SampleableType K]
    (ops : BucketStOps HSt T Sig K I) (inB : ℕ → Bool)
    (prng : PRFPRNG KR Sig I K) (tL : Option ℕ) (t : ℕ) (lam : I) (σ0 : Sig) (h0 : HSt)
    (hc0 : ops.cache h0 = fun _ => none) (hft0 : ops.fTable h0 = fun _ => [])
    (hcr0 : ops.corrRoot h0 = none) (htH : healEpoch tL ≤ t) :
    LeComp (RootInitPostGen ops inB tL t)
      ((simulateQ (pImpl prng) ((rootHybridGen ops inB prng tL t 0 false lam none).run h0)).run
        { σ := σ0, b := true })
      ((simulateQ (pImpl prng) ((rootHybridGen ops inB prng tL (t + 1) 0 false lam none).run h0)).run
        { σ := σ0, b := false }) := by
  have h0_nlt_t : ¬ (t < 0) := by bound_solve
  have h0_nlt_t1 : ¬ (t + 1 < 0) := by bound_solve
  have h0_ne_t1 : ¬ (0 = t + 1) := by bound_solve
  unfold rootHybridGen; dsimp only
  run_simp [resolveCorrRootGen_of_none ops hcr0, hcr0, Option.isSome_none, Bool.or_self,
    h0_nlt_t, h0_nlt_t1, h0_ne_t1]
  have hok : ∀ {rL rR : Option Sig} {kVal : K} {spL' spR' : PRNGGs},
      RelStepRootOpt (healEpoch tL) t (spPinStepGen inB t 0 spR'.σ) 0 rL rR →
      spL'.table = ops.fTable h0 t → spL'.b = true → spR'.b = false →
      (0 < t → spL'.σ = spR'.σ) → (0 < t → spL'.prf = false) →
      spR'.prf = false → spR'.prng = false → (healEpoch tL ≤ 0 → spR'.corr = false) →
      LeComp (RootInitPostGen ops inB tL t) (pure ((some (rL, kVal), h0), spL')) (pure ((some (rR, kVal), h0), spR')) :=
    fun hr htab hbL hbR hσ hprfL hprfR hprng hcorr =>
      LeComp.pure (Or.inr ⟨_, _, _, rfl, rfl, hr, hc0, hc0, hcr0, hcr0, fun _ _ => rfl,
        htab, hbL, hbR, hσ, hprfL, hprfR, hprng, hcorr⟩)
  by_cases hge_tH : (!(0 < healEpoch tL)) = true
  · have htH0 : healEpoch tL = 0 := by simp at hge_tH; bound_solve
    have htL_none : tL = none := by cases tL <;> simp [healEpoch] at htH0 ⊢
    subst htL_none
    simp only [healEpoch, Nat.lt_irrefl, decide_false, Bool.not_false, ↓reduceIte,
      Option.isSome_none, Bool.false_and, Bool.false_eq_true]
    by_cases h0_eq_t : 0 = t
    · subst t
      by_cases hin : inB 0 = true
      · run_simp [hin, simulateQ_pImpl_stateT_lift, simulateQ_pImpl_challPrfQuery,
          simulateQ_pImpl_processQuery, run_processImpl_some]
        refine (leComp_challPrf_lookupFGen ops prng 0 lam h0
          { σ := σ0, b := true } { σ := (prng.up σ0 lam).1, b := false } rfl
          (by simp [hft0])).bind ?_
        rintro ⟨resL, spL1⟩ ⟨⟨kOut, hR1⟩, spR1⟩
          (hnone | ⟨hresL, hcR1, hcrR1, _, hspR1, _, hbL1, hft1, htab1⟩)
        · dsimp only at hnone; subst hnone; run_simp; exact LeComp.pure_left _ _ fun _ _ => Or.inl rfl
        · dsimp only at hresL hcR1 hcrR1 hspR1 hbL1 hft1 htab1; subst hresL hspR1; run_simp
          exact LeComp.pure (Or.inr ⟨some (prng.up σ0 lam).1, none, kOut, rfl, rfl,
            Or.inr (Or.inr (Or.inl ⟨rfl, ⟨_, rfl, Or.inl (by simp [spPinStepGen])⟩, rfl⟩)),
            hc0, hcR1.trans hc0, hcr0, hcrR1.trans hcr0, fun t0 ht0 => (hft1 t0 ht0).symm,
            htab1, hbL1, rfl, fun h => (Nat.not_lt_zero _ h).elim,
            fun h => (Nat.not_lt_zero _ h).elim, rfl, rfl, fun _ => rfl⟩)
      · prng_simp [hin]
        exact hok (Or.inr (Or.inr (Or.inl ⟨rfl, ⟨_, rfl, Or.inl (by simp [spPinStepGen])⟩, rfl⟩)))
          (by simp [hft0]) rfl rfl (fun h => (Nat.not_lt_zero _ h).elim)
          (fun h => (Nat.not_lt_zero _ h).elim) rfl rfl (fun _ => rfl)
    · have h0_lt_t : 0 < t := by bound_solve
      simp only [h0_eq_t, ↓reduceIte]
      by_cases hin : inB 0 = true
      · run_simp [hin, simulateQ_pImpl_stateT_lift, simulateQ_pImpl_challPrfQuery,
          simulateQ_pImpl_processQuery, run_processImpl_some]
        refine (leComp_lookupFGen_step ops prng t 0 lam h0 h0
          { σ := (prng.up σ0 lam).1, b := true } { σ := (prng.up σ0 lam).1, b := false }
          h0_eq_t (fun _ _ => rfl)).bind ?_
        rintro ⟨⟨kL, hL1⟩, spL1⟩ ⟨⟨kR, hR1⟩, spR1⟩
          ⟨hk, hcL1, hcR1, hcrL1, hcrR1, _, _, hspL1, hspR1, hft1, htab1⟩
        dsimp only at hk hcL1 hcR1 hcrL1 hcrR1 hspL1 hspR1 hft1 htab1; subst hk hspL1 hspR1; run_simp
        exact LeComp.pure (Or.inr ⟨none, none, kL, rfl, rfl,
          Or.inr (Or.inl ⟨htH0.le, h0_lt_t, rfl, rfl⟩), hcL1.trans hc0, hcR1.trans hc0,
          hcrL1.trans hcr0, hcrR1.trans hcr0, hft1, by rw [htab1, hft0], rfl, rfl,
          fun _ => rfl, fun _ => rfl, rfl, rfl, fun _ => rfl⟩)
      · prng_simp [hin]
        exact hok (Or.inr (Or.inl ⟨htH0.le, h0_lt_t, rfl, rfl⟩)) (by simp [hft0]) rfl rfl
          (fun _ => rfl) (fun _ => rfl) rfl rfl (fun _ => rfl)
  · have h0_lt_tH : 0 < healEpoch tL := by by_contra hle; exact hge_tH (by simp [hle])
    have h0_ne_t : ¬ (0 = t) := by bound_solve
    prng_simp [h0_ne_t, hge_tH]
    exact hok (Or.inl ⟨h0_lt_tH, _, rfl, rfl⟩) (by simp [hft0]) rfl rfl
      (fun _ => rfl) (fun _ => rfl) rfl rfl (fun h => absurd h (not_le.mpr h0_lt_tH))

@[expose] def RootSendPostGen {HSt : Type} (ops : BucketStOps HSt T Sig K I)
    (inB : ℕ → Bool) (tL : Option ℕ) (t eMax : ℕ) (hL hR : HSt) (σR : Sig)
    (r1 r2 : (Option (Option Sig × K) × HSt) × PRNGGs) : Prop :=
  r1.1.1 = none ∨
  ∃ rL' rR' kVal,
    r1.1.1 = some (rL', kVal) ∧ r2.1.1 = some (rR', kVal) ∧
    RelStepRootOpt (healEpoch tL) t (spPinStepGen inB t (eMax + 1) r2.2.σ) (eMax + 1) rL' rR' ∧
    (t ≤ eMax →
      spPinStepGen inB t (eMax + 1) r2.2.σ = spPinStepGen inB t eMax σR ∨
      spPinStepGen inB t (eMax + 1) r2.2.σ = none) ∧
    (t ≤ eMax → inB (t + 1) = true → r2.2.σ = σR) ∧
    ops.cache r1.1.2 = ops.cache hL ∧ ops.cache r2.1.2 = ops.cache hR ∧
    ops.corrRoot r1.1.2 = none ∧ ops.corrRoot r2.1.2 = none ∧
    ops.extra r1.1.2 = ops.extra hL ∧ ops.extra r2.1.2 = ops.extra hR ∧
    (∀ t0, t0 ≠ t → ops.fTable r1.1.2 t0 = ops.fTable r2.1.2 t0) ∧
    r1.2.table = ops.fTable r2.1.2 t ∧ r1.2.b = true ∧ r2.2.b = false ∧
    (eMax + 1 < t → r1.2.σ = r2.2.σ) ∧ (eMax + 1 < t → r1.2.prf = false) ∧
    (eMax + 1 ≤ t → r2.2.prf = false) ∧ r2.2.prng = false ∧
    (healEpoch tL ≤ eMax + 1 → (eMax + 1 ≤ t ∨ inB (t + 1) = true) → r2.2.corr = false)

theorem leComp_rootSendGen_step {HSt : Type}
    [DecidableEq I] [SampleableType KR] [SampleableType I] [SampleableType K]
    (ops : BucketStOps HSt T Sig K I) (inB : ℕ → Bool)
    (prng : PRFPRNG KR Sig I K) (tL : Option ℕ) (t eMax : ℕ) (ik0 : I)
    (rL0 rR0 : Option Sig) (hL hR : HSt) (spL spR : PRNGGs)
    (htH : healEpoch tL ≤ t)
    (hr0 : RelStepRootOpt (healEpoch tL) t (spPinStepGen inB t eMax spR.σ) eMax rL0 rR0)
    (hcrL : ops.corrRoot hL = none) (hcrR : ops.corrRoot hR = none)
    (hft : ∀ t0, t0 ≠ t → ops.fTable hL t0 = ops.fTable hR t0)
    (htab : spL.table = ops.fTable hR t)
    (hbL : spL.b = true) (hbR : spR.b = false)
    (hσ_lt : eMax < t → spL.σ = spR.σ)
    (hprfR_lt : eMax < t ∨ (eMax = t ∧ inB (t + 1) = false) → spR.prf = false)
    (hprngR : spR.prng = false)
    (hcorrR : healEpoch tL ≤ eMax → (eMax ≤ t ∨ inB (t + 1) = true) → spR.corr = false) :
    LeComp (RootSendPostGen ops inB tL t eMax hL hR spR.σ)
      ((simulateQ (pImpl prng) ((rootHybridGen ops inB prng tL t (eMax + 1) false ik0 rL0).run hL)).run spL)
      ((simulateQ (pImpl prng) ((rootHybridGen ops inB prng tL (t + 1) (eMax + 1) false ik0 rR0).run hR)).run spR) := by
  rcases spL with ⟨σL, bL, corrL, prngL, prfL, tabL⟩
  rcases spR with ⟨σR, bR, corrR, prngR, prfR, tabR⟩
  dsimp only at hr0 htab hbL hbR hσ_lt hprfR_lt hprngR hcorrR; subst hbL hbR hprngR htab
  have hisSomeL : (false || (ops.corrRoot hL).isSome) = false := by simp [hcrL]
  have hisSomeR : (false || (ops.corrRoot hR).isSome) = false := by simp [hcrR]
  have hpure_none : ∀ {pR} {hL' : HSt} {spL' : PRNGGs},
      LeComp (RootSendPostGen ops inB tL t eMax hL hR σR) (pure ((none, hL'), spL')) pR :=
    fun {_ _ _} => LeComp.pure_left _ _ fun _ _ => Or.inl rfl
  have hpure_same : ∀ {rL' rR' : Option Sig} {kVal : K} {spL' spR' : PRNGGs},
      RelStepRootOpt (healEpoch tL) t (spPinStepGen inB t (eMax + 1) spR'.σ) (eMax + 1) rL' rR' →
      (t ≤ eMax → spPinStepGen inB t (eMax + 1) spR'.σ = spPinStepGen inB t eMax σR ∨
        spPinStepGen inB t (eMax + 1) spR'.σ = none) →
      (t ≤ eMax → inB (t + 1) = true → spR'.σ = σR) →
      spL'.table = ops.fTable hR t → spL'.b = true → spR'.b = false →
      (eMax + 1 < t → spL'.σ = spR'.σ) → (eMax + 1 < t → spL'.prf = false) →
      (eMax + 1 ≤ t → spR'.prf = false) → spR'.prng = false →
      (healEpoch tL ≤ eMax + 1 → (eMax + 1 ≤ t ∨ inB (t + 1) = true) → spR'.corr = false) →
      LeComp (RootSendPostGen ops inB tL t eMax hL hR σR)
        (pure ((some (rL', kVal), hL), spL')) (pure ((some (rR', kVal), hR), spR')) :=
    fun hr' hpin hσR htab' hbL' hbR' hσ' hprfL' hprfR' hprng' hcorr' =>
      LeComp.pure (Or.inr ⟨_, _, _, rfl, rfl, hr', hpin, hσR, rfl, rfl, hcrL, hcrR,
        rfl, rfl, hft, htab', hbL', hbR', hσ', hprfL', hprfR', hprng', hcorr'⟩)
  by_cases ht_lt : t < eMax + 1
  · by_cases heq_t1 : eMax + 1 = t + 1
    · have heMax_eq : eMax = t := by bound_solve
      subst heMax_eq
      have hcorrR0 : corrR = false := hcorrR htH (Or.inl le_rfl); subst hcorrR0
      have hpin0 : spPinStepGen inB eMax eMax σR = some σR := by simp [spPinStepGen]
      have hrL0_eq : rL0 = some σR := by
        rcases hr0 with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, ⟨σ, hrL, hpin_eq⟩, _⟩ | ⟨_, _⟩
        · bound_solve
        · bound_solve
        · rw [hpin0] at hpin_eq; rcases hpin_eq with h1 | h2 <;> [cases h1; cases h2]; exact hrL
        · bound_solve
      have hnlt_t1 : ¬ (eMax + 1 < eMax + 1) := by bound_solve
      have his_tH_f : (tL.isSome && decide (eMax + 1 = healEpoch tL)) = false := by
        simp [show eMax + 1 ≠ healEpoch tL by bound_solve]
      unfold rootHybridGen; dsimp only
      run_simp [Nat.add_sub_cancel, ht_lt, hnlt_t1, hisSomeR, his_tH_f,
        resolveCorrRootGen_of_none ops hcrL, resolveCorrRootGen_of_none ops hcrR, hrL0_eq]
      by_cases hin : inB (eMax + 1) = true
      · prng_simp [hin, Bool.or_self]
        exact hpure_same (Or.inr (Or.inr (Or.inr ⟨by bound_solve, _, rfl, rfl⟩)))
          (fun _ => Or.inl (by simp [spPinStepGen, hin])) (fun _ _ => rfl) rfl rfl rfl
          (fun _ => by bound_solve) (fun _ => by bound_solve) (fun _ => by bound_solve) rfl
          (fun _ _ => rfl)
      · have hin_f := Bool.eq_false_iff.mpr hin
        have hprfR0 : prfR = false := hprfR_lt (Or.inr ⟨rfl, hin_f⟩); subst hprfR0
        prng_simp [hin_f]
        exact hpure_same (Or.inr (Or.inr (Or.inr ⟨by bound_solve, _, rfl, rfl⟩)))
          (fun _ => Or.inr (by simp [spPinStepGen, hin_f]))
          (fun _ h => by rw [hin_f] at h; cases h) rfl rfl rfl
          (fun _ => by bound_solve) (fun _ => by bound_solve) (fun _ => rfl) rfl
          (fun _ h => h.elim (fun _ => by bound_solve) (fun h2 => by rw [hin_f] at h2; cases h2))
    · have ht1_lt : t + 1 < eMax + 1 := by bound_solve
      obtain ⟨σ0, hrL0_eq, hrR0_eq⟩ : ∃ σ0, rL0 = some σ0 ∧ rR0 = some σ0 := by
        rcases hr0 with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, h⟩ <;> first | exact h | bound_solve
      unfold rootHybridGen; dsimp only
      run_simp [Nat.add_sub_cancel, ht_lt, ht1_lt,
        resolveCorrRootGen_of_none ops hcrL, resolveCorrRootGen_of_none ops hcrR, hrL0_eq, hrR0_eq]
      exact hpure_same (Or.inr (Or.inr (Or.inr ⟨ht_lt, _, rfl, rfl⟩)))
        (fun _ => Or.inl (by simp [spPinStepGen, show ¬ eMax < t by bound_solve,
          show ¬ eMax ≤ t by bound_solve]))
        (fun _ _ => rfl) rfl rfl rfl (fun _ => by bound_solve) (fun _ => by bound_solve)
        (fun _ => by bound_solve) rfl
        (fun _ h => hcorrR (by bound_solve) (Or.inr (h.resolve_left (by bound_solve))))
  · have heMax_lt_t : eMax < t := by bound_solve
    have hprfR := hprfR_lt (Or.inl heMax_lt_t); have hσ_eq := hσ_lt heMax_lt_t; subst hprfR hσ_eq
    have hnlt_t1 : ¬ (t + 1 < eMax + 1) := by bound_solve
    have hne_t1 : ¬ (eMax + 1 = t + 1) := by bound_solve
    have hcorr_of_not_tH : healEpoch tL ≤ eMax + 1 →
        (tL.isSome && decide (eMax + 1 = healEpoch tL)) = false → corrR = false :=
      fun hge hnf => hcorrR (by cases tL with | none => simp [healEpoch] | some l => simp at hnf; bound_solve)
        (Or.inl (Nat.le_of_lt heMax_lt_t))
    have hpure_lt : ∀ {rL' rR' : Option Sig} {kVal : K} {spL' spR' : PRNGGs},
        RelStepRootOpt (healEpoch tL) t (spPinStepGen inB t (eMax + 1) spR'.σ) (eMax + 1) rL' rR' →
        spL'.table = ops.fTable hR t → spL'.b = true → spR'.b = false →
        (eMax + 1 < t → spL'.σ = spR'.σ) → (eMax + 1 < t → spL'.prf = false) →
        spR'.prf = false → spR'.prng = false →
        (healEpoch tL ≤ eMax + 1 → spR'.corr = false) →
        LeComp (RootSendPostGen ops inB tL t eMax hL hR σL)
          (pure ((some (rL', kVal), hL), spL')) (pure ((some (rR', kVal), hR), spR')) :=
      fun hr' htab' hbL' hbR' hσ' hprfL' hprfR' hprng' hcorr' =>
        hpure_same hr' (fun _ => by bound_solve) (fun _ _ => by bound_solve)
          htab' hbL' hbR' hσ' hprfL' (fun _ => hprfR') hprng' (fun h _ => hcorr' h)
    unfold rootHybridGen; dsimp only
    run_simp [Nat.add_sub_cancel, ht_lt, hnlt_t1, hne_t1, hisSomeL, hisSomeR]
    by_cases heq_t : eMax + 1 = t
    · have hge_tH : (!(eMax + 1 < healEpoch tL)) = true := by simp; bound_solve
      simp only [heq_t, ↓reduceIte]
      have hge_t : (!(t < healEpoch tL)) = true := by rw [← heq_t]; exact hge_tH
      have his_eq : (tL.isSome && decide (t = healEpoch tL)) =
          (tL.isSome && decide (eMax + 1 = healEpoch tL)) := by rw [heq_t]
      have hpin_t : ∀ σ' : Sig, RelStepRootOpt (healEpoch tL) t
          (spPinStepGen inB t (eMax + 1) σ') (eMax + 1) (some σ') none :=
        fun _ => Or.inr (Or.inr (Or.inl ⟨heq_t, ⟨_, rfl, Or.inl (by simp [spPinStepGen, heq_t])⟩, rfl⟩))
      by_cases his_tH : (tL.isSome && decide (eMax + 1 = healEpoch tL)) = true
      · prng_simp [hge_t, his_eq.trans his_tH]
        refine LeComp.sample_bind ($ᵗ I) fun Ir _ => ?_
        cases prfL
        · run_simp [simulateQ_pImpl_run_lift_sampleT, simulateQ_pImpl_sampleT]
          refine LeComp.sample_bind ($ᵗ K) fun kRand _ => ?_
          prng_simp []
          exact hpure_lt (hpin_t _) rfl rfl rfl (fun _ => by bound_solve)
            (fun _ => by bound_solve) rfl rfl (fun _ => rfl)
        · run_simp; exact hpure_none
      · have his_f := Bool.eq_false_iff.mpr his_tH
        have hcorrR0 := hcorr_of_not_tH (by bound_solve) his_f
        simp only [hge_t, his_eq.trans his_f, Bool.false_eq_true, ↓reduceIte]
        by_cases hin : inB t = true
        · run_simp [hin, simulateQ_pImpl_stateT_lift, simulateQ_pImpl_challPrfQuery,
            simulateQ_pImpl_processQuery, run_processImpl_some]
          refine (leComp_challPrf_lookupFGen ops prng t ik0 hR
            { σ := σL, b := true, corr := corrL, prng := prngL, prf := prfL, table := ops.fTable hR t }
            { σ := (prng.up σL ik0).1, b := false, corr := corrR, prng := false, prf := false,
              table := tabR } rfl rfl).bind ?_
          rintro ⟨resL, spL1⟩ ⟨⟨kOut, hR1⟩, spR1⟩
            (hnone | ⟨hresL, hcR1, hcrR1, heR1, hspR1, _, hbL1, hft1, htab1⟩)
          · dsimp only at hnone; subst hnone; run_simp; exact hpure_none
          · dsimp only at hresL hcR1 hcrR1 heR1 hspR1 hbL1 hft1 htab1; subst hresL hspR1; run_simp
            exact LeComp.pure (Or.inr ⟨_, _, _, rfl, rfl, hpin_t _,
              (fun _ => by bound_solve), (fun _ _ => by bound_solve),
              rfl, hcR1, hcrL, hcrR1.trans hcrR, rfl, heR1,
              (fun t0 ht0 => (hft t0 ht0).trans (hft1 t0 ht0).symm), htab1, hbL1, rfl,
              (fun _ => by bound_solve), (fun _ => by bound_solve), (fun _ => rfl), rfl,
              (fun _ _ => hcorrR0)⟩)
        · prng_simp [hin]
          cases prfL
          · prng_simp []
            exact hpure_lt (hpin_t _) rfl rfl rfl (fun _ => by bound_solve)
              (fun _ => by bound_solve) rfl rfl (fun _ => hcorrR0)
          · run_simp; exact hpure_none
    · have heMax1_lt_t : eMax + 1 < t := by bound_solve
      simp only [heq_t, ↓reduceIte]
      cases prfL
      · by_cases hge_tH : (!(eMax + 1 < healEpoch tL)) = true
        · simp only [hge_tH, ↓reduceIte]
          have hge_tH_prop : healEpoch tL ≤ eMax + 1 := by
            simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hge_tH; bound_solve
          by_cases his_tH : (tL.isSome && decide (eMax + 1 = healEpoch tL)) = true
          · prng_simp [his_tH]
            refine LeComp.sample_bind ($ᵗ I) fun Ir _ => ?_
            run_simp [simulateQ_pImpl_run_lift_sampleT, simulateQ_pImpl_sampleT]
            refine LeComp.sample_bind ($ᵗ K) fun kRand _ => hpure_lt
              (Or.inr (Or.inl ⟨hge_tH_prop, heMax1_lt_t, rfl, rfl⟩))
              rfl rfl rfl (fun _ => rfl) (fun _ => rfl) rfl rfl (fun _ => rfl)
          · have hcorrR0 := hcorr_of_not_tH hge_tH_prop (Bool.eq_false_iff.mpr his_tH)
            simp only [his_tH, Bool.false_eq_true, ↓reduceIte]
            by_cases hin : inB (eMax + 1) = true
            · prng_simp [hin]
              refine (leComp_lookupFGen_step ops prng t (eMax + 1) ik0 hL hR
                { σ := (prng.up σL ik0).1, b := true, corr := corrL, prng := prngL, prf := false,
                  table := ops.fTable hR t }
                { σ := (prng.up σL ik0).1, b := false, corr := corrR, prng := false, prf := false,
                  table := tabR } heq_t hft).bind ?_
              rintro ⟨⟨kL, hL1⟩, spL1⟩ ⟨⟨kR, hR1⟩, spR1⟩
                ⟨hk, hcL1, hcR1, hcrL1, hcrR1, heL1, heR1, hspL1, hspR1, hft1, htab1⟩
              dsimp only at hk hcL1 hcR1 hcrL1 hcrR1 heL1 heR1 hspL1 hspR1 hft1 htab1
              subst hk hspL1 hspR1; run_simp
              exact LeComp.pure (Or.inr ⟨_, _, _, rfl, rfl,
                Or.inr (Or.inl ⟨hge_tH_prop, heMax1_lt_t, rfl, rfl⟩),
                (fun _ => by bound_solve), (fun _ _ => by bound_solve),
                hcL1, hcR1, hcrL1.trans hcrL, hcrR1.trans hcrR, heL1, heR1,
                hft1, htab1.symm, rfl, rfl, (fun _ => rfl), (fun _ => rfl), (fun _ => rfl), rfl,
                (fun _ _ => hcorrR0)⟩)
            · prng_simp [hin]
              exact hpure_lt (Or.inr (Or.inl ⟨hge_tH_prop, heMax1_lt_t, rfl, rfl⟩))
                rfl rfl rfl (fun _ => rfl) (fun _ => rfl) rfl rfl (fun _ => hcorrR0)
        · have hlt_tH : eMax + 1 < healEpoch tL := by by_contra hle; exact hge_tH (by simp [hle])
          prng_simp [hge_tH]
          exact hpure_lt (Or.inl ⟨hlt_tH, _, rfl, rfl⟩)
            rfl rfl rfl (fun _ => rfl) (fun _ => rfl) rfl rfl (fun _ => by bound_solve)
      · split_ifs <;> (prng_simp []; exact hpure_none)

/-! ### 3. Generic `HooksForgedSpec` & Unified `ForgedHdr` Step Coupling -/

@[expose] def startRecvMissGen {HSt : Type} [DecidableEq I] [SampleableType K]
    (ops : BucketStOps HSt T Sig K I) (cka : CKAScheme KC Γ CCoins T I)
    (prng : PRFPRNG KR Sig I K) (fs : FSAEADScheme K SS RS (Header T) M E)
    (qep : ℕ) (tL : Option ℕ) (inRecv : ℕ → Bool) (t t0 : ℕ) (pl : Bool)
    (γ0 : Γ) (σv0 : Option Sig) (tn0 : T) (h0 : HSt) :
    HM (PRFPRNG.spec Sig I K) HSt (Option (Option (Γ × Option Sig × RS))) :=
  let tH := healEpoch tL
  if !(qep + 1 < t0) && inRecv t0 then
    if tL.isSome && t0 = tH then return none
    else if pl || (ops.corrRoot h0).isSome || t < t0 then
      match resolveCorrRootGen ops h0 (t0 - 1) σv0 with
      | none => return none
      | some σ =>
        let kk := cka.receive γ0 tn0
        let p := prng.up σ kk.2
        return some (some (kk.1, some p.1, fs.initReceiver p.2))
    else if t0 = t then
      let kk := cka.receive γ0 tn0
      StateT.lift (PRFPRNG.challPrfQuery (State := Sig) (Input := I) (Output := K) kk.2) >>= fun
        | none => return none
        | some (σOut, kOut) => return some (some (kk.1, some σOut, fs.initReceiver kOut))
    else if !(t0 < tH) then
      let kk := cka.receive γ0 tn0
      lookupFGen ops t0 kk.2 >>= fun kOut =>
        return some (some (kk.1, none, fs.initReceiver kOut))
    else return some none
  else return some none

@[expose] def startRecvGen {HSt : Type} [DecidableEq T] [DecidableEq I] [SampleableType K]
    (ops : BucketStOps HSt T Sig K I) (cka : CKAScheme KC Γ CCoins T I)
    (prng : PRFPRNG KR Sig I K) (fs : FSAEADScheme K SS RS (Header T) M E)
    (qep : ℕ) (tL : Option ℕ) (inRecv : ℕ → Bool) (t t0 : ℕ) (pl : Bool)
    (γ0 : Γ) (σv0 : Option Sig) (tn0 : T) :
    HM (PRFPRNG.spec Sig I K) HSt (Option (Option (Γ × Option Sig × RS))) := do
  let h0 ← get
  let honest := match ops.cache h0 t0 with
    | some (tCached, σc, kVal) => if tCached = tn0 then some (σc, kVal) else none
    | none => none
  match honest with
  | some (σc, kVal) =>
    let σc' := resolveCorrRootGen ops h0 t0 σc
    return some (some ((cka.receive γ0 tn0).1, σc', fs.initReceiver kVal))
  | none => startRecvMissGen ops cka prng fs qep tL inRecv t t0 pl γ0 σv0 tn0 h0

structure HooksForgedSpec {HSt : Type} [DecidableEq T] [DecidableEq I]
    [SampleableType CCoins] [SampleableType K]
    (ops : BucketStOps HSt T Sig K I) (cka : CKAScheme KC Γ CCoins T I)
    (prng : PRFPRNG KR Sig I K) (fs : FSAEADScheme K SS RS (Header T) M E)
    (qep : ℕ) (tL : Option ℕ) (inB inRecv : ℕ → Bool)
    (hk : ℕ → Hooks (PRFPRNG.spec Sig I K) HSt Γ T Sig SS RS M E CCoins Γ (Option Sig) SS RS) :
    Prop where
  hinRecv : ∀ t0, inRecv t0 = true → healEpoch tL ≤ t0 ∧ inB t0 = true
  startSend_pl_false : ∀ t ctx P t0 γ0 σv0 r0 h0, postLeak tL ctx = false →
    (((hk t).startSend ctx P t0 γ0 σv0 r0).run h0) =
    ((do
      let coins ← match r0 with | some c => pure c | none => StateT.lift (sampleT CCoins)
      let c := cka.send γ0 coins
      match ← rootHybridGen ops inB prng tL t t0 false c.2.2 σv0 with
      | none => return none
      | some (σ', kVal) =>
        modify fun s => ops.updCache s t0 (some (c.2.1, σ', kVal))
        return some (c.1, c.2.1, σ', fs.initSender kVal)).run h0)
  startRecv_eq : ∀ t ctx P t0 γ0 σv0 tn0 h0,
    (((hk t).startRecv ctx P t0 γ0 σv0 tn0).run h0) =
    ((startRecvGen ops cka prng fs qep tL inRecv t t0 (postLeak tL ctx) γ0 σv0 tn0).run h0)
  fsSend_eq : ∀ t ctx P t0 ss h m r,
    (hk t).fsSend ctx P t0 ss h m r = pure (some (fs.send ss h m))
  fsRecv_eq : ∀ t ctx P t0 rs h e r,
    (hk t).fsRecv ctx P t0 rs h e r = pure (some (fs.receive rs h e))
  commit_eq : ∀ t ctx P old new, (hk t).commit ctx P old new = pure (some new)
  reveal_eq : ∀ t ctx P vp,
    (hk t).reveal ctx P vp =
      (if !(vp.tcur < healEpoch tL) || !(max (ctx.epoch .A) (ctx.epoch .B) < healEpoch tL) then
        pure none
      else match vp.root with
        | some σ => pure (some (realParty vp vp.γ σ vp.vS vp.vR))
        | none => pure none)

structure SpStepInvGen {HSt : Type} (ops : BucketStOps HSt T Sig K I)
    (inB : ℕ → Bool) (tL : Option ℕ) (t eMax : ℕ)
    (hL hR : HSt) (spR : PRNGGs) (hL1 hR1 : HSt) (spL1 spR1 : PRNGGs) : Prop where
  hcL : ops.cache hL1 = ops.cache hL
  hcR : ops.cache hR1 = ops.cache hR
  hcrL : ops.corrRoot hL1 = none
  hcrR : ops.corrRoot hR1 = none
  hft : ∀ t0, t0 ≠ t → ops.fTable hL1 t0 = ops.fTable hR1 t0
  htab : spL1.table = ops.fTable hR1 t
  hbL : spL1.b = true
  hbR : spR1.b = false
  hσR : spR1.σ = spR.σ
  hσ_lt : eMax < t → spL1.σ = spR1.σ
  hprfR_lt : eMax < t ∨ (eMax = t ∧ inB (t + 1) = false) → spR1.prf = false
  hprngR : spR1.prng = false
  hcorrR : healEpoch tL ≤ eMax → (eMax ≤ t ∨ inB (t + 1) = true) → spR1.corr = false

structure SyncStepGen {HSt : Type} (ops : BucketStOps HSt T Sig K I)
    (inB : ℕ → Bool) (Δcka : ℕ) (tL : Option ℕ) (t : ℕ)
    (esL : EState (VP Γ T (Option Sig) SS RS) M (Header T × E) HSt) (spL : PRNGGs)
    (esR : EState (VP Γ T (Option Sig) SS RS) M (Header T × E) HSt) (spR : PRNGGs) : Prop where
  abortL : esL.abort = false
  abortR : esR.abort = false
  g_eq : eraseSt esL.g = eraseSt esR.g
  vp_rel : ∀ P, RelVPStepOpt (healEpoch tL) t
    (spPinStepGen inB t (max (esR.g.epoch .A) (esR.g.epoch .B)) spR.σ)
    (esR.g.epoch P) P (esL.g.st P) (esR.g.st P)
  cache_rel : ∀ e, RelCacheStepOpt (healEpoch tL) t
    (spPinStepGen inB t (max (esR.g.epoch .A) (esR.g.epoch .B)) spR.σ)
    e (ops.cache esL.h e) (ops.cache esR.h e)
  cache_gt_max : ∀ e, max (esR.g.epoch .A) (esR.g.epoch .B) < e →
    ops.cache esL.h e = none ∧ ops.cache esR.h e = none
  fTable_ne : ∀ t0, t0 ≠ t → ops.fTable esL.h t0 = ops.fTable esR.h t0
  table_t : spL.table = ops.fTable esR.h t
  spL_b : spL.b = true
  spR_b : spR.b = false
  sp_σ_lt : max (esR.g.epoch .A) (esR.g.epoch .B) < t → spL.σ = spR.σ
  spR_prf_lt : max (esR.g.epoch .A) (esR.g.epoch .B) < t ∨
    (max (esR.g.epoch .A) (esR.g.epoch .B) = t ∧ inB (t + 1) = false) → spR.prf = false
  spR_prng : spR.prng = false
  spR_corr : healEpoch tL ≤ max (esR.g.epoch .A) (esR.g.epoch .B) →
    (max (esR.g.epoch .A) (esR.g.epoch .B) ≤ t ∨ inB (t + 1) = true) → spR.corr = false
  comp_inv : ∀ pos ∈ esR.g.comp, healedBy esR.g.tL (2 + Δcka) pos.epoch = false
  trans_epoch : ∀ r ∈ esR.g.trans,
    r.pos.epoch ≤ esR.g.epoch r.pos.sender ∧ r.ct.1.1 = r.pos.epoch
  vp_curCka : ∀ P, P.sendsIn (esR.g.epoch P + 1) = false → 0 < esR.g.epoch P →
    ∀ Tc, (esR.g.st P).curCkaMsg = some Tc →
      ∃ rR k, ops.cache esR.h (esR.g.epoch P) = some (Tc, rR, k)
  trans_cache : ∀ r ∈ esR.g.trans, 0 < r.pos.epoch →
    ∀ Tc, r.ct.1.2 = some Tc → ∃ rR k, ops.cache esR.h r.pos.epoch = some (Tc, rR, k)
  epoch_le : ∀ P, esR.g.epoch P ≤ esR.g.epoch P.other + 1
  epoch_sends : ∀ P, esR.g.epoch P.other < esR.g.epoch P → P.sendsIn (esR.g.epoch P) = true
  corrRoot_L : ops.corrRoot esL.h = none
  corrRoot_R : ops.corrRoot esR.h = none
  pl_false : postLeak tL esR.g = false

@[expose] def DoomedForgedRawGen {HSt : Type} (tL : Option ℕ)
    (es : EState (VP Γ T (Option Sig) SS RS) M (Header T × E) HSt) : Prop :=
  es.abort = true ∨
  (es.g.win = false ∧
    (∀ P, (es.g.st P).id = P ∧ (es.g.st P).tcur = es.g.epoch P) ∧
    (∀ r ∈ es.g.trans, r.ct.1.1 = r.pos.epoch) ∧
    ∃ cur, es.g.tL = some cur ∧ cur ∈ es.g.leaks ∧ ltOpt tL cur = true)

@[expose] def DoomedForgedGen {HSt : Type} (tL : Option ℕ)
    (st : EState (VP Γ T (Option Sig) SS RS) M (Header T × E) HSt × Option ℕ) : Prop :=
  st.1.abort = true ∨
  (st.1.g.win = true ∧ st.2 = none) ∨
  (st.1.g.win = true ∧ ∃ tWin cur,
    st.2 = some tWin ∧ cur ∈ st.1.g.leaks ∧ ltOpt tL cur = true ∧ cur < tWin) ∨
  (st.1.g.win = false ∧ st.2 = none ∧
    (∀ P, (st.1.g.st P).id = P ∧ (st.1.g.st P).tcur = st.1.g.epoch P) ∧
    (∀ r ∈ st.1.g.trans, r.ct.1.1 = r.pos.epoch) ∧
    ∃ cur, st.1.g.tL = some cur ∧ cur ∈ st.1.g.leaks ∧ ltOpt tL cur = true)

@[expose] def StepRelRawGen {HSt α : Type} (ops : BucketStOps HSt T Sig K I)
    (inB : ℕ → Bool) (Δcka : ℕ) (tL : Option ℕ) (t : ℕ)
    (rL rR : (α × EState (VP Γ T (Option Sig) SS RS) M (Header T × E) HSt) × PRNGGs) : Prop :=
  DoomedForgedRawGen tL rL.1.2 ∨
  (rL.1.1 = rR.1.1 ∧ SyncStepGen ops inB Δcka tL t rL.1.2 rL.2 rR.1.2 rR.2)

theorem eraseSt_set_win {St Msg C : Type} {gL gR : GameState St Msg C}
    (hg : eraseSt gL = eraseSt gR) (w : Bool) :
    eraseSt { gL with win := w } = eraseSt { gR with win := w } := by
  cases gL; cases gR; simp only [eraseSt] at hg ⊢; injection hg; simp_all

theorem syncStepGen_h_step {HSt : Type} {ops : BucketStOps HSt T Sig K I}
    {inB : ℕ → Bool} {Δcka : ℕ} {tL : Option ℕ} {t : ℕ}
    {esL esR : EState (VP Γ T (Option Sig) SS RS) M (Header T × E) HSt}
    {spL spR spL1 spR1 : PRNGGs} {hL1 hR1 : HSt}
    (hsync : SyncStepGen ops inB Δcka tL t esL spL esR spR)
    (hinv : SpStepInvGen ops inB tL t (max (esR.g.epoch .A) (esR.g.epoch .B))
      esL.h esR.h spR hL1 hR1 spL1 spR1) :
    SyncStepGen ops inB Δcka tL t { esL with h := hL1 } spL1 { esR with h := hR1 } spR1 :=
  ⟨hsync.abortL, hsync.abortR, hsync.g_eq,
    fun P => hinv.hσR ▸ hsync.vp_rel P,
    fun e => by rw [hinv.hσR, hinv.hcL, hinv.hcR]; exact hsync.cache_rel e,
    fun e hgt => by rw [hinv.hcL, hinv.hcR]; exact hsync.cache_gt_max e hgt,
    hinv.hft, hinv.htab, hinv.hbL, hinv.hbR, hinv.hσ_lt, hinv.hprfR_lt, hinv.hprngR, hinv.hcorrR,
    hsync.comp_inv, hsync.trans_epoch,
    fun P hns hpos Tc hTc => hinv.hcR ▸ hsync.vp_curCka P hns hpos Tc hTc,
    fun r hr hpos Tc hTc => hinv.hcR ▸ hsync.trans_cache r hr hpos Tc hTc,
    hsync.epoch_le, hsync.epoch_sends, hinv.hcrL, hinv.hcrR, hsync.pl_false⟩

theorem syncStepGen_set_win {HSt : Type} {ops : BucketStOps HSt T Sig K I}
    {inB : ℕ → Bool} {Δcka : ℕ} {tL : Option ℕ} {t : ℕ}
    {esL esR : EState (VP Γ T (Option Sig) SS RS) M (Header T × E) HSt} {spL spR : PRNGGs}
    (hsync : SyncStepGen ops inB Δcka tL t esL spL esR spR) :
    SyncStepGen ops inB Δcka tL t
      { esL with g := { esL.g with win := true } } spL
      { esR with g := { esR.g with win := true } } spR :=
  ⟨hsync.abortL, hsync.abortR, eraseSt_set_win hsync.g_eq true, hsync.vp_rel, hsync.cache_rel,
    hsync.cache_gt_max, hsync.fTable_ne, hsync.table_t, hsync.spL_b, hsync.spR_b,
    hsync.sp_σ_lt, hsync.spR_prf_lt, hsync.spR_prng, hsync.spR_corr, hsync.comp_inv,
    hsync.trans_epoch, hsync.vp_curCka, hsync.trans_cache, hsync.epoch_le, hsync.epoch_sends,
    hsync.corrRoot_L, hsync.corrRoot_R, hsync.pl_false⟩

theorem syncStepGen_of_vRecv_accept {HSt : Type} [DecidableEq T] [DecidableEq M] [DecidableEq E]
    {ops : BucketStOps HSt T Sig K I} {inB : ℕ → Bool} {Δcka : ℕ} {tL : Option ℕ} {t : ℕ}
    {esL esR : EState (VP Γ T (Option Sig) SS RS) M (Header T × E) HSt} {spL spR : PRNGGs}
    {P : Party} {c : Header T × E} {vpL' vpR' : VP Γ T (Option Sig) SS RS} {pos : Pos}
    (hsync : SyncStepGen ops inB Δcka tL t esL spL esR spR)
    (hpos_ep : pos.epoch = c.1.1) (htle : c.1.1 ≤ esR.g.epoch P + 1) (hns : P.sendsIn c.1.1 = false)
    (hvp' : RelVPStepOpt (healEpoch tL) t
      (spPinStepGen inB t (max (esR.g.epoch .A) (esR.g.epoch .B)) spR.σ)
      (max (esR.g.epoch P) c.1.1) P vpL' vpR')
    (hcur_le : c.1.1 ≤ esR.g.epoch P → vpR'.curCkaMsg = (esR.g.st P).curCkaMsg)
    (hnew_le_other : c.1.1 = esR.g.epoch P + 1 → c.1.1 ≤ esR.g.epoch P.other) :
    SyncStepGen ops inB Δcka tL t
      { esL with g := esL.g.accept P vpL' pos } spL
      { esR with g := esR.g.accept P vpR' pos } spR := by
  have hacc_ep : (esR.g.accept P vpR' pos).epoch =
      Function.update esR.g.epoch P (max (esR.g.epoch P) c.1.1) := by
    dsimp only [GameState.accept, GameState.delete]; rw [hpos_ep]
  have hmax_eq : max ((esR.g.accept P vpR' pos).epoch .A) ((esR.g.accept P vpR' pos).epoch .B) =
      max (esR.g.epoch .A) (esR.g.epoch .B) := by
    rw [hacc_ep]
    by_cases hnew : c.1.1 = esR.g.epoch P + 1
    · have hc_le := hnew_le_other hnew
      cases P <;> simp [Party.other] at hc_le ⊢ <;> bound_solve
    · have htle_e : c.1.1 ≤ esR.g.epoch P := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne htle hnew)
      rw [Nat.max_eq_left htle_e, Function.update_eq_self]
  obtain ⟨_, htr_ep, hcurCka, htr_cache, hep_le, hep_sends⟩ :=
    accept_core_invs_gen (qep := max (esR.g.epoch .A) (esR.g.epoch .B))
      hpos_ep htle hns rfl (fun Q => by cases Q <;> simp)
      hsync.trans_epoch hsync.vp_curCka hsync.trans_cache
      hsync.epoch_le hsync.epoch_sends hcur_le hnew_le_other
  refine ⟨hsync.abortL, hsync.abortR, eraseSt_accept hsync.g_eq P vpL' vpR' pos,
    ?_, fun e => hmax_eq.symm ▸ hsync.cache_rel e,
    fun e hgt => hsync.cache_gt_max e (hmax_eq ▸ hgt),
    hsync.fTable_ne, hsync.table_t, hsync.spL_b, hsync.spR_b,
    hmax_eq.symm ▸ hsync.sp_σ_lt, hmax_eq.symm ▸ hsync.spR_prf_lt, hsync.spR_prng,
    hmax_eq.symm ▸ hsync.spR_corr, comp_inv_accept esR.g (2 + Δcka) P vpR' pos hsync.comp_inv,
    htr_ep, hcurCka, htr_cache, hep_le, hep_sends,
    hsync.corrRoot_L, hsync.corrRoot_R, hsync.pl_false⟩
  intro Q; dsimp only; rw [hmax_eq, hacc_ep]; dsimp only [GameState.accept]
  by_cases hQ : Q = P
  · subst Q; simp only [Function.update_self]; exact hvp'
  · simp only [Function.update_of_ne hQ]; exact hsync.vp_rel Q

theorem run_commitE_prngBucket {HSt : Type} [DecidableEq T] [DecidableEq M] [DecidableEq E]
    (hk : Hooks (PRFPRNG.spec Sig I K) HSt Γ T Sig SS RS M E CCoins Γ (Option Sig) SS RS)
    (hcom : ∀ s P old new, hk.commit s P old new = pure (some new))
    (s : Ctx Γ T (Option Sig) SS RS M E) (P : Party)
    (old new : VP Γ T (Option Sig) SS RS) (pos : Pos)
    (es : EState (VP Γ T (Option Sig) SS RS) M (Header T × E) HSt) :
    (commitE hk s P old new pos).run es = pure (some (s.accept P new pos), es) := by
  simp [commitE, hcom, run_liftH, GameState.accept]

theorem support_liftH_g_eq {HSt : Type} [DecidableEq I] [SampleableType I] [SampleableType K]
    (prng : PRFPRNG KR Sig I K) {α : Type}
    (x : HM (PRFPRNG.spec Sig I K) HSt α)
    (es : EState (VP Γ T (Option Sig) SS RS) M (Header T × E) HSt) (sp : PRNGGs)
    {r : (α × EState (VP Γ T (Option Sig) SS RS) M (Header T × E) HSt) × PRNGGs}
    (hr : r ∈ support ((simulateQ (pImpl prng) ((liftH x).run es)).run sp)) :
    r.1.2.g = es.g ∧ r.1.2.abort = es.abort := by
  rw [run_liftH, simulateQ_bind, StateT.run_bind, MonadAttach.mem_support_bind] at hr
  rcases hr with ⟨⟨⟨_, _⟩, _⟩, _, hr2⟩; simp at hr2; rcases hr2 with rfl; exact ⟨rfl, rfl⟩

theorem support_vSend_props {HSt : Type} [DecidableEq I] [Inhabited E]
    [SampleableType I] [SampleableType K]
    (prng : PRFPRNG KR Sig I K)
    (hk : Hooks (PRFPRNG.spec Sig I K) HSt Γ T Sig SS RS M E CCoins Γ (Option Sig) SS RS)
    (ctx : Ctx Γ T (Option Sig) SS RS M E) (P : Party) (vp : VP Γ T (Option Sig) SS RS)
    (ep : ℕ) (m : M) (r_coins : Option CCoins) (h0 : HSt) (sp0 : PRNGGs)
    {r : (Option (VP Γ T (Option Sig) SS RS × (Header T × E)) × HSt) × PRNGGs}
    {vp' : VP Γ T (Option Sig) SS RS} {ct : Header T × E}
    (hid : vp.id = P) (htcur : vp.tcur = ep)
    (hr : r ∈ support ((simulateQ (pImpl prng) ((vSend hk ctx P vp m none r_coins).run h0)).run sp0))
    (hsome : r.1.1 = some (vp', ct)) :
    vp'.id = P ∧ vp'.tcur = (if P.sendsIn (ep + 1) then ep + 1 else ep) ∧ ct.1.1 = vp'.tcur := by
  unfold vSend at hr; rw [hid, htcur] at hr
  by_cases hs : P.sendsIn (ep + 1) = true
  · supp_simp [hs] at hr
    rcases hr with ⟨⟨⟨_ | ⟨γ', T', σ', ss⟩, _⟩, _⟩, _, hr2⟩
    · supp_simp at hr2; subst hr2; simp at hsome
    · supp_simp at hr2
      rcases hr2 with ⟨⟨⟨_ | ⟨v', e⟩, _⟩, _⟩, _, hr3⟩ <;> (supp_simp at hr3; subst hr3)
      · simp at hsome
      · rcases Option.some.inj hsome with ⟨rfl, rfl⟩; simp [hs]
  · run_simp [hs] at hr
    rcases hvS : vp.vS with _ | v
    · supp_simp [hvS] at hr; subst hr
      rcases Option.some.inj hsome with ⟨rfl, rfl⟩; simp [hid, htcur, hs]
    · supp_simp [hvS] at hr
      rcases hr with ⟨⟨⟨_ | ⟨v', e⟩, _⟩, _⟩, _, hr3⟩ <;> (supp_simp at hr3; subst hr3)
      · simp at hsome
      · rcases Option.some.inj hsome with ⟨rfl, rfl⟩; simp [hid, htcur, hs]

theorem support_vRecv_props {HSt : Type} [DecidableEq I] [SampleableType I] [SampleableType K]
    (prng : PRFPRNG KR Sig I K)
    (hk : Hooks (PRFPRNG.spec Sig I K) HSt Γ T Sig SS RS M E CCoins Γ (Option Sig) SS RS)
    (ctx : Ctx Γ T (Option Sig) SS RS M E) (P : Party) (vp : VP Γ T (Option Sig) SS RS)
    (ep : ℕ) (c : Header T × E) (rec : Option (Record M (Header T × E))) (h0 : HSt) (sp0 : PRNGGs)
    {r : (Option (Option (VP Γ T (Option Sig) SS RS × ℕ × ℕ × M)) × HSt) × PRNGGs}
    {vp' : VP Γ T (Option Sig) SS RS} {t' i' : ℕ} {m' : M}
    (hid : vp.id = P) (htcur : vp.tcur = ep)
    (hr : r ∈ support ((simulateQ (pImpl prng) ((vRecv hk ctx P vp c rec).run h0)).run sp0))
    (hsome : r.1.1 = some (some (vp', t', i', m'))) :
    t' = c.1.1 ∧ c.1.1 ≤ ep + 1 ∧ vp'.id = P ∧ vp'.tcur = max ep c.1.1 := by
  unfold vRecv at hr; dsimp only at hr; rw [hid, htcur] at hr
  by_cases hrej : (P.sendsIn c.1.1 || decide (ep + 1 < c.1.1)) = true
  · supp_simp [hrej] at hr; subst hr; simp at hsome
  · simp only [hrej, Bool.false_eq_true, ↓reduceIte] at hr
    have htle : c.1.1 ≤ ep + 1 := by simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hrej; bound_solve
    by_cases hnew : c.1.1 = ep + 1
    · simp only [hnew, ↓reduceIte] at hr
      rcases htn : c.1.2 with _ | Tn
      · supp_simp [htn] at hr; subst hr; simp at hsome
      · supp_simp [htn] at hr
        rcases hr with ⟨⟨⟨_ | _ | ⟨γ', σ', rs⟩, _⟩, _⟩, _, hr2⟩ <;> try (supp_simp at hr2; subst hr2; simp at hsome)
        supp_simp [Function.update_self] at hr2
        rcases hr2 with ⟨⟨⟨_ | _ | ⟨v', i, m⟩, _⟩, _⟩, _, hr3⟩ <;> (supp_simp at hr3; subst hr3) <;> try simp at hsome
        rcases hsome with ⟨rfl, rfl, rfl, rfl⟩
        exact ⟨hnew.symm, htle, rfl, by dsimp only; bound_solve⟩
    · have htle_ep : c.1.1 ≤ ep := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne htle hnew)
      run_simp [hnew] at hr
      rcases hvR : vp.vR c.1.1 with _ | v
      · supp_simp [hvR] at hr; subst hr; simp at hsome
      · supp_simp [hvR] at hr
        rcases hr with ⟨⟨⟨_ | _ | ⟨v', i, m⟩, _⟩, _⟩, _, hr3⟩ <;> (supp_simp at hr3; subst hr3) <;> try simp at hsome
        rcases hsome with ⟨rfl, rfl, rfl, rfl⟩
        exact ⟨rfl, htle, hid, htcur.trans (Nat.max_eq_left htle_ep).symm⟩

section UnifiedForgedSteps

variable {HSt : Type} [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
  [SampleableType KR] [SampleableType CCoins] [SampleableType I] [SampleableType K]
  (ops : BucketStOps HSt T Sig K I) (cka : CKAScheme KC Γ CCoins T I)
  (prng : PRFPRNG KR Sig I K) (fs : FSAEADScheme K SS RS (Header T) M E)
  (Δcka qep : ℕ) (tL : Option ℕ) (inB inRecv : ℕ → Bool)
  (hk : ℕ → Hooks (PRFPRNG.spec Sig I K) HSt Γ T Sig SS RS M E CCoins Γ (Option Sig) SS RS)

local notation "EsG" => EState (VP Γ T (Option Sig) SS RS) M (Header T × E) HSt

theorem inTransit_mem {St Msg C : Type} [DecidableEq C] {g : GameState St Msg C}
    {P : Party} {c : C} {r : Record Msg C} (htr : g.inTransit P c = some r) :
    r ∈ g.trans ∧ r.pos.sender = P ∧ r.ct = c := by
  unfold GameState.inTransit at htr
  have hfind := List.find?_some htr
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hfind
  exact ⟨List.mem_of_find?_eq_some htr, hfind.1, hfind.2⟩

@[expose] def VRecvCachedPostGen (t : ℕ) (σPin : Option Sig) (P : Party) (ep : ℕ)
    (vpR : VP Γ T (Option Sig) SS RS) (c : Header T × E) (hL hR : HSt) (spL spR : PRNGGs)
    (r1 r2 : (Option (Option (VP Γ T (Option Sig) SS RS × ℕ × ℕ × M)) × HSt) × PRNGGs) : Prop :=
  (r1.1.1 = some none ∧ r2.1.1 = some none ∧
    r1.1.2 = hL ∧ r2.1.2 = hR ∧ r1.2 = spL ∧ r2.2 = spR) ∨
  ∃ vpL' vpR' i' m',
    r1.1.1 = some (some (vpL', c.1.1, i', m')) ∧
    r2.1.1 = some (some (vpR', c.1.1, i', m')) ∧
    c.1.1 ≤ ep + 1 ∧ P.sendsIn c.1.1 = false ∧
    RelVPStepOpt (healEpoch tL) t σPin (max ep c.1.1) P vpL' vpR' ∧
    r1.1.2 = hL ∧ r2.1.2 = hR ∧ r1.2 = spL ∧ r2.2 = spR ∧
    (c.1.1 ≤ ep → vpR'.curCkaMsg = vpR.curCkaMsg)

theorem leComp_vRecv_cached_gen (hSpec : HooksForgedSpec ops cka prng fs qep tL inB inRecv hk)
    {t : ℕ} {σPin : Option Sig} {ctxL ctxR : Ctx Γ T (Option Sig) SS RS M E}
    {P : Party} {ep : ℕ} {vpL vpR : VP Γ T (Option Sig) SS RS}
    {c : Header T × E} {rec : Option (Record M (Header T × E))}
    {hL hR : HSt} {spL spR : PRNGGs}
    (hvp : RelVPStepOpt (healEpoch tL) t σPin ep P vpL vpR)
    (hcache : ∀ e, RelCacheStepOpt (healEpoch tL) t σPin e (ops.cache hL e) (ops.cache hR e))
    (hcrL : ops.corrRoot hL = none) (hcrR : ops.corrRoot hR = none)
    (hc_hit : c.1.1 = ep + 1 → ∀ tn0, c.1.2 = some tn0 →
      ∃ rR kc, ops.cache hR (ep + 1) = some (tn0, rR, kc)) :
    LeComp (VRecvCachedPostGen (M := M) tL t σPin P ep vpR c hL hR spL spR)
      ((simulateQ (pImpl prng) ((vRecv (hk t) ctxL P vpL c rec).run hL)).run spL)
      ((simulateQ (pImpl prng) ((vRecv (hk (t + 1)) ctxR P vpR c rec).run hR)).run spR) := by
  have hrej_ok : LeComp (VRecvCachedPostGen (M := M) tL t σPin P ep vpR c hL hR spL spR)
      (pure ((some none, hL), spL)) (pure ((some none, hR), spR)) :=
    LeComp.pure (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
  unfold vRecv; dsimp only; rw [hvp.id_L, hvp.id_R, hvp.tcur_L, hvp.tcur_R]
  by_cases hrej : (P.sendsIn c.1.1 || decide (ep + 1 < c.1.1)) = true
  · run_simp [hrej]; exact hrej_ok
  · simp only [hrej, Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hrej
    have hns : P.sendsIn c.1.1 = false := Bool.eq_false_iff.mpr hrej.1
    have htle : c.1.1 ≤ ep + 1 := Nat.le_of_not_lt hrej.2
    by_cases hnew : c.1.1 = ep + 1
    · simp only [hnew, ↓reduceIte]
      cases htn0 : c.1.2 with
      | none => run_simp; exact hrej_ok
      | some tn0 =>
        obtain ⟨rR, kc, hcR_eq⟩ := hc_hit hnew tn0 htn0
        obtain ⟨Tc, rL, rR', kc', hcL_eq, hcR_eq', hr_rel⟩ :
            ∃ Tc rL rR' kc', ops.cache hL (ep + 1) = some (Tc, rL, kc') ∧
              ops.cache hR (ep + 1) = some (Tc, rR', kc') ∧
              RelStepRootOpt (healEpoch tL) t σPin (ep + 1) rL rR' := by
          rcases hcache (ep + 1) with ⟨_, hnone⟩ | hsome
          · rw [hcR_eq] at hnone; cases hnone
          · exact hsome
        rw [hcR_eq] at hcR_eq'; cases hcR_eq'
        run_simp [hSpec.startRecv_eq, hSpec.fsRecv_eq, startRecvGen, hcL_eq, hcR_eq,
          resolveCorrRootGen_of_none ops hcrL, resolveCorrRootGen_of_none ops hcrR,
          hvp.γ_eq, Function.update_self]
        cases hfs : fs.receive (fs.initReceiver kc) c.1 c.2 with
        | none => run_simp; exact hrej_ok
        | some res =>
          rcases res with ⟨v', i', m'⟩; run_simp
          refine LeComp.pure (Or.inr ⟨_, _, i', m', by rw [hnew], by rw [hnew], hnew.le,
            hnew ▸ hns, ?_, rfl, rfl, rfl, rfl, fun _ => by bound_solve⟩)
          rw [hnew, Nat.max_eq_right (Nat.le_succ ep)]
          exact ⟨rfl, rfl, rfl, rfl, rfl, hvp.Tcur_eq, hvp.vS_eq,
            fun t' => by by_cases ht' : t' = ep + 1 <;> simp [ht', hvp.vR_eq t'], hr_rel⟩
    · have htle_ep : c.1.1 ≤ ep := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne htle hnew)
      run_simp [hnew]; rw [hvp.vR_eq c.1.1]
      cases hvR : vpR.vR c.1.1 with
      | none => run_simp; exact hrej_ok
      | some v =>
        simp only [hSpec.fsRecv_eq, pure_bind]
        cases hfs : fs.receive v c.1 c.2 with
        | none => run_simp; exact hrej_ok
        | some res =>
          rcases res with ⟨v', i', m'⟩; run_simp
          refine LeComp.pure (Or.inr ⟨_, _, i', m', rfl, rfl, htle, hns, ?_,
            rfl, rfl, rfl, rfl, fun _ => rfl⟩)
          rw [Nat.max_eq_left htle_ep]
          exact ⟨hvp.id_L, hvp.tcur_L, hvp.id_R, hvp.tcur_R, hvp.γ_eq, hvp.Tcur_eq, hvp.vS_eq,
            fun t' => by by_cases ht' : t' = c.1.1 <;> simp [ht', hvp.vR_eq t'], hvp.root_rel⟩

private abbrev StartRecvPostGen (t eMax : ℕ) (hL hR : HSt) (spR : PRNGGs)
    (r1 r2 : (Option (Option (Γ × Option Sig × RS)) × HSt) × PRNGGs) : Prop :=
  r1.1.1 = none ∨
  (r1.1.1 = some none ∧ r2.1.1 = some none ∧
    SpStepInvGen ops inB tL t eMax hL hR spR r1.1.2 r2.1.2 r1.2 r2.2) ∨
  ∃ γ' rL' rR' rs,
    r1.1.1 = some (some (γ', rL', rs)) ∧ r2.1.1 = some (some (γ', rR', rs)) ∧
    SpStepInvGen ops inB tL t eMax hL hR spR r1.1.2 r2.1.2 r1.2 r2.2

private theorem leComp_startRecv_inject_gen
    (hSpec : HooksForgedSpec ops cka prng fs qep tL inB inRecv hk)
    (t ep eMax : ℕ) (ctxL ctxR : Ctx Γ T (Option Sig) SS RS M E) (P : Party)
    (γ0 : Γ) (rL0 rR0 : Option Sig) (tn0 : T) (hL hR : HSt) (spL spR : PRNGGs)
    (hep_le : ep ≤ eMax) (hplL : postLeak tL ctxL = false) (hplR : postLeak tL ctxR = false)
    (hr0 : RelStepRootOpt (healEpoch tL) t (spPinStepGen inB t eMax spR.σ) ep rL0 rR0)
    (hc0 : RelCacheStepOpt (healEpoch tL) t (spPinStepGen inB t eMax spR.σ) (ep + 1)
      (ops.cache hL (ep + 1)) (ops.cache hR (ep + 1)))
    (hinv0 : SpStepInvGen ops inB tL t eMax hL hR spR hL hR spL spR) :
    LeComp (StartRecvPostGen ops tL inB t eMax hL hR spR)
      ((simulateQ (pImpl prng) (((hk t).startRecv ctxL P (ep + 1) γ0 rL0 tn0).run hL)).run spL)
      ((simulateQ (pImpl prng) (((hk (t + 1)).startRecv ctxR P (ep + 1) γ0 rR0 tn0).run hR)).run spR) := by
  rw [hSpec.startRecv_eq, hSpec.startRecv_eq, hplL, hplR]
  unfold startRecvGen; dsimp only
  run_simp [resolveCorrRootGen_of_none ops hinv0.hcrL, resolveCorrRootGen_of_none ops hinv0.hcrR]
  have hmiss : LeComp (StartRecvPostGen ops tL inB t eMax hL hR spR)
      ((simulateQ (pImpl prng)
        ((startRecvMissGen ops cka prng fs qep tL inRecv t (ep + 1) false γ0 rL0 tn0 hL).run hL)).run spL)
      ((simulateQ (pImpl prng)
        ((startRecvMissGen ops cka prng fs qep tL inRecv (t + 1) (ep + 1) false γ0 rR0 tn0 hR).run hR)).run spR) := by
    unfold startRecvMissGen; dsimp only
    run_simp [hinv0.hcrL, hinv0.hcrR, Option.isSome_none, Bool.false_or, decide_eq_true_eq,
      resolveCorrRootGen_of_none ops hinv0.hcrL, resolveCorrRootGen_of_none ops hinv0.hcrR]
    by_cases hcond : (!(decide (qep + 1 < ep + 1)) && inRecv (ep + 1)) = true
    · simp only [hcond, ↓reduceIte]
      by_cases his_tH : (tL.isSome && decide (ep + 1 = healEpoch tL)) = true
      · run_simp [his_tH]; exact LeComp.pure_left _ _ fun _ _ => Or.inl rfl
      · have ⟨htH_le, hinB⟩ := hSpec.hinRecv (ep + 1) (Bool.and_eq_true _ _ ▸ hcond).2
        have hge_tH : (!(ep + 1 < healEpoch tL)) = true := by simp; bound_solve
        have htH_lt : healEpoch tL < ep + 1 := by
          cases tL with
          | none => simp [healEpoch]
          | some l =>
            simp only [Option.isSome_some, Bool.true_and, decide_eq_true_eq] at his_tH; bound_solve
        simp only [his_tH, Bool.false_eq_true, ↓reduceIte]
        by_cases ht_lt : t < ep + 1
        · by_cases heq_t1 : ep + 1 = t + 1
          · have hnlt_t1 : ¬ (t + 1 < ep + 1) := by bound_solve
            have hin_t1 : inB (t + 1) = true := heq_t1 ▸ hinB
            have hpin_eq : spPinStepGen inB t eMax spR.σ = some spR.σ := by simp [spPinStepGen, hin_t1]
            have hrL0_eq : rL0 = some spR.σ := by
              rcases hr0 with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, ⟨σ, hrL, hp⟩, _⟩ | ⟨_, _⟩
              · bound_solve
              · bound_solve
              · rw [hpin_eq] at hp; rcases hp with h1 | h2 <;> [cases h1; cases h2]; exact hrL
              · bound_solve
            have hcorrR0 : spR.corr = false := hinv0.hcorrR (by bound_solve) (Or.inr hin_t1)
            simp only [ht_lt, hnlt_t1, ↓reduceIte]
            run_simp [heq_t1, hrL0_eq, simulateQ_pImpl_stateT_lift,
              simulateQ_pImpl_challPrfQuery, run_challPrfImpl, hcorrR0, hinv0.hprngR,
              hinv0.hbR, Bool.or_self]
            exact LeComp.pure (Or.inr (Or.inr ⟨(cka.receive γ0 tn0).1,
              some (prng.up spR.σ (cka.receive γ0 tn0).2).1,
              some (prng.up spR.σ (cka.receive γ0 tn0).2).1,
              fs.initReceiver (prng.up spR.σ (cka.receive γ0 tn0).2).2, rfl, rfl,
              SpStepInvGen.mk rfl rfl hinv0.hcrL hinv0.hcrR hinv0.hft hinv0.htab hinv0.hbL rfl rfl
                (fun _ => by bound_solve)
                (fun h => h.elim (fun _ => by bound_solve) (fun ⟨_, h2⟩ => by rw [hin_t1] at h2; cases h2))
                rfl (fun _ _ => rfl)⟩))
          · have ht1_lt : t + 1 < ep + 1 := by bound_solve
            obtain ⟨σ0, hrL0_eq, hrR0_eq⟩ : ∃ σ0, rL0 = some σ0 ∧ rR0 = some σ0 := by
              rcases hr0 with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, h⟩ <;> first | exact h | bound_solve
            run_simp [ht_lt, ht1_lt, hrL0_eq, hrR0_eq]
            exact LeComp.pure (Or.inr (Or.inr ⟨(cka.receive γ0 tn0).1,
              some (prng.up σ0 (cka.receive γ0 tn0).2).1,
              some (prng.up σ0 (cka.receive γ0 tn0).2).1,
              fs.initReceiver (prng.up σ0 (cka.receive γ0 tn0).2).2, rfl, rfl, hinv0⟩))
        · have hnlt_t1 : ¬ (t + 1 < ep + 1) := by bound_solve
          have hne_t1 : ¬ (ep + 1 = t + 1) := by bound_solve
          simp only [ht_lt, hnlt_t1, hne_t1, ↓reduceIte]
          by_cases heq_t : ep + 1 = t
          · simp only [heq_t, ↓reduceIte]
            have hge_t : (!(t < healEpoch tL)) = true := by rw [← heq_t]; exact hge_tH
            run_simp [hge_t, simulateQ_pImpl_stateT_lift, simulateQ_pImpl_challPrfQuery]
            refine (leComp_challPrf_lookupFGen ops prng t (cka.receive γ0 tn0).2 hR spL spR
              hinv0.hbL hinv0.htab).bind ?_
            rintro ⟨resL, spL1⟩ ⟨⟨kOut, hR1⟩, spR1⟩
              (hnone | ⟨hresL, hcR1, hcrR1, _, hspR1, hσL1, hbL1, hft1, htab1⟩)
            · dsimp only at hnone; subst hnone; run_simp; exact LeComp.pure_left _ _ fun _ _ => Or.inl rfl
            · dsimp only at hresL hcR1 hcrR1 hspR1 hσL1 hbL1 hft1 htab1; subst hresL hspR1; run_simp
              exact LeComp.pure (Or.inr (Or.inr ⟨(cka.receive γ0 tn0).1,
                some (prng.up spL.σ (cka.receive γ0 tn0).2).1, none, fs.initReceiver kOut, rfl, rfl,
                SpStepInvGen.mk rfl hcR1 hinv0.hcrL (hcrR1.trans hinv0.hcrR)
                  (fun t0 ht0 => (hinv0.hft t0 ht0).trans (hft1 t0 ht0).symm)
                  htab1 hbL1 hinv0.hbR rfl (fun h => hσL1.trans (hinv0.hσ_lt h))
                  hinv0.hprfR_lt hinv0.hprngR hinv0.hcorrR⟩))
          · run_simp [heq_t, hge_tH]
            refine (leComp_lookupFGen_step ops prng t (ep + 1) (cka.receive γ0 tn0).2 hL hR spL spR
              heq_t hinv0.hft).bind ?_
            rintro ⟨⟨kL, hL1⟩, spL1⟩ ⟨⟨kR, hR1⟩, spR1⟩
              ⟨hk, hcL1, hcR1, hcrL1, hcrR1, _, _, hspL1, hspR1, hft1, htab1⟩
            dsimp only at hk hcL1 hcR1 hcrL1 hcrR1 hspL1 hspR1 hft1 htab1
            subst hk hspL1 hspR1; run_simp
            exact LeComp.pure (Or.inr (Or.inr ⟨(cka.receive γ0 tn0).1, none, none,
              fs.initReceiver kL, rfl, rfl,
              SpStepInvGen.mk hcL1 hcR1 (hcrL1.trans hinv0.hcrL) (hcrR1.trans hinv0.hcrR) hft1
                (by rw [htab1, ← hinv0.htab]) hinv0.hbL hinv0.hbR rfl
                hinv0.hσ_lt hinv0.hprfR_lt hinv0.hprngR hinv0.hcorrR⟩))
    · run_simp [hcond]; exact LeComp.pure (Or.inr (Or.inl ⟨rfl, rfl, hinv0⟩))
  rcases hc0 with ⟨hcL, hcR⟩ | ⟨Tc, rL', rR', kVal, hcL, hcR, _⟩
  · simpa only [hcL, hcR] using hmiss
  · simp only [hcL, hcR]
    by_cases heq : Tc = tn0
    · subst heq; run_simp
      exact LeComp.pure (Or.inr (Or.inr ⟨(cka.receive γ0 Tc).1, rL', rR', fs.initReceiver kVal,
        rfl, rfl, hinv0⟩))
    · simpa only [heq, ↓reduceIte] using hmiss

/-! ### 4. Unified Raw Oracle Step Couplings (`transmit`, `deliverE`, `injectE`, `corr`) -/

@[expose] def transmitRawGen (hk0 : Hooks (PRFPRNG.spec Sig I K) HSt Γ T Sig SS RS M E CCoins Γ (Option Sig) SS RS)
    (arg : Party × M × Option CCoins) : EM (PRFPRNG.spec Sig I K) Γ T (Option Sig) SS RS M E HSt (Option (Header T × E)) := do
  let es ← get
  if es.abort || es.g.win then return none
  match es.g.epMgmt (2 + Δcka) qep arg.1 arg.2.2.isSome with
  | none => return none
  | some s₁ =>
    match ← liftH (vSend hk0 s₁ arg.1 (s₁.st arg.1) arg.2.1 none arg.2.2) with
    | none => abortE; return none
    | some (st', c) =>
      modify fun es => { es with g := s₁.record (2 + Δcka) arg.1 st' ⟨⟨arg.1, s₁.epoch arg.1, s₁.idx arg.1 + 1⟩, arg.2.1, c⟩ false }
      return some c

private theorem doomed_record_vSend_gen
    (hk0 : Hooks (PRFPRNG.spec Sig I K) HSt Γ T Sig SS RS M E CCoins Γ (Option Sig) SS RS)
    (P : Party) (m : M) (r_coins : Option CCoins) {es : EsG} {s₁ : Ctx Γ T (Option Sig) SS RS M E}
    {sp : PRNGGs} {cur : ℕ}
    (hep : es.g.epMgmt (2 + Δcka) qep P r_coins.isSome = some s₁)
    (hwin : es.g.win = false)
    (hvp_inv : ∀ Q, (es.g.st Q).id = Q ∧ (es.g.st Q).tcur = es.g.epoch Q)
    (htr_inv : ∀ r ∈ es.g.trans, r.ct.1.1 = r.pos.epoch)
    (hcur : s₁.tL = some cur) (hmem : cur ∈ s₁.leaks) (hlt : ltOpt tL cur = true)
    {r : (Option (Header T × E) × EsG) × PRNGGs}
    (hr : r ∈ support ((simulateQ (pImpl prng)
      (((liftH (vSend hk0 s₁ P (s₁.st P) m none r_coins)) >>= fun
        | none => do abortE; pure none
        | some (st', c) => do
            let rcd : Record M (Header T × E) := ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, c⟩
            modify fun es => { es with g := s₁.record (2 + Δcka) P st' rcd false }
            pure (some c)).run es)).run sp)) :
    DoomedForgedRawGen tL r.1.2 := by
  obtain ⟨hs₁_win, hs₁_st, hs₁_tr, hs₁_ep_upd⟩ := epMgmt_win_st_trans_epoch hep
  supp_simp [hs₁_st, run_liftH] at hr
  rcases hr with ⟨⟨⟨res_vs, _⟩, _⟩, hr_vs, hr_rest⟩
  rcases res_vs with _ | ⟨st', ct⟩
  · supp_simp [abortE] at hr_rest; subst hr_rest; exact Or.inl rfl
  · supp_simp at hr_rest; subst hr_rest
    obtain ⟨hst'_id, hst'_tcur, hct_ep⟩ := support_vSend_props prng hk0 s₁ P
      (es.g.st P) (es.g.epoch P) m r_coins es.h sp (hvp_inv P).1 (hvp_inv P).2 hr_vs rfl
    have hs₁_epP : s₁.epoch P = if P.sendsIn (es.g.epoch P + 1) then es.g.epoch P + 1
        else es.g.epoch P := by rw [hs₁_ep_upd]; simp
    refine Or.inr ⟨hs₁_win.trans hwin, ?_, ?_, ⟨cur, hcur, hmem, hlt⟩⟩
    · intro Q; dsimp only [GameState.record]
      by_cases hQ : Q = P
      · subst Q; simp only [Function.update_self]; exact ⟨hst'_id, hst'_tcur.trans hs₁_epP.symm⟩
      · simp only [Function.update_of_ne hQ, hs₁_st, hs₁_ep_upd]; exact hvp_inv Q
    · intro rec hrec; dsimp only [GameState.record] at hrec ⊢
      rcases List.mem_cons.mp hrec with rfl | hr'
      · exact hct_ep.trans (hst'_tcur.trans hs₁_epP.symm)
      · rw [hs₁_tr] at hr'; exact htr_inv rec hr'

theorem leComp_transmitRaw_gen
    (hSpec : HooksForgedSpec ops cka prng fs qep tL inB inRecv hk)
    (t : ℕ) (htH : healEpoch tL ≤ t) (arg : Party × M × Option CCoins)
    {esL esR : EsG} {spL spR : PRNGGs}
    (hsync : SyncStepGen ops inB Δcka tL t esL spL esR spR) :
    LeComp (StepRelRawGen ops inB Δcka tL t)
      ((simulateQ (pImpl prng) ((transmitRawGen Δcka qep (hk t) arg).run esL)).run spL)
      ((simulateQ (pImpl prng) ((transmitRawGen Δcka qep (hk (t + 1)) arg).run esR)).run spR) := by
  rcases arg with ⟨P, m, r_coins⟩; unfold transmitRawGen; run_simp
  rw [hsync.abortL, hsync.abortR, eraseSt_win hsync.g_eq]
  by_cases habw : (false || esR.g.win) = true
  · run_simp [habw]; exact LeComp.pure (Or.inr ⟨rfl, hsync⟩)
  · simp only [habw, Bool.false_eq_true, ↓reduceIte]
    rcases epMgmt_sync hsync.g_eq (2 + Δcka) qep P r_coins.isSome with ⟨h1, h2⟩ |
      ⟨s₁L, s₁R, h1, h2, hs₁_er, hs₁L_st, hs₁R_st, hs₁_trans, hs₁_ep_fn, hs₁_comp_imp⟩
    · run_simp [h1, h2]; exact LeComp.pure (Or.inr ⟨rfl, hsync⟩)
    · by_cases hpl1 : postLeak tL s₁R = true
      · have hplL1 : postLeak tL s₁L = true := (BucketPRNGCommon.postLeak_eraseSt hs₁_er tL).trans hpl1
        have hplL0 : postLeak tL esL.g = false :=
          (BucketPRNGCommon.postLeak_eraseSt hsync.g_eq tL).trans hsync.pl_false
        have hwinL : esL.g.win = false := (eraseSt_win hsync.g_eq).trans (by simpa using habw)
        have hep_eq := eraseSt_epoch hsync.g_eq
        have htr_eq := congrArg GameState.trans hsync.g_eq
        obtain ⟨cur, hcur, hmem, hlt_cur⟩ :
            ∃ cur, s₁L.tL = some cur ∧ cur ∈ s₁L.leaks ∧ ltOpt tL cur = true := by
          rcases epMgmt_some_cases h1 with ⟨_, _, rfl | rfl⟩ | ⟨_, rfl⟩
          · dsimp only [postLeak] at hplL0 hplL1; rw [hplL0] at hplL1; cases hplL1
          · exact ⟨maxOpt esL.g.tL (esL.g.epoch P + 1), rfl, by simp [GameState.leak],
              by simpa [postLeak, GameState.leak] using hplL1⟩
          · rw [hplL0] at hplL1; cases hplL1
        simp only [h1, h2]
        exact leComp_of_support_left _ _ fun a ha _ _ => Or.inl
          (doomed_record_vSend_gen prng Δcka qep tL (hk t) P m r_coins h1 hwinL
            (fun Q => ⟨(hsync.vp_rel Q).id_L, (hsync.vp_rel Q).tcur_L.trans (congrFun hep_eq Q).symm⟩)
            (fun r hr => (hsync.trans_epoch r (htr_eq ▸ hr)).2) hcur hmem hlt_cur ha)
      · have hplR1 : postLeak tL s₁R = false := Bool.eq_false_iff.mpr hpl1
        have hplL1 : postLeak tL s₁L = false := (BucketPRNGCommon.postLeak_eraseSt hs₁_er tL).trans hplR1
        have hvp := hsync.vp_rel P
        run_simp [h1, h2, hs₁L_st, hs₁R_st, run_liftH]
        unfold vSend; rw [hvp.id_L, hvp.tcur_L, hvp.id_R, hvp.tcur_R]
        by_cases hsends : P.sendsIn (esR.g.epoch P + 1) = true
        · have hheq : esR.g.epoch P = esR.g.epoch P.other :=
            epoch_eq_other_of_sendsIn_succ hsync.epoch_le hsync.epoch_sends hsends
          have he_max : esR.g.epoch P = max (esR.g.epoch .A) (esR.g.epoch .B) :=
            (max_epoch_eq_of_eq hheq).symm
          have hs₁_ep : s₁R.epoch = Function.update esR.g.epoch P (esR.g.epoch P + 1) := by
            rw [hs₁_ep_fn]; simp [hsends]
          have hs₁_max : max (s₁R.epoch .A) (s₁R.epoch .B) = esR.g.epoch P + 1 := by
            rw [hs₁_ep, max_epoch_update_succ hheq]
          run_simp [hsends, hSpec.startSend_pl_false t s₁L P _ _ _ r_coins esL.h hplL1,
            hSpec.startSend_pl_false (t + 1) s₁R P _ _ _ r_coins esR.h hplR1]
          cases r_coins
          on_goal 1 =>
            dsimp only; run_simp [simulateQ_pImpl_run_lift_sampleT]
            refine LeComp.sample_bind ($ᵗ CCoins) fun coins _ => ?_
          on_goal 2 => rename_i coins; dsimp only; run_simp
          all_goals
            rw [hvp.γ_eq]
            refine (leComp_rootSendGen_step ops inB prng tL t (esR.g.epoch P)
              (cka.send (esR.g.st P).γ coins).2.2 (esL.g.st P).root (esR.g.st P).root
              esL.h esR.h spL spR htH (he_max ▸ hvp.root_rel) hsync.corrRoot_L hsync.corrRoot_R
              hsync.fTable_ne hsync.table_t hsync.spL_b hsync.spR_b
              (he_max ▸ hsync.sp_σ_lt) (he_max ▸ hsync.spR_prf_lt)
              hsync.spR_prng (he_max ▸ hsync.spR_corr)).bind ?_
            rintro ⟨⟨resL, hL1⟩, spL1⟩ ⟨⟨resR, hR1⟩, spR1⟩
              (hnone | ⟨rL', rR', kVal, hresL, hresR, hr', hσR_ge, _, hcL1, hcR1, hcrL1, hcrR1,
                _, _, hft1, htab1, hbL1, hbR1, hσ1, _, hprf1, hprng1, hcorr1⟩)
            · dsimp only at hnone; subst hnone; run_simp [abortE]
              exact LeComp.pure_left _ _ fun _ _ => Or.inl (Or.inl rfl)
            · dsimp only at hresL hresR; subst hresL hresR; run_simp [hSpec.fsSend_eq]
              set c0 := cka.send (esR.g.st P).γ coins
              set p0 := fs.send (fs.initSender kVal) (esR.g.epoch P + 1, some c0.2.1) m
              set vpL' : VP Γ T (Option Sig) SS RS :=
                { id := P, root := rL', vS := some p0.1, vR := (esL.g.st P).vR,
                  γ := c0.1, curCkaMsg := some c0.2.1, tcur := esR.g.epoch P + 1 }
              set vpR' : VP Γ T (Option Sig) SS RS :=
                { id := P, root := rR', vS := some p0.1, vR := (esR.g.st P).vR,
                  γ := c0.1, curCkaMsg := some c0.2.1, tcur := esR.g.epoch P + 1 }
              have her_rec : eraseSt (s₁L.record (2 + Δcka) P vpL'
                    ⟨⟨P, s₁L.epoch P, s₁L.idx P + 1⟩, m, ((esR.g.epoch P + 1, some c0.2.1), p0.2)⟩ false) =
                  eraseSt (s₁R.record (2 + Δcka) P vpR'
                    ⟨⟨P, s₁R.epoch P, s₁R.idx P + 1⟩, m, ((esR.g.epoch P + 1, some c0.2.1), p0.2)⟩ false) := by
                rw [eraseSt_epoch hs₁_er, eraseSt_idx hs₁_er]
                exact eraseSt_record hs₁_er (2 + Δcka) P vpL' vpR' _ false
              obtain ⟨h_tr, h_cur, h_tc, h_le, h_sends⟩ :=
                record_send_core_invs_gen (Δ := 2 + Δcka) (m := m) (vpL' := vpR')
                  (c := ((esR.g.epoch P + 1, some c0.2.1), p0.2))
                  (cache1 := ops.cache (ops.updCache hR1 (esR.g.epoch P + 1) (some (c0.2.1, rR', kVal))))
                  hs₁_trans hs₁R_st hs₁_ep_fn (by simp [hsends, vpR'])
                  hsync.trans_epoch hsync.vp_curCka hsync.trans_cache hsync.epoch_le hsync.epoch_sends
                  (fun _ => ⟨⟨c0.2.1, kVal, rfl, by rw [ops.cache_updCache]; simp [vpR']⟩,
                    fun e' he' => by rw [ops.cache_updCache, Function.update_of_ne he', hcR1]⟩)
                  (fun hns => by rw [hsends] at hns; cases hns)
              refine LeComp.pure (Or.inr ⟨rfl, ⟨hsync.abortL, hsync.abortR, her_rec, ?_, ?_, ?_,
                (fun t0 ht0 => by rw [ops.fTable_updCache, ops.fTable_updCache]; exact hft1 t0 ht0),
                (by rw [ops.fTable_updCache]; exact htab1), hbL1, hbR1,
                (by dsimp only [GameState.record]; rw [hs₁_max]; exact hσ1),
                (by dsimp only [GameState.record]; rw [hs₁_max]; exact fun h =>
                  hprf1 (by rcases h with h1 | ⟨h1, _⟩ <;> bound_solve)),
                hprng1, (by dsimp only [GameState.record]; rw [hs₁_max]; exact hcorr1),
                comp_inv_record s₁R (2 + Δcka) P vpR' _ false rfl (hs₁_comp_imp hsync.comp_inv),
                h_tr, h_cur, h_tc, h_le, h_sends,
                (ops.corrRoot_updCache ..).trans hcrL1, (ops.corrRoot_updCache ..).trans hcrR1, hplR1⟩⟩)
              · intro Q; dsimp only [GameState.record]; rw [hs₁_max, hs₁_ep]
                by_cases hQ : Q = P
                · subst Q; simp only [Function.update_self]
                  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hvp.vR_eq, hr'⟩
                · simp only [Function.update_of_ne hQ, hs₁L_st, hs₁R_st]
                  by_cases hQt : esR.g.epoch Q = t
                  · rcases hσR_ge (by rw [← hQt, he_max]; cases Q <;> simp) with heq | hnone
                    · rw [heq, he_max]; exact hsync.vp_rel Q
                    · exact (hsync.vp_rel Q).change_σ (Or.inr hnone)
                  · exact (hsync.vp_rel Q).change_σ (Or.inl hQt)
              · intro e'; dsimp only [GameState.record]; rw [hs₁_max, ops.cache_updCache, ops.cache_updCache]
                by_cases he' : e' = esR.g.epoch P + 1
                · subst he'; simp only [Function.update_self]; exact Or.inr ⟨_, rL', rR', kVal, rfl, rfl, hr'⟩
                · rw [Function.update_of_ne he', Function.update_of_ne he', hcL1, hcR1]
                  by_cases he'_t : e' = t
                  · subst he'_t
                    by_cases hle : e' ≤ esR.g.epoch P
                    · rcases hσR_ge hle with heq | hnone
                      · rw [heq, he_max]; exact hsync.cache_rel e'
                      · exact (hsync.cache_rel e').change_σ (Or.inr (Or.inl hnone))
                    · exact (hsync.cache_rel e').change_σ (Or.inr (Or.inr (hsync.cache_gt_max e' (by bound_solve))))
                  · exact (hsync.cache_rel e').change_σ (Or.inl he'_t)
              · intro e' hgt; dsimp only [GameState.record] at hgt ⊢; rw [hs₁_max] at hgt
                have he' : e' ≠ esR.g.epoch P + 1 := by bound_solve
                rw [ops.cache_updCache, ops.cache_updCache, Function.update_of_ne he',
                  Function.update_of_ne he', hcL1, hcR1]
                exact hsync.cache_gt_max e' (by bound_solve)
        · have hns := Bool.eq_false_iff.mpr hsends
          have hs₁_ep : s₁R.epoch = esR.g.epoch := by rw [hs₁_ep_fn]; simp [hns]
          have hfin : ∀ {vpL' vpR' : VP Γ T (Option Sig) SS RS} {c : Header T × E},
              c.1 = (esR.g.epoch P, vpR'.curCkaMsg) →
              vpR'.curCkaMsg = (esR.g.st P).curCkaMsg →
              RelVPStepOpt (healEpoch tL) t (spPinStepGen inB t (max (esR.g.epoch .A) (esR.g.epoch .B)) spR.σ)
                (esR.g.epoch P) P vpL' vpR' →
              SyncStepGen ops inB Δcka tL t
                { esL with g := s₁L.record (2 + Δcka) P vpL' ⟨⟨P, s₁L.epoch P, s₁L.idx P + 1⟩, m, c⟩ false } spL
                { esR with g := s₁R.record (2 + Δcka) P vpR' ⟨⟨P, s₁R.epoch P, s₁R.idx P + 1⟩, m, c⟩ false } spR := by
            intro vpL' vpR' c hc_hdr hcur_eq hvp'
            have her_rec : eraseSt (s₁L.record (2 + Δcka) P vpL'
                  ⟨⟨P, s₁L.epoch P, s₁L.idx P + 1⟩, m, c⟩ false) =
                eraseSt (s₁R.record (2 + Δcka) P vpR'
                  ⟨⟨P, s₁R.epoch P, s₁R.idx P + 1⟩, m, c⟩ false) := by
              rw [eraseSt_epoch hs₁_er, eraseSt_idx hs₁_er]
              exact eraseSt_record hs₁_er (2 + Δcka) P vpL' vpR' _ false
            obtain ⟨h_tr, h_cur, h_tc, h_le, h_sends⟩ := record_send_core_invs_gen (Δ := 2 + Δcka) (m := m)
              hs₁_trans hs₁R_st hs₁_ep_fn (by simpa [hns] using hc_hdr) hsync.trans_epoch hsync.vp_curCka
              hsync.trans_cache hsync.epoch_le hsync.epoch_sends
              (fun hs => by rw [hns] at hs; cases hs) (fun _ => ⟨rfl, hcur_eq⟩)
            exact ⟨hsync.abortL, hsync.abortR, her_rec,
              (fun Q => by
                dsimp only [GameState.record]; rw [hs₁_ep]
                by_cases hQ : Q = P
                · subst Q; simpa [hns] using hvp'
                · simp only [Function.update_of_ne hQ, hs₁L_st, hs₁R_st]; exact hsync.vp_rel Q),
              (fun e' => by dsimp only [GameState.record]; rw [hs₁_ep]; exact hsync.cache_rel e'),
              (fun e' hgt => by dsimp only [GameState.record] at hgt ⊢; rw [hs₁_ep] at hgt; exact hsync.cache_gt_max e' hgt),
              hsync.fTable_ne, hsync.table_t, hsync.spL_b, hsync.spR_b,
              (by dsimp only [GameState.record]; rw [hs₁_ep]; exact hsync.sp_σ_lt),
              (by dsimp only [GameState.record]; rw [hs₁_ep]; exact hsync.spR_prf_lt), hsync.spR_prng,
              (by dsimp only [GameState.record]; rw [hs₁_ep]; exact hsync.spR_corr),
              comp_inv_record s₁R (2 + Δcka) P vpR' _ false rfl (hs₁_comp_imp hsync.comp_inv),
              h_tr, h_cur, h_tc, h_le, h_sends, hsync.corrRoot_L, hsync.corrRoot_R, hplR1⟩
          run_simp [hns]
          rcases hvSR : (esR.g.st P).vS with _ | ss
          · have hvSL : (esL.g.st P).vS = none := hvp.vS_eq.trans hvSR
            run_simp [hvSL, hvp.tcur_L, hvp.tcur_R, hvp.Tcur_eq]
            exact LeComp.pure (Or.inr ⟨rfl, hfin rfl rfl hvp⟩)
          · have hvSL : (esL.g.st P).vS = some ss := hvp.vS_eq.trans hvSR
            run_simp [hvSL, hSpec.fsSend_eq, hvp.tcur_L, hvp.tcur_R, hvp.Tcur_eq]
            exact LeComp.pure (Or.inr ⟨rfl, hfin rfl rfl
              ⟨hvp.id_L, rfl, hvp.id_R, rfl, hvp.γ_eq, rfl, rfl, hvp.vR_eq, hvp.root_rel⟩⟩)

theorem leComp_deliverE_gen
    (hSpec : HooksForgedSpec ops cka prng fs qep tL inB inRecv hk)
    (t : ℕ) (cfg : Config M) (hdw : cfg.deliverWin = false) (arg : Party × (Header T × E))
    {esL esR : EsG} {spL spR : PRNGGs}
    (hsync : SyncStepGen ops inB Δcka tL t esL spL esR spR) :
    LeComp (StepRelRawGen ops inB Δcka tL t)
      ((simulateQ (pImpl prng) ((deliverE (hk t) fs.maxSkip cfg arg).run esL)).run spL)
      ((simulateQ (pImpl prng) ((deliverE (hk (t + 1)) fs.maxSkip cfg arg).run esR)).run spR) := by
  rcases arg with ⟨P, c⟩; unfold deliverE; run_simp
  rw [hsync.abortL, hsync.abortR, eraseSt_win hsync.g_eq, eraseSt_inTransit hsync.g_eq]
  by_cases habw : (false || esR.g.win) = true
  · run_simp [habw]; exact LeComp.pure (Or.inr ⟨rfl, hsync⟩)
  · simp only [habw, Bool.false_eq_true, ↓reduceIte]
    cases htr : esR.g.inTransit P.other c with
    | none => run_simp; exact LeComp.pure (Or.inr ⟨rfl, hsync⟩)
    | some r =>
      have hr_mem := inTransit_mem htr
      have hr_ep := hsync.trans_epoch r hr_mem.1
      have hr_pos_ep : r.pos.epoch = c.1.1 := by rw [← hr_ep.2, hr_mem.2.2]
      have hc_hit : c.1.1 = esR.g.epoch P + 1 → ∀ tn0, c.1.2 = some tn0 →
          ∃ rR kc, ops.cache esR.h (esR.g.epoch P + 1) = some (tn0, rR, kc) := fun hnew tn0 htn0 => by
        rw [← hnew, ← hr_pos_ep]
        exact hsync.trans_cache r hr_mem.1 (by bound_solve) tn0 (hr_mem.2.2.symm ▸ htn0)
      run_simp [hdw, Bool.false_and, run_liftH]
      refine (leComp_vRecv_cached_gen ops cka prng fs qep tL inB inRecv hk hSpec
        (hsync.vp_rel P) hsync.cache_rel hsync.corrRoot_L hsync.corrRoot_R hc_hit).bind ?_
      rintro ⟨⟨resL, hL1⟩, spL1⟩ ⟨⟨resR, hR1⟩, spR1⟩
        (⟨hL_n, hR_n, hhL1, hhR1, hspL1, hspR1⟩ |
          ⟨vpL', vpR', i', m', hL_s, hR_s, htle, hns, hvp', hhL1, hhR1, hspL1, hspR1, hcur_le⟩)
      · dsimp only at hL_n hR_n hhL1 hhR1 hspL1 hspR1
        subst hL_n hR_n hhL1 hhR1 hspL1 hspR1; run_simp
        exact LeComp.pure (Or.inr ⟨rfl, hsync⟩)
      · dsimp only at hL_s hR_s hhL1 hhR1 hspL1 hspR1
        subst hL_s hR_s hhL1 hhR1 hspL1 hspR1
        run_simp [run_commitE_prngBucket _ (hSpec.commit_eq _)]
        rw [eraseSt_chall hsync.g_eq]
        exact LeComp.pure (Or.inr ⟨rfl, syncStepGen_of_vRecv_accept hsync hr_pos_ep htle hns hvp'
          hcur_le (fun _ => by rw [← hr_pos_ep, ← hr_mem.2.1]; exact hr_ep.1)⟩)

theorem leComp_injectE_gen
    (hSpec : HooksForgedSpec ops cka prng fs qep tL inB inRecv hk)
    (t : ℕ) (cfg : Config M) (arg : Party × (Header T × E))
    {esL esR : EsG} {spL spR : PRNGGs}
    (hsync : SyncStepGen ops inB Δcka tL t esL spL esR spR) :
    LeComp (StepRelRawGen ops inB Δcka tL t)
      ((simulateQ (pImpl prng) ((injectE (hk t) (2 + Δcka) qep cfg arg).run esL)).run spL)
      ((simulateQ (pImpl prng) ((injectE (hk (t + 1)) (2 + Δcka) qep cfg arg).run esR)).run spR) := by
  rcases arg with ⟨P, c⟩; unfold injectE; run_simp
  rw [hsync.abortL, hsync.abortR, eraseSt_win hsync.g_eq,
    eraseSt_inTransit hsync.g_eq, eraseSt_safeInj hsync.g_eq]
  by_cases hguard : (false || esR.g.win || (esR.g.inTransit P.other c).isSome ||
      !esR.g.safeInj (2 + Δcka)) = true
  · run_simp [hguard]; exact LeComp.pure (Or.inr ⟨rfl, hsync⟩)
  · run_simp [hguard, run_liftH]
    have hsafe : esR.g.safeInj (2 + Δcka) = true := by
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hguard
      exact Bool.eq_true_of_not_eq_false hguard.2
    have hvp := hsync.vp_rel P
    unfold vRecv; dsimp only; rw [hvp.id_L, hvp.id_R, hvp.tcur_L, hvp.tcur_R]
    by_cases hrej : (P.sendsIn c.1.1 || decide (esR.g.epoch P + 1 < c.1.1)) = true
    · run_simp [hrej]; exact LeComp.pure (Or.inr ⟨rfl, hsync⟩)
    · simp only [hrej, Bool.false_eq_true, ↓reduceIte]
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hrej
      have hns : P.sendsIn c.1.1 = false := Bool.eq_false_iff.mpr hrej.1
      have htle : c.1.1 ≤ esR.g.epoch P + 1 := Nat.le_of_not_lt hrej.2
      by_cases hnew : c.1.1 = esR.g.epoch P + 1
      · simp only [hnew, ↓reduceIte]
        cases htn0 : c.1.2 with
        | none => run_simp; exact LeComp.pure (Or.inr ⟨rfl, hsync⟩)
        | some tn0 =>
          run_simp; rw [hvp.γ_eq]
          have hinv0 : SpStepInvGen ops inB tL t (max (esR.g.epoch .A) (esR.g.epoch .B))
              esL.h esR.h spR esL.h esR.h spL spR :=
            ⟨rfl, rfl, hsync.corrRoot_L, hsync.corrRoot_R, hsync.fTable_ne, hsync.table_t,
              hsync.spL_b, hsync.spR_b, rfl, hsync.sp_σ_lt, hsync.spR_prf_lt,
              hsync.spR_prng, hsync.spR_corr⟩
          refine (leComp_startRecv_inject_gen ops cka prng fs qep tL inB inRecv hk hSpec t
            (esR.g.epoch P) (max (esR.g.epoch .A) (esR.g.epoch .B)) esL.g esR.g P
            (esR.g.st P).γ (esL.g.st P).root (esR.g.st P).root tn0 esL.h esR.h spL spR
            (by cases P <;> simp) ((BucketPRNGCommon.postLeak_eraseSt hsync.g_eq tL).trans hsync.pl_false)
            hsync.pl_false hvp.root_rel (hsync.cache_rel (esR.g.epoch P + 1)) hinv0).bind ?_
          rintro ⟨⟨resL, hL1⟩, spL1⟩ ⟨⟨resR, hR1⟩, spR1⟩
            (hnone | ⟨hL_n, hR_n, hinv1⟩ | ⟨γ', rL', rR', rs, hL_s, hR_s, hinv1⟩)
          · dsimp only at hnone; subst hnone; run_simp [abortE]
            exact LeComp.pure_left _ _ fun _ _ => Or.inl (Or.inl rfl)
          · dsimp only at hL_n hR_n; subst hL_n hR_n; run_simp
            exact LeComp.pure (Or.inr ⟨rfl, syncStepGen_h_step hsync hinv1⟩)
          · dsimp only at hL_s hR_s; subst hL_s hR_s
            have hs1 := syncStepGen_h_step hsync hinv1
            run_simp [Function.update_self, hSpec.fsRecv_eq]
            cases hfs : fs.receive rs c.1 c.2 with
            | none => run_simp; exact LeComp.pure (Or.inr ⟨rfl, hs1⟩)
            | some res =>
              rcases res with ⟨v', i', m'⟩; run_simp
              by_cases hqep : qep + 1 < esR.g.epoch P + 1
              · run_simp [hqep]; exact LeComp.pure (Or.inr ⟨rfl, hs1⟩)
              · simp only [hqep, ↓reduceIte]; rw [eraseSt_trivial hsync.g_eq,
                  trivial_false_of_safeInj esR.g (2 + Δcka) P i' hsafe hsync.comp_inv]
                by_cases hfull : cfg.injectFull (esR.g.epoch P + 1) = true
                · run_simp [hfull]; exact LeComp.pure (Or.inr ⟨rfl, syncStepGen_set_win hs1⟩)
                · run_simp [hfull]; exact LeComp.pure (Or.inr ⟨rfl, hs1⟩)
      · have htle_ep : c.1.1 ≤ esR.g.epoch P := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne htle hnew)
        run_simp [hnew]; rw [hvp.vR_eq c.1.1]
        cases hvR : (esR.g.st P).vR c.1.1 with
        | none => run_simp; exact LeComp.pure (Or.inr ⟨rfl, hsync⟩)
        | some v =>
          run_simp [hSpec.fsRecv_eq]
          cases hfs : fs.receive v c.1 c.2 with
          | none => run_simp; exact LeComp.pure (Or.inr ⟨rfl, hsync⟩)
          | some res =>
            rcases res with ⟨v', i', m'⟩; run_simp
            by_cases hqep : qep + 1 < c.1.1
            · run_simp [hqep]; exact LeComp.pure (Or.inr ⟨rfl, hsync⟩)
            · simp only [hqep, ↓reduceIte]; rw [eraseSt_trivial hsync.g_eq]
              by_cases htriv : esR.g.trivial (2 + Δcka) ⟨P.other, c.1.1, i'⟩ = true
              · run_simp [htriv, run_commitE_prngBucket _ (hSpec.commit_eq _)]
                refine LeComp.pure (Or.inr ⟨rfl, syncStepGen_of_vRecv_accept hsync rfl htle hns ?_
                  (fun _ => rfl) (fun heq => False.elim (hnew heq))⟩)
                rw [Nat.max_eq_left htle_ep]
                exact ⟨hvp.id_L, hvp.tcur_L, hvp.id_R, hvp.tcur_R, hvp.γ_eq, hvp.Tcur_eq, hvp.vS_eq,
                  fun t' => by by_cases ht' : t' = c.1.1 <;> simp [ht', hvp.vR_eq t'], hvp.root_rel⟩
              · simp only [htriv, Bool.false_eq_true, ↓reduceIte]
                by_cases hfull : cfg.injectFull c.1.1 = true
                · run_simp [hfull]; exact LeComp.pure (Or.inr ⟨rfl, syncStepGen_set_win hsync⟩)
                · run_simp [hfull]; exact LeComp.pure (Or.inr ⟨rfl, hsync⟩)

@[expose] def corrRawGen (corrAllow : Ctx Γ T (Option Sig) SS RS M E → Party → Bool)
    (hk0 : Hooks (PRFPRNG.spec Sig I K) HSt Γ T Sig SS RS M E CCoins Γ (Option Sig) SS RS) (P : Party) :
    EM (PRFPRNG.spec Sig I K) Γ T (Option Sig) SS RS M E HSt (Option (PartyState Γ T Sig SS RS)) := do
  let es ← get
  if es.abort || es.g.win || !corrAllow es.g P then return none
  let s₁ := es.g.afterCorr P
  match ← liftH (hk0.reveal es.g P (es.g.st P)) with
  | none => abortE; return none
  | some st => modify fun es => { es with g := s₁ }; return some st

theorem leComp_corrRaw_gen
    (hSpec : HooksForgedSpec ops cka prng fs qep tL inB inRecv hk)
    (corrAllow : Ctx Γ T (Option Sig) SS RS M E → Party → Bool)
    (hca : ∀ g₁ g₂ P, eraseSt g₁ = eraseSt g₂ → corrAllow g₁ P = corrAllow g₂ P)
    (t : ℕ) (htH : healEpoch tL ≤ t) (P : Party) {esL esR : EsG} {spL spR : PRNGGs}
    (hsync : SyncStepGen ops inB Δcka tL t esL spL esR spR) :
    LeComp (StepRelRawGen ops inB Δcka tL t)
      ((simulateQ (pImpl prng) ((corrRawGen corrAllow (hk t) P).run esL)).run spL)
      ((simulateQ (pImpl prng) ((corrRawGen corrAllow (hk (t + 1)) P).run esR)).run spR) := by
  unfold corrRawGen; run_simp
  rw [hsync.abortL, hsync.abortR, eraseSt_win hsync.g_eq, hca _ _ P hsync.g_eq]
  by_cases hguard : (false || esR.g.win || !corrAllow esR.g P) = true
  · run_simp [hguard]; exact LeComp.pure (Or.inr ⟨rfl, hsync⟩)
  · simp only [hguard, Bool.false_eq_true, ↓reduceIte]
    have hvp := hsync.vp_rel P
    have hep_eq := eraseSt_epoch hsync.g_eq
    by_cases hcond : (!(esR.g.epoch P < healEpoch tL) ||
        !(max (esR.g.epoch .A) (esR.g.epoch .B) < healEpoch tL)) = true
    · have hcondL : (!((esL.g.st P).tcur < healEpoch tL) ||
          !(max (esL.g.epoch .A) (esL.g.epoch .B) < healEpoch tL)) = true := by
        simpa only [hvp.tcur_L, hep_eq] using hcond
      run_simp [run_liftH, hSpec.reveal_eq, hcondL, abortE]
      exact LeComp.pure_left _ _ fun _ _ => Or.inl (Or.inl rfl)
    · have hcondL : (!((esL.g.st P).tcur < healEpoch tL) ||
          !(max (esL.g.epoch .A) (esL.g.epoch .B) < healEpoch tL)) = false := by
        simpa only [hvp.tcur_L, hep_eq] using Bool.eq_false_iff.mpr hcond
      have hcondR : (!((esR.g.st P).tcur < healEpoch tL) ||
          !(max (esR.g.epoch .A) (esR.g.epoch .B) < healEpoch tL)) = false := by
        simpa only [hvp.tcur_R] using Bool.eq_false_iff.mpr hcond
      have he_lt : esR.g.epoch P < healEpoch tL := by
        simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hcond
        exact of_decide_eq_true hcond.1
      obtain ⟨σ, hrL, hrR⟩ := hvp.root_rel.some_of_lt_tH htH he_lt
      run_simp [run_liftH, hSpec.reveal_eq, hcondL, hcondR, hrL, hrR]
      by_cases hlt_max : ltOpt tL (max (esR.g.epoch .A) (esR.g.epoch .B)) = true
      · have hwinR : esR.g.win = false := by
          simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hguard; exact hguard.1.2
        have hwinL : esL.g.win = false := (eraseSt_win hsync.g_eq).trans hwinR
        have htr_eq := congrArg GameState.trans hsync.g_eq
        refine LeComp.pure (Or.inl (Or.inr ⟨hwinL,
          fun Q => ⟨(hsync.vp_rel Q).id_L, (hsync.vp_rel Q).tcur_L.trans (congrFun hep_eq Q).symm⟩,
          fun r hr => (hsync.trans_epoch r (htr_eq ▸ hr)).2,
          maxOpt esL.g.tL (max (esL.g.epoch .A) (esL.g.epoch .B)),
          by simp [GameState.afterCorr, GameState.leak],
          by simp [GameState.afterCorr, GameState.leak],
          by rw [hep_eq]
             exact ltOpt_mono_right (by cases esL.g.tL <;> simp [maxOpt]) hlt_max⟩))
      · have hlt_f := Bool.eq_false_iff.mpr hlt_max
        have hpl_ac : postLeak tL (esR.g.afterCorr P) = false := by
          have hpl0 := hsync.pl_false
          simp only [postLeak, GameState.afterCorr, GameState.leak] at hpl0 ⊢
          cases htLR : esR.g.tL with
          | none => simp [maxOpt, hlt_f]
          | some prev =>
            rw [htLR] at hpl0; simp only [maxOpt]
            cases tL with
            | none => simp [ltOpt] at hpl0
            | some l => simp only [ltOpt, decide_eq_false_iff_not] at hpl0 hlt_f ⊢; bound_solve
        refine LeComp.pure (Or.inr ⟨?_,
          ⟨hsync.abortL, hsync.abortR, eraseSt_afterCorr hsync.g_eq P, hsync.vp_rel,
            hsync.cache_rel, hsync.cache_gt_max, hsync.fTable_ne, hsync.table_t, hsync.spL_b,
            hsync.spR_b, hsync.sp_σ_lt, hsync.spR_prf_lt, hsync.spR_prng, hsync.spR_corr,
            comp_inv_afterCorr esR.g (2 + Δcka) (by bound_solve) P
              (fun r hr => (hsync.trans_epoch r hr).1) hsync.comp_inv,
            hsync.trans_epoch, hsync.vp_curCka, hsync.trans_cache, hsync.epoch_le,
            hsync.epoch_sends, hsync.corrRoot_L, hsync.corrRoot_R, hpl_ac⟩⟩)
        dsimp only [realParty]
        rw [hvp.id_L, hvp.id_R, hvp.γ_eq, hvp.Tcur_eq, hvp.tcur_L, hvp.tcur_R, hvp.vS_eq,
          funext hvp.vR_eq]

/-! ### 5. Unified `DoomedForgedGen` Helpers -/

theorem doomed_branch4_of_accept_gen {abort0 : Bool} {es : EsG} {P : Party}
    {vp' : VP Γ T (Option Sig) SS RS} {pos : Pos} {h' : HSt} {cur : ℕ}
    (hwin : es.g.win = false)
    (hvp_inv : ∀ Q, (es.g.st Q).id = Q ∧ (es.g.st Q).tcur = es.g.epoch Q)
    (htr_inv : ∀ r ∈ es.g.trans, r.ct.1.1 = r.pos.epoch)
    (hvp'_id : vp'.id = P) (hvp'_tcur : vp'.tcur = max (es.g.epoch P) pos.epoch)
    (hcur : es.g.tL = some cur) (hmem : cur ∈ es.g.leaks) (hlt : ltOpt tL cur = true) :
    DoomedForgedGen tL ({ g := es.g.accept P vp' pos, h := h', abort := abort0 }, none) := by
  refine Or.inr (Or.inr (Or.inr ⟨hwin, rfl, ?_, ?_, ⟨cur, hcur, hmem, hlt⟩⟩))
  · intro Q; dsimp only [GameState.accept, GameState.delete]
    by_cases hQ : Q = P
    · subst Q; simp only [Function.update_self]; exact ⟨hvp'_id, hvp'_tcur⟩
    · simp only [Function.update_of_ne hQ]; exact hvp_inv Q
  · intro r hr; exact htr_inv r (List.mem_filter.mp hr).1

theorem doomed_transmitRaw_gen
    (hk0 : Hooks (PRFPRNG.spec Sig I K) HSt Γ T Sig SS RS M E CCoins Γ (Option Sig) SS RS)
    (arg : Party × M × Option CCoins) {es : EsG} {sp : PRNGGs} {cur : ℕ}
    (hab : es.abort = false) (hwin : es.g.win = false)
    (hvp_inv : ∀ Q, (es.g.st Q).id = Q ∧ (es.g.st Q).tcur = es.g.epoch Q)
    (htr_inv : ∀ r ∈ es.g.trans, r.ct.1.1 = r.pos.epoch)
    (hcur : es.g.tL = some cur) (hmem : cur ∈ es.g.leaks) (hlt : ltOpt tL cur = true)
    {r : (Option (Header T × E) × EsG) × PRNGGs}
    (hr : r ∈ support ((simulateQ (pImpl prng) ((transmitRawGen Δcka qep hk0 arg).run es)).run sp)) :
    DoomedForgedGen tL (r.1.2, none) := by
  rcases arg with ⟨P, m, r_coins⟩
  run_simp [transmitRawGen, hab, hwin, Bool.or_self] at hr
  cases hep : es.g.epMgmt (2 + Δcka) qep P r_coins.isSome with
  | none =>
    supp_simp [hep] at hr; subst hr
    exact Or.inr (Or.inr (Or.inr ⟨hwin, rfl, hvp_inv, htr_inv, cur, hcur, hmem, hlt⟩))
  | some s₁ =>
    obtain ⟨cur', hcur', hmem', hlt'⟩ :
        ∃ cur', s₁.tL = some cur' ∧ cur' ∈ s₁.leaks ∧ ltOpt tL cur' = true := by
      rcases epMgmt_some_cases hep with ⟨_, _, rfl | rfl⟩ | ⟨_, rfl⟩
      · exact ⟨cur, hcur, hmem, hlt⟩
      · exact ⟨maxOpt es.g.tL (es.g.epoch P + 1), by simp [GameState.leak, hcur, maxOpt],
          by simp [GameState.leak], by rw [hcur]; exact ltOpt_mono_right (Nat.le_max_left _ _) hlt⟩
      · exact ⟨cur, hcur, hmem, hlt⟩
    simp only [hep] at hr
    rcases doomed_record_vSend_gen prng Δcka qep tL hk0 P m r_coins hep hwin hvp_inv htr_inv
        hcur' hmem' hlt' hr with hab' | ⟨hw', hvp', htr', hcu⟩
    · exact Or.inl hab'
    · exact Or.inr (Or.inr (Or.inr ⟨hw', rfl, hvp', htr', hcu⟩))

private theorem doomed_same_g {es es1 : EsG} {wWin : Option ℕ} {cur : ℕ}
    (hwin : es.g.win = false)
    (hvp_inv : ∀ Q, (es.g.st Q).id = Q ∧ (es.g.st Q).tcur = es.g.epoch Q)
    (htr_inv : ∀ r ∈ es.g.trans, r.ct.1.1 = r.pos.epoch)
    (hcur : es.g.tL = some cur) (hmem : cur ∈ es.g.leaks) (hlt : ltOpt tL cur = true)
    (hg1 : es1.g = es.g) :
    DoomedForgedGen tL (es1, if es1.g.win = true then wWin else none) := by
  rw [hg1]; simp only [hwin, Bool.false_eq_true, ↓reduceIte]
  exact Or.inr (Or.inr (Or.inr ⟨by rwa [hg1], rfl, by rwa [hg1], by rwa [hg1],
    cur, by rwa [hg1], by rwa [hg1], hlt⟩))

theorem doomed_deliverE_gen
    (hk0 : Hooks (PRFPRNG.spec Sig I K) HSt Γ T Sig SS RS M E CCoins Γ (Option Sig) SS RS)
    (hcom : ∀ s P old new, hk0.commit s P old new = pure (some new))
    (cfg : Config M) (hdw : cfg.deliverWin = false) (arg : Party × (Header T × E))
    {es : EsG} {sp : PRNGGs} {cur : ℕ}
    (hab : es.abort = false) (hwin : es.g.win = false)
    (hvp_inv : ∀ Q, (es.g.st Q).id = Q ∧ (es.g.st Q).tcur = es.g.epoch Q)
    (htr_inv : ∀ r ∈ es.g.trans, r.ct.1.1 = r.pos.epoch)
    (hcur : es.g.tL = some cur) (hmem : cur ∈ es.g.leaks) (hlt : ltOpt tL cur = true)
    {r : (Option (RecvResult M) × EsG) × PRNGGs}
    (hr : r ∈ support ((simulateQ (pImpl prng) ((deliverE hk0 fs.maxSkip cfg arg).run es)).run sp)) :
    DoomedForgedGen tL (r.1.2, none) := by
  rcases arg with ⟨P, c⟩
  have hsame : ∀ es1 : EsG, es1.g = es.g → DoomedForgedGen tL (es1, none) := fun es1 hg1 => by
    simpa [ite_self] using doomed_same_g tL (wWin := none) hwin hvp_inv htr_inv hcur hmem hlt hg1
  run_simp [deliverE, hab, hwin, Bool.or_self] at hr
  cases htr : es.g.inTransit P.other c with
  | none => supp_simp [htr] at hr; subst hr; exact hsame es rfl
  | some rec =>
    have hrec_mem := inTransit_mem htr
    have hc_ep : c.1.1 = rec.pos.epoch := hrec_mem.2.2 ▸ htr_inv rec hrec_mem.1
    supp_simp [htr, hdw, Bool.false_and, run_liftH] at hr
    rcases hr with ⟨⟨⟨res_vr, _⟩, _⟩, hr_vr, hr_rest⟩
    rcases res_vr with _ | (_ | ⟨vp', t', i', m'⟩)
    · supp_simp [abortE] at hr_rest; subst hr_rest; exact Or.inl rfl
    · supp_simp at hr_rest; subst hr_rest; exact hsame _ rfl
    · supp_simp [run_commitE_prngBucket hk0 hcom] at hr_rest; subst hr_rest
      obtain ⟨_, _, hvp'_id, hvp'_tcur⟩ := support_vRecv_props prng hk0 es.g P
        (es.g.st P) (es.g.epoch P) c (some rec) es.h sp (hvp_inv P).1 (hvp_inv P).2 hr_vr rfl
      exact doomed_branch4_of_accept_gen tL hwin hvp_inv htr_inv hvp'_id (hc_ep ▸ hvp'_tcur)
        hcur hmem hlt

theorem doomed_vRecv_inj_gen
    (hk0 : Hooks (PRFPRNG.spec Sig I K) HSt Γ T Sig SS RS M E CCoins Γ (Option Sig) SS RS)
    (hcom : ∀ s P old new, hk0.commit s P old new = pure (some new))
    (cfg : Config M) (P : Party) (c : Header T × E) (badEp : ℕ → Prop) [DecidablePred badEp]
    (wWin : Option ℕ) {es : EsG} {sp : PRNGGs} {cur : ℕ}
    (hwin : es.g.win = false)
    (hvp_inv : ∀ Q, (es.g.st Q).id = Q ∧ (es.g.st Q).tcur = es.g.epoch Q)
    (htr_inv : ∀ r ∈ es.g.trans, r.ct.1.1 = r.pos.epoch)
    (hcur : es.g.tL = some cur) (hmem : cur ∈ es.g.leaks) (hlt : ltOpt tL cur = true)
    {k : Option (Option (VP Γ T (Option Sig) SS RS × ℕ × ℕ × M)) →
      EM (PRFPRNG.spec Sig I K) Γ T (Option Sig) SS RS M E HSt (Option (RecvResult M))}
    {r1 : (Option (RecvResult M) × EsG) × PRNGGs}
    (hk_none : k none = (do abortE; pure none))
    (hk_rej : k (some none) = pure (some .rejected))
    (hk_some : ∀ vp' t' i' m', k (some (some (vp', t', i', m'))) =
      (if badEp t' then pure (some .rejected)
       else if es.g.trivial (2 + Δcka) ⟨P.other, t', i'⟩ then
         (commitE hk0 es.g P (es.g.st P) vp' ⟨P.other, t', i'⟩ >>= fun
           | none => pure none
           | some s₁ => do modify fun es => { es with g := s₁ }; pure (some (.accepted t' i' (some m'))))
       else if cfg.injectFull t' then
         (do modify fun es => { es with g := { es.g with win := true } }; pure (some .rejected))
       else pure (some .rejected)))
    (hwin_doom : ∀ es1 : EsG, es1.g = es.g →
      DoomedForgedGen tL ({ es1 with g := { es1.g with win := true } }, wWin))
    (hr : r1 ∈ support ((simulateQ (pImpl prng)
      ((liftH (vRecv hk0 es.g P (es.g.st P) c none) >>= k).run es)).run sp)) :
    DoomedForgedGen tL (r1.1.2, if r1.1.2.g.win = true then wWin else none) := by
  have hsame : ∀ {es1 : EsG}, es1.g = es.g →
      DoomedForgedGen tL (es1, if es1.g.win = true then wWin else none) :=
    fun hg1 => doomed_same_g tL hwin hvp_inv htr_inv hcur hmem hlt hg1
  supp_simp at hr
  rcases hr with ⟨⟨⟨res_vr, es1⟩, _⟩, hr_vr, hr_rest⟩
  have hg1 := support_liftH_g_eq prng _ es sp hr_vr
  rcases res_vr with _ | (_ | ⟨vp', t', i', m'⟩)
  · supp_simp [hk_none, abortE] at hr_rest; subst hr_rest; exact Or.inl rfl
  · supp_simp [hk_rej] at hr_rest; subst hr_rest; exact hsame hg1.1
  · rw [run_liftH, simulateQ_bind, StateT.run_bind, MonadAttach.mem_support_bind] at hr_vr
    rcases hr_vr with ⟨⟨⟨res0, h1⟩, sp1⟩, hr_v0, hr_v1⟩
    supp_simp at hr_v1
    rcases Prod.mk.inj hr_v1 with ⟨hp1, _⟩; rcases Prod.mk.inj hp1 with ⟨hres0, _⟩
    obtain ⟨ht'_eq, _, hvp'_id, hvp'_tcur⟩ := support_vRecv_props prng hk0 es.g P
      (es.g.st P) (es.g.epoch P) c none es.h sp (hvp_inv P).1 (hvp_inv P).2 hr_v0 hres0.symm
    subst ht'_eq; rw [hk_some] at hr_rest
    by_cases hbad : badEp c.1.1
    · supp_simp [hbad] at hr_rest; subst hr_rest; exact hsame hg1.1
    · simp only [hbad, ↓reduceIte] at hr_rest
      by_cases htriv : es.g.trivial (2 + Δcka) ⟨P.other, c.1.1, i'⟩ = true
      · supp_simp [htriv, run_commitE_prngBucket hk0 hcom] at hr_rest; subst hr_rest
        have hacc_win : (es.g.accept P vp' ⟨P.other, c.1.1, i'⟩).win = false := hwin
        dsimp only; simp only [hacc_win, Bool.false_eq_true, ↓reduceIte]
        exact doomed_branch4_of_accept_gen tL (pos := ⟨P.other, c.1.1, i'⟩)
          hwin hvp_inv htr_inv hvp'_id hvp'_tcur hcur hmem hlt
      · simp only [htriv, Bool.false_eq_true, ↓reduceIte] at hr_rest
        by_cases hfull : cfg.injectFull c.1.1 = true
        · supp_simp [hfull] at hr_rest; subst hr_rest; dsimp only; simp only [↓reduceIte]
          exact hwin_doom es1 hg1.1
        · supp_simp [hfull] at hr_rest; subst hr_rest; exact hsame hg1.1

theorem doomed_injectE_gen
    (hk0 : Hooks (PRFPRNG.spec Sig I K) HSt Γ T Sig SS RS M E CCoins Γ (Option Sig) SS RS)
    (hcom : ∀ s P old new, hk0.commit s P old new = pure (some new))
    (cfg : Config M) (isHon : HSt → Header T → Bool) (arg : Party × (Header T × E))
    {es : EsG} {sp : PRNGGs} {cur : ℕ}
    (hab : es.abort = false) (hwin : es.g.win = false)
    (hvp_inv : ∀ Q, (es.g.st Q).id = Q ∧ (es.g.st Q).tcur = es.g.epoch Q)
    (htr_inv : ∀ r ∈ es.g.trans, r.ct.1.1 = r.pos.epoch)
    (hcur : es.g.tL = some cur) (hmem : cur ∈ es.g.leaks) (hlt : ltOpt tL cur = true)
    {r : (Option (RecvResult M) × EsG) × PRNGGs}
    (hr : r ∈ support ((simulateQ (pImpl prng) ((injectE hk0 (2 + Δcka) qep cfg arg).run es)).run sp)) :
    let wWin := if (decide (arg.2.1.1 = (es.g.st arg.1).tcur + 1) && !isHon es.h arg.2.1) = true
      then some arg.2.1.1 else none
    DoomedForgedGen tL (r.1.2, if r.1.2.g.win = true then wWin else none) := by
  rcases arg with ⟨P, c⟩; dsimp only
  simp only [injectE] at hr
  rw [StateT.run_bind, StateT.run_get, pure_bind] at hr
  simp only [hab, hwin, Bool.or_self, Bool.false_or] at hr
  by_cases hguard : ((es.g.inTransit P.other c).isSome || !es.g.safeInj (2 + Δcka)) = true
  · supp_simp [hguard] at hr; subst hr
    exact doomed_same_g tL hwin hvp_inv htr_inv hcur hmem hlt rfl
  · have hsafe : es.g.safeInj (2 + Δcka) = true := by
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hguard
      exact Bool.eq_true_of_not_eq_false hguard.2
    have hcur_le_epP : cur + (2 + Δcka) ≤ es.g.epoch P := by
      unfold GameState.safeInj at hsafe; rw [hcur] at hsafe
      have hmin := healedBy_some_le hsafe cur rfl
      have hleP : min (es.g.epoch .A) (es.g.epoch .B) ≤ es.g.epoch P := by cases P <;> simp
      bound_solve
    simp only [hguard, Bool.false_eq_true, ↓reduceIte] at hr
    refine doomed_vRecv_inj_gen prng Δcka tL hk0 hcom cfg P c (fun t' => qep + 1 < t')
      (if (decide (c.1.1 = (es.g.st P).tcur + 1) && !isHon es.h c.1) = true then some c.1.1 else none)
      hwin hvp_inv htr_inv hcur hmem hlt rfl rfl
      (fun _ _ _ _ => by dsimp; split_ifs <;> first | rfl | (congr 1; funext x; cases x <;> rfl))
      (fun es1 hg1 => ?_) hr
    by_cases hnf : (decide (c.1.1 = (es.g.st P).tcur + 1) && !isHon es.h c.1) = true
    · simp only [hnf, ↓reduceIte]
      have hc_eq : c.1.1 = es.g.epoch P + 1 := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hnf; rw [(hvp_inv P).2] at hnf; exact hnf.1
      exact Or.inr (Or.inr (Or.inl ⟨rfl, c.1.1, cur, rfl, hg1 ▸ hmem, hlt, by bound_solve⟩))
    · simp only [hnf, Bool.false_eq_true, ↓reduceIte]; exact Or.inr (Or.inl ⟨rfl, rfl⟩)

theorem doomed_corrRaw_gen
    (corrAllow : Ctx Γ T (Option Sig) SS RS M E → Party → Bool)
    (hk0 : Hooks (PRFPRNG.spec Sig I K) HSt Γ T Sig SS RS M E CCoins Γ (Option Sig) SS RS)
    (P : Party) {es : EsG} {sp : PRNGGs} {cur : ℕ}
    (hwin : es.g.win = false)
    (hvp_inv : ∀ Q, (es.g.st Q).id = Q ∧ (es.g.st Q).tcur = es.g.epoch Q)
    (htr_inv : ∀ r ∈ es.g.trans, r.ct.1.1 = r.pos.epoch)
    (hcur : es.g.tL = some cur) (hmem : cur ∈ es.g.leaks) (hlt : ltOpt tL cur = true)
    {r : (Option (PartyState Γ T Sig SS RS) × EsG) × PRNGGs}
    (hr : r ∈ support ((simulateQ (pImpl prng) ((corrRawGen corrAllow hk0 P).run es)).run sp)) :
    DoomedForgedGen tL (r.1.2, none) := by
  run_simp [corrRawGen] at hr
  by_cases hguard : (es.abort || es.g.win || !corrAllow es.g P) = true
  · supp_simp [hguard] at hr; subst hr
    exact Or.inr (Or.inr (Or.inr ⟨hwin, rfl, hvp_inv, htr_inv, cur, hcur, hmem, hlt⟩))
  · supp_simp [hguard, run_liftH] at hr
    rcases hr with ⟨⟨⟨res_rv, _⟩, _⟩, _, hr_rest⟩
    rcases res_rv with _ | _
    · supp_simp [abortE] at hr_rest; subst hr_rest; exact Or.inl rfl
    · supp_simp at hr_rest; subst hr_rest
      exact Or.inr (Or.inr (Or.inr ⟨hwin, rfl, hvp_inv, htr_inv,
        maxOpt es.g.tL (max (es.g.epoch .A) (es.g.epoch .B)),
        by simp [GameState.afterCorr, GameState.leak],
        by simp [GameState.afterCorr, GameState.leak],
        hcur ▸ ltOpt_mono_right (Nat.le_max_left _ _) hlt⟩))

end UnifiedForgedSteps

/-! ### 6. Specialized `BucketPRNGAuth` Relations & Runner Exports (for `Hop2bMain` & `Hop2c`) -/

@[expose] def RelStepRoot (tH t : ℕ) (σR_sp : Sig) (e : ℕ) (rL rR : Option Sig) : Prop :=
  (e < tH ∧ ∃ σ, rL = some σ ∧ rR = some σ) ∨
  (tH ≤ e ∧ e < t ∧ rL = none ∧ rR = none) ∨
  (e = t ∧ rL = some σR_sp ∧ rR = none) ∨
  (t < e ∧ ∃ σ, rL = some σ ∧ rR = some σ)

theorem RelStepRoot.toOpt {tH t : ℕ} {σR_sp : Sig} {e : ℕ} {rL rR : Option Sig}
    (h : RelStepRoot tH t σR_sp e rL rR) : RelStepRootOpt tH t (some σR_sp) e rL rR := by
  rcases h with h1 | h2 | ⟨h3, hL, hR⟩ | h4
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl ⟨h3, ⟨σR_sp, hL, Or.inl rfl⟩, hR⟩))
  · exact Or.inr (Or.inr (Or.inr h4))

theorem RelStepRoot.ofOpt {tH t : ℕ} {σR_sp : Sig} {e : ℕ} {rL rR : Option Sig}
    (h : RelStepRootOpt tH t (some σR_sp) e rL rR) : RelStepRoot tH t σR_sp e rL rR := by
  rcases h with h1 | h2 | ⟨h3, ⟨σ, hL, hEq | hNo⟩, hR⟩ | h4
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · cases hEq; exact Or.inr (Or.inr (Or.inl ⟨h3, hL, hR⟩))
  · cases hNo
  · exact Or.inr (Or.inr (Or.inr h4))

theorem RelStepRoot.change_σ {tH t : ℕ} {σ₁ σ₂ : Sig} {e : ℕ} {rL rR : Option Sig}
    (hne : e ≠ t) (h : RelStepRoot tH t σ₁ e rL rR) : RelStepRoot tH t σ₂ e rL rR :=
  RelStepRoot.ofOpt (h.toOpt.change_σ (Or.inl hne))

theorem RelStepRoot.eq_of_ne_t {tH t : ℕ} {σR_sp : Sig} {e : ℕ} {rL rR : Option Sig}
    (hne : e ≠ t) (h : RelStepRoot tH t σR_sp e rL rR) : rL = rR := by
  rcases h with ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ | ⟨heq, _⟩ | ⟨_, _, rfl, rfl⟩
  all_goals first | rfl | exact (hne heq).elim

theorem RelStepRoot.some_of_lt_tH {tH t : ℕ} {σR_sp : Sig} {e : ℕ} {rL rR : Option Sig}
    (htLo : tH ≤ t) (hlt : e < tH) (h : RelStepRoot tH t σR_sp e rL rR) :
    ∃ σ, rL = some σ ∧ rR = some σ :=
  h.toOpt.some_of_lt_tH htLo hlt

theorem RelStepRoot.resolve_after_set_corrRoot
    {tH t e : ℕ} {σR σC : Sig} {rL rR : Option Sig}
    {hL hR : PRNGBucketAuthState T Sig K I}
    (hr : RelStepRoot tH t σR e rL rR) (hge : tH ≤ e) (hσC : e ≤ t → σC = σR) :
    ∃ σOut,
      resolveCorrRoot { hL with corrRoot := some (e, σC) } e rL = some σOut ∧
      resolveCorrRoot { hR with corrRoot := some (e, σC) } e rR = some σOut := by
  rcases hr with ⟨hlt, _⟩ | ⟨_, _, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨_, σ, rfl, rfl⟩
  · bound_solve
  · exact ⟨σC, by simp [resolveCorrRoot], by simp [resolveCorrRoot]⟩
  · rw [hσC le_rfl]; exact ⟨σR, by simp [resolveCorrRoot], by simp [resolveCorrRoot]⟩
  · exact ⟨σ, by simp [resolveCorrRoot], by simp [resolveCorrRoot]⟩

@[expose] def RelCacheStep (tH t : ℕ) (σR_sp : Sig) (e : ℕ)
    (cL cR : Option (T × Option Sig × K)) : Prop :=
  (cL = none ∧ cR = none) ∨
  ∃ Tc rL rR k, cL = some (Tc, rL, k) ∧ cR = some (Tc, rR, k) ∧ RelStepRoot tH t σR_sp e rL rR

theorem RelCacheStep.change_σ {tH t : ℕ} {σ₁ σ₂ : Sig} {e : ℕ}
    {cL cR : Option (T × Option Sig × K)}
    (hcond : e ≠ t ∨ (cL = none ∧ cR = none))
    (h : RelCacheStep tH t σ₁ e cL cR) : RelCacheStep tH t σ₂ e cL cR := by
  rcases hcond with hne | hnone
  · rcases h with h0 | ⟨Tc, rL, rR, k, hcL, hcR, hr⟩
    · exact Or.inl h0
    · exact Or.inr ⟨Tc, rL, rR, k, hcL, hcR, hr.change_σ hne⟩
  · exact Or.inl hnone

structure VPBaseRel (e : ℕ) (P : Party) (vpL vpR : VP Γ T (Option Sig) SS RS) : Prop where
  id_L : vpL.id = P
  tcur_L : vpL.tcur = e
  id_R : vpR.id = P
  tcur_R : vpR.tcur = e
  γ_eq : vpL.γ = vpR.γ
  Tcur_eq : vpL.curCkaMsg = vpR.curCkaMsg
  vS_eq : vpL.vS = vpR.vS
  vR_eq : ∀ t', vpL.vR t' = vpR.vR t'

theorem leComp_rootSend_step
    [DecidableEq I] [SampleableType KR] [SampleableType I] [SampleableType K]
    (prng : PRFPRNG KR Sig I K) (tL : Option ℕ) (t eMax : ℕ) (ik0 : I)
    (rL0 rR0 : Option Sig) (hL hR : PRNGBucketAuthState T Sig K I) (spL spR : PRNGGs)
    (htH : healEpoch tL ≤ t) (hcrL : hL.corrRoot = none) (hcrR : hR.corrRoot = none)
    (hr0 : RelStepRoot (healEpoch tL) t spR.σ eMax rL0 rR0)
    (hft : ∀ t0, t0 ≠ t → hL.fTable t0 = hR.fTable t0) (htab : spL.table = hR.fTable t)
    (hbL : spL.b = true) (hbR : spR.b = false)
    (hσ_lt : eMax < t → spL.σ = spR.σ) (hprfR_lt : eMax < t → spR.prf = false)
    (hprngR : spR.prng = false) (hcorrR : healEpoch tL ≤ eMax → spR.corr = false) :
    LeComp
      (fun (r1 r2 : (Option (Option Sig × K) × PRNGBucketAuthState T Sig K I) × PRNGGs) =>
        r1.1.1 = none ∨
        ∃ rL' rR' kVal,
          r1.1.1 = some (rL', kVal) ∧ r2.1.1 = some (rR', kVal) ∧
          RelStepRoot (healEpoch tL) t r2.2.σ (eMax + 1) rL' rR' ∧
          (t ≤ eMax → r2.2.σ = spR.σ) ∧
          r1.1.2.cache = hL.cache ∧ r2.1.2.cache = hR.cache ∧
          r1.1.2.corrRoot = none ∧ r2.1.2.corrRoot = none ∧
          (∀ t0, t0 ≠ t → r1.1.2.fTable t0 = r2.1.2.fTable t0) ∧
          r1.2.table = r2.1.2.fTable t ∧ r1.2.b = true ∧ r2.2.b = false ∧
          (eMax + 1 < t → r1.2.σ = r2.2.σ) ∧ (eMax + 1 < t → r1.2.prf = false) ∧
          (eMax + 1 ≤ t → r2.2.prf = false) ∧ r2.2.prng = false ∧
          (healEpoch tL ≤ eMax + 1 → r2.2.corr = false))
      ((simulateQ (pImpl prng) ((rootPRNGBucketAuthHybrid (T := T) prng tL t (eMax + 1) false ik0 rL0).run hL)).run spL)
      ((simulateQ (pImpl prng) ((rootPRNGBucketAuthHybrid (T := T) prng tL (t + 1) (eMax + 1) false ik0 rR0).run hR)).run spR) := by
  rw [← rootHybridGen_auth, ← rootHybridGen_auth]
  intro F₁ F₂ hF
  refine leComp_rootSendGen_step (authStOps (T := T)) (fun _ => true) prng tL t eMax ik0 rL0 rR0
    hL hR spL spR htH (by simpa [spPinStepGen] using hr0.toOpt) hcrL hcrR hft htab hbL hbR hσ_lt
    (fun h => hprfR_lt (h.elim id fun ⟨_, hf⟩ => by cases hf)) hprngR
    (fun h _ => hcorrR h) F₁ F₂ fun a b h => hF a b ?_
  rcases h with h | ⟨rL', rR', kVal, h1, h2, hr', _, hσR, hcL, hcR, hcrL', hcrR', _, _,
    hft', htab', hbL', hbR', hσ', hprfL', hprfR', hprng', hcorr'⟩
  · exact Or.inl h
  · exact Or.inr ⟨rL', rR', kVal, h1, h2, RelStepRoot.ofOpt (by simpa [spPinStepGen] using hr'),
      fun hle => hσR hle rfl, hcL, hcR, hcrL', hcrR', hft', htab', hbL', hbR',
      hσ', hprfL', hprfR', hprng', fun hle => hcorr' hle (Or.inr rfl)⟩

theorem eraseSt_postLeak {St₁ St₂ Msg C : Type}
    {g₁ : GameState St₁ Msg C} {g₂ : GameState St₂ Msg C}
    (he : eraseSt g₁ = eraseSt g₂) (tL : Option ℕ) : postLeak tL g₁ = postLeak tL g₂ :=
  BucketPRNGCommon.postLeak_eraseSt he tL

theorem tL_mem_epMgmt {St Msg C : Type} {g s₁ : GameState St Msg C}
    {Δ qep : ℕ} {P : Party} {bad : Bool}
    (hmem : ∀ cur, g.tL = some cur → cur ∈ g.leaks) (hep : g.epMgmt Δ qep P bad = some s₁) :
    ∀ cur, s₁.tL = some cur → cur ∈ s₁.leaks := by
  rcases epMgmt_some_cases hep with ⟨_, _, rfl | rfl⟩ | ⟨_, rfl⟩
  · exact hmem
  · intro cur hcur; simp only [GameState.leak, Option.some.injEq] at hcur ⊢
    subst hcur; exact List.mem_cons_self
  · exact hmem

theorem safeCh_true_of_postLeak_false_admissible {St Msg C : Type} {tL : Option ℕ} {Δcka : ℕ}
    {g : GameState St Msg C} {P : Party}
    (hpl : postLeak tL g = false) (hadm : lastLeakGuessAdmissible (2 + Δcka) tL (g.epoch P) = true) :
    g.safeCh (2 + Δcka) P = true := by
  unfold GameState.safeCh; cases hgtL : g.tL with
  | none => simp [healedBy]
  | some cur =>
    simp only [postLeak, hgtL] at hpl; cases tL with
    | none => simp [ltOpt] at hpl
    | some l =>
      simp only [ltOpt, decide_eq_false_iff_not] at hpl
      simp only [lastLeakGuessAdmissible, healedBy, decide_eq_true_eq] at hadm ⊢; bound_solve

@[expose] def authOutBucket [DecidableEq T] [DecidableEq M] [DecidableEq E]
    (Δcka : ℕ) (tL : Option ℕ) (st : EsPw) : Bool :=
  match st.2 with
  | none => false
  | some tWin => !st.1.abort && st.1.g.win && authLosingConditionsAvoided (2 + Δcka) tL tWin st.1.g

theorem authOut_eq_false_of_doomedGen {HSt : Type} [DecidableEq T] [DecidableEq M] [DecidableEq E]
    {Δ : ℕ} {tL : Option ℕ} {st : EState (VP Γ T (Option Sig) SS RS) M (Header T × E) HSt × Option ℕ}
    (hd : DoomedForgedGen tL st) :
    (match st.2 with
      | none => false
      | some tWin => !st.1.abort && st.1.g.win && authLosingConditionsAvoided Δ tL tWin st.1.g) = false := by
  rcases st with ⟨es, winEp⟩
  rcases hd with hab | ⟨_, hnone⟩ | ⟨_, tWin, cur, hsome, hmem, hlt, hcur_lt⟩ | ⟨_, hnone, _⟩
  · dsimp only at hab; cases winEp <;> simp [hab]
  · dsimp only at hnone; subst hnone; rfl
  · dsimp only at hsome hmem; subst hsome
    have hall : es.g.leaks.all (fun l => !(ltOpt tL l && decide (l < tWin))) = false :=
      List.all_eq_false.mpr ⟨cur, hmem, by simp [hlt, hcur_lt]⟩
    dsimp only [authLosingConditionsAvoided]; rw [hall]; simp
  · dsimp only at hnone; subst hnone; rfl

theorem authOutBucket_eq_false_of_doomedGen [DecidableEq T] [DecidableEq M] [DecidableEq E]
    {Δcka : ℕ} {tL : Option ℕ} {st : EsPw} (hd : DoomedForgedGen tL st) :
    authOutBucket Δcka tL st = false :=
  authOut_eq_false_of_doomedGen hd

@[expose] def stepPBucketGen [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType I] [SampleableType K]
    (prng : PRFPRNG KR Sig I K) (hk : PBAHk) (Δcka qep maxSkip : ℕ) (tL : Option ℕ) (onf : Bool)
    (q : (unifSpec + SMQ).Domain) (st : EsPw) (sp : PRNGGs) :
    ProbComp (((unifSpec + SMQ).Range q × EsPw) × PRNGGs) :=
  (simulateQ (pImpl prng) ((implPRNGBucketAuthGen hk Δcka qep maxSkip tL onf q).run st)).run sp

@[expose] def runPBucketGen [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType I] [SampleableType K]
    (prng : PRFPRNG KR Sig I K) (hk : PBAHk) (Δcka qep maxSkip : ℕ) (tL : Option ℕ) (onf : Bool)
    (oa : OracleComp (unifSpec + SMQ) Bool) (st : EsPw) (sp : PRNGGs) : ProbComp Bool := do
  let r ← (simulateQ (pImpl prng)
    ((simulateQ (implPRNGBucketAuthGen hk Δcka qep maxSkip tL onf) oa).run st)).run sp
  pure (authOutBucket Δcka tL r.1.2)

theorem stepPBucketGen_state_eq_of_abort_or_win
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType I] [SampleableType K]
    (prng : PRFPRNG KR Sig I K) (hk : PBAHk) (Δcka qep maxSkip : ℕ) (tL : Option ℕ) (onf : Bool)
    (q : (unifSpec + SMQ).Domain) (es : EsP) (winEp : Option ℕ) (sp : PRNGGs)
    (haw : es.abort = true ∨ es.g.win = true) :
    ∀ r ∈ support (stepPBucketGen prng hk Δcka qep maxSkip tL onf q (es, winEp) sp),
      r.1.2 = (es, winEp) := by
  intro r hr
  have hor : (es.abort || es.g.win) = true := by rcases haw with h | h <;> simp [h]
  rcases q with n | ((((⟨P, m, r_coins⟩ | arg) | ⟨P, c⟩) | ⟨P, c⟩) | P)
  · simp [stepPBucketGen, implPRNGBucketAuthGen, pImpl, StateT.run_lift, simulateQ_bind,
      simulateQ_query, map_eq_bind_pure_comp, bind_assoc] at hr
    rcases hr with ⟨_, _, rfl⟩; rfl
  · supp_simp [stepPBucketGen, implPRNGBucketAuthGen, QueryImpl.add_apply, hor] at hr; subst hr; rfl
  · simp [stepPBucketGen, implPRNGBucketAuthGen] at hr; subst hr; rfl
  · supp_simp [stepPBucketGen, implPRNGBucketAuthGen, deliverE, QueryImpl.add_apply,
      StateT.run_lift, hor] at hr
    subst hr; rfl
  · have hguard : (es.abort || es.g.win || (es.g.inTransit P.other c).isSome ||
        !es.g.safeInj (2 + Δcka)) = true := by simp [hor]
    have hno_flip : (!es.g.win && es.g.win && (!onf ||
        (decide (c.1.1 = (es.g.st P).tcur + 1) && !isHonestHdrPRNGBucket es.h c.1))) = false := by
      cases es.g.win <;> simp
    supp_simp [stepPBucketGen, implPRNGBucketAuthGen, injectE, QueryImpl.add_apply,
      StateT.run_lift, hguard, hno_flip] at hr
    subst hr; rfl
  · have hguard : (es.abort || es.g.win || !es.g.corrAllowed P) = true := by simp [hor]
    supp_simp [stepPBucketGen, implPRNGBucketAuthGen, QueryImpl.add_apply, hguard] at hr
    subst hr; rfl

theorem runPBucketGen_doomed
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType I] [SampleableType K]
    (prng : PRFPRNG KR Sig I K) (hk : PBAHk) (Δcka qep maxSkip : ℕ) (tL : Option ℕ) (onf : Bool)
    (Doomed : EsPw → Prop)
    (hOut : ∀ st, Doomed st → authOutBucket Δcka tL st = false)
    (hStep : ∀ q st sp, Doomed st →
      ∀ r ∈ support (stepPBucketGen prng hk Δcka qep maxSkip tL onf q st sp), Doomed r.1.2)
    (oa : OracleComp (unifSpec + SMQ) Bool) {st : EsPw} {sp : PRNGGs} (hd : Doomed st) :
    𝒟[runPBucketGen prng hk Δcka qep maxSkip tL onf oa st sp] {true} = 0 := by
  have h := BucketPRNGCommon.twoLayer_dead_eq_false (pImpl prng)
    (implPRNGBucketAuthGen hk Δcka qep maxSkip tL onf) (fun st _ => Doomed st)
    (fun q st sp h r hr => hStep q st sp h r hr) oa (fun _ st _ => pure (authOutBucket Δcka tL st))
    (fun _ st _ h => by simp [hOut st h]) (gsL := sp) hd
  rw [runPBucketGen, h]; simp

theorem runPBucketGen_le
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType I] [SampleableType K]
    (prng : PRFPRNG KR Sig I K) (hkL hkR : PBAHk) (Δcka qep maxSkip : ℕ) (tL : Option ℕ) (onf : Bool)
    (Doomed : EsPw → Prop) (Sync : EsPw → PRNGGs → EsPw → PRNGGs → Prop)
    (hOutDoom : ∀ st, Doomed st → authOutBucket Δcka tL st = false)
    (hStepDoom : ∀ q st sp, Doomed st →
      ∀ r ∈ support (stepPBucketGen prng hkL Δcka qep maxSkip tL onf q st sp), Doomed r.1.2)
    (hOutSync : ∀ stL spL stR spR, Sync stL spL stR spR →
      authOutBucket Δcka tL stL = authOutBucket Δcka tL stR)
    (hStepSync : ∀ q stL spL stR spR, Sync stL spL stR spR →
      LeComp (fun r1 r2 => Doomed r1.1.2 ∨ (r1.1.1 = r2.1.1 ∧ Sync r1.1.2 r1.2 r2.1.2 r2.2))
        (stepPBucketGen prng hkL Δcka qep maxSkip tL onf q stL spL)
        (stepPBucketGen prng hkR Δcka qep maxSkip tL onf q stR spR))
    (oa : OracleComp (unifSpec + SMQ) Bool) {stL stR : EsPw} {spL spR : PRNGGs}
    (hs : Sync stL spL stR spR) :
    𝒟[runPBucketGen prng hkL Δcka qep maxSkip tL onf oa stL spL] {true} ≤
      𝒟[runPBucketGen prng hkR Δcka qep maxSkip tL onf oa stR spR] {true} :=
  BucketPRNGCommon.twoLayer_sync_le (pImpl prng) (implPRNGBucketAuthGen hkL Δcka qep maxSkip tL onf)
    (pImpl prng) (implPRNGBucketAuthGen hkR Δcka qep maxSkip tL onf) (fun st _ => Doomed st) Sync
    (fun q st sp h r hr => hStepDoom q st sp h r hr)
    (fun q stL spL stR spR contL contR hS hDead hSync =>
      (hStepSync q stL spL stR spR hS) _ _ fun r1 r2 h => by
        rcases h with hd | ⟨hu, hs'⟩
        · rw [hDead r1.1.1 r1.1.2 r1.2 hd]; simp
        · rw [← hu]; exact hSync r1.1.1 r1.1.2 r1.2 r2.1.2 r2.2 hs')
    oa (fun _ st _ => pure (authOutBucket Δcka tL st))
    (fun _ st _ => pure (authOutBucket Δcka tL st))
    (fun _ st _ h => by simp [hOutDoom st h])
    (fun _ stL spL stR spR h => by simp [hOutSync stL spL stR spR h]) hs

theorem prng_branch_true_redGen_le_succ_false
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep : ℕ)
    (tL : Option ℕ) (t : ℕ) (onf : Bool) (hkL hkR : PBAHk)
    (htLo : healEpoch tL ≤ t) (A : SchemeAdversary Γ T Sig SS RS M CCoins E)
    (hRun : ∀ (kc : KC) (rL0 rR0 : Option Sig) (kVal : K)
        (hL0 hR0 : PRNGBucketAuthState T Sig K I) (spL0 spR0 : PRNGGs),
        RelStepRoot (healEpoch tL) t spR0.σ 0 rL0 rR0 →
        hL0.cache = (fun _ => none) → hR0.cache = (fun _ => none) →
        hL0.corrRoot = none → hR0.corrRoot = none →
        (∀ t0, t0 ≠ t → hL0.fTable t0 = hR0.fTable t0) →
        spL0.table = hR0.fTable t → spL0.b = true → spR0.b = false →
        (0 < t → spL0.σ = spR0.σ) → (0 < t → spL0.prf = false) →
        spR0.prf = false → spR0.prng = false → (healEpoch tL ≤ 0 → spR0.corr = false) →
        let pL := mkParties (T := T) (cka.initA kc) (cka.initB kc) rL0 (fs.initSender kVal) (fs.initReceiver kVal)
        let pR := mkParties (T := T) (cka.initA kc) (cka.initB kc) rR0 (fs.initSender kVal) (fs.initReceiver kVal)
        let esL0 : EsP := { g := { st := fun P => match P with | .A => pL.1 | .B => pL.2, b := false }, h := hL0 }
        let esR0 : EsP := { g := { st := fun P => match P with | .A => pR.1 | .B => pR.2, b := false }, h := hR0 }
        𝒟[runPBucketGen prng hkL Δcka qep fs.maxSkip tL onf A (esL0, none) spL0] {true} ≤
          𝒟[runPBucketGen prng hkR Δcka qep fs.maxSkip tL onf A (esR0, none) spR0] {true}) :
    let out (m : ℕ) (hk : PBAHk) : OracleComp (unifSpec + PRFPRNG.spec Sig I K) Bool := do
      match ← runPRNGAuthBucketHybridGen cka prng fs hk lam Δcka qep tL m onf A with
      | none => return false
      | some (_, es, winEp) =>
        match winEp with
        | none => return false
        | some tWin => return (!es.abort && es.g.win && authLosingConditionsAvoided (2 + Δcka) tL tWin es.g)
    𝒟[PRFPRNG.branch prng true (out t hkL)] {true} ≤
      𝒟[PRFPRNG.branch prng false (out (t + 1) hkR)] {true} := by
  have hpImpl : (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT PRNGGs ProbComp) +
      prng.oracleImpl = pImpl prng := rfl
  unfold PRFPRNG.branch runPRNGAuthBucketHybridGen initPRNGBucketAuthHybrid
  run_simp [hpImpl, StateT.run'_eq, map_eq_bind_pure_comp, simulateQ_pImpl_run_lift_sampleT]
  refine evalDist_bind_mono ($ᵗ KR) _ _ fun kr _ => evalDist_bind_mono ($ᵗ KC) _ _ fun kc _ => ?_
  rw [← rootHybridGen_auth, ← rootHybridGen_auth]
  refine (leComp_rootInitGen_step (authStOps (T := T)) (fun _ => true) prng tL t lam (prng.init kr)
    {} rfl rfl rfl htLo) _ _ ?_
  rintro ⟨⟨resL, hL0⟩, spL0⟩ ⟨⟨resR, hR0⟩, spR0⟩
    (hnone | ⟨rL0, rR0, kVal, hresL, hresR, hr0, hcL0, hcR0, hcrL0, hcrR0, hft0, htab0,
      hbL0, hbR0, hσ0, hprfL0, hprf0, hprng0, hcorr0⟩)
  · dsimp only at hnone; subst hnone; simp
  · dsimp only at hresL hresR; subst hresL hresR; run_simp
    have hr0' : RelStepRoot (healEpoch tL) t spR0.σ 0 rL0 rR0 :=
      RelStepRoot.ofOpt (by simpa [spPinStepGen] using hr0)
    refine le_of_eq_of_le ?_ (le_of_le_of_eq
      (hRun kc rL0 rR0 kVal hL0 hR0 spL0 spR0 hr0' hcL0 hcR0 hcrL0 hcrR0 hft0 htab0 hbL0 hbR0
        hσ0 hprfL0 hprf0 hprng0 hcorr0) ?_)
    · exact congrArg (fun c => 𝒟[c] {true}) (congrArg (_ >>= ·) (funext fun ⟨⟨_, _, w⟩, _⟩ => by
        cases w <;> simp [authOutBucket, Function.comp_def]))
    · exact (congrArg (fun c => 𝒟[c] {true}) (congrArg (_ >>= ·) (funext fun ⟨⟨_, _, w⟩, _⟩ => by
        cases w <;> simp [authOutBucket, Function.comp_def]))).symm

end Common

end

end Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthHop2bCommon
