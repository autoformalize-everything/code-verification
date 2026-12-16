/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.SM.Reductions -- proof-setup: allow-public-import
import VCVio.OracleComp.EvalDist.Measure

/-!
# Step lemmas for Lemma 10

**Checked by Lean.**

Defines the synchronization invariant `Sync` between `redCKAAuth` (uniform CKA key in epoch
`t_heal`) and `redPRNGAuth` (real root RNG) for ACD19 §5.3.2 Lemma 10, and proves `Sync`
preservation for each engine oracle.
-/

public section

open OracleComp OracleSpec ENNReal MeasureTheory Function

namespace CryptoGames.SM.Construction.AuthL10

open Engine SM GameState

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {KC Γ CCoins T I : Type} {KR Sig K : Type} {SS RS M E : Type}
  [DecidableEq T] [DecidableEq M] [DecidableEq E] [DecidableEq I] [Inhabited E]
  [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I]
  [SampleableType K]

variable (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
  (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep : ℕ)

@[expose] def eraseSt {St Msg C : Type} (g : GameState St Msg C) : GameState Unit Msg C :=
  { st := fun _ => (), epoch := g.epoch, idx := g.idx, tL := g.tL, trans := g.trans,
    chall := g.chall, comp := g.comp, maxAcc := g.maxAcc, b := g.b, win := g.win,
    leaks := g.leaks, corrs := g.corrs }

@[expose] def localCKA (mo : Mode) (Δcka t : ℕ) : Bool :=
  mo.tL.isNone || decide (mo.tH + Δcka ≤ t)

@[expose] def knownRoot (mo : Mode) (t : ℕ) : Bool :=
  decide (mo.tStar ≤ t) || (mo.tL.isSome && decide (t < mo.tH))

@[expose] def cImpl (tH : ℕ) :
    QueryImpl (unifSpec + CKA.spec Γ CCoins T I) (StateT (CKA.GameState Γ T) ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (CKA.GameState Γ T) ProbComp)
    + CKA.oracleImpl cka Δcka tH

@[expose] def pImpl :
    QueryImpl (unifSpec + PRFPRNG.spec Sig I K) (StateT (PRFPRNG.GameState Sig I K) ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (PRFPRNG.GameState Sig I K) ProbComp)
    + PRFPRNG.oracleImpl prng

abbrev EStateC (Γ T Sig SS RS M E I : Type) :=
  EState (PartyState (Option Γ) T Sig SS RS) M (Header T × E) (CKAState T I)

abbrev EStateP (Γ T Sig SS RS M E K : Type) :=
  EState (PartyState Γ T (Option Sig) SS RS) M (Header T × E) (PRNGState T Sig K)

abbrev SMSpec (Γ T Sig SS RS M CCoins E : Type) :=
  unifSpec + SM.spec (PartyState Γ T Sig SS RS) M CCoins (Header T × E)

abbrev SMComp (Γ T Sig SS RS M CCoins E : Type) :=
  OracleComp (SMSpec Γ T Sig SS RS M CCoins E)

local notation "ESC" => EStateC Γ T Sig SS RS M E I
local notation "ESP" => EStateP Γ T Sig SS RS M E K
local notation "SC" => CKA.GameState Γ T
local notation "SP" => PRFPRNG.GameState Sig I K
local notation "SSpec" => SMSpec Γ T Sig SS RS M CCoins E
local notation "SComp" => SMComp Γ T Sig SS RS M CCoins E
local notation "CtxC" => Ctx (Option Γ) T Sig SS RS M E
local notation "CtxP" => Ctx Γ T (Option Sig) SS RS M E
local notation "VPc" => VP (Option Γ) T Sig SS RS
local notation "VPp" => VP Γ T (Option Sig) SS RS
local notation "Rec" => Record M (Header T × E)
local notation "HkC" => hooksCKA cka prng fs Δcka
local notation "HkP" => hooksPRNG cka prng fs
local notation "cI" => cImpl cka Δcka
local notation "pI" => pImpl prng
local notation "maxEp" g:arg => max (GameState.epoch g Party.A) (GameState.epoch g Party.B)

local macro "qupd" P:ident "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (intro Q; by_cases h : Q = $P <;> simp [h, $ts,*]))

@[expose] def stepC (mo : Mode) (q : (SSpec).Domain) (esC : ESC) (sc : SC) :
    ProbComp (((SSpec).Range q × ESC) × SC) :=
  (simulateQ (cI mo.tH) ((implE (HkC mo) (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy q).run esC)).run sc

@[expose] def stepP (mo : Mode) (q : (SSpec).Domain) (esP : ESP) (sp : SP) :
    ProbComp (((SSpec).Range q × ESP) × SP) :=
  (simulateQ pI ((implE (HkP mo) (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy q).run esP)).run sp

local notation "stepC'" => stepC cka prng fs Δcka qep
local notation "stepP'" => stepP cka prng fs Δcka qep

local macro "srun" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [StateT.run_bind, StateT.run_pure, StateT.run_modify,
    simulateQ_bind, simulateQ_pure, pure_bind, bind_assoc, $ts,*])

local macro "sim_run" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp [StateT.lift, simulateQ_bind, simulateQ_query, simulateQ_pure,
    map_eq_bind_pure_comp, StateT.run_bind, StateT.run_pure, StateT.run_modify, bind_assoc, $ts,*])

local macro "cka_run" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| sim_run [hooksCKA, cacheC, liftC, cImpl, CKA.oracleImpl, CKA.sendQuery, CKA.sendImpl,
    CKA.sendWithAdversaryCoinsQuery, CKA.sendWithAdversaryCoinsImpl, CKA.challQuery, CKA.challImpl,
    CKA.receiveQuery, CKA.receiveImpl, CKA.corrQuery, CKA.corrImpl, CKA.GameState.afterSend,
    CKA.GameState.afterReceive, CKA.GameState.finished, StateT.run_get, StateT.run_set, $ts,*])

local macro "prng_run" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| sim_run [rootPRNG, processCorr, liftP, pImpl, PRFPRNG.oracleImpl,
    PRFPRNG.processQuery, PRFPRNG.processImpl, PRFPRNG.corrQuery, PRFPRNG.corrImpl,
    PRFPRNG.challPrfQuery, PRFPRNG.challPrfImpl, PRFPRNG.challPrngQuery, PRFPRNG.challPrngImpl,
    PRFPRNG.samIfNec, StateT.run_get, StateT.run_set, $ts,*])

@[expose] def runL (mo : Mode) (oa : SComp Bool) (esC : ESC) (sc : SC) : ProbComp Bool := do
  let r ← (simulateQ (cI mo.tH)
    ((simulateQ (implE (HkC mo) (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy) oa).run esC)).run sc
  pure (authOut (2 + Δcka) mo.policy r.1.2)

@[expose] def runR (mo : Mode) (oa : SComp Bool) (esP : ESP) (sp : SP) : ProbComp Bool := do
  let r ← (simulateQ pI
    ((simulateQ (implE (HkP mo) (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy) oa).run esP)).run sp
  pure (authOut (2 + Δcka) mo.policy r.1.2)

local notation "runL'" => runL cka prng fs Δcka qep
local notation "runR'" => runR cka prng fs Δcka qep

theorem runL_pure (mo : Mode) (b' : Bool) (esC : ESC) (sc : SC) :
    runL' mo (pure b') esC sc = pure (authOut (2 + Δcka) mo.policy esC) := by
  simp [runL, map_eq_bind_pure_comp]

theorem runR_pure (mo : Mode) (b' : Bool) (esP : ESP) (sp : SP) :
    runR' mo (pure b') esP sp = pure (authOut (2 + Δcka) mo.policy esP) := by
  simp [runR, map_eq_bind_pure_comp]

theorem runL_query_bind (mo : Mode) (q : (SSpec).Domain) (k : (SSpec).Range q → SComp Bool)
    (esC : ESC) (sc : SC) :
    runL' mo (liftM (OracleSpec.query q) >>= k) esC sc =
      stepC' mo q esC sc >>= fun r => runL' mo (k r.1.1) r.1.2 r.2 := by
  simp [runL, stepC, simulateQ_bind, StateT.run_bind, map_eq_bind_pure_comp, bind_assoc]

theorem runR_query_bind (mo : Mode) (q : (SSpec).Domain) (k : (SSpec).Range q → SComp Bool)
    (esP : ESP) (sp : SP) :
    runR' mo (liftM (OracleSpec.query q) >>= k) esP sp =
      stepP' mo q esP sp >>= fun r => runR' mo (k r.1.1) r.1.2 r.2 := by
  simp [runR, stepP, simulateQ_bind, StateT.run_bind, map_eq_bind_pure_comp, bind_assoc]

theorem evalDist_bind_false_of_support {α : Type} (mx : ProbComp α) (f : α → ProbComp Bool)
    (h : ∀ a ∈ support mx, 𝒟[f a] = 𝒟[(pure false : ProbComp Bool)]) :
    𝒟[mx >>= f] = 𝒟[(pure false : ProbComp Bool)] := by
  rw [evalDist_bind_congr_of_support mx f (fun _ => pure false) h, OracleComp.evalDist_bind_const]

theorem stepP_coinsE (mo : Mode) (n : unifSpec.Domain) (esP : ESP) (sp : SP) :
    stepP' mo (.inl n) esP sp =
      (fun u => ((u, esP), sp)) <$> (query (spec := unifSpec) n : ProbComp (Fin (n + 1))) := by
  sim_run [stepP, implE, coinsE, pImpl]

theorem stepC_abort (mo : Mode) (q : (SSpec).Domain) (esC : ESC) (sc : SC) (hab : esC.abort = true) :
    ∀ r ∈ support (stepC' mo q esC sc), r.1.2.abort = true := by
  intro r hr
  rcases q with n | ((((q | q) | q) | q) | P)
  · have hC : stepC' mo (.inl n) esC sc =
        (fun u => ((u, esC), sc)) <$> (query (spec := unifSpec) n : ProbComp (Fin (n + 1))) := by
      sim_run [stepC, implE, coinsE, cImpl]
    rw [hC, support_map] at hr; rcases hr with ⟨_, _, rfl⟩; exact hab
  all_goals
    simp only [stepC, implE, QueryImpl.add_apply, transmitE, challE, deliverE, injectE, corrE,
      StateT.run_bind, StateT.run_get, pure_bind, hab, Bool.true_or, ↓reduceIte,
      StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hr
    subst hr; exact hab

theorem runL_abort_apply_true_le (mo : Mode) (oa : SComp Bool) {esC : ESC} {sc : SC}
    (hab : esC.abort = true) (rhs : ℝ≥0∞) :
    𝒟[runL' mo oa esC sc] {true} ≤ rhs := by
  have h : 𝒟[runL' mo oa esC sc] = 𝒟[(pure false : ProbComp Bool)] := by
    induction oa using OracleComp.inductionOn generalizing esC sc with
    | pure _ => rw [runL_pure]; simp [authOut, hab]
    | query_bind q k ih =>
      rw [runL_query_bind]
      exact evalDist_bind_false_of_support _ _ fun r hr => ih r.1.1 (stepC_abort cka prng fs Δcka qep mo q esC sc hab r hr)
  rw [h]; simp

section EraseSt

variable {St₁ St₂ Msg C : Type} [DecidableEq Msg] [DecidableEq C]
  {g₁ g₁' : GameState St₁ Msg C} {g₂ g₂' : GameState St₂ Msg C}

theorem eraseSt_epoch (h : eraseSt g₁ = eraseSt g₂) : g₁.epoch = g₂.epoch := congrArg GameState.epoch h
theorem eraseSt_idx (h : eraseSt g₁ = eraseSt g₂) : g₁.idx = g₂.idx := congrArg GameState.idx h
theorem eraseSt_tL (h : eraseSt g₁ = eraseSt g₂) : g₁.tL = g₂.tL := congrArg GameState.tL h
theorem eraseSt_trans (h : eraseSt g₁ = eraseSt g₂) : g₁.trans = g₂.trans := congrArg GameState.trans h
theorem eraseSt_chall (h : eraseSt g₁ = eraseSt g₂) : g₁.chall = g₂.chall := congrArg GameState.chall h
theorem eraseSt_comp (h : eraseSt g₁ = eraseSt g₂) : g₁.comp = g₂.comp := congrArg GameState.comp h
theorem eraseSt_maxAcc (h : eraseSt g₁ = eraseSt g₂) : g₁.maxAcc = g₂.maxAcc := congrArg GameState.maxAcc h
theorem eraseSt_b (h : eraseSt g₁ = eraseSt g₂) : g₁.b = g₂.b := congrArg GameState.b h
theorem eraseSt_win (h : eraseSt g₁ = eraseSt g₂) : g₁.win = g₂.win := congrArg GameState.win h
theorem eraseSt_leaks (h : eraseSt g₁ = eraseSt g₂) : g₁.leaks = g₂.leaks := congrArg GameState.leaks h
theorem eraseSt_corrs (h : eraseSt g₁ = eraseSt g₂) : g₁.corrs = g₂.corrs := congrArg GameState.corrs h

@[simp] theorem eraseSt_update_st (g : GameState St₁ Msg C) (st' : Party → St₁) :
    eraseSt { g with st := st' } = eraseSt g := rfl

end EraseSt

local macro "erase_eq" h:ident "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp [eraseSt, eraseSt_epoch $h, eraseSt_idx $h, eraseSt_tL $h, eraseSt_trans $h,
    eraseSt_chall $h, eraseSt_comp $h, eraseSt_maxAcc $h, eraseSt_b $h, eraseSt_win $h,
    eraseSt_leaks $h, eraseSt_corrs $h, $ts,*])

section EraseSt2

variable {St₁ St₂ Msg C : Type} [DecidableEq Msg] [DecidableEq C]
  {g₁ g₁' : GameState St₁ Msg C} {g₂ g₂' : GameState St₂ Msg C}

theorem eraseSt_safeCh (h : eraseSt g₁ = eraseSt g₂) (Δ : ℕ) (P : Party) :
    g₁.safeCh Δ P = g₂.safeCh Δ P := by simp [safeCh, eraseSt_tL h, eraseSt_epoch h]

theorem eraseSt_safeInj (h : eraseSt g₁ = eraseSt g₂) (Δ : ℕ) :
    g₁.safeInj Δ = g₂.safeInj Δ := by simp [safeInj, eraseSt_tL h, eraseSt_epoch h]

theorem eraseSt_inTransit (h : eraseSt g₁ = eraseSt g₂) (Q : Party) (c : C) :
    g₁.inTransit Q c = g₂.inTransit Q c := by simp [inTransit, eraseSt_trans h]

theorem eraseSt_trivial (h : eraseSt g₁ = eraseSt g₂) (Δ : ℕ) (pos : Pos) :
    g₁.trivial Δ pos = g₂.trivial Δ pos := by simp [GameState.trivial, eraseSt_comp h, eraseSt_trans h, eraseSt_tL h]

theorem eraseSt_corrAllowed (h : eraseSt g₁ = eraseSt g₂) (P : Party) :
    g₁.corrAllowed P = g₂.corrAllowed P := by simp [corrAllowed, eraseSt_chall h, eraseSt_trans h, eraseSt_comp h]

theorem eraseSt_afterCorr (h : eraseSt g₁ = eraseSt g₂) (P : Party) :
    eraseSt (g₁.afterCorr P) = eraseSt (g₂.afterCorr P) := by erase_eq h [afterCorr, leak]

theorem eraseSt_record (h : eraseSt g₁ = eraseSt g₂) (Δ : ℕ) (P : Party) (st₁ : St₁) (st₂ : St₂)
    (r : Record Msg C) (isCh : Bool) :
    eraseSt (g₁.record Δ P st₁ r isCh) = eraseSt (g₂.record Δ P st₂ r isCh) := by
  erase_eq h [record, eraseSt_safeCh h]

theorem eraseSt_accept (h : eraseSt g₁ = eraseSt g₂) (P : Party) (st₁ : St₁) (st₂ : St₂) (pos : Pos) :
    eraseSt (g₁.accept P st₁ pos) = eraseSt (g₂.accept P st₂ pos) := by erase_eq h [accept, delete]

theorem eraseSt_leakDoom (h : eraseSt g₁ = eraseSt g₂) (h' : eraseSt g₁' = eraseSt g₂') (π : Policy) :
    π.leakDoom g₁ g₁' = π.leakDoom g₂ g₂' := by simp [Policy.leakDoom, eraseSt_leaks h', eraseSt_epoch h]

theorem eraseSt_corrDoom (h : eraseSt g₁ = eraseSt g₂) (π : Policy) (P : Party) :
    π.corrDoom g₁ P = π.corrDoom g₂ P := by simp [Policy.corrDoom, eraseSt_epoch h]

theorem eraseSt_authOK (h : eraseSt g₁ = eraseSt g₂) (Δ : ℕ) (tL : Option ℕ) (tStar : ℕ) :
    authLosingConditionsAvoided Δ tL tStar g₁ = authLosingConditionsAvoided Δ tL tStar g₂ := by
  simp [authLosingConditionsAvoided, canon, eraseSt_leaks h, eraseSt_corrs h]

end EraseSt2

/-! ## Stateless game and policy lemmas -/

theorem knownRoot_of_not_doom {St Msg C : Type} (mo : Mode) (hauth : mo.auth = true)
    (g : GameState St Msg C) (P : Party)
    (hl : mo.policy.leakDoom g (g.afterCorr P) = false)
    (hc : mo.policy.corrDoom g P = false) :
    knownRoot mo (g.epoch P) = true := by
  by_contra hnk; simp only [Bool.not_eq_true] at hnk
  have hlt_star : g.epoch P < mo.tStar := Nat.lt_of_not_ge fun hle => by simp [knownRoot, hle] at hnk
  have hlt_tL : ltOpt mo.tL (g.epoch P) = true := by
    cases htL : mo.tL with
    | none => simp [ltOpt]
    | some l =>
      have h2 : ¬ g.epoch P < mo.tH := fun hlt => by simp [knownRoot, htL, hlt] at hnk
      simp only [Mode.tH, htL, healEpoch] at h2; simp only [ltOpt, decide_eq_true_eq]; omega
  let L := maxOpt g.tL (max (g.epoch .A) (g.epoch .B))
  have hP_le_max : g.epoch P ≤ max (g.epoch .A) (g.epoch .B) := by cases P <;> simp
  have hmax_le_L : max (g.epoch .A) (g.epoch .B) ≤ L := by dsimp [L, maxOpt]; cases g.tL <;> simp
  have hP_le_L := le_trans hP_le_max hmax_le_L
  have hL_ltOpt : ltOpt mo.tL L = true := by
    cases htL : mo.tL with
    | none => simp [ltOpt]
    | some l => simp only [htL, ltOpt, decide_eq_true_eq] at hlt_tL ⊢; omega
  simp only [Policy.leakDoom, Mode.policy, afterCorr, leak, List.any_cons, Bool.or_eq_false_iff,
    Bool.and_eq_false_iff] at hl
  by_cases hL_star : L < mo.tStar
  · have := hl.1.1; simp [L, hL_ltOpt, hL_star] at this
  · by_cases hS : g.epoch (Party.senderOf mo.tStar) < mo.tStar
    · rcases hl.2 with h2 | h2
      · simp [L, Nat.le_of_not_lt hL_star] at h2
      · simp [hS] at h2
    · have hP_eq_R : P = Party.receiverOf mo.tStar := by
        unfold Party.receiverOf; cases P <;> cases hS' : Party.senderOf mo.tStar <;> simp_all [Party.other]
      subst hP_eq_R; simp [Policy.corrDoom, Mode.policy, hauth, hlt_tL] at hc

theorem healedBy_leak_false (tL : Option ℕ) (l Δ e : ℕ) (h : healedBy tL Δ e = false) :
    healedBy (some (maxOpt tL l)) Δ e = false := by
  cases tL with
  | none => simp [healedBy] at h
  | some l₀ => dsimp only [healedBy, maxOpt] at h ⊢; rw [decide_eq_false_iff_not] at h ⊢; omega

theorem comp_inv_record {St Msg C : Type} (g : GameState St Msg C) (Δ : ℕ) (P : Party)
    (st' : St) (r : Record Msg C) (isCh : Bool) (hr : r.pos.epoch = g.epoch P)
    (hcomp : ∀ pos ∈ g.comp, healedBy g.tL Δ pos.epoch = false) :
    ∀ pos ∈ (g.record Δ P st' r isCh).comp, healedBy (g.record Δ P st' r isCh).tL Δ pos.epoch = false := by
  intro pos hpos; simp only [record] at hpos ⊢
  split at hpos
  · exact hcomp pos hpos
  · rename_i hns; simp only [Bool.not_eq_true, safeCh] at hns
    rcases List.mem_cons.mp hpos with rfl | hpos'
    · simpa [hr] using hns
    · exact hcomp pos hpos'

theorem comp_inv_accept {St Msg C : Type} (g : GameState St Msg C) (Δ : ℕ) (P : Party)
    (st' : St) (p : Pos) (hcomp : ∀ pos ∈ g.comp, healedBy g.tL Δ pos.epoch = false) :
    ∀ pos ∈ (g.accept P st' p).comp, healedBy (g.accept P st' p).tL Δ pos.epoch = false := by
  intro pos hpos; simp only [accept, delete, List.mem_filter] at hpos ⊢; exact hcomp pos hpos.1

theorem comp_inv_afterCorr {St Msg C : Type} (g : GameState St Msg C) (Δ : ℕ) (hΔ : 0 < Δ)
    (P : Party) (htrans : ∀ r ∈ g.trans, r.pos.epoch ≤ g.epoch r.pos.sender)
    (hcomp : ∀ pos ∈ g.comp, healedBy g.tL Δ pos.epoch = false) :
    ∀ pos ∈ (g.afterCorr P).comp, healedBy (g.afterCorr P).tL Δ pos.epoch = false := by
  intro pos hpos
  simp only [afterCorr, leak, List.mem_append, List.mem_map, List.mem_filter] at hpos ⊢
  rcases hpos with ⟨r, ⟨hr_mem, _⟩, rfl⟩ | hpos'
  · have hle := htrans r hr_mem
    have h_max : g.epoch r.pos.sender ≤ max (g.epoch .A) (g.epoch .B) := by cases r.pos.sender <;> simp
    have h_opt : max (g.epoch .A) (g.epoch .B) ≤ maxOpt g.tL (max (g.epoch .A) (g.epoch .B)) := by
      cases g.tL <;> simp [maxOpt]
    dsimp only [healedBy]; rw [decide_eq_false_iff_not]; omega
  · exact healedBy_leak_false g.tL _ Δ pos.epoch (hcomp pos hpos')

theorem trivial_false_of_safeInj {St Msg C : Type} (g : GameState St Msg C) (Δ : ℕ)
    (P : Party) (i : ℕ) (hsafe : g.safeInj Δ = true)
    (hcomp : ∀ pos ∈ g.comp, healedBy g.tL Δ pos.epoch = false) :
    g.trivial Δ ⟨P.other, g.epoch P + 1, i⟩ = false := by
  have hheal : healedBy g.tL Δ (g.epoch P + 1) = true := by
    simp only [safeInj] at hsafe
    have hmin : min (g.epoch .A) (g.epoch .B) ≤ g.epoch P := by cases P <;> simp
    cases htL : g.tL with
    | none => simp [healedBy]
    | some l => simp only [htL, healedBy, decide_eq_true_eq] at hsafe ⊢; omega
  simp only [GameState.trivial, hheal, Bool.not_true, Bool.and_false, Bool.or_false, Bool.eq_false_iff, ne_eq,
    List.contains_iff_mem]
  intro hmem; have := hcomp _ hmem; simp [hheal] at this

theorem sendsIn_senderOf (t : ℕ) : (Party.senderOf t).sendsIn t = true := by
  unfold Party.senderOf Party.sendsIn; split <;> simp_all

theorem sendsIn_receiverOf (t : ℕ) : (Party.receiverOf t).sendsIn t = false := by
  rcases Nat.mod_two_eq_zero_or_one t with h2 | h2 <;>
    simp [Party.receiverOf, Party.senderOf, Party.sendsIn, Party.other, h2]

theorem sendsIn_other (P : Party) (t : ℕ) : P.other.sendsIn t = !P.sendsIn t := by
  rcases Nat.mod_two_eq_zero_or_one t with h2 | h2 <;> cases P <;> simp [Party.other, Party.sendsIn, h2]

theorem eq_senderOf_of_sendsIn {P : Party} {t : ℕ} (h : P.sendsIn t = true) :
    P = Party.senderOf t := by cases P <;> simp [Party.sendsIn, Party.senderOf] at h ⊢ <;> omega

@[simp] theorem senderOf_other (t : ℕ) : (Party.senderOf t).other = Party.receiverOf t := rfl
@[simp] theorem receiverOf_other (t : ℕ) : (Party.receiverOf t).other = Party.senderOf t := Party.other_other _

theorem party_cases_of_epoch (t : ℕ) (P : Party) : P = Party.senderOf t ∨ P = Party.receiverOf t := by
  unfold Party.receiverOf; cases P <;> cases Party.senderOf t <;> simp [Party.other]

theorem epoch_eq_of_synced {ep : Party → ℕ} {m : ℕ}
    (hS : ep (Party.senderOf m) = m) (hR : ep (Party.receiverOf m) = m) (P : Party) :
    ep P = m := (party_cases_of_epoch m P).elim (fun h => h ▸ hS) (fun h => h ▸ hR)

/-! ## Synchronization invariant `Sync` -/

/-- Synchronization invariant between `(esC, sc)` in `CKA.branch` (`b = true`) and `(esP, sp)` in
`PRFPRNG.branch` (`b = false`) while `esC.abort = false`. -/
structure Sync (mo : Mode) (esC : ESC) (sc : SC) (esP : ESP) (sp : SP) : Prop where
  abort_C : esC.abort = false
  abort_P : esP.abort = false
  b_C : sc.b = true
  b_P : sp.b = false
  g_eq : eraseSt esP.g = eraseSt esC.g
  id_C : ∀ P, (esC.g.st P).id = P
  id_P : ∀ P, (esP.g.st P).id = P
  tcur_C : ∀ P, (esC.g.st P).tcur = esC.g.epoch P
  tcur_P : ∀ P, (esP.g.st P).tcur = esC.g.epoch P
  vS_eq : ∀ P, (esP.g.st P).vS = (esC.g.st P).vS
  vR_eq : ∀ P, (esP.g.st P).vR = (esC.g.st P).vR
  Tcur_eq : ∀ P, (esP.g.st P).curCkaMsg = (esC.g.st P).curCkaMsg
  γ_C : ∀ P, (esC.g.st P).γ = if localCKA mo Δcka (esC.g.epoch P) then some (esP.g.st P).γ else none
  root_P : ∀ P, (esP.g.st P).root = if knownRoot mo (esC.g.epoch P) then some (esC.g.st P).root else none
  cka_st : ∀ P,
    (localCKA mo Δcka (esC.g.epoch P) = false ∨ localCKA mo Δcka (esC.g.epoch P.other) = false) →
    sc.st P = (esP.g.st P).γ ∧ sc.epoch P = esC.g.epoch P
  trans_inv : ∀ r ∈ esC.g.trans,
    r.ct.1.1 = r.pos.epoch ∧ r.pos.sender.sendsIn r.pos.epoch = true ∧
    r.pos.epoch ≤ esC.g.epoch r.pos.sender ∧
    (r.pos.epoch = esC.g.epoch r.pos.sender → r.ct.1.2 = (esC.g.st r.pos.sender).curCkaMsg)
  comp_inv : ∀ pos ∈ esC.g.comp, healedBy esC.g.tL (2 + Δcka) pos.epoch = false
  epoch_S : esC.g.epoch (Party.senderOf (maxEp esC.g)) =
    maxEp esC.g
  cache_gt : ∀ t, maxEp esC.g < t →
    esC.h.cache t = none ∧ esP.h.cache t = none
  ping_pong :
    let m := maxEp esC.g
    let S := Party.senderOf m
    let R := Party.receiverOf m
    (esC.g.epoch R = m ∧ (esC.g.st .A).root = (esC.g.st .B).root) ∨
    (0 < m ∧ esC.g.epoch R + 1 = m ∧
      ∃ Tm Im,
        esC.h.cache m = some (Tm, Im) ∧ (esC.g.st S).curCkaMsg = some Tm ∧
        (esC.g.st S).root = (prng.up (esC.g.st R).root Im).1 ∧
        esP.h.cache m = some (Tm, (esP.g.st S).root, (prng.up (esC.g.st R).root Im).2) ∧
        (localCKA mo Δcka (m - 1) = false → sc.lastMsg = some Tm))
  prng_before_tH :
    let m := maxEp esC.g
    m < mo.tStar → (mo.tL.isSome && decide (m < mo.tH)) = true →
    sp.σ = (esC.g.st (Party.senderOf m)).root ∧ sp.corr = true ∧ sp.prng = false ∧ sp.prf = false
  prng_after_tH :
    let m := maxEp esC.g
    m < mo.tStar → (mo.tL.isSome && decide (m < mo.tH)) = false →
    sp.σ = (esC.g.st (Party.senderOf m)).root ∧ sp.corr = false ∧ sp.prng = false ∧
    (m + 1 < mo.tStar → sp.prf = false)
  prng_at_tStar :
    let m := maxEp esC.g
    let R := Party.receiverOf mo.tStar
    m = mo.tStar → esC.g.epoch R + 1 = mo.tStar →
    (mo.tL.isSome && decide (mo.tStar = mo.tH)) = false →
    sp.σ = (esC.g.st R).root ∧ sp.corr = false ∧ sp.prng = false

local notation "S10" => Sync (Γ := Γ) (T := T) (SS := SS) (RS := RS) (M := M) (E := E) prng Δcka
local notation "KContL" α:arg => α → ESC → SC → ProbComp Bool
local notation "KContR" α:arg => α → ESP → SP → ProbComp Bool
set_option quotPrecheck false in
local notation "IH10" mo:arg cL:arg cR:arg =>
  ∀ u {esC' sc' esP' sp'}, S10 mo esC' sc' esP' sp' → 𝒟[cL u esC' sc'] {true} ≤ 𝒟[cR u esP' sp'] {true}
set_option quotPrecheck false in
local notation "Hab10" cL:arg =>
  ∀ {esC' : ESC} {sc' : SC} (rhs : ℝ≥0∞), EState.abort esC' = true → 𝒟[cL none esC' sc'] {true} ≤ rhs
local notation "CKAPost" Δ:arg mo:arg esC:arg esP:arg P:arg γ':arg Tm:arg sc':arg =>
  localCKA mo Δ (GameState.epoch (EState.g esC) P) = false →
    CKA.GameState.st sc' P = γ' ∧ CKA.GameState.epoch sc' P = GameState.epoch (EState.g esC) P + 1 ∧
    CKA.GameState.st sc' (Party.other P) = PartyState.γ (GameState.st (EState.g esP) (Party.other P)) ∧
    CKA.GameState.epoch sc' (Party.other P) = GameState.epoch (EState.g esC) P ∧
    CKA.GameState.lastMsg sc' = some Tm

@[simp] lemma run_liftH {ι : Type} {tspec : OracleSpec.{0, 0} ι} {Γv T Sv SSv RSv M E HS α : Type}
    (x : HM tspec HS α) (es : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS) :
    (liftH x).run es = (x.run es.h >>= fun rh => pure (rh.1, { es with h := rh.2 })) := rfl

theorem Sync.authOut_eq {prng : PRFPRNG KR Sig I K} {Δcka : ℕ} {mo : Mode}
    {esC : ESC} {sc : SC} {esP : ESP} {sp : SP} (hS : Sync prng Δcka mo esC sc esP sp) :
    authOut (2 + Δcka) mo.policy esC = authOut (2 + Δcka) mo.policy esP := by
  simp [authOut, hS.abort_C, hS.abort_P, eraseSt_win hS.g_eq, eraseSt_authOK hS.g_eq]

theorem Sync.realParty_eq {prng : PRFPRNG KR Sig I K} {Δcka : ℕ} {mo : Mode}
    {esC : ESC} {sc : SC} {esP : ESP} {sp : SP}
    (hS : Sync prng Δcka mo esC sc esP sp) (P : Party) (γ : Γ) (σ : Sig) :
    realParty (esC.g.st P) γ σ (esC.g.st P).vS (esC.g.st P).vR =
      realParty (esP.g.st P) γ σ (esP.g.st P).vS (esP.g.st P).vR := by
  simp [realParty, hS.id_C P, hS.id_P P, hS.vS_eq P, hS.vR_eq P, hS.Tcur_eq P, hS.tcur_C P, hS.tcur_P P]

theorem Sync.afterCorr {prng : PRFPRNG KR Sig I K} {Δcka : ℕ} {mo : Mode}
    {esC : ESC} {sc : SC} {esP : ESP} {sp : SP} (hS : Sync prng Δcka mo esC sc esP sp) (P : Party) :
    Sync prng Δcka mo { esC with g := esC.g.afterCorr P } sc { esP with g := esP.g.afterCorr P } sp :=
  { hS with
    g_eq := eraseSt_afterCorr hS.g_eq P
    comp_inv := comp_inv_afterCorr esC.g (2 + Δcka) (by omega) P (fun r hr => (hS.trans_inv r hr).2.2.1) hS.comp_inv }

/-! ## Step lemmas for `coinsE`, `challE`, and `corrE` -/

theorem step_coinsE_le (mo : Mode) (n : unifSpec.Domain)
    (contL : KContL ((SSpec).Range (.inl n))) (contR : KContR ((SSpec).Range (.inl n)))
    {esC : ESC} {sc : SC} {esP : ESP} {sp : SP} (hS : S10 mo esC sc esP sp)
    (ih : IH10 mo contL contR) :
    𝒟[stepC' mo (.inl n) esC sc >>= fun r => contL r.1.1 r.1.2 r.2] {true} ≤
      𝒟[stepP' mo (.inl n) esP sp >>= fun r => contR r.1.1 r.1.2 r.2] {true} := by
  have hC : stepC' mo (.inl n) esC sc =
      (fun u => ((u, esC), sc)) <$> (query (spec := unifSpec) n : ProbComp (Fin (n + 1))) := by
    sim_run [stepC, implE, coinsE, cImpl]
  rw [hC, stepP_coinsE, bind_map_left, bind_map_left]
  exact OracleComp.evalDist_bind_apply_mono_of_support _ _ _ (MeasurableSet.singleton true) fun u _ => ih u hS

theorem stepP_challE (mo : Mode) (hauth : mo.auth = true)
    (q : Party × M × M × Option CCoins) (esP : ESP) (sp : SP) :
    stepP' mo (.inr (.inl (.inl (.inl (.inr q))))) esP sp = pure ((none, esP), sp) := by
  rcases q with ⟨P, m₀, m₁, r⟩
  simp only [stepP, implE, QueryImpl.add_apply, challE, Mode.cfg, hauth, ↓reduceIte,
    Config.auth, Bool.not_false, Bool.or_true, StateT.run_bind, StateT.run_get, pure_bind]
  split <;> [simp; (split <;> simp)]

theorem step_challE_le (mo : Mode) (hauth : mo.auth = true) (q : Party × M × M × Option CCoins)
    (contL : KContL (Option (Header T × E))) (contR : KContR (Option (Header T × E)))
    {esC : ESC} {sc : SC} {esP : ESP} {sp : SP} (hS : S10 mo esC sc esP sp)
    (ih : IH10 mo contL contR) :
    𝒟[stepC' mo (.inr (.inl (.inl (.inl (.inr q))))) esC sc >>= fun r => contL r.1.1 r.1.2 r.2] {true} ≤
      𝒟[stepP' mo (.inr (.inl (.inl (.inl (.inr q))))) esP sp >>= fun r => contR r.1.1 r.1.2 r.2] {true} := by
  have hC : stepC' mo (.inr (.inl (.inl (.inl (.inr q))))) esC sc = pure ((none, esC), sc) := by
    rcases q with ⟨P, m₀, m₁, r⟩
    simp only [stepC, implE, QueryImpl.add_apply, challE, Mode.cfg, hauth, ↓reduceIte,
      Config.auth, Bool.not_false, Bool.or_true, StateT.run_bind, StateT.run_get, pure_bind]
    split <;> [simp; (split <;> simp)]
  rw [hC, stepP_challE cka prng fs Δcka qep mo hauth, pure_bind, pure_bind]; exact ih none hS

theorem step_corrE_le (mo : Mode) (hauth : mo.auth = true) (P : Party)
    (contL : KContL (Option (PartyState Γ T Sig SS RS))) (contR : KContR (Option (PartyState Γ T Sig SS RS)))
    {esC : ESC} {sc : SC} {esP : ESP} {sp : SP} (habort : Hab10 contL)
    (hS : S10 mo esC sc esP sp) (ih : IH10 mo contL contR) :
    𝒟[stepC' mo (.inr (.inr P)) esC sc >>= fun r => contL r.1.1 r.1.2 r.2] {true} ≤
      𝒟[stepP' mo (.inr (.inr P)) esP sp >>= fun r => contR r.1.1 r.1.2 r.2] {true} := by
  have hwin := eraseSt_win hS.g_eq; have hca := eraseSt_corrAllowed hS.g_eq P
  srun [stepC, stepP, implE, QueryImpl.add_apply, corrE, hS.abort_C, hS.abort_P,
    hwin, hca, Bool.false_or, StateT.run_get]
  by_cases hguard : esC.g.win || !esC.g.corrAllowed P
  · simp [hguard]; exact ih none hS
  · simp only [hguard, Bool.false_eq_true, ↓reduceIte]
    have hld := eraseSt_leakDoom hS.g_eq (eraseSt_afterCorr hS.g_eq P) mo.policy
    have hcd := eraseSt_corrDoom hS.g_eq mo.policy P
    by_cases hdoom : mo.policy.leakDoom esC.g (esC.g.afterCorr P) || mo.policy.corrDoom esC.g P
    · srun [hdoom, ↓reduceIte, abortE]; exact habort _ rfl
    · simp only [Bool.not_eq_true, Bool.or_eq_false_iff] at hdoom
      have hrootP : (esP.g.st P).root = some (esC.g.st P).root := by
        rw [hS.root_P P, knownRoot_of_not_doom mo hauth esC.g P hdoom.1 hdoom.2]; rfl
      srun [hld, hcd, hdoom.1, hdoom.2, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        run_liftH, hooksPRNG, hrootP, hS.realParty_eq P]
      by_cases hloc : localCKA mo Δcka (esC.g.epoch P)
      · have hγC : (esC.g.st P).γ = some (esP.g.st P).γ := by rw [hS.γ_C P, hloc]; rfl
        srun [hooksCKA, hγC, hS.realParty_eq P]; exact ih _ (hS.afterCorr P)
      · simp only [Bool.not_eq_true] at hloc
        have hγC : (esC.g.st P).γ = none := by rw [hS.γ_C P, hloc]; rfl
        have hcka := (hS.cka_st P (Or.inl hloc)).1
        by_cases hcorr : sc.allowCorr mo.tH = true ∨ mo.tH + Δcka ≤ sc.epoch P
        · cka_run [hγC, hcorr, hcka, hS.realParty_eq P]; exact ih _ (hS.afterCorr P)
        · cka_run [abortE, hγC, hcorr]; exact habort _ rfl

private theorem eq_receiverOf_of_ne_senderOf {P : Party} {t : ℕ} (h : P ≠ Party.senderOf t) :
    P = Party.receiverOf t := by
  unfold Party.receiverOf; cases P <;> cases hS : Party.senderOf t <;> simp_all [Party.other]

lemma estate_mk_abort_false {VPt M C HS : Type} {es : EState VPt M C HS} (h : es.abort = false) :
    ({ g := es.g, h := es.h, abort := false } : EState VPt M C HS) = es := by cases es; simp_all

@[simp] lemma hooksCKA_fsRecv {mo ctx P t rs h e rec} :
    (HkC mo).fsRecv ctx P t rs h e rec = pure (some (fs.receive rs h e)) := rfl

@[simp] lemma hooksPRNG_fsRecv {mo ctx P t rs h e rec} :
    (HkP mo).fsRecv ctx P t rs h e rec = pure (some (fs.receive rs h e)) := rfl

@[simp] lemma hooksPRNG_commit {mo ctx P old new} :
    (HkP mo).commit ctx P old new = pure (some new) := rfl

theorem Sync.sp_at_recv_tStar {prng : PRFPRNG KR Sig I K} {Δcka : ℕ} {mo : Mode}
    {esC : ESC} {sc : SC} {esP : ESP} {sp : SP} (hS : Sync prng Δcka mo esC sc esP sp) (P : Party)
    (htStar : esC.g.epoch P + 1 = mo.tStar) (hloc : localCKA mo Δcka (esC.g.epoch P) = true) :
    sp.σ = (esC.g.st P).root ∧ sp.corr = false ∧ sp.prng = false := by
  have hnot_eq : (mo.tL.isSome && decide (mo.tStar = mo.tH)) = false := by
    simp only [localCKA, Bool.or_eq_true, decide_eq_true_eq] at hloc
    rcases hloc with h | h
    · cases h' : mo.tL <;> simp_all
    · simp [show mo.tStar ≠ mo.tH by omega]
  have hnot_lt : (mo.tL.isSome && decide (maxEp esC.g < mo.tH)) = false := by
    simp only [localCKA, Bool.or_eq_true, decide_eq_true_eq] at hloc
    rcases hloc with h | h
    · cases h' : mo.tL <;> simp_all
    · have : esC.g.epoch P ≤ maxEp esC.g := by cases P <;> simp
      simp [show ¬ maxEp esC.g < mo.tH by omega]
  rcases hS.ping_pong with ⟨hR, hroot⟩ | ⟨hm0, hR, _⟩
  · have hP := epoch_eq_of_synced hS.epoch_S hR P
    obtain ⟨hσ, hcorr, hprng, _⟩ := hS.prng_after_tH (by omega) hnot_lt
    have hrootP : (esC.g.st (Party.senderOf (maxEp esC.g))).root = (esC.g.st P).root := by
      cases P <;> cases Party.senderOf (maxEp esC.g) <;> simp [hroot]
    exact ⟨hσ.trans hrootP, hcorr, hprng⟩
  · by_cases hPS : P = Party.senderOf (maxEp esC.g)
    · have hP : esC.g.epoch P = maxEp esC.g := by rw [hPS, hS.epoch_S]
      obtain ⟨hσ, hcorr, hprng, _⟩ := hS.prng_after_tH (by omega) hnot_lt
      exact ⟨by simpa [hPS] using hσ, hcorr, hprng⟩
    · have hPR := eq_receiverOf_of_ne_senderOf hPS
      have hm_eq : maxEp esC.g = mo.tStar := by rw [← hPR] at hR; omega
      obtain ⟨hσ, hcorr, hprng⟩ := hS.prng_at_tStar hm_eq (by simpa [hm_eq] using hR) hnot_eq
      exact ⟨(show P = Party.receiverOf mo.tStar by simpa [hm_eq] using hPR) ▸ hσ, hcorr, hprng⟩

theorem Sync.set_prf {prng : PRFPRNG KR Sig I K} {Δcka : ℕ} {mo : Mode}
    {esC : ESC} {sc : SC} {esP : ESP} {sp : SP} (hS : Sync prng Δcka mo esC sc esP sp) (p : Bool)
    (hp : p = sp.prf ∨ (sp.corr = false ∧ maxEp esC.g + 1 ≥ mo.tStar)) :
    Sync prng Δcka mo esC sc esP { sp with prf := p } :=
  { hS with
    prng_before_tH := fun hm hlt => by
      obtain ⟨h1, h2, h3, h4⟩ := hS.prng_before_tH hm hlt
      exact ⟨h1, h2, h3, hp.elim (fun h => h ▸ h4) (fun h => by simp [h.1] at h2)⟩
    prng_after_tH := fun hm hlt => by
      obtain ⟨h1, h2, h3, h4⟩ := hS.prng_after_tH hm hlt
      exact ⟨h1, h2, h3, fun hm1 => hp.elim (fun h => h ▸ h4 hm1) (fun h => by omega)⟩ }

theorem Sync.set_win_prf {prng : PRFPRNG KR Sig I K} {Δcka : ℕ} {mo : Mode}
    {esC : ESC} {sc : SC} {esP : ESP} {sp : SP} (hS : Sync prng Δcka mo esC sc esP sp) (w p : Bool)
    (hp : p = sp.prf ∨ (sp.corr = false ∧ maxEp esC.g + 1 ≥ mo.tStar)) :
    Sync prng Δcka mo { esC with g := { esC.g with win := w } } sc
      { esP with g := { esP.g with win := w } } { sp with prf := p } :=
  { hS.set_prf p hp with g_eq := by erase_eq hS.g_eq [] }

lemma accept_epoch_of_le {St Msg C : Type} (g : GameState St Msg C) (P : Party) (st' : St)
    (pos : Pos) (h : pos.epoch ≤ g.epoch P) : (g.accept P st' pos).epoch = g.epoch := by
  ext Q; by_cases hQP : Q = P <;> simp [accept, delete, hQP, Nat.max_eq_left h]

lemma accept_st {St Msg C : Type} (g : GameState St Msg C) (P : Party) (st' : St)
    (pos : Pos) : (g.accept P st' pos).st = update g.st P st' := rfl

@[simp] lemma accept_update_self {St Msg C : Type} (g : GameState St Msg C) (P : Party)
    (st' : St) (pos : Pos) :
    { g.accept P st' pos with st := update (g.accept P st' pos).st P st' } = g.accept P st' pos := by
  simp [accept]

private theorem Sync.of_same_epoch {prng : PRFPRNG KR Sig I K} {Δcka : ℕ} {mo : Mode}
    {esC : ESC} {sc : SC} {esP : ESP} {sp : SP} (hS : Sync prng Δcka mo esC sc esP sp)
    (P : Party) (vS' : Option SS) (vR' : ℕ → Option RS) {gC' : CtxC} {gP' : CtxP}
    (hg_eq : eraseSt gP' = eraseSt gC') (hep : gC'.epoch = esC.g.epoch)
    (hstC : gC'.st = update esC.g.st P { esC.g.st P with vS := vS', vR := vR' })
    (hstP : gP'.st = update esP.g.st P { esP.g.st P with vS := vS', vR := vR' })
    (htrans : ∀ r ∈ gC'.trans, r.ct.1.1 = r.pos.epoch ∧ r.pos.sender.sendsIn r.pos.epoch = true ∧
      r.pos.epoch ≤ gC'.epoch r.pos.sender ∧
      (r.pos.epoch = gC'.epoch r.pos.sender → r.ct.1.2 = (gC'.st r.pos.sender).curCkaMsg))
    (hcomp : ∀ pos ∈ gC'.comp, healedBy gC'.tL (2 + Δcka) pos.epoch = false) :
    Sync prng Δcka mo { esC with g := gC' } sc { esP with g := gP' } sp := by
  have hrootC : ∀ Q, (gC'.st Q).root = (esC.g.st Q).root := fun Q => by by_cases h : Q = P <;> simp [hstC, h]
  have hTcurC : ∀ Q, (gC'.st Q).curCkaMsg = (esC.g.st Q).curCkaMsg := fun Q => by by_cases h : Q = P <;> simp [hstC, h]
  have hrootP : ∀ Q, (gP'.st Q).root = (esP.g.st Q).root := fun Q => by by_cases h : Q = P <;> simp [hstP, h]
  exact { hS with
    g_eq := hg_eq
    id_C := by qupd P [hstC, hS.id_C]
    id_P := by qupd P [hstP, hS.id_P]
    tcur_C := by qupd P [hep, hstC, hS.tcur_C]
    tcur_P := by qupd P [hep, hstP, hS.tcur_P]
    vS_eq := by qupd P [hstC, hstP, hS.vS_eq]
    vR_eq := by qupd P [hstC, hstP, hS.vR_eq]
    Tcur_eq := by qupd P [hstC, hstP, hS.Tcur_eq]
    γ_C := by qupd P [hep, hstC, hstP, hS.γ_C]
    root_P := by qupd P [hep, hstC, hstP, hS.root_P]
    cka_st := fun Q => by by_cases h : Q = P <;> simpa [hep, hstP, h] using hS.cka_st Q
    trans_inv := htrans, comp_inv := hcomp
    epoch_S := by simpa [hep] using hS.epoch_S
    cache_gt := by simpa [hep] using hS.cache_gt
    ping_pong := by simpa [hep, hrootC, hTcurC, hrootP] using hS.ping_pong
    prng_before_tH := by simpa [hep, hrootC] using hS.prng_before_tH
    prng_after_tH := by simpa [hep, hrootC] using hS.prng_after_tH
    prng_at_tStar := by simpa [hep, hrootC] using hS.prng_at_tStar }

theorem Sync.accept_old {prng : PRFPRNG KR Sig I K} {Δcka : ℕ} {mo : Mode}
    {esC : ESC} {sc : SC} {esP : ESP} {sp : SP} (hS : Sync prng Δcka mo esC sc esP sp)
    (P : Party) (vR' : ℕ → Option RS) (pos : Pos) (hle : pos.epoch ≤ esC.g.epoch P) :
    Sync prng Δcka mo { esC with g := esC.g.accept P { esC.g.st P with vR := vR' } pos } sc
      { esP with g := esP.g.accept P { esP.g.st P with vR := vR' } pos } sp :=
  hS.of_same_epoch P (esC.g.st P).vS vR' (eraseSt_accept hS.g_eq P _ _ pos)
    (accept_epoch_of_le _ _ _ _ hle) rfl (by simp [accept_st, hS.vS_eq P])
    (fun r hr => by
      dsimp only; rw [accept_epoch_of_le _ _ _ _ hle]; simp only [accept, delete, List.mem_filter] at hr
      obtain ⟨h1, h2, h3, h4⟩ := hS.trans_inv r hr.1
      exact ⟨h1, h2, h3, fun hep => by rw [h4 hep]; by_cases hP : r.pos.sender = P <;> simp [accept_st, hP]⟩)
    (comp_inv_accept esC.g (2 + Δcka) P _ pos hS.comp_inv)

theorem Sync.cache_at_succ {prng : PRFPRNG KR Sig I K} {Δcka : ℕ} {mo : Mode}
    {esC : ESC} {sc : SC} {esP : ESP} {sp : SP} (hS : Sync prng Δcka mo esC sc esP sp)
    (P : Party) (t : ℕ) (ht : t = esC.g.epoch P + 1) :
    (esC.h.cache t = none ∧ esP.h.cache t = none) ∨
      ∃ Tm Im, esC.h.cache t = some (Tm, Im) ∧
        esP.h.cache t = some (Tm, (esP.g.st (Party.senderOf t)).root, (prng.up (esC.g.st P).root Im).2) := by
  by_cases hgt : maxEp esC.g < t
  · exact Or.inl (hS.cache_gt t hgt)
  · rcases hS.ping_pong with ⟨hR, _⟩ | ⟨hm0, hR, Tm, Im, hcC, _, _, hcP, _⟩
    · have := epoch_eq_of_synced hS.epoch_S hR P; omega
    · have hS_ep := hS.epoch_S
      have hPR := eq_receiverOf_of_ne_senderOf (P := P) (t := maxEp esC.g)
        fun hPS => by rw [hPS, hS_ep] at ht; omega
      have htm : t = maxEp esC.g := by rw [hPR] at ht; omega
      exact Or.inr ⟨Tm, Im, by simpa [htm] using hcC, by rw [htm, hPR]; exact hcP⟩

private lemma startRecv_CKA_unhonest (mo : Mode) (ctx : CtxC) (P : Party) (t : ℕ)
    (γv : Option Γ) (σ : Sig) (Tn : T) (hc : CKAState T I) (h : ∀ Im, hc.cache t ≠ some (Tn, Im)) :
    ((HkC mo).startRecv ctx P t γv σ Tn).run hc =
      (if mo.auth && t = mo.tStar then
        match γv with
        | some γ => let k := cka.receive γ Tn; let p := prng.up σ k.2
          pure (some (some (some k.1, p.1, fs.initReceiver p.2)), hc)
        | none => pure (none, hc)
      else pure (some none, hc)) := by
  rcases hcache : hc.cache t with _ | ⟨Tc, Ik⟩
  · simp only [hooksCKA, hcache, StateT.run_bind, StateT.run_get, pure_bind]; split <;> [split <;> rfl; rfl]
  · simp only [hooksCKA, hcache, show Tc ≠ Tn from fun heq => h Ik (heq ▸ hcache), ↓reduceIte,
      StateT.run_bind, StateT.run_get, pure_bind]
    split <;> [split <;> rfl; rfl]

lemma startRecv_PRNG_unhonest (mo : Mode) (ctx : CtxP) (P : Party) (t : ℕ)
    (γ : Γ) (σv : Option Sig) (Tn : T) (hp : PRNGState T Sig K)
    (h : ∀ σc k, hp.cache t ≠ some (Tn, σc, k)) :
    ((HkP mo).startRecv ctx P t γ σv Tn).run hp =
      (if mo.auth && t = mo.tStar then
        let kk := cka.receive γ Tn
        ((liftP (PRFPRNG.challPrfQuery kk.2)).run hp >>= fun r =>
          match r.1 with
          | none => pure (none, r.2)
          | some (σ', k') => pure (some (some (kk.1, some σ', fs.initReceiver k')), r.2))
      else pure (some none, hp)) := by
  rcases hcache : hp.cache t with _ | ⟨Tc, σc, k⟩
  all_goals
    simp only [hooksPRNG, hcache, StateT.run_bind, StateT.run_get, pure_bind]
    try simp only [show Tc ≠ Tn from fun heq => h σc k (heq ▸ hcache), ↓reduceIte]
    split
    · simp only [StateT.run_bind]; congr 1; ext r; rcases r with ⟨_ | ⟨σ', k'⟩, hp'⟩ <;> rfl
    · rfl

/-! ## Step lemma for `injectE` -/

theorem step_injectE_le (mo : Mode) (hauth : mo.auth = true) (q : Party × (Header T × E))
    (contL : KContL (Option (RecvResult M))) (contR : KContR (Option (RecvResult M)))
    {esC : ESC} {sc : SC} {esP : ESP} {sp : SP} (habort : Hab10 contL)
    (hS : S10 mo esC sc esP sp) (ih : IH10 mo contL contR) :
    𝒟[stepC' mo (.inr (.inl (.inr q))) esC sc >>= fun r => contL r.1.1 r.1.2 r.2] {true} ≤
      𝒟[stepP' mo (.inr (.inl (.inr q))) esP sp >>= fun r => contR r.1.1 r.1.2 r.2] {true} := by
  rcases q with ⟨P, c⟩
  have hwin := eraseSt_win hS.g_eq; have htrans := eraseSt_inTransit hS.g_eq P.other c
  have hsafe := eraseSt_safeInj hS.g_eq (2 + Δcka)
  have hesC_eq := estate_mk_abort_false hS.abort_C; have hesP_eq := estate_mk_abort_false hS.abort_P
  have hrej := ih (some .rejected) hS
  srun [stepC, stepP, implE, QueryImpl.add_apply, injectE, hS.abort_C, hS.abort_P,
    hwin, htrans, hsafe, Bool.false_or, StateT.run_get]
  by_cases hguard : esC.g.win || (esC.g.inTransit P.other c).isSome || !esC.g.safeInj (2 + Δcka)
  · simp [hguard]; exact ih none hS
  · simp only [Bool.not_eq_true, Bool.or_eq_false_iff, Bool.not_eq_false'] at hguard
    rcases hguard with ⟨⟨hwin0, htrans0⟩, hsafe0⟩
    srun [hwin0, htrans0, hsafe0, Bool.or_self, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, vRecv, run_liftH, hS.id_C P, hS.id_P P, hS.tcur_C P, hS.tcur_P P]
    by_cases hsend : P.sendsIn c.1.1 || decide (esC.g.epoch P + 1 < c.1.1)
    · simp [hsend, hesC_eq, hesP_eq, hrej]
    · simp only [Bool.not_eq_true, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hsend
      rcases hsend with ⟨hsend0, hle⟩
      simp only [hsend0, hle, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      by_cases hnew : c.1.1 = esC.g.epoch P + 1
      · have htriv_false : ∀ i', esC.g.trivial (2 + Δcka) ⟨P.other, esC.g.epoch P + 1, i'⟩ = false :=
          fun i' => trivial_false_of_safeInj esC.g (2 + Δcka) P i' hsafe0 hS.comp_inv
        have htrivP_false : ∀ i', esP.g.trivial (2 + Δcka) ⟨P.other, esC.g.epoch P + 1, i'⟩ = false :=
          fun i' => (eraseSt_trivial hS.g_eq _ _).trans (htriv_false i')
        simp only [hnew, ↓reduceIte]
        cases hTn : c.1.2 with
        | none => simp [hesC_eq, hesP_eq, hrej]
        | some Tn =>
          let mC := ((HkC mo).startRecv esC.g P (esC.g.epoch P + 1) (esC.g.st P).γ (esC.g.st P).root Tn).run esC.h
          let mP := ((HkP mo).startRecv esP.g P (esC.g.epoch P + 1) (esP.g.st P).γ (esP.g.st P).root Tn).run esP.h
          have hcase :
              (∃ Im, esC.h.cache (esC.g.epoch P + 1) = some (Tn, Im) ∧
                esP.h.cache (esC.g.epoch P + 1) =
                  some (Tn, (esP.g.st (Party.senderOf (esC.g.epoch P + 1))).root, (prng.up (esC.g.st P).root Im).2)) ∨
              ((∀ Im, esC.h.cache (esC.g.epoch P + 1) ≠ some (Tn, Im)) ∧
               (∀ σc k, esP.h.cache (esC.g.epoch P + 1) ≠ some (Tn, σc, k))) := by
            rcases hS.cache_at_succ P c.1.1 hnew with ⟨hcC, hcP⟩ | ⟨Tm, Im, hcC, hcP⟩
            · rw [hnew] at hcC hcP; exact Or.inr ⟨by simp [hcC], by simp [hcP]⟩
            · rw [hnew] at hcC hcP; by_cases hTm : Tm = Tn
              · subst hTm; exact Or.inl ⟨Im, hcC, hcP⟩
              · exact Or.inr ⟨by simp [hcC, hTm], by simp [hcP, hTm]⟩
          have hstep :
              (∃ (γC' : Option Γ) (σC' : Sig) (γP' : Γ) (σP' : Option Sig) (rs : RS) (sp' : SP),
                (sp'.prf = sp.prf ∨ (sp.corr = false ∧ maxEp esC.g + 1 ≥ mo.tStar)) ∧
                sp' = { sp with prf := sp'.prf } ∧ mC = pure (some (some (γC', σC', rs)), esC.h) ∧
                (simulateQ pI mP).run sp = pure ((some (some (γP', σP', rs)), esP.h), sp')) ∨
              mC = pure (none, esC.h) ∨ (mC = pure (some none, esC.h) ∧ mP = pure (some none, esP.h)) := by
            rcases hcase with ⟨Im, hcC, hcP⟩ | ⟨hcC_none, hcP_none⟩
            · let p := prng.up (esC.g.st P).root Im
              exact Or.inl ⟨(esC.g.st P).γ.map fun γ => (cka.receive γ Tn).1, p.1,
                (cka.receive (esP.g.st P).γ Tn).1, (esP.g.st (Party.senderOf (esC.g.epoch P + 1))).root,
                fs.initReceiver p.2, sp, Or.inl rfl, rfl,
                by simp [mC, hooksCKA, hcC, p, StateT.run_bind, StateT.run_get, StateT.run_pure],
                by simp [mP, hooksPRNG, hcP, p, StateT.run_bind, StateT.run_get, StateT.run_pure, simulateQ_pure]⟩
            · have hsC_un := startRecv_CKA_unhonest cka prng fs Δcka mo esC.g P (esC.g.epoch P + 1)
                (esC.g.st P).γ (esC.g.st P).root Tn esC.h hcC_none
              have hsP_un := startRecv_PRNG_unhonest cka prng fs mo esP.g P (esC.g.epoch P + 1)
                (esP.g.st P).γ (esP.g.st P).root Tn esP.h hcP_none
              by_cases htStar : esC.g.epoch P + 1 = mo.tStar
              · by_cases hloc : localCKA mo Δcka (esC.g.epoch P)
                · have hγC : (esC.g.st P).γ = some (esP.g.st P).γ := by simp [hS.γ_C P, hloc]
                  obtain ⟨hσ, hcorr0, hprng0⟩ := hS.sp_at_recv_tStar P htStar hloc
                  have hm_ge : maxEp esC.g + 1 ≥ mo.tStar := by
                    have : esC.g.epoch P ≤ maxEp esC.g := by cases P <;> simp
                    omega
                  let kk := cka.receive (esP.g.st P).γ Tn; let p := prng.up (esC.g.st P).root kk.2
                  exact Or.inl ⟨some kk.1, p.1, kk.1, some p.1, fs.initReceiver p.2,
                    { sp with prf := true }, Or.inr ⟨hcorr0, hm_ge⟩, rfl,
                    by dsimp only [mC]; rw [hsC_un]; simp [hauth, htStar, hγC, kk, p],
                    by dsimp only [mP]; rw [hsP_un]; prng_run [hauth, htStar, hcorr0, hprng0, hS.b_P, hσ, kk, p]⟩
                · simp only [Bool.not_eq_true] at hloc
                  exact Or.inr (Or.inl (by dsimp only [mC]; rw [hsC_un]; simp [hauth, htStar, hS.γ_C P, hloc]))
              · exact Or.inr (Or.inr ⟨by dsimp only [mC]; rw [hsC_un]; simp [hauth, htStar],
                  by dsimp only [mP]; rw [hsP_un]; simp [hauth, htStar]⟩)
          rcases hstep with ⟨γC', σC', γP', σP', rs, sp', hsp', hsp_eq, hsC, hsP⟩ | hsC_abort | ⟨hsC_rej, hsP_rej⟩
          · have hS' : S10 mo esC sc esP sp' := hsp_eq ▸ hS.set_prf sp'.prf hsp'
            have hrej' := ih (some .rejected) hS'; dsimp only [mC, mP] at hsC hsP
            srun [hsC, hsP, hooksCKA_fsRecv, hooksPRNG_fsRecv]
            rcases hfs : fs.receive rs c.1 c.2 with _ | ⟨v', i', m'⟩
            · simp [hfs, hesC_eq, hesP_eq, hrej']
            · simp [hfs, StateT.run_pure, simulateQ_pure, pure_bind, bind_assoc]
              by_cases hqep : qep < esC.g.epoch P
              · simp [hqep, hesC_eq, hesP_eq, hrej']
              · simp only [hqep, ↓reduceIte, htriv_false i', htrivP_false i', Bool.false_eq_true]
                by_cases hinj : (mo.cfg (M := M)).injectFull (esC.g.epoch P + 1)
                · srun [hinj, ↓reduceIte, map_eq_bind_pure_comp, Function.comp_apply, ← hsp_eq]
                  exact ih (some .rejected) (hsp_eq ▸ hS.set_win_prf true sp'.prf hsp')
                · simp [hinj, hesC_eq, hesP_eq, hrej']
          · dsimp only [mC] at hsC_abort; srun [hsC_abort, abortE]; exact habort _ rfl
          · dsimp only [mC, mP] at hsC_rej hsP_rej; simp [hsC_rej, hsP_rej, hesC_eq, hesP_eq, hrej]
      · have hle_ep : c.1.1 ≤ esC.g.epoch P := by omega
        have hvRP : (esP.g.st P).vR c.1.1 = (esC.g.st P).vR c.1.1 := by rw [hS.vR_eq P]
        simp only [hnew, ↓reduceIte, hvRP]
        rcases hvR : (esC.g.st P).vR c.1.1 with _ | v
        · simp [hesC_eq, hesP_eq, hrej]
        · srun [hooksCKA_fsRecv, hooksPRNG_fsRecv]
          rcases hfs : fs.receive v c.1 c.2 with _ | ⟨v', i', m'⟩
          · simp [hfs, hesC_eq, hesP_eq, hrej]
          · srun [hfs]
            by_cases hqep : qep + 1 < c.1.1
            · simp [hqep, hesC_eq, hesP_eq, hrej]
            · let pos : Pos := ⟨P.other, c.1.1, i'⟩
              have htrivP := eraseSt_trivial hS.g_eq (2 + Δcka) ⟨P.other, c.1.1, i'⟩
              simp only [hqep, ↓reduceIte, htrivP]
              by_cases htriv : esC.g.trivial (2 + Δcka) ⟨P.other, c.1.1, i'⟩
              · let vR' := update (esC.g.st P).vR c.1.1 (some v')
                have hvR'_eq : update (esP.g.st P).vR c.1.1 (some v') = vR' := by simp [vR', hS.vR_eq P]
                srun [htriv, ↓reduceIte, commitE, hooksCKA, hooksPRNG_commit, hvR'_eq, run_liftH,
                  hS.tcur_C P, lt_self_iff_false, Bool.false_and, Bool.false_eq_true,
                  map_eq_bind_pure_comp, Function.comp_apply, accept_update_self]
                simpa [pos, vR', hS.id_C P, hS.id_P P, hS.tcur_C P, hS.tcur_P P] using
                  ih _ (hS.accept_old P vR' pos hle_ep)
              · simp only [htriv, Bool.false_eq_true, ↓reduceIte]
                by_cases hinj : (mo.cfg (M := M)).injectFull c.1.1
                · srun [hinj, ↓reduceIte]; exact ih (some .rejected) (hS.set_win_prf true sp.prf (Or.inl rfl))
                · simp [hinj, hesC_eq, hesP_eq, hrej]

/-! ## Step lemma for `deliverE` -/

theorem party_eq_or_eq_other (Q P : Party) : Q = P ∨ Q = P.other := by
  cases Q <;> cases P <;> simp [Party.other]

@[simp] lemma hooksCKA_commit {mo ctx P old new} :
    (HkC mo).commit ctx P old new =
      (if old.tcur < new.tcur && old.γ.isNone then do
        match ← liftC (CKA.receiveQuery P) with
        | none => return none
        | some () =>
          if mo.tH + Δcka ≤ new.tcur then
            match ← liftC (CKA.corrQuery P) with
            | none => return none
            | some γ => return some { new with γ := some γ }
          else return some new
      else return some new) := rfl

lemma hooksCKA_startRecv_honest (mo : Mode) (ctx : CtxC) (P : Party) (t : ℕ)
    (γv : Option Γ) (σ : Sig) (Tm : T) (Im : I) (hc : CKAState T I)
    (hcache : hc.cache t = some (Tm, Im)) :
    ((HkC mo).startRecv ctx P t γv σ Tm).run hc =
      pure (some (some (γv.map fun γ => (cka.receive γ Tm).1,
        (prng.up σ Im).1, fs.initReceiver (prng.up σ Im).2)), hc) := by
  simp [hooksCKA, hcache, StateT.run_bind, StateT.run_get, StateT.run_pure]

theorem inTransit_some_props {St Msg C : Type} [DecidableEq C]
    {g : GameState St Msg C} {Q : Party} {c : C} {r : Record Msg C}
    (h : g.inTransit Q c = some r) : r ∈ g.trans ∧ r.pos.sender = Q ∧ r.ct = c := by
  unfold inTransit at h
  have hp := List.find?_some h; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
  exact ⟨List.mem_of_find?_eq_some h, hp.1, hp.2⟩

theorem accept_epoch_of_succ {St Msg C : Type} [DecidableEq C]
    (g : GameState St Msg C) (P : Party) (st' : St) (pos : Pos)
    (hpos : pos.epoch = g.epoch P + 1) (hother : g.epoch P.other = g.epoch P + 1) :
    (g.accept P st' pos).epoch = fun _ => g.epoch P + 1 := by
  ext Q; simp only [accept, delete, update_apply]
  rcases party_eq_or_eq_other Q P with rfl | hQ
  · simp [hpos]
  · rw [hQ]; simp [Party.other_ne, hother]

@[simp] theorem accept_update_st_self {St Msg C : Type} [DecidableEq C]
    (g : GameState St Msg C) (P : Party) (st₁ st₂ : St) (pos : Pos) :
    { (g.accept P st₁ pos) with st := update (g.accept P st₁ pos).st P st₂ } = g.accept P st₂ pos := by
  simp [accept, delete]

private theorem max_epoch_of_other_succ {ep : Party → ℕ} {P : Party}
    (hother : ep P.other = ep P + 1) : max (ep .A) (ep .B) = ep P + 1 := by
  cases P <;> simp [Party.other] at hother ⊢ <;> omega

theorem Sync.deliver_new_info {prng : PRFPRNG KR Sig I K} {Δcka : ℕ} {mo : Mode}
    {esC : ESC} {sc : SC} {esP : ESP} {sp : SP} (hS : Sync prng Δcka mo esC sc esP sp)
    {P : Party} {c : Header T × E} {r : Rec}
    (hr : esC.g.inTransit P.other c = some r) (hnew : c.1.1 = esC.g.epoch P + 1) :
    let m := esC.g.epoch P + 1
    r.pos.epoch = m ∧ P = Party.receiverOf m ∧ P.other = Party.senderOf m ∧
    esC.g.epoch P.other = m ∧ maxEp esC.g = m ∧
    ∃ Tm Im, c.1.2 = some Tm ∧ esC.h.cache m = some (Tm, Im) ∧
      (esC.g.st P.other).curCkaMsg = some Tm ∧
      (esC.g.st P.other).root = (prng.up (esC.g.st P).root Im).1 ∧
      esP.h.cache m = some (Tm, (esP.g.st P.other).root, (prng.up (esC.g.st P).root Im).2) ∧
      (localCKA mo Δcka (esC.g.epoch P) = false → sc.lastMsg = some Tm) := by
  obtain ⟨hmem, hsender, hct⟩ := inTransit_some_props hr
  obtain ⟨ht1, hsend, hle_ep, hTcur⟩ := hS.trans_inv r hmem
  rw [hct] at ht1 hTcur; rw [hsender] at hsend hle_ep hTcur
  rcases hS.ping_pong with ⟨hR, _⟩ | ⟨hm0, hR, Tm, Im, hcC, hST, hSroot, hcP, hlast⟩
  · have := epoch_eq_of_synced hS.epoch_S hR P; have := epoch_eq_of_synced hS.epoch_S hR P.other; omega
  · have hS_ep := hS.epoch_S
    have hP_eq_R := eq_receiverOf_of_ne_senderOf (P := P) (t := maxEp esC.g)
      fun hEq => by
        have h1 : esC.g.epoch P = maxEp esC.g := by rw [hEq, hS_ep]
        have h2 : esC.g.epoch P.other + 1 = maxEp esC.g := by
          rw [show P.other = Party.receiverOf _ by rw [hEq, senderOf_other], hR]
        omega
    have hM_eq : maxEp esC.g = esC.g.epoch P + 1 := by rw [← hP_eq_R] at hR; exact hR.symm
    rw [hM_eq] at hP_eq_R hS_ep hcC hST hSroot hcP hlast
    have hO_eq_Sm : P.other = Party.senderOf (esC.g.epoch P + 1) := by simpa [receiverOf_other] using congrArg Party.other hP_eq_R
    have hO_ep : esC.g.epoch P.other = esC.g.epoch P + 1 := by rw [hO_eq_Sm, hS_ep]
    rw [← hP_eq_R] at hSroot hcP; rw [← hO_eq_Sm] at hST hSroot hcP
    refine ⟨by omega, hP_eq_R, hO_eq_Sm, hO_ep, hM_eq, Tm, Im,
      by rw [hTcur (by omega), hST], hcC, hST, hSroot, hcP, fun hloc => hlast (by simpa using hloc)⟩

theorem Sync.accept_new {prng : PRFPRNG KR Sig I K} {Δcka : ℕ} {mo : Mode}
    {esC : ESC} {sc sc' : SC} {esP : ESP} {sp : SP} (hS : Sync prng Δcka mo esC sc esP sp)
    (P : Party) (γP' : Γ) (vR' : ℕ → Option RS) (pos : Pos)
    (hpos : pos.epoch = esC.g.epoch P + 1) (hother : esC.g.epoch P.other = esC.g.epoch P + 1)
    (hsc_b : sc'.b = true)
    (hcka' : localCKA mo Δcka (esC.g.epoch P + 1) = false →
      sc'.st P = γP' ∧ sc'.epoch P = esC.g.epoch P + 1 ∧
      sc'.st P.other = (esP.g.st P.other).γ ∧ sc'.epoch P.other = esC.g.epoch P + 1) :
    let m := esC.g.epoch P + 1
    let γC' := if localCKA mo Δcka m then some γP' else none
    let stC' : VPc := { esC.g.st P with tcur := m, γ := γC', root := (esC.g.st P.other).root, vR := vR' }
    let stP' : VPp := { esP.g.st P with tcur := m, γ := γP', root := (esP.g.st P.other).root, vR := vR' }
    Sync prng Δcka mo { esC with g := esC.g.accept P stC' pos } sc'
      { esP with g := esP.g.accept P stP' pos } sp := by
  intro m γC' stC' stP'
  have hep := accept_epoch_of_succ esC.g P stC' pos hpos hother
  have hmax := max_epoch_of_other_succ hother
  have hneP : Party.senderOf (esC.g.epoch P + 1) ≠ P := fun hEq => by
    have hS_ep : esC.g.epoch (Party.senderOf m) = m := by simpa [hmax, m] using hS.epoch_S
    rw [hEq] at hS_ep; omega
  refine { hS with
    b_C := hsc_b, g_eq := eraseSt_accept hS.g_eq P _ _ pos
    id_C := by qupd P [accept_st, hS.id_C, stC']
    id_P := by qupd P [accept_st, hS.id_P, stP']
    tcur_C := fun Q => by
      dsimp only; rw [hep]; rcases party_eq_or_eq_other Q P with rfl | hQ
      · simp [accept_st, stC', m]
      · rw [hQ]; simp [accept_st, Party.other_ne, hS.tcur_C, hother]
    tcur_P := fun Q => by
      dsimp only; rw [hep]; rcases party_eq_or_eq_other Q P with rfl | hQ
      · simp [accept_st, stP', m]
      · rw [hQ]; simp [accept_st, Party.other_ne, hS.tcur_P, hother]
    vS_eq := by qupd P [accept_st, hS.vS_eq, stC', stP']
    vR_eq := by qupd P [accept_st, hS.vR_eq, stC', stP']
    Tcur_eq := by qupd P [accept_st, hS.Tcur_eq, stC', stP']
    γ_C := fun Q => by
      dsimp only; rw [hep]; rcases party_eq_or_eq_other Q P with rfl | hQ
      · simp [accept_st, stC', stP', γC', m]
      · rw [hQ]; simpa [accept_st, Party.other_ne, hother] using hS.γ_C P.other
    root_P := fun Q => by
      dsimp only; rw [hep]; rcases party_eq_or_eq_other Q P with rfl | hQ
      · simpa [accept_st, stC', stP', hother] using hS.root_P Q.other
      · rw [hQ]; simpa [accept_st, Party.other_ne, hother] using hS.root_P P.other
    cka_st := fun Q hloc => by
      dsimp only at hloc ⊢; rw [hep] at hloc ⊢
      obtain ⟨h1, h2, h3, h4⟩ := hcka' (hloc.elim id id)
      rcases party_eq_or_eq_other Q P with rfl | hQ
      · simp [accept_st, stP', h1, h2]
      · rw [hQ]; simp [accept_st, Party.other_ne, h3, h4]
    trans_inv := fun r hr => by
      dsimp only; rw [hep]; dsimp only; simp only [accept, delete, List.mem_filter] at hr
      obtain ⟨h1, h2, h3, h4⟩ := hS.trans_inv r hr.1
      have hle_sender : esC.g.epoch r.pos.sender ≤ m := by
        rcases party_eq_or_eq_other r.pos.sender P with hP | hO <;> [rw [hP]; rw [hO]] <;> omega
      refine ⟨h1, h2, by omega, fun hep' => ?_⟩
      have hne : r.pos.sender ≠ P := fun hP => by rw [hP] at h3; omega
      have hO : r.pos.sender = P.other := (party_eq_or_eq_other r.pos.sender P).resolve_left hne
      rw [h4 (by rw [hO, hother, hep'])]; simp [accept_st, hne]
    comp_inv := comp_inv_accept esC.g (2 + Δcka) P _ pos hS.comp_inv
    epoch_S := by dsimp only; rw [hep]; simp
    cache_gt := by dsimp only; rw [hep]; simpa [hmax] using hS.cache_gt
    ping_pong := by
      dsimp only; rw [hep]; left; refine ⟨by simp, ?_⟩
      have hroot : ∀ Q, ((esC.g.accept P stC' pos).st Q).root = (esC.g.st P.other).root := fun Q => by
        rcases party_eq_or_eq_other Q P with rfl | hQ
        · simp [accept_st, stC']
        · rw [hQ]; simp [accept_st, Party.other_ne]
      exact (hroot .A).trans (hroot .B).symm
    prng_before_tH := by
      dsimp only; rw [hep]; simp only [max_self, accept_st, update, hneP, ↓reduceDIte]; simpa [hmax] using hS.prng_before_tH
    prng_after_tH := by
      dsimp only; rw [hep]; simp only [max_self, accept_st, update, hneP, ↓reduceDIte]; simpa [hmax] using hS.prng_after_tH
    prng_at_tStar := by dsimp only; rw [hep]; dsimp only; intro hm hR; omega }

theorem step_deliverE_le (mo : Mode) (hauth : mo.auth = true) (P : Party) (c : Header T × E)
    (contL : KContL (Option (RecvResult M))) (contR : KContR (Option (RecvResult M)))
    {esC : ESC} {sc : SC} {esP : ESP} {sp : SP} (hS : S10 mo esC sc esP sp)
    (ih : IH10 mo contL contR) :
    𝒟[stepC' mo (.inr (.inl (.inl (.inr (P, c))))) esC sc >>= fun r => contL r.1.1 r.1.2 r.2] {true} ≤
      𝒟[stepP' mo (.inr (.inl (.inl (.inr (P, c))))) esP sp >>= fun r => contR r.1.1 r.1.2 r.2] {true} := by
  have hwin := eraseSt_win hS.g_eq; have htrans := eraseSt_inTransit hS.g_eq P.other c
  have hchall := eraseSt_chall hS.g_eq; have hrej := ih (some .rejected) hS
  have hdw : (mo.cfg (M := M)).deliverWin = false := by simp [Mode.cfg, Config.auth, hauth]
  have hesC_eq := estate_mk_abort_false hS.abort_C; have hesP_eq := estate_mk_abort_false hS.abort_P
  srun [stepC, stepP, implE, QueryImpl.add_apply, deliverE, hS.abort_C, hS.abort_P,
    hwin, htrans, hdw, Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte, StateT.run_get]
  by_cases hwin0 : esC.g.win
  · simp [hwin0]; exact ih none hS
  · simp only [hwin0, Bool.false_eq_true, ↓reduceIte]
    rcases hr : esC.g.inTransit P.other c with _ | r
    · simp; exact ih none hS
    · obtain ⟨hmem, hsender, hct⟩ := inTransit_some_props hr
      obtain ⟨ht1, hsend, hle_ep, _⟩ := hS.trans_inv r hmem
      have hr_c : r.pos.epoch = c.1.1 := by rw [← hct, ht1]
      have hsendP : P.sendsIn c.1.1 = false := by
        have := sendsIn_other P.other c.1.1; rw [Party.other_other, ← hr_c, ← hsender, hsend] at this
        simpa [hr_c] using this
      have hmax_le : c.1.1 ≤ esC.g.epoch P + 1 := by
        have hle_O : c.1.1 ≤ esC.g.epoch P.other := by rw [← hr_c, ← hsender]; exact hle_ep
        have hO_le : esC.g.epoch P.other ≤ esC.g.epoch P + 1 := by
          rcases hS.ping_pong with ⟨hR, _⟩ | ⟨_, hR, _⟩
          · have := epoch_eq_of_synced hS.epoch_S hR P; have := epoch_eq_of_synced hS.epoch_S hR P.other; omega
          · rcases party_cases_of_epoch (maxEp esC.g) P with hPS | hPR
            · have := hS.epoch_S; rw [← hPS] at this; cases P <;> simp [Party.other] at this hR ⊢ <;> omega
            · have := hS.epoch_S; rw [← hPR] at hR; cases P <;> simp [Party.other] at this hR ⊢ <;> omega
        omega
      srun [vRecv, run_liftH, hS.id_C P, hS.id_P P, hS.tcur_C P, hS.tcur_P P, hsendP,
        show ¬ esC.g.epoch P + 1 < c.1.1 by omega, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      by_cases hnew : c.1.1 = esC.g.epoch P + 1
      · obtain ⟨hr_ep, _, _, hO_ep, _, Tm, Im, hct2, hcC, _, hSroot, hcP, hlast⟩ := hS.deliver_new_info hr hnew
        let p := prng.up (esC.g.st P).root Im; have hp1 : p.1 = (esC.g.st P.other).root := hSroot.symm
        let γP' := (cka.receive (esP.g.st P).γ Tm).1
        have hstartC := hooksCKA_startRecv_honest cka prng fs Δcka mo esC.g P (esC.g.epoch P + 1)
          (esC.g.st P).γ (esC.g.st P).root Tm Im esC.h hcC
        have hstartP : (simulateQ pI (((HkP mo).startRecv esP.g P (esC.g.epoch P + 1)
            (esP.g.st P).γ (esP.g.st P).root Tm).run esP.h)).run sp =
            pure ((some (some (γP', (esP.g.st P.other).root, fs.initReceiver p.2)), esP.h), sp) := by
          simp [hooksPRNG, hcP, p, γP', StateT.run_bind, StateT.run_get, StateT.run_pure, simulateQ_pure]
        srun [hnew, ↓reduceIte, hct2, hstartC, hstartP, hp1, hooksCKA_fsRecv, hooksPRNG_fsRecv, update_self]
        dsimp only [p]
        rcases hfs : fs.receive (fs.initReceiver (prng.up (esC.g.st P).root Im).2) c.1 c.2 with _ | ⟨v', i', m'⟩
        · simp [hfs, hesC_eq, hesP_eq, hrej]
        · let m := esC.g.epoch P + 1
          let vR' := update (update (esC.g.st P).vR m (some (fs.initReceiver p.2))) m (some v')
          have hvRP := hS.vR_eq P; dsimp only
          srun [commitE, run_liftH, hooksPRNG_commit, hchall, hvRP, map_eq_bind_pure_comp, Function.comp_apply]
          by_cases hloc : localCKA mo Δcka (esC.g.epoch P) = true
          · have hloc_m : localCKA mo Δcka m = true := by
              simp only [localCKA, Bool.or_eq_true, decide_eq_true_eq] at hloc ⊢
              exact hloc.elim Or.inl fun h2 => Or.inr (by omega)
            have hγC : (esC.g.st P).γ = some (esP.g.st P).γ := by rw [hS.γ_C P, hloc]; rfl
            srun [hooksCKA_commit, hγC, Option.isNone_some, Bool.and_false, Bool.false_eq_true,
              ↓reduceIte, Option.map_some, accept_update_self]
            simpa [m, hloc_m, vR', γP', hSroot, hS.id_C P, hS.id_P P, hS.tcur_C P, hS.tcur_P P] using
              ih _ (hS.accept_new P γP' vR' r.pos hr_ep hO_ep hS.b_C (fun h => by simp [m, hloc_m] at h))
          · simp only [Bool.not_eq_true] at hloc
            have hγC : (esC.g.st P).γ = none := by rw [hS.γ_C P, hloc]; rfl
            obtain ⟨hsc_stP, hsc_epP⟩ := hS.cka_st P (Or.inl hloc)
            obtain ⟨hsc_stO, hsc_epO⟩ := hS.cka_st P.other (Or.inr (by simpa using hloc))
            have hcanR : sc.canReceive P = true := by simp [CKA.GameState.canReceive, hsc_epO, hsc_epP, hO_ep]
            have hlast_eq : sc.lastMsg = some Tm := hlast hloc
            let sc' := sc.afterReceive P γP'
            have htL_none : mo.tL.isNone = false := by simp only [localCKA, Bool.or_eq_false_iff] at hloc; exact hloc.1
            cka_run [hooksCKA_commit, hγC, hS.tcur_C P, hcanR, hlast_eq, hsc_stP]
            by_cases hfin : mo.tH + Δcka ≤ esC.g.epoch P + 1
            · have hloc_m : localCKA mo Δcka m = true := by simp [localCKA, m, hfin]
              cka_run [hfin, hsc_epP, accept_update_st_self]
              simpa [m, hloc_m, vR', γP', sc', CKA.GameState.afterReceive, hsc_epP, hlast_eq, hSroot,
                hS.id_C P, hS.id_P P, hS.tcur_C P, hS.tcur_P P] using
                ih _ (hS.accept_new (sc' := sc') P γP' vR' r.pos hr_ep hO_ep hS.b_C (fun h => by simp [m, hloc_m] at h))
            · have hloc_m : localCKA mo Δcka m = false := by simp [localCKA, m, htL_none, hfin]
              sim_run [hfin, accept_update_self]
              simpa [m, hloc_m, vR', γP', sc', CKA.GameState.afterReceive, hsc_epP, hlast_eq, hSroot,
                hS.id_C P, hS.id_P P, hS.tcur_C P, hS.tcur_P P] using
                ih _ (hS.accept_new (sc' := sc') P γP' vR' r.pos hr_ep hO_ep hS.b_C fun _ => by
                  simp [sc', CKA.GameState.afterReceive, Party.other_ne, hsc_epP, hsc_stO, hsc_epO, hO_ep, m])
      · have hle_ep : r.pos.epoch ≤ esC.g.epoch P := by omega
        have hvRP : (esP.g.st P).vR c.1.1 = (esC.g.st P).vR c.1.1 := by rw [hS.vR_eq P]
        simp only [hnew, ↓reduceIte, hvRP]
        rcases hvR : (esC.g.st P).vR c.1.1 with _ | v
        · simp [hesC_eq, hesP_eq, hrej]
        · srun [hooksCKA_fsRecv, hooksPRNG_fsRecv]
          rcases hfs : fs.receive v c.1 c.2 with _ | ⟨v', i', m'⟩
          · simp [hfs, hesC_eq, hesP_eq, hrej]
          · let vR' := update (esC.g.st P).vR c.1.1 (some v')
            have hvRP_all := hS.vR_eq P
            srun [commitE, run_liftH, hooksCKA_commit, hooksPRNG_commit, hchall, hvRP_all, hS.tcur_C P,
              lt_self_iff_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
              map_eq_bind_pure_comp, Function.comp_apply, accept_update_self]
            simpa [vR', hS.id_C P, hS.id_P P, hS.tcur_C P, hS.tcur_P P] using ih _ (hS.accept_old P vR' r.pos hle_ep)

/-! ## Step lemma for `transmitE` -/

theorem sendsIn_of_succ_false {P : Party} {t : ℕ} (h : P.sendsIn (t + 1) = false) :
    P.sendsIn t = true := by cases P <;> simp [Party.sendsIn] at h ⊢ <;> omega

theorem sendsIn_pred_false {P : Party} {t : ℕ} (h : P.sendsIn (t + 1) = true) :
    P.sendsIn t = false := by cases P <;> simp [Party.sendsIn] at h ⊢ <;> omega

@[simp] lemma hooksCKA_fsSend {mo ctx P t v h m pair} :
    (HkC mo).fsSend ctx P t v h m pair = pure (some (fs.send v h m)) := rfl

@[simp] lemma hooksPRNG_fsSend {mo ctx P t v h m pair} :
    (HkP mo).fsSend ctx P t v h m pair = pure (some (fs.send v h m)) := rfl

theorem Sync.record_same_epoch {prng : PRFPRNG KR Sig I K} {Δcka : ℕ} {mo : Mode}
    {esC : ESC} {sc : SC} {esP : ESP} {sp : SP} (hS : Sync prng Δcka mo esC sc esP sp)
    (P : Party) (vS' : Option SS) (m_msg : M) (e : E) (hsend : P.sendsIn (esC.g.epoch P) = true) :
    let c : Header T × E := ((esC.g.epoch P, (esC.g.st P).curCkaMsg), e)
    let rcd : Rec := ⟨⟨P, esC.g.epoch P, esC.g.idx P + 1⟩, m_msg, c⟩
    Sync prng Δcka mo
      { esC with g := esC.g.record (2 + Δcka) P { esC.g.st P with vS := vS' } rcd false } sc
      { esP with g := esP.g.record (2 + Δcka) P { esP.g.st P with vS := vS' } rcd false } sp := by
  intro c rcd
  exact hS.of_same_epoch P vS' (esC.g.st P).vR (eraseSt_record hS.g_eq (2 + Δcka) P _ _ rcd false) rfl rfl
    (by simp [record, hS.vR_eq P])
    (fun r hr => by
      simp only [record, List.mem_cons] at hr
      rcases hr with rfl | hr'
      · exact ⟨rfl, hsend, le_rfl, fun _ => by simp [record, rcd, c]⟩
      · obtain ⟨h1, h2, h3, h4⟩ := hS.trans_inv r hr'
        exact ⟨h1, h2, h3, fun hep => by
          rw [h4 hep]; rcases party_eq_or_eq_other r.pos.sender P with hEq | hEq <;> simp [hEq, record, Party.other_ne]⟩)
    (comp_inv_record esC.g (2 + Δcka) P _ rcd false rfl hS.comp_inv)

theorem localCKA_mono (mo : Mode) (Δcka : ℕ) {t₁ t₂ : ℕ}
    (h : localCKA mo Δcka t₁ = true) (hle : t₁ ≤ t₂) : localCKA mo Δcka t₂ = true := by
  simp only [localCKA, Bool.or_eq_true, decide_eq_true_eq] at h ⊢; exact h.elim Or.inl fun h2 => Or.inr (by omega)

theorem Sync.ping_pong_synced {prng : PRFPRNG KR Sig I K} {Δcka : ℕ} {mo : Mode}
    {esC : ESC} {sc : SC} {esP : ESP} {sp : SP} (hS : Sync prng Δcka mo esC sc esP sp)
    (P : Party) (hsend : P.sendsIn (esC.g.epoch P + 1) = true) :
    esC.g.epoch P.other = esC.g.epoch P ∧ maxEp esC.g = esC.g.epoch P ∧
    (esC.g.st P.other).root = (esC.g.st P).root := by
  have hsend0 := sendsIn_pred_false hsend
  rcases hS.ping_pong with ⟨hR, hrootAB⟩ | ⟨_, hR, _⟩
  · have hepP := epoch_eq_of_synced hS.epoch_S hR P
    have hepO := epoch_eq_of_synced hS.epoch_S hR P.other
    exact ⟨hepO.trans hepP.symm, hepP.symm, by cases P <;> simp [Party.other, hrootAB]⟩
  · exfalso; let M := maxEp esC.g
    have hS_ep : esC.g.epoch (Party.senderOf M) = M := hS.epoch_S
    rcases party_cases_of_epoch M P with hP | hP
    · have hsM : P.sendsIn (esC.g.epoch P) = true := by rw [hP, hS_ep]; exact sendsIn_senderOf M
      simp [hsM] at hsend0
    · have hsM : P.sendsIn (esC.g.epoch P + 1) = false := by rw [hP, hR]; exact sendsIn_receiverOf M
      simp [hsM] at hsend

private theorem Sync.root_senderOf_max {prng : PRFPRNG KR Sig I K} {Δcka : ℕ} {mo : Mode}
    {esC : ESC} {sc : SC} {esP : ESP} {sp : SP} (hS : Sync prng Δcka mo esC sc esP sp)
    (P : Party) (hsend : P.sendsIn (esC.g.epoch P + 1) = true) :
    (esC.g.st (Party.senderOf (maxEp esC.g))).root = (esC.g.st P).root := by
  have hroot0 := (hS.ping_pong_synced P hsend).2.2
  rcases party_eq_or_eq_other (Party.senderOf (maxEp esC.g)) P with hEq | hEq <;>
    simp [hEq, hroot0]

@[expose] def epMgmtNew {St Msg C : Type} (g : GameState St Msg C) (Δ : ℕ) (P : Party)
    (bad : Bool) : GameState St Msg C :=
  let s₁ := if bad && !(g.safeCh Δ P) then g.leak (g.epoch P + 1) else g
  { s₁ with epoch := update s₁.epoch P (s₁.epoch P + 1), idx := update s₁.idx P 0 }

theorem epMgmt_eq_epMgmtNew {St Msg C : Type} (g : GameState St Msg C) (Δ qep : ℕ)
    (P : Party) (bad : Bool) (hsend : P.sendsIn (g.epoch P + 1) = true)
    (hqep : ¬ qep < g.epoch P + 1) : g.epMgmt Δ qep P bad = some (epMgmtNew g Δ P bad) := by
  simp [epMgmt, epMgmtNew, hsend, show ¬ qep ≤ g.epoch P by omega]

theorem eraseSt_epMgmtNew {St₁ St₂ Msg C : Type} [DecidableEq Msg] [DecidableEq C]
    {g₁ : GameState St₁ Msg C} {g₂ : GameState St₂ Msg C}
    (h : eraseSt g₁ = eraseSt g₂) (Δ : ℕ) (P : Party) (bad : Bool) :
    eraseSt (epMgmtNew g₁ Δ P bad) = eraseSt (epMgmtNew g₂ Δ P bad) := by
  dsimp only [epMgmtNew]; rw [eraseSt_safeCh h Δ P, eraseSt_epoch h]
  split <;> [erase_eq h [leak]; erase_eq h []]

@[simp] theorem epMgmtNew_st {St Msg C : Type} (g : GameState St Msg C) (Δ : ℕ) (P : Party)
    (bad : Bool) : (epMgmtNew g Δ P bad).st = g.st := by simp [epMgmtNew, leak]; split <;> rfl

@[simp] theorem epMgmtNew_epoch {St Msg C : Type} (g : GameState St Msg C) (Δ : ℕ) (P : Party)
    (bad : Bool) : (epMgmtNew g Δ P bad).epoch = update g.epoch P (g.epoch P + 1) := by
  have h : (if bad && !(g.safeCh Δ P) then g.leak (g.epoch P + 1) else g).epoch = g.epoch := by split <;> rfl
  dsimp only [epMgmtNew]; rw [h]

@[simp] theorem epMgmtNew_idx_self {St Msg C : Type} (g : GameState St Msg C) (Δ : ℕ)
    (P : Party) (bad : Bool) : (epMgmtNew g Δ P bad).idx P = 0 := by simp [epMgmtNew]

@[simp] theorem epMgmtNew_trans {St Msg C : Type} (g : GameState St Msg C) (Δ : ℕ) (P : Party)
    (bad : Bool) : (epMgmtNew g Δ P bad).trans = g.trans := by simp [epMgmtNew, leak]; split <;> rfl

theorem comp_inv_epMgmtNew {St Msg C : Type} (g : GameState St Msg C) (Δ : ℕ) (P : Party)
    (bad : Bool) (hcomp : ∀ pos ∈ g.comp, healedBy g.tL Δ pos.epoch = false) :
    ∀ pos ∈ (epMgmtNew g Δ P bad).comp, healedBy (epMgmtNew g Δ P bad).tL Δ pos.epoch = false := by
  intro pos hpos; dsimp only [epMgmtNew] at hpos ⊢; split at hpos
  · rename_i hc; simp only [hc, ↓reduceIte, leak] at hpos ⊢
    exact healedBy_leak_false g.tL (g.epoch P + 1) Δ pos.epoch (hcomp pos hpos)
  · rename_i hc; simp only [hc, ↓reduceIte] at hpos ⊢; exact hcomp pos hpos

theorem max_epoch_update_succ {ep : Party → ℕ} {P : Party} (hO : ep P.other = ep P) :
    max (update ep P (ep P + 1) .A) (update ep P (ep P + 1) .B) = ep P + 1 := by
  cases P <;> simp [Party.other] at hO ⊢ <;> omega

theorem Sync.record_new_epoch {prng : PRFPRNG KR Sig I K} {Δcka : ℕ} {mo : Mode}
    {esC : ESC} {sc : SC} {esP : ESP} {sp : SP} (hS : Sync prng Δcka mo esC sc esP sp)
    (P : Party) (bad : Bool) (γP' : Γ) (Tm : T) (Im : I) (v' : SS) (m_msg : M) (e : E)
    (sc' : SC) (sp' : SP) (hsend : P.sendsIn (esC.g.epoch P + 1) = true)
    (hb_sc' : sc'.b = true) (hb_sp' : sp'.b = false)
    (hcka' : CKAPost Δcka mo esC esP P γP' Tm sc')
    (hprng_before : esC.g.epoch P + 1 < mo.tStar →
      (mo.tL.isSome && decide (esC.g.epoch P + 1 < mo.tH)) = true →
      sp'.σ = (prng.up (esC.g.st P).root Im).1 ∧ sp'.corr = true ∧ sp'.prng = false ∧ sp'.prf = false)
    (hprng_after : esC.g.epoch P + 1 < mo.tStar →
      (mo.tL.isSome && decide (esC.g.epoch P + 1 < mo.tH)) = false →
      sp'.σ = (prng.up (esC.g.st P).root Im).1 ∧ sp'.corr = false ∧ sp'.prng = false ∧
      (esC.g.epoch P + 1 + 1 < mo.tStar → sp'.prf = false))
    (hprng_at : esC.g.epoch P + 1 = mo.tStar →
      (mo.tL.isSome && decide (mo.tStar = mo.tH)) = false →
      sp'.σ = (esC.g.st P).root ∧ sp'.corr = false ∧ sp'.prng = false) :
    let m := esC.g.epoch P + 1
    let p := prng.up (esC.g.st P).root Im
    let σP' := if knownRoot mo m then some p.1 else none
    let stC' : VPc :=
      { esC.g.st P with
        tcur := m, γ := if localCKA mo Δcka m then some γP' else none,
        curCkaMsg := some Tm, root := p.1, vS := some v' }
    let stP' : VPp :=
      { esP.g.st P with tcur := m, γ := γP', curCkaMsg := some Tm, root := σP', vS := some v' }
    let c : Header T × E := ((m, some Tm), e)
    let rcd : Rec := ⟨⟨P, m, 1⟩, m_msg, c⟩
    let gC₁ := epMgmtNew esC.g (2 + Δcka) P bad
    let gP₁ := epMgmtNew esP.g (2 + Δcka) P bad
    Sync prng Δcka mo
      { esC with g := gC₁.record (2 + Δcka) P stC' rcd false,
                 h := { cache := update esC.h.cache m (some (Tm, Im)) } } sc'
      { esP with g := gP₁.record (2 + Δcka) P stP' rcd false,
                 h := { cache := update esP.h.cache m (some (Tm, σP', p.2)) } } sp' := by
  intro m p σP' stC' stP' c rcd gC₁ gP₁
  obtain ⟨hO_ep, hmax0, hroot0⟩ := hS.ping_pong_synced P hsend
  have hP_sender : P = Party.senderOf m := eq_senderOf_of_sendsIn hsend
  have hO_recv : P.other = Party.receiverOf m := by rw [hP_sender, senderOf_other]
  have hep_eq := eraseSt_epoch hS.g_eq; have hmax_m := max_epoch_update_succ hO_ep
  have hgC₁ : gC₁.epoch = update esC.g.epoch P m := epMgmtNew_epoch esC.g (2 + Δcka) P bad
  have hgC₁_st : gC₁.st = esC.g.st := epMgmtNew_st esC.g (2 + Δcka) P bad
  have hgP₁_st : gP₁.st = esP.g.st := epMgmtNew_st esP.g (2 + Δcka) P bad
  have hloc_prev : localCKA mo Δcka m = false → localCKA mo Δcka (esC.g.epoch P) = false := fun h => by
    cases h0 : localCKA mo Δcka (esC.g.epoch P) with
    | false => rfl
    | true => have := localCKA_mono mo Δcka h0 (Nat.le_succ _); simp [m, this] at h
  refine { hS with
    b_C := hb_sc', b_P := hb_sp'
    g_eq := eraseSt_record (eraseSt_epMgmtNew hS.g_eq (2 + Δcka) P bad) (2 + Δcka) P stP' stC' rcd false
    id_C := by qupd P [hgC₁_st, stC', record, hS.id_C]
    id_P := by qupd P [hgP₁_st, stP', record, hS.id_P]
    tcur_C := by qupd P [hgC₁, hgC₁_st, stC', m, record, hS.tcur_C]
    tcur_P := by qupd P [hgC₁, hgP₁_st, stP', m, hep_eq, record, hS.tcur_P]
    vS_eq := by qupd P [hgC₁_st, hgP₁_st, stC', stP', record, hS.vS_eq]
    vR_eq := by qupd P [hgC₁_st, hgP₁_st, stC', stP', record, hS.vR_eq]
    Tcur_eq := by qupd P [hgC₁_st, hgP₁_st, stC', stP', record, hS.Tcur_eq]
    γ_C := by qupd P [hgC₁, hgC₁_st, hgP₁_st, stC', stP', m, record, hS.γ_C]
    root_P := by qupd P [hgC₁, hgC₁_st, hgP₁_st, stC', stP', σP', m, record, hS.root_P]
    cka_st := fun Q hloc => by
      dsimp only [record] at hloc ⊢; rw [hgC₁] at hloc ⊢
      have hloc0 : localCKA mo Δcka (esC.g.epoch P) = false := by
        rcases party_eq_or_eq_other Q P with hQ | hQ <;> rw [hQ] at hloc
        · simp only [update_self, update_of_ne (Party.other_ne P), hO_ep] at hloc; exact hloc.elim hloc_prev id
        · simp only [Party.other_other, update_self, update_of_ne (Party.other_ne P), hO_ep] at hloc
          exact hloc.elim id hloc_prev
      obtain ⟨h1, h2, h3, h4, _⟩ := hcka' hloc0
      rcases party_eq_or_eq_other Q P with rfl | hQ
      · simp [hgP₁_st, stP', record, h1, h2, m]
      · rw [hQ]; simp [hgP₁_st, stP', record, Party.other_ne, h3, h4, hO_ep]
    trans_inv := fun r hr => by
      dsimp only [record] at hr ⊢; rw [hgC₁, hgC₁_st]; rw [epMgmtNew_trans] at hr
      rcases List.mem_cons.mp hr with rfl | hr'
      · exact ⟨rfl, by simp [rcd, m, hsend], by simp [rcd, m], fun _ => by simp [rcd, c, stC']⟩
      · obtain ⟨h1, h2, h3, h4⟩ := hS.trans_inv r hr'
        refine ⟨h1, h2, ?_, fun hep => ?_⟩
        · rcases party_eq_or_eq_other r.pos.sender P with hEq | hEq
          · rw [hEq] at h3 ⊢; simp [m]; omega
          · rw [hEq] at h3 ⊢; simp [Party.other_ne, h3]
        · rcases party_eq_or_eq_other r.pos.sender P with hEq | hEq
          · rw [hEq] at h3 hep; simp only [update_self] at hep; omega
          · rw [hEq, update_of_ne (Party.other_ne P), ← hEq]
            exact h4 (by rw [hEq] at hep ⊢; simpa [Party.other_ne] using hep)
    comp_inv := comp_inv_record gC₁ (2 + Δcka) P stC' rcd false (by simp [gC₁, rcd, m])
      (comp_inv_epMgmtNew esC.g (2 + Δcka) P bad hS.comp_inv)
    epoch_S := by dsimp only [record]; rw [hgC₁, hmax_m, ← hP_sender]; simp [m]
    cache_gt := fun t ht => by
      dsimp only [record] at ht ⊢; rw [hgC₁, hmax_m] at ht
      simp [update_of_ne (show t ≠ m by omega), hS.cache_gt t (by omega)]
    ping_pong := by
      dsimp only [record]; rw [hgC₁, hgC₁_st, hgP₁_st, hmax_m]; right
      refine ⟨by omega, by rw [← hO_recv]; simp [Party.other_ne, hO_ep, m], Tm, Im, by simp [m],
        by rw [← hP_sender]; simp [stC'],
        by rw [← hP_sender, ← hO_recv]; simp [stC', Party.other_ne, hroot0, p],
        by rw [← hP_sender, ← hO_recv]; simp [stP', Party.other_ne, hroot0, p, m],
        fun hloc => (hcka' (by simpa [m] using hloc)).2.2.2.2⟩
    prng_before_tH := by dsimp only [record]; rw [hgC₁, hgC₁_st, hmax_m, ← hP_sender]; simpa [stC', p] using hprng_before
    prng_after_tH := by dsimp only [record]; rw [hgC₁, hgC₁_st, hmax_m, ← hP_sender]; simpa [stC', p] using hprng_after
    prng_at_tStar := by
      dsimp only [record]; rw [hgC₁, hgC₁_st, hmax_m]; intro hm _ hnot_eq
      rw [show Party.receiverOf mo.tStar = P.other by rw [← hm, hO_recv]]
      simp only [update_of_ne (Party.other_ne P), hroot0]; exact hprng_at hm hnot_eq }

@[expose] def postSendC (P : Party) (m_msg : M) (bad : Bool) (esC : ESC)
    (res : Option (Option Γ × T × Sig × SS) × CKAState T I) : Option (Header T × E) × ESC :=
  match res.1 with
  | none => (none, { esC with h := res.2, abort := true })
  | some (γ', Tm, σ', ss) =>
    let m := esC.g.epoch P + 1; let h : Header T := (m, some Tm); let fe := fs.send ss h m_msg
    let stC' : VPc := { esC.g.st P with tcur := m, γ := γ', curCkaMsg := some Tm, root := σ', vS := some fe.1 }
    let gC₁ := epMgmtNew esC.g (2 + Δcka) P bad
    (some (h, fe.2), { esC with g := gC₁.record (2 + Δcka) P stC' ⟨⟨P, m, 1⟩, m_msg, (h, fe.2)⟩ false, h := res.2 })

@[expose] def postSendP (P : Party) (m_msg : M) (bad : Bool) (esP : ESP)
    (res : Option (Γ × T × Option Sig × SS) × PRNGState T Sig K) : Option (Header T × E) × ESP :=
  match res.1 with
  | none => (none, { esP with h := res.2, abort := true })
  | some (γ', Tm, σ', ss) =>
    let m := esP.g.epoch P + 1; let h : Header T := (m, some Tm); let fe := fs.send ss h m_msg
    let stP' : VPp := { esP.g.st P with tcur := m, γ := γ', curCkaMsg := some Tm, root := σ', vS := some fe.1 }
    let gP₁ := epMgmtNew esP.g (2 + Δcka) P bad
    (some (h, fe.2), { esP with g := gP₁.record (2 + Δcka) P stP' ⟨⟨P, m, 1⟩, m_msg, (h, fe.2)⟩ false, h := res.2 })

local notation "postC" => postSendC fs Δcka
local notation "postP" => postSendP fs Δcka

private theorem stepC_transmit_new (mo : Mode) (P : Party) (m_msg : M) (r : Option CCoins)
    (esC : ESC) (sc : SC) (hab : esC.abort = false) (hwin : esC.g.win = false)
    (hid : (esC.g.st P).id = P) (htcur : (esC.g.st P).tcur = esC.g.epoch P)
    (hsend : P.sendsIn (esC.g.epoch P + 1) = true) (hqep : ¬ qep < esC.g.epoch P + 1)
    (hdoom : mo.policy.leakDoom esC.g (epMgmtNew esC.g (2 + Δcka) P r.isSome) = false) :
    stepC' mo (.inr (.inl (.inl (.inl (.inl (P, m_msg, r)))))) esC sc =
      (simulateQ (cI mo.tH) (((HkC mo).startSend (epMgmtNew esC.g (2 + Δcka) P r.isSome)
        P (esC.g.epoch P + 1) (esC.g.st P).γ (esC.g.st P).root r).run esC.h)).run sc >>=
        fun out => pure (postC P m_msg r.isSome esC out.1, out.2) := by
  have hep := epMgmt_eq_epMgmtNew esC.g (2 + Δcka) qep P r.isSome hsend hqep
  simp only [stepC, implE, QueryImpl.add_apply, transmitE, hab, hwin, Bool.or_self, Bool.false_eq_true,
    ↓reduceIte, hep, hdoom, vSend, epMgmtNew_st, hid, htcur, hsend, run_liftH, StateT.run_bind,
    StateT.run_get, pure_bind, bind_assoc, simulateQ_bind]
  congr 1; funext ⟨⟨ans, h'⟩, sc'⟩
  rcases ans with _ | ⟨γ', Tm, σ', ss⟩
  · simp [postSendC, abortE, StateT.run_modify, simulateQ_pure, StateT.run_pure]
  · simp [postSendC, FSAEADScheme.send, hid, hab, StateT.run_modify, StateT.run_pure, simulateQ_pure, epMgmtNew_st, htcur]

theorem stepP_transmit_new (mo : Mode) (P : Party) (m_msg : M) (r : Option CCoins)
    (esP : ESP) (sp : SP) (hab : esP.abort = false) (hwin : esP.g.win = false)
    (hid : (esP.g.st P).id = P) (htcur : (esP.g.st P).tcur = esP.g.epoch P)
    (hsend : P.sendsIn (esP.g.epoch P + 1) = true) (hqep : ¬ qep < esP.g.epoch P + 1)
    (hdoom : mo.policy.leakDoom esP.g (epMgmtNew esP.g (2 + Δcka) P r.isSome) = false) :
    stepP' mo (.inr (.inl (.inl (.inl (.inl (P, m_msg, r)))))) esP sp =
      (simulateQ pI (((HkP mo).startSend (epMgmtNew esP.g (2 + Δcka) P r.isSome)
        P (esP.g.epoch P + 1) (esP.g.st P).γ (esP.g.st P).root r).run esP.h)).run sp >>=
        fun out => pure (postP P m_msg r.isSome esP out.1, out.2) := by
  have hep := epMgmt_eq_epMgmtNew esP.g (2 + Δcka) qep P r.isSome hsend hqep
  simp only [stepP, implE, QueryImpl.add_apply, transmitE, hab, hwin, Bool.or_self, Bool.false_eq_true,
    ↓reduceIte, hep, hdoom, vSend, epMgmtNew_st, hid, htcur, hsend, run_liftH, StateT.run_bind,
    StateT.run_get, pure_bind, bind_assoc, simulateQ_bind]
  congr 1; funext ⟨⟨ans, h'⟩, sp'⟩
  rcases ans with _ | ⟨γ', Tm, σ', ss⟩
  · simp [postSendP, abortE, StateT.run_modify, simulateQ_pure, StateT.run_pure]
  · simp [postSendP, FSAEADScheme.send, hid, hab, StateT.run_modify, StateT.run_pure, simulateQ_pure, epMgmtNew_st, htcur]

theorem tH_le_tStar_of_validGuess (mo : Mode) (Δcka : ℕ)
    (hvalid : lastLeakGuessAdmissible (2 + Δcka) mo.tL mo.tStar = true)
    (htL : mo.tL.isSome = true) : mo.tH + Δcka ≤ mo.tStar := by
  cases h : mo.tL with
  | none => simp [h] at htL
  | some l => simp only [lastLeakGuessAdmissible, healedBy, h, decide_eq_true_eq, Mode.tH, healEpoch] at hvalid ⊢; omega

theorem ih_postSend_new (mo : Mode) (P : Party) (m_msg : M) (bad : Bool)
    (contL : KContL (Option (Header T × E))) (contR : KContR (Option (Header T × E)))
    {esC : ESC} {sc : SC} {esP : ESP} {sp : SP} (hS : S10 mo esC sc esP sp)
    (ih : IH10 mo contL contR) (γP' : Γ) (Tm : T) (Im : I) (sc' : SC) (sp' : SP)
    (hsend : P.sendsIn (esC.g.epoch P + 1) = true) (hb_sc' : sc'.b = true) (hb_sp' : sp'.b = false)
    (hcka' : CKAPost Δcka mo esC esP P γP' Tm sc')
    (hprng_before : esC.g.epoch P + 1 < mo.tStar →
      (mo.tL.isSome && decide (esC.g.epoch P + 1 < mo.tH)) = true →
      sp'.σ = (prng.up (esC.g.st P).root Im).1 ∧ sp'.corr = true ∧ sp'.prng = false ∧ sp'.prf = false)
    (hprng_after : esC.g.epoch P + 1 < mo.tStar →
      (mo.tL.isSome && decide (esC.g.epoch P + 1 < mo.tH)) = false →
      sp'.σ = (prng.up (esC.g.st P).root Im).1 ∧ sp'.corr = false ∧ sp'.prng = false ∧
      (esC.g.epoch P + 1 + 1 < mo.tStar → sp'.prf = false))
    (hprng_at : esC.g.epoch P + 1 = mo.tStar →
      (mo.tL.isSome && decide (mo.tStar = mo.tH)) = false →
      sp'.σ = (esC.g.st P).root ∧ sp'.corr = false ∧ sp'.prng = false) :
    let m := esC.g.epoch P + 1
    let p := prng.up (esC.g.st P).root Im
    let σP' := if knownRoot mo m then some p.1 else none
    let resC : Option (Option Γ × T × Sig × SS) × CKAState T I :=
      (some (if localCKA mo Δcka m then some γP' else none, Tm, p.1, fs.initSender p.2),
        { cache := update esC.h.cache m (some (Tm, Im)) })
    let resP : Option (Γ × T × Option Sig × SS) × PRNGState T Sig K :=
      (some (γP', Tm, σP', fs.initSender p.2), { cache := update esP.h.cache m (some (Tm, σP', p.2)) })
    let outC := postC P m_msg bad esC resC
    let outP := postP P m_msg bad esP resP
    𝒟[contL outC.1 outC.2 sc'] {true} ≤ 𝒟[contR outP.1 outP.2 sp'] {true} := by
  intro m p σP' resC resP outC outP
  have hepP := congrFun (eraseSt_epoch hS.g_eq) P
  let fe := fs.send (fs.initSender p.2) (m, some Tm) m_msg
  have hS' := hS.record_new_epoch P bad γP' Tm Im fe.1 m_msg fe.2 sc' sp' hsend hb_sc' hb_sp'
    hcka' hprng_before hprng_after hprng_at
  dsimp only [outC, outP, resC, resP, postSendC, postSendP]; simp only [hepP, m]
  exact ih (some ((m, some Tm), fe.2)) hS'

theorem simulateQ_liftM_unif {ι : Type} {tspec : OracleSpec.{0, 0} ι} {S α : Type}
    (impl : QueryImpl tspec (StateT S ProbComp)) (mx : ProbComp α) :
    simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT S ProbComp) + impl)
      (liftM mx : TComp tspec α) = StateT.lift mx := by
  ext st
  change (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT S ProbComp) + impl)
    (liftM mx : TComp tspec α)).run st = (mx >>= fun a => pure (a, st))
  rw [← liftComp_eq_liftM]
  induction mx using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t r ih =>
    rw [liftComp_bind, liftComp_liftM_query]
    have hq : (liftM (OracleSpec.query t) : TComp tspec _) =
        (liftM (OracleSpec.query (spec := unifSpec + tspec) (.inl t)) : TComp tspec _) := rfl
    have hrun :
        ((liftM ((QueryImpl.liftTarget (StateT S ProbComp) (QueryImpl.ofLift unifSpec ProbComp) + impl)
          (.inl t)) : StateT S ProbComp (unifSpec.Range t))).run st =
        ((liftM (OracleSpec.query t) : ProbComp _) >>= fun u => pure (u, st)) := rfl
    rw [hq, simulateQ_query_bind]
    simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, StateT.run_bind]
    rw [hrun]; simp only [bind_assoc, pure_bind, ih]

@[simp] theorem simulateQ_sampleT_cImpl (tH : ℕ) (α : Type) [SampleableType α] :
    simulateQ (cI tH) (sampleT α) = StateT.lift ($ᵗ α : ProbComp α) := simulateQ_liftM_unif _ _

@[simp] theorem simulateQ_sampleT_pImpl (α : Type) [SampleableType α] :
    simulateQ pI (sampleT α) = StateT.lift ($ᵗ α : ProbComp α) := simulateQ_liftM_unif _ _

@[expose] def startSendP_body (mo : Mode) (m : ℕ) (γ : Γ) (σv : Option Sig) (coins : CCoins) :
    HM (PRFPRNG.spec Sig I K) (PRNGState T Sig K) (Option (Γ × T × Option Sig × SS)) := do
  let c := cka.send γ coins
  match ← rootPRNG prng mo m c.2.2 σv with
  | none => return none
  | some (σ', k) =>
    modify fun s => { s with cache := update s.cache m (some (c.2.1, σ', k)) }
    return some (c.1, c.2.1, σ', fs.initSender k)

local notation "sPB" => startSendP_body cka prng fs

theorem startSendP_some_eq (mo : Mode) (ctx : CtxP) (P : Party) (m : ℕ) (γ : Γ) (σv : Option Sig)
    (coins : CCoins) (h : PRNGState T Sig K) :
    (((HkP mo).startSend ctx P m γ σv (some coins)).run h) = (sPB mo m γ σv coins).run h := rfl

theorem startSendP_none_eq (mo : Mode) (ctx : CtxP) (P : Party) (m : ℕ) (γ : Γ) (σv : Option Sig)
    (h : PRNGState T Sig K) (sp : SP) :
    (simulateQ pI (((HkP mo).startSend ctx P m γ σv none).run h)).run sp =
      ($ᵗ CCoins : ProbComp CCoins) >>= fun coins => (simulateQ pI ((sPB mo m γ σv coins).run h)).run sp := by
  change (simulateQ pI ((StateT.lift (sampleT CCoins) >>= fun coins => sPB mo m γ σv coins).run h)).run sp = _
  simp [StateT.lift, StateT.run_bind, simulateQ_bind, map_eq_bind_pure_comp, bind_assoc]

private abbrev PRNGPost (mo : Mode) (m : ℕ) (σ₀ : Sig) (I₁ : I) (sp' : SP) : Prop :=
  sp'.b = false ∧
  (m < mo.tStar → (mo.tL.isSome && decide (m < mo.tH)) = true →
    sp'.σ = (prng.up σ₀ I₁).1 ∧ sp'.corr = true ∧ sp'.prng = false ∧ sp'.prf = false) ∧
  (m < mo.tStar → (mo.tL.isSome && decide (m < mo.tH)) = false →
    sp'.σ = (prng.up σ₀ I₁).1 ∧ sp'.corr = false ∧ sp'.prng = false ∧ (m + 1 < mo.tStar → sp'.prf = false)) ∧
  (m = mo.tStar → (mo.tL.isSome && decide (mo.tStar = mo.tH)) = false →
    sp'.σ = σ₀ ∧ sp'.corr = false ∧ sp'.prng = false)

theorem startSendP_coins_le (mo : Mode)
    (hvalid : lastLeakGuessAdmissible (2 + Δcka) mo.tL mo.tStar = true)
    (P : Party) (m_msg : M) (bad : Bool)
    (contL : KContL (Option (Header T × E))) (contR : KContR (Option (Header T × E)))
    {esC : ESC} {sc : SC} {esP : ESP} {sp : SP} (hS : S10 mo esC sc esP sp)
    (ih : IH10 mo contL contR) (coins : CCoins) (sc' : SC)
    (hsend : P.sendsIn (esC.g.epoch P + 1) = true)
    (hnot_tH : (mo.tL.isSome && decide (esC.g.epoch P + 1 = mo.tH)) = false)
    (hb_sc' : sc'.b = true)
    (hcka' : CKAPost Δcka mo esC esP P (cka.send (esP.g.st P).γ coins).1 (cka.send (esP.g.st P).γ coins).2.1 sc') :
    let m := esC.g.epoch P + 1
    let c_cka := cka.send (esP.g.st P).γ coins
    let p := prng.up (esC.g.st P).root c_cka.2.2
    let resC : Option (Option Γ × T × Sig × SS) × CKAState T I :=
      (some (if localCKA mo Δcka m then some c_cka.1 else none, c_cka.2.1, p.1, fs.initSender p.2),
        { cache := update esC.h.cache m (some (c_cka.2.1, c_cka.2.2)) })
    let outC := postC P m_msg bad esC resC
    𝒟[contL outC.1 outC.2 sc'] {true} ≤
      𝒟[(simulateQ pI ((sPB mo m (esP.g.st P).γ (esP.g.st P).root coins).run esP.h)).run sp >>=
        fun out => let outP := postP P m_msg bad esP out.1; contR outP.1 outP.2 out.2] {true} := by
  intro m c_cka p resC outC
  obtain ⟨hO_ep, hmax0, hroot0⟩ := hS.ping_pong_synced P hsend
  have hroot_max := hS.root_senderOf_max P hsend
  let σP' := if knownRoot mo m then some p.1 else none
  let resP : Option (Γ × T × Option Sig × SS) × PRNGState T Sig K :=
    (some (c_cka.1, c_cka.2.1, σP', fs.initSender p.2), { cache := update esP.h.cache m (some (c_cka.2.1, σP', p.2)) })
  suffices ∃ sp',
      (simulateQ pI ((sPB mo m (esP.g.st P).γ (esP.g.st P).root coins).run esP.h)).run sp = pure (resP, sp') ∧
      PRNGPost prng mo m (esC.g.st P).root c_cka.2.2 sp' by
    rcases this with ⟨sp', hP, hb, h1, h2, h3⟩; rw [hP, pure_bind]
    exact ih_postSend_new prng fs Δcka mo P m_msg bad contL contR hS ih c_cka.1 c_cka.2.1 c_cka.2.2
      sc' sp' hsend hb_sc' hb hcka' h1 h2 h3
  by_cases hgt_star : mo.tStar < m
  · have hkr0 : knownRoot mo (esC.g.epoch P) = true := by simp [knownRoot, show mo.tStar ≤ esC.g.epoch P by omega]
    have hkr_m : knownRoot mo m = true := by simp [knownRoot, show mo.tStar ≤ m by omega]
    have hrootP0 : (esP.g.st P).root = some (esC.g.st P).root := by simp [hS.root_P P, hkr0]
    exact ⟨sp, by prng_run [startSendP_body, hgt_star, hrootP0, hkr_m, c_cka, p, σP', resP],
      hS.b_P, fun h => by omega, fun h => by omega, fun h => by omega⟩
  · by_cases heq_star : m = mo.tStar
    · have hkr_m : knownRoot mo m = true := by simp [knownRoot, heq_star]
      have hnot_lt0 : (mo.tL.isSome && decide (maxEp esC.g < mo.tH)) = false := by
        rw [hmax0]; cases htL : mo.tL with
        | none => simp
        | some l =>
          have := tH_le_tStar_of_validGuess mo Δcka hvalid (by simp [htL])
          simp only [htL, Option.isSome_some, Bool.true_and, decide_eq_false_iff_not] at hnot_tH ⊢; omega
      obtain ⟨hσ, hcorr, hprng, _⟩ := hS.prng_after_tH (by omega) hnot_lt0; rw [hroot_max] at hσ
      have hnot_tH_star : ¬(mo.tL.isSome = true ∧ mo.tStar = mo.tH) := by
        rw [← heq_star]; simpa [m, Bool.and_eq_false_iff, decide_eq_false_iff_not] using hnot_tH
      exact ⟨{ sp with prf := true },
        by dsimp only [resP, σP']; rw [hkr_m]; prng_run [startSendP_body, hgt_star, heq_star, hnot_tH_star, hcorr, hprng, hS.b_P, hσ, c_cka, p],
        hS.b_P, fun h => by omega, fun h => by omega, fun _ _ => ⟨hσ, hcorr, hprng⟩⟩
    · have hlt0 : maxEp esC.g < mo.tStar := by omega
      by_cases hlt_tH : (mo.tL.isSome && decide (m < mo.tH)) = true
      · have hkr_m : knownRoot mo m = true := by simp [knownRoot, hlt_tH]
        have hlt_tH0 : (mo.tL.isSome && decide (maxEp esC.g < mo.tH)) = true := by
          rw [hmax0]; simp only [Bool.and_eq_true, decide_eq_true_eq] at hlt_tH ⊢; exact ⟨hlt_tH.1, by omega⟩
        obtain ⟨hσ, hcorr, hprng, hprf⟩ := hS.prng_before_tH hlt0 hlt_tH0; rw [hroot_max] at hσ
        exact ⟨{ sp with σ := p.1, corr := true },
          by prng_run [startSendP_body, hgt_star, heq_star,
            show (mo.tL.isSome && (m = mo.tH)) = false by simpa [m] using hnot_tH,
            show (mo.tL.isSome && (m < mo.tH)) = true by simpa [m] using hlt_tH,
            hcorr, hprng, hprf, hσ, hkr_m, c_cka, p, σP', resP],
          hS.b_P, fun _ _ => ⟨rfl, rfl, hprng, hprf⟩, fun _ h => by simp [m, hlt_tH] at h, fun h => by omega⟩
      · simp only [Bool.not_eq_true] at hlt_tH
        have hkr_m : knownRoot mo m = false := by simp [knownRoot, hlt_tH, show ¬ mo.tStar ≤ m by omega]
        have hlt_tH0 : (mo.tL.isSome && decide (maxEp esC.g < mo.tH)) = false := by
          rw [hmax0]; cases htL : mo.tL with
          | none => simp
          | some l => simp only [htL, Option.isSome_some, Bool.true_and, decide_eq_false_iff_not] at hnot_tH hlt_tH ⊢; omega
        obtain ⟨hσ, hcorr, hprng, hprf0⟩ := hS.prng_after_tH hlt0 hlt_tH0
        rw [hroot_max] at hσ; have hprf := hprf0 (by omega)
        exact ⟨{ sp with σ := p.1, corr := false },
          by prng_run [startSendP_body, hgt_star, heq_star,
            show (mo.tL.isSome && (m = mo.tH)) = false by simpa [m] using hnot_tH,
            show (mo.tL.isSome && (m < mo.tH)) = false by simpa [m] using hlt_tH,
            hcorr, hprng, hprf, hσ, hkr_m, c_cka, p, σP', resP],
          hS.b_P, fun _ h => by simp [m, hlt_tH] at h, fun _ _ => ⟨rfl, rfl, hprng, fun _ => hprf⟩, fun h => by omega⟩

theorem startSendP_chall_le (mo : Mode)
    (hvalid : lastLeakGuessAdmissible (2 + Δcka) mo.tL mo.tStar = true)
    (P : Party) (m_msg : M)
    (contL : KContL (Option (Header T × E))) (contR : KContR (Option (Header T × E)))
    {esC : ESC} {sc : SC} {esP : ESP} {sp : SP} (hS : S10 mo esC sc esP sp)
    (ih : IH10 mo contL contR) (coins : CCoins) (sc' : SC)
    (hsend : P.sendsIn (esC.g.epoch P + 1) = true)
    (htH : (mo.tL.isSome && decide (esC.g.epoch P + 1 = mo.tH)) = true)
    (hb_sc' : sc'.b = true)
    (hcka' : CKAPost Δcka mo esC esP P (cka.send (esP.g.st P).γ coins).1 (cka.send (esP.g.st P).γ coins).2.1 sc') :
    let m := esC.g.epoch P + 1
    let c_cka := cka.send (esP.g.st P).γ coins
    𝒟[($ᵗ I : ProbComp I) >>= fun I₁ =>
        let p := prng.up (esC.g.st P).root I₁
        let resC : Option (Option Γ × T × Sig × SS) × CKAState T I :=
          (some (if localCKA mo Δcka m then some c_cka.1 else none, c_cka.2.1, p.1, fs.initSender p.2),
            { cache := update esC.h.cache m (some (c_cka.2.1, I₁)) })
        let outC := postC P m_msg false esC resC
        contL outC.1 outC.2 sc'] {true} ≤
      𝒟[(simulateQ pI ((sPB mo m (esP.g.st P).γ (esP.g.st P).root coins).run esP.h)).run sp >>=
        fun out => let outP := postP P m_msg false esP out.1; contR outP.1 outP.2 out.2] {true} := by
  intro m c_cka
  obtain ⟨hO_ep, hmax0, hroot0⟩ := hS.ping_pong_synced P hsend
  have hroot_max := hS.root_senderOf_max P hsend
  obtain ⟨htL_some, hm_tH⟩ : mo.tL.isSome = true ∧ m = mo.tH := by simpa [m, Bool.and_eq_true, decide_eq_true_eq] using htH
  have hm_le_star : m ≤ mo.tStar := by have := tH_le_tStar_of_validGuess mo Δcka hvalid htL_some; omega
  have hgt_star : ¬ mo.tStar < m := by omega
  have hlt_tH0 : (mo.tL.isSome && decide (maxEp esC.g < mo.tH)) = true := by
    rw [hmax0]; simp [htL_some, show esC.g.epoch P < mo.tH by omega]
  obtain ⟨hσ, hcorr, hprng, hprf⟩ := hS.prng_before_tH (by omega) hlt_tH0; rw [hroot_max] at hσ
  suffices ∃ (sp_fn : I → SP),
      (simulateQ pI ((sPB mo m (esP.g.st P).γ (esP.g.st P).root coins).run esP.h)).run sp =
        (($ᵗ I : ProbComp I) >>= fun I₁ =>
          let p := prng.up (esC.g.st P).root I₁; let σP' := if knownRoot mo m then some p.1 else none
          pure ((some (c_cka.1, c_cka.2.1, σP', fs.initSender p.2),
            { cache := update esP.h.cache m (some (c_cka.2.1, σP', p.2)) }), sp_fn I₁)) ∧
      ∀ I₁, PRNGPost prng mo m (esC.g.st P).root I₁ (sp_fn I₁) by
    rcases this with ⟨sp_fn, hP, hpost⟩; rw [hP, bind_assoc]
    refine OracleComp.evalDist_bind_apply_mono_of_support _ _ _ (MeasurableSet.singleton true) fun I₁ _ => ?_
    obtain ⟨hb, h1, h2, h3⟩ := hpost I₁; rw [pure_bind]
    exact ih_postSend_new prng fs Δcka mo P m_msg false contL contR hS ih c_cka.1 c_cka.2.1 I₁
      sc' (sp_fn I₁) hsend hb_sc' hb hcka' h1 h2 h3
  by_cases heq_star : m = mo.tStar
  · have hkr_m : knownRoot mo m = true := by simp [knownRoot, heq_star]
    exact ⟨fun I₁ => { sp with σ := (prng.up (esC.g.st P).root I₁).1, corr := true, prng := true },
      by simp only [hkr_m]; prng_run [startSendP_body, hgt_star, heq_star, htL_some, heq_star.symm.trans hm_tH, hcorr, hprng, hprf, hS.b_P, hσ, c_cka],
      fun _ => ⟨hS.b_P, fun h => by omega, fun h => by omega, fun _ h => by simp [← heq_star, m, htL_some, hm_tH] at h⟩⟩
  · have hlt_tH : (mo.tL.isSome && decide (m < mo.tH)) = false := by simp [hm_tH]
    have hkr_m : knownRoot mo m = false := by simp [knownRoot, hlt_tH, show ¬ mo.tStar ≤ m by omega]
    exact ⟨fun I₁ => { sp with σ := (prng.up (esC.g.st P).root I₁).1, corr := false },
      by prng_run [startSendP_body, hgt_star, heq_star, htL_some, ← hm_tH, hcorr, hprng, hprf, hσ, hkr_m, c_cka],
      fun _ => ⟨hS.b_P, fun _ h => by simp [m, hlt_tH] at h,
        fun _ _ => ⟨rfl, rfl, hprng, fun _ => hprf⟩, fun h => by omega⟩⟩

theorem step_transmitE_le (mo : Mode)
    (hvalid : lastLeakGuessAdmissible (2 + Δcka) mo.tL mo.tStar = true)
    (P : Party) (m_msg : M) (r : Option CCoins)
    (contL : KContL (Option (Header T × E))) (contR : KContR (Option (Header T × E)))
    {esC : ESC} {sc : SC} {esP : ESP} {sp : SP} (habort : Hab10 contL)
    (hS : S10 mo esC sc esP sp) (ih : IH10 mo contL contR) :
    𝒟[stepC' mo (.inr (.inl (.inl (.inl (.inl (P, m_msg, r)))))) esC sc >>= fun res =>
        contL res.1.1 res.1.2 res.2] {true} ≤
      𝒟[stepP' mo (.inr (.inl (.inl (.inl (.inl (P, m_msg, r)))))) esP sp >>= fun res =>
        contR res.1.1 res.1.2 res.2] {true} := by
  have hwin := eraseSt_win hS.g_eq; have hepP := congrFun (eraseSt_epoch hS.g_eq) P
  have hidxP := congrFun (eraseSt_idx hS.g_eq) P
  by_cases hwin0 : esC.g.win = true
  · simp [stepC, stepP, implE, transmitE, hS.abort_C, hS.abort_P, hwin, hwin0]; exact ih none hS
  · simp only [Bool.not_eq_true] at hwin0
    by_cases hsend : P.sendsIn (esC.g.epoch P + 1) = true
    · by_cases hqep : qep < esC.g.epoch P + 1
      · have hqep_le : qep ≤ esC.g.epoch P := by omega
        simp [stepC, stepP, implE, transmitE, epMgmt, hS.abort_C, hS.abort_P, hwin, hwin0, hepP, hsend, hqep_le]
        exact ih none hS
      · have hld := eraseSt_leakDoom hS.g_eq (eraseSt_epMgmtNew hS.g_eq (2 + Δcka) P r.isSome) mo.policy
        by_cases hdoom : mo.policy.leakDoom esC.g (epMgmtNew esC.g (2 + Δcka) P r.isSome)
        · srun [stepC, implE, QueryImpl.add_apply, transmitE, abortE, StateT.run_get,
            epMgmt_eq_epMgmtNew esC.g (2 + Δcka) qep P r.isSome hsend hqep, hS.abort_C, hwin0, hdoom,
            Bool.or_self, Bool.false_eq_true, ↓reduceIte]
          exact habort _ rfl
        · simp only [Bool.not_eq_true] at hdoom
          rw [stepC_transmit_new cka prng fs Δcka qep mo P m_msg r esC sc hS.abort_C hwin0
              (hS.id_C P) (hS.tcur_C P) hsend hqep hdoom,
            stepP_transmit_new cka prng fs Δcka qep mo P m_msg r esP sp hS.abort_P (by rw [hwin, hwin0])
              (hS.id_P P) (by rw [hS.tcur_P P, hepP]) (by rw [hepP]; exact hsend)
              (by rw [hepP]; exact hqep) (by rw [hld, hdoom]),
            bind_assoc, bind_assoc]
          let m := esC.g.epoch P + 1
          let mkResC (coins : CCoins) (Ik : I) : Option (Option Γ × T × Sig × SS) × CKAState T I :=
            let c_cka := cka.send (esP.g.st P).γ coins; let p := prng.up (esC.g.st P).root Ik
            (some (if localCKA mo Δcka m then some c_cka.1 else none, c_cka.2.1, p.1, fs.initSender p.2),
              { cache := update esC.h.cache m (some (c_cka.2.1, Ik)) })
          let startC := (simulateQ (cI mo.tH) (((HkC mo).startSend (epMgmtNew esC.g (2 + Δcka) P r.isSome)
            P m (esC.g.st P).γ (esC.g.st P).root r).run esC.h)).run sc
          let scOk (sc_fn : CCoins → SC) := ∀ coins,
            CKAPost Δcka mo esC esP P (cka.send (esP.g.st P).γ coins).1 (cka.send (esP.g.st P).γ coins).2.1 (sc_fn coins)
          let stepR := (simulateQ pI (((HkP mo).startSend (epMgmtNew esP.g (2 + Δcka) P r.isSome)
            P (esP.g.epoch P + 1) (esP.g.st P).γ (esP.g.st P).root r).run esP.h)).run sp
          have hcoins : ∀ (sc_fn : CCoins → SC),
              (mo.tL.isSome && decide (esC.g.epoch P + 1 = mo.tH)) = false →
              (∀ coins, (sc_fn coins).b = true) → scOk sc_fn →
              startC = ((match r with | some c => pure c | none => $ᵗ CCoins) >>= fun coins =>
                pure (mkResC coins (cka.send (esP.g.st P).γ coins).2.2, sc_fn coins)) →
              𝒟[startC >>= fun out => pure (postC P m_msg r.isSome esC out.1, out.2) >>= fun res =>
                  contL res.1.1 res.1.2 res.2] {true} ≤
                𝒟[stepR >>= fun out => pure (postP P m_msg r.isSome esP out.1, out.2) >>= fun res =>
                  contR res.1.1 res.1.2 res.2] {true} := by
            intro sc_fn hnot_tH hb_sc hcka hC; dsimp only [stepR]
            cases r with
            | some coins =>
              simp only [Option.isSome_some, pure_bind] at hC ⊢
              rw [hC, pure_bind, hepP, startSendP_some_eq]
              simpa [m, mkResC, pure_bind] using startSendP_coins_le cka prng fs Δcka mo hvalid P m_msg true
                contL contR hS ih coins (sc_fn coins) hsend hnot_tH (hb_sc coins) (hcka coins)
            | none =>
              simp only [Option.isSome_none] at hC ⊢
              rw [hC, hepP, startSendP_none_eq, bind_assoc, bind_assoc]
              refine OracleComp.evalDist_bind_apply_mono_of_support _ _ _ (MeasurableSet.singleton true) fun coins _ => ?_
              rw [pure_bind, pure_bind]
              exact startSendP_coins_le cka prng fs Δcka mo hvalid P m_msg false contL contR hS ih coins
                (sc_fn coins) hsend hnot_tH (hb_sc coins) (hcka coins)
          by_cases hloc : localCKA mo Δcka (esC.g.epoch P)
          · have hloc_m := localCKA_mono mo Δcka hloc (Nat.le_succ _)
            have hnot_tH : (mo.tL.isSome && decide (esC.g.epoch P + 1 = mo.tH)) = false := by
              simp only [localCKA, Bool.or_eq_true, decide_eq_true_eq] at hloc
              rcases hloc with h | h
              · cases h' : mo.tL <;> simp_all
              · simp [show esC.g.epoch P + 1 ≠ mo.tH by omega]
            have hγC : (esC.g.st P).γ = some (esP.g.st P).γ := by simp [hS.γ_C P, hloc]
            exact hcoins (fun _ => sc) hnot_tH (fun _ => hS.b_C) (fun _ h => by simp [hloc] at h) (by
              cases r <;> sim_run [startC, hooksCKA, cacheC, hγC, hloc_m, m, mkResC])
          · simp only [Bool.not_eq_true] at hloc
            have hγC : (esC.g.st P).γ = none := by simp [hS.γ_C P, hloc]
            have htL_none : mo.tL.isNone = false := by simp only [localCKA, Bool.or_eq_false_iff] at hloc; exact hloc.1
            have htL_some : mo.tL.isSome = true := by cases h' : mo.tL <;> simp_all
            obtain ⟨hsc_stP, hsc_epP⟩ := hS.cka_st P (Or.inl hloc)
            obtain ⟨hsc_stO, hsc_epO⟩ := hS.cka_st P.other (Or.inr (by simpa using hloc))
            obtain ⟨hO_ep, _, _⟩ := hS.ping_pong_synced P hsend
            have hcanS : sc.canSend P = true := by simp [CKA.GameState.canSend, hsc_epP, hsc_epO, hO_ep, hsend]
            let scAfter (coins : CCoins) : SC :=
              sc.afterSend P (cka.send (esP.g.st P).γ coins).1 (cka.send (esP.g.st P).γ coins).2.1
            have hsc_after : scOk scAfter := fun coins _ => by
              simp [scAfter, CKA.GameState.afterSend, Party.other_ne, hsc_epP, hsc_stO, hsc_epO, hO_ep]
            cases r with
            | some coins =>
              by_cases hbad_ok : mo.tH < esC.g.epoch P + 1 + 2
              · have hC : startC = pure ((none, esC.h), sc) := by cka_run [startC, hγC, hcanS, hsc_epP, hbad_ok]
                dsimp only [startC, m, Option.isSome] at hC; simp only [Option.isSome_some]; rw [hC, pure_bind, pure_bind]
                exact habort _ rfl
              · have hnot_tH : (mo.tL.isSome && decide (esC.g.epoch P + 1 = mo.tH)) = false := by
                  simp [show esC.g.epoch P + 1 ≠ mo.tH by omega]
                have hfin : ¬ (mo.tH + Δcka ≤ m) := by omega
                have hloc_m : localCKA mo Δcka m = false := by simp [localCKA, htL_none, hfin]
                exact hcoins scAfter hnot_tH (fun _ => hS.b_C) hsc_after (by
                  cka_run [startC, hγC, hcanS, hsc_epP, hsc_stP, hbad_ok, hfin, hloc_m, m, mkResC, scAfter])
            | none =>
              by_cases heq_tH : esC.g.epoch P + 1 = mo.tH
              · have htH : (mo.tL.isSome && decide (esC.g.epoch P + 1 = mo.tH)) = true := by simp [htL_some, heq_tH]
                have hC : startC = ($ᵗ CCoins : ProbComp CCoins) >>= fun coins => ($ᵗ I : ProbComp I) >>= fun I₁ =>
                    pure (mkResC coins I₁, scAfter coins) := by
                  by_cases hΔ : Δcka = 0 <;>
                    cka_run [startC, localCKA, htL_none, hγC, heq_tH, hcanS, hsc_epP, hsc_stP, hS.b_C, hΔ, m, mkResC, scAfter]
                dsimp only [startC, m, Option.isSome] at hC; simp only [Option.isSome_none]
                rw [hC, hepP, startSendP_none_eq, bind_assoc, bind_assoc]
                refine OracleComp.evalDist_bind_apply_mono_of_support _ _ _ (MeasurableSet.singleton true) fun coins _ => ?_
                rw [bind_assoc]
                simpa [pure_bind] using startSendP_chall_le cka prng fs Δcka mo hvalid P m_msg contL contR hS ih coins
                  (scAfter coins) hsend htH hS.b_C (hsc_after coins)
              · have hnot_tH : (mo.tL.isSome && decide (esC.g.epoch P + 1 = mo.tH)) = false := by simp [heq_tH]
                exact hcoins scAfter hnot_tH (fun _ => hS.b_C) hsc_after (by
                  by_cases hfin : mo.tH + Δcka ≤ m
                  · have hloc_m : localCKA mo Δcka m = true := by simp [localCKA, hfin]
                    cka_run [startC, hγC, heq_tH, hcanS, hsc_epP, hsc_stP, hfin, hloc_m, m, mkResC, scAfter]
                  · have hloc_m : localCKA mo Δcka m = false := by simp [localCKA, htL_none, hfin]
                    cka_run [startC, hγC, heq_tH, hcanS, hsc_epP, hsc_stP, hfin, hloc_m, m, mkResC, scAfter])
    · simp only [Bool.not_eq_true] at hsend; have hsend0 := sendsIn_of_succ_false hsend
      srun [stepC, stepP, implE, QueryImpl.add_apply, transmitE, epMgmt, hS.abort_C, hS.abort_P,
        hwin, hwin0, hepP, hsend, Bool.or_self, Bool.false_eq_true, ↓reduceIte, StateT.run_get]
      by_cases hqep : qep < esC.g.epoch P
      · simp [hqep]; exact ih none hS
      · have hld := eraseSt_leakDoom hS.g_eq hS.g_eq mo.policy; simp only [hqep, ↓reduceIte, hld]
        by_cases hdoom : mo.policy.leakDoom esC.g esC.g
        · srun [hdoom, ↓reduceIte, abortE]; exact habort _ rfl
        · srun [hdoom, Bool.false_eq_true, ↓reduceIte, vSend, run_liftH, hS.id_C P, hS.id_P P,
            hS.tcur_C P, hS.tcur_P P, hsend, hS.vS_eq P, hS.Tcur_eq P, hidxP]
          rcases hvS : (esC.g.st P).vS with _ | v
          · have hstC : ({ esC.g.st P with vS := none } : VPc) = esC.g.st P := by
              rcases h : esC.g.st P with ⟨_, _, _, _, _, _, _⟩; rw [h] at hvS; subst hvS; rfl
            have hstP : ({ esP.g.st P with vS := none } : VPp) = esP.g.st P := by
              have hvSP0 := (hS.vS_eq P).trans hvS; rcases h : esP.g.st P with ⟨_, _, _, _, _, _, _⟩
              rw [h] at hvSP0; subst hvSP0; rfl
            have hres := hS.record_same_epoch P none m_msg default hsend0
            rw [hstC, hstP] at hres; simpa [hepP] using ih _ hres
          · srun [hooksCKA_fsSend, hooksPRNG_fsSend]
            simpa [hepP, hS.id_C P, hS.id_P P, hS.tcur_C P, hS.tcur_P P, hS.Tcur_eq P] using
              ih _ (hS.record_same_epoch P (some (fs.send v (esC.g.epoch P, (esC.g.st P).curCkaMsg) m_msg).1)
                m_msg (fs.send v (esC.g.epoch P, (esC.g.st P).curCkaMsg) m_msg).2 hsend0)

end CryptoGames.SM.Construction.AuthL10
