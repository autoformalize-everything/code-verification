/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.SM.Theorem8.Lemma10Aux -- proof-setup: allow-public-import
import VCVio.OracleComp.EvalDist.Measure

/-!
# Proof of Lemma 10 (Theorem 8, Hop H1 → H2)

**Checked by Lean.** Proves ACD19 §5.3.2 Lemma 10 (`lemma10_proof`), bounding the ideal CKA branch
of `redCKAAuth` by the real PRF-PRNG branch of `redPRNGAuth`.
-/

public section

open OracleComp OracleSpec ENNReal

namespace CryptoGames.SM.Construction.AuthL10

open Engine

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {KC Γ CCoins T I : Type} {KR Sig K : Type} {SS RS M E : Type}
  [DecidableEq T] [DecidableEq M] [DecidableEq E] [DecidableEq I] [Inhabited E]
  [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I]
  [SampleableType K]

variable (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
  (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep : ℕ)

local notation "ESC" => EStateC Γ T Sig SS RS M E I
local notation "ESP" => EStateP Γ T Sig SS RS M E K
local notation "SC" => CKA.GameState Γ T
local notation "SP" => PRFPRNG.GameState Sig I K
local notation "PImpl" =>
  QueryImpl.liftTarget (StateT SP ProbComp) (QueryImpl.ofLift unifSpec ProbComp) +
    PRFPRNG.oracleImpl prng
local notation "runL'" => runL cka prng fs Δcka qep
local notation "runR'" => runR cka prng fs Δcka qep
local notation "up0" kr:arg => PRFPRNG.up prng (PRFPRNG.init prng kr) lam
local notation "ckInit" kc:arg => CKA.initState cka kc true
local notation "ckB" tL:arg t:arg A:arg => CKA.branch cka Δcka (healEpoch tL) true (redCKAAuth cka prng fs lam Δcka qep tL t A)
local notation "prB" tL:arg t:arg A:arg => PRFPRNG.branch prng false (redPRNGAuth cka prng fs lam Δcka qep tL t A)
set_option quotPrecheck false in
local notation "pInitRun" tL:arg t:arg kr:arg =>
  StateT.run (simulateQ PImpl (StateT.run (initPRNG cka prng fs lam ⟨true, tL, t⟩) {})) { σ := PRFPRNG.init prng kr, b := false }
set_option quotPrecheck false in
local notation "initPRNGRes" kr:arg σv:arg sp:arg =>
  (($ᵗ KC : ProbComp KC) >>= fun kc =>
    let out := up0 kr
    pure ((some (mkParties (cka.initA kc) (cka.initB kc) σv
      (fs.initSender out.2) (fs.initReceiver out.2)), {}), sp))

private theorem runL_le_runR (mo : Mode) (hauth : mo.auth = true)
    (hvalid : SM.lastLeakGuessAdmissible (2 + Δcka) mo.tL mo.tStar = true)
    (oa : SMComp Γ T Sig SS RS M CCoins E Bool) {esC : ESC} {sc : SC} {esP : ESP} {sp : SP}
    (hS : Sync prng Δcka mo esC sc esP sp) :
    𝒟[runL' mo oa esC sc] {true} ≤ 𝒟[runR' mo oa esP sp] {true} := by
  induction oa using OracleComp.inductionOn generalizing esC sc esP sp with
  | pure _ => rw [runL_pure, runR_pure, hS.authOut_eq]
  | query_bind q k ih =>
    rw [runL_query_bind, runR_query_bind]
    let kL := fun u => runL' mo (k u); let kR := fun u => runR' mo (k u)
    let ab {α : Type} (f : Option α → SMComp Γ T Sig SS RS M CCoins E Bool) :=
      fun {esC' : ESC} {sc' : SC} (rhs : ℝ≥0∞) (h : esC'.abort = true) =>
        runL_abort_apply_true_le cka prng fs Δcka qep mo (f none) (sc := sc') h rhs
    rcases q with n | ((((⟨P, m_msg, r⟩ | q_ch) | ⟨P, c⟩) | q_inj) | P)
    · exact step_coinsE_le cka prng fs Δcka qep mo n kL kR hS @ih
    · exact step_transmitE_le cka prng fs Δcka qep mo hvalid P m_msg r kL kR (ab k) hS @ih
    · exact step_challE_le cka prng fs Δcka qep mo hauth q_ch kL kR hS @ih
    · exact step_deliverE_le cka prng fs Δcka qep mo hauth P c kL kR hS @ih
    · exact step_injectE_le cka prng fs Δcka qep mo hauth q_inj kL kR (ab k) hS @ih
    · exact step_corrE_le cka prng fs Δcka qep mo hauth P kL kR (ab k) hS @ih

theorem validGuess_some_pos {Δ l t : ℕ}
    (h : SM.lastLeakGuessAdmissible (2 + Δ) (some l) t = true) : 0 < t := by
  simp only [SM.lastLeakGuessAdmissible, SM.healedBy, decide_eq_true_eq] at h; omega

@[simp]
theorem simulateQ_sampleT_run {ι : Type} {tspec : OracleSpec.{0, 0} ι} {S α : Type}
    [SampleableType α] (impl : QueryImpl tspec (StateT S ProbComp)) (st : S) :
    (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT S ProbComp) + impl)
      (sampleT α)).run st = (($ᵗ α : ProbComp α) >>= fun a => pure (a, st)) := by
  unfold sampleT; rw [simulateQ_liftM_unif]; rfl

@[simp]
theorem simulateQ_sampleT_run_id {ι : Type} {tspec : OracleSpec.{0, 0} ι} {S α : Type}
    [SampleableType α] (impl : QueryImpl tspec (StateT S ProbComp)) (st : S) :
    (simulateQ ((QueryImpl.id' unifSpec).liftTarget (StateT S ProbComp) + impl)
      (sampleT α)).run st = (($ᵗ α : ProbComp α) >>= fun a => pure (a, st)) :=
  simulateQ_sampleT_run impl st

@[expose] def initES_C (tL : Option ℕ) (kr : KR) (kc : KC) : ESC :=
  let out := prng.up (prng.init kr) lam
  let γA := match tL with | none => some (cka.initA kc) | some _ => none
  let γB := match tL with | none => some (cka.initB kc) | some _ => none
  let vp := mkParties (T := T) γA γB out.1 (fs.initSender out.2) (fs.initReceiver out.2)
  { g := { st := fun P => match P with | .A => vp.1 | .B => vp.2, b := false }, h := {} }

@[expose] def initES_P (σv : Option Sig) (kr : KR) (kc : KC) : ESP :=
  let out := prng.up (prng.init kr) lam
  let vp := mkParties (T := T) (cka.initA kc) (cka.initB kc) σv
    (fs.initSender out.2) (fs.initReceiver out.2)
  { g := { st := fun P => match P with | .A => vp.1 | .B => vp.2, b := false }, h := {} }

@[expose] def initSP (tL : Option ℕ) (kr : KR) : SP :=
  { σ := (prng.up (prng.init kr) lam).1, corr := tL.isSome, b := false }

@[expose] def initSP_zero (kr : KR) : SP :=
  { σ := prng.init kr, prf := true, b := false }

local notation "iC" => initES_C cka prng fs lam
local notation "iP" => initES_P cka prng fs lam

private theorem sync_init_base (tL : Option ℕ) (t : ℕ) (σv : Option Sig)
    (kr : KR) (kc kc_ext : KC) (sp : SP) (hbP : sp.b = false)
    (hγ : ∀ P, ((iC tL kr kc).g.st P).γ =
      if localCKA ⟨true, tL, t⟩ Δcka 0 then some ((iP σv kr kc).g.st P).γ else none)
    (hroot : σv = if knownRoot ⟨true, tL, t⟩ 0 then some (up0 kr).1 else none)
    (hcka : ∀ P, localCKA ⟨true, tL, t⟩ Δcka 0 = false → (ckInit kc_ext).st P = ((iP σv kr kc).g.st P).γ)
    (hpre : 0 < t → (tL.isSome && decide (0 < (⟨true, tL, t⟩ : Mode).tH)) = true →
      sp.σ = (up0 kr).1 ∧ sp.corr = true ∧ sp.prng = false ∧ sp.prf = false)
    (hpost : 0 < t → (tL.isSome && decide (0 < (⟨true, tL, t⟩ : Mode).tH)) = false →
      sp.σ = (up0 kr).1 ∧ sp.corr = false ∧ sp.prng = false ∧ (1 < t → sp.prf = false)) :
    Sync prng Δcka ⟨true, tL, t⟩ (iC tL kr kc) (ckInit kc_ext) (iP σv kr kc) sp where
  abort_C := rfl; abort_P := rfl; b_C := rfl; b_P := hbP; g_eq := rfl
  id_C := fun P => by cases P <;> rfl
  id_P := fun P => by cases P <;> rfl
  tcur_C := fun P => by cases P <;> rfl
  tcur_P := fun P => by cases P <;> rfl
  vS_eq := fun P => by cases P <;> rfl
  vR_eq := fun P => by cases P <;> rfl
  Tcur_eq := fun P => by cases P <;> rfl
  γ_C := hγ
  root_P := fun P => by cases P <;> exact hroot
  cka_st := fun P h => ⟨hcka P (h.elim id id), rfl⟩
  trans_inv := fun _ hr => by simp [initES_C] at hr
  comp_inv := fun _ hpos => by simp [initES_C] at hpos
  epoch_S := rfl
  cache_gt := fun _ _ => ⟨rfl, rfl⟩
  ping_pong := Or.inl ⟨rfl, rfl⟩
  prng_before_tH := hpre; prng_after_tH := hpost
  prng_at_tStar := fun h1 h2 => by change 0 = t at h1; change 0 + 1 = t at h2; omega

theorem sync_init_none_zero (kr : KR) (kc kc_ext : KC) :
    Sync prng Δcka ⟨true, none, 0⟩ (iC none kr kc) (ckInit kc_ext) (iP (some (up0 kr).1) kr kc) (initSP_zero prng kr) :=
  sync_init_base cka prng fs lam Δcka none 0 _ kr kc kc_ext _ rfl
    (fun P => by cases P <;> rfl) (by simp [knownRoot])
    (fun _ h => by simp [localCKA] at h) (fun _ h => by simp at h) (fun h => by omega)

theorem sync_init_none_pos (t : ℕ) (ht : 0 < t) (kr : KR) (kc kc_ext : KC) :
    Sync prng Δcka ⟨true, none, t⟩ (iC none kr kc) (ckInit kc_ext) (iP none kr kc) (initSP prng lam none kr) :=
  sync_init_base cka prng fs lam Δcka none t none kr kc kc_ext _ rfl
    (fun P => by cases P <;> rfl) (by simp [knownRoot, show ¬ t ≤ 0 by omega])
    (fun _ h => by simp [localCKA] at h) (fun _ h => by simp at h) (fun _ _ => ⟨rfl, rfl, rfl, fun _ => rfl⟩)

theorem sync_init_some (l t : ℕ) (hvg : SM.lastLeakGuessAdmissible (2 + Δcka) (some l) t = true) (kr : KR) (kc : KC) :
    Sync prng Δcka ⟨true, some l, t⟩ (iC (some l) kr kc) (ckInit kc) (iP (some (up0 kr).1) kr kc) (initSP prng lam (some l) kr) :=
  sync_init_base cka prng fs lam Δcka (some l) t _ kr kc kc _ rfl
    (fun P => by cases P <;> simp [initES_C, mkParties, localCKA, Mode.tH, healEpoch])
    (by simp [knownRoot, Mode.tH, healEpoch])
    (fun P _ => by cases P <;> rfl) (fun _ _ => ⟨rfl, rfl, rfl, rfl⟩) (fun _ h => by simp [Mode.tH, healEpoch] at h)

local macro "prng_init_simp" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp [initPRNG, rootPRNG, processCorr, liftP, PRFPRNG.oracleImpl,
    PRFPRNG.challPrfQuery, PRFPRNG.challPrfImpl, PRFPRNG.processQuery, PRFPRNG.processImpl,
    PRFPRNG.corrQuery, PRFPRNG.corrImpl, PRFPRNG.samIfNec, Mode.tH, healEpoch,
    StateT.run_bind, StateT.run_pure, StateT.run_get, StateT.run_set,
    simulateQ_bind, simulateQ_query, simulateQ_pure, map_eq_bind_pure_comp, bind_assoc, $ts,*])

theorem initPRNG_run_none_zero (kr : KR) :
    pInitRun none 0 kr = initPRNGRes kr (some (up0 kr).1) (initSP_zero prng kr) := by
  prng_init_simp [initSP_zero]

theorem initPRNG_run_none_pos (t : ℕ) (ht : 0 < t) (kr : KR) :
    pInitRun none t kr = initPRNGRes kr none (initSP prng lam none kr) := by
  prng_init_simp [initSP, show ¬ (0 = t) by omega]

theorem initPRNG_run_some (l t : ℕ)
    (hvg : SM.lastLeakGuessAdmissible (2 + Δcka) (some l) t = true) (kr : KR) :
    pInitRun (some l) t kr = initPRNGRes kr (some (up0 kr).1) (initSP prng lam (some l) kr) := by
  have := validGuess_some_pos hvg; prng_init_simp [initSP, show ¬ (0 = t) by omega]

theorem authOut_of_validGuess_false {VPt M C HS : Type} [DecidableEq M] (Δ : ℕ) (π : Policy)
    (h : SM.lastLeakGuessAdmissible Δ π.tL π.tStar = false) (es : EState VPt M C HS) :
    authOut Δ π es = false := by
  simp [authOut, SM.authLosingConditionsAvoided, h]

private theorem bind_mono {α : Type} (mx : ProbComp α) (f g : α → ProbComp Bool)
    (h : ∀ a ∈ support mx, 𝒟[f a] {true} ≤ 𝒟[g a] {true}) :
    𝒟[mx >>= f] {true} ≤ 𝒟[mx >>= g] {true} :=
  OracleComp.evalDist_bind_apply_mono_of_support mx f g (MeasurableSet.singleton true) h

private theorem branch_redPRNG_eq (tL : Option ℕ) (t : ℕ)
    (A : SchemeAdversary Γ T Sig SS RS M CCoins E) (σv : KR → Option Sig) (sp : KR → SP)
    (hinit : ∀ kr, pInitRun tL t kr = initPRNGRes kr (σv kr) (sp kr)) :
    prB tL t A = ($ᵗ KR >>= fun kr => $ᵗ KC >>= fun kc => runR' ⟨true, tL, t⟩ A (iP (σv kr) kr kc) (sp kr)) := by
  unfold PRFPRNG.branch redPRNGAuth runPRNG engRun runR initES_P
  simp only [pImpl, Mode.policy, StateT.run'_eq, StateT.run_bind, simulateQ_bind, hinit,
    map_eq_bind_pure_comp, bind_assoc, pure_bind, simulateQ_pure, StateT.run_pure, Function.comp_apply]
  rfl

local macro "ck_branch_eq" : tactic =>
  `(tactic| (
    unfold CKA.branch redCKAAuth runCKA engRun initCKA runL initES_C
    simp only [cImpl, Mode.tH, Mode.policy, StateT.run'_eq, StateT.run_lift, StateT.run_bind,
      StateT.run_pure, simulateQ_bind, simulateQ_pure, simulateQ_sampleT_run,
      map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
    rfl))

theorem lemma10_proof (hc : cka.Correct) (tL : Option ℕ) (t : ℕ)
    (A : SchemeAdversary Γ T Sig SS RS M CCoins E) :
    𝒟[ckB tL t A] {true} ≤ 𝒟[prB tL t A] {true} := by
  by_cases hvg : SM.lastLeakGuessAdmissible (2 + Δcka) tL t = true
  · cases htL : tL with
    | none =>
      subst htL
      have hL : ckB none t A = ($ᵗ KC >>= fun kc_ext => $ᵗ KR >>= fun kr => $ᵗ KC >>= fun kc =>
          runL' ⟨true, none, t⟩ A (iC none kr kc) (ckInit kc_ext)) := by ck_branch_eq
      have hnone : ∀ (σv : KR → Option Sig) (sp : KR → SP),
          prB none t A = ($ᵗ KR >>= fun kr => $ᵗ KC >>= fun kc => runR' ⟨true, none, t⟩ A (iP (σv kr) kr kc) (sp kr)) →
          (∀ kr kc kc_ext, Sync prng Δcka ⟨true, none, t⟩ (iC none kr kc) (ckInit kc_ext) (iP (σv kr) kr kc) (sp kr)) →
          𝒟[ckB none t A] {true} ≤ 𝒟[prB none t A] {true} := by
        intro σv sp hR hsync; rw [hL, hR]
        conv_rhs => rw [← OracleComp.evalDist_bind_const ($ᵗ KC)]
        exact bind_mono _ _ _ fun kc_ext _ => bind_mono _ _ _ fun kr _ => bind_mono _ _ _ fun kc _ =>
          runL_le_runR cka prng fs Δcka qep ⟨true, none, t⟩ rfl hvg A (hsync kr kc kc_ext)
      rcases Nat.eq_zero_or_pos t with rfl | ht
      · exact hnone _ (initSP_zero prng)
          (branch_redPRNG_eq cka prng fs lam Δcka qep none 0 A _ _ (initPRNG_run_none_zero cka prng fs lam))
          (sync_init_none_zero cka prng fs lam Δcka)
      · exact hnone (fun _ => none) (initSP prng lam none)
          (branch_redPRNG_eq cka prng fs lam Δcka qep none t A _ _ (initPRNG_run_none_pos cka prng fs lam t ht))
          (sync_init_none_pos cka prng fs lam Δcka t ht)
    | some l =>
      subst htL
      have hL : ckB (some l) t A = ($ᵗ KC >>= fun kc => $ᵗ KR >>= fun kr =>
          runL' ⟨true, some l, t⟩ A (iC (some l) kr kc) (ckInit kc)) := by ck_branch_eq
      rw [hL, branch_redPRNG_eq cka prng fs lam Δcka qep (some l) t A _ (initSP prng lam (some l))
          (initPRNG_run_some cka prng fs lam Δcka l t hvg),
        OracleComp.evalDist_bind_bind_swap ($ᵗ KR) ($ᵗ KC)]
      exact bind_mono _ _ _ fun kc _ => bind_mono _ _ _ fun kr _ =>
        runL_le_runR cka prng fs Δcka qep ⟨true, some l, t⟩ rfl hvg A
          (sync_init_some cka prng fs lam Δcka l t hvg kr kc)
  · have hvg_f : SM.lastLeakGuessAdmissible (2 + Δcka) tL t = false := Bool.eq_false_iff.mpr hvg
    have hred : redCKAAuth cka prng fs lam Δcka qep tL t A =
        (runCKA cka prng fs lam Δcka qep ⟨true, tL, t⟩ false A >>= fun _ => pure false) := by
      dsimp only [redCKAAuth]; congr 1; funext r
      cases r with
      | none => rfl
      | some p => exact congrArg pure (authOut_of_validGuess_false (2 + Δcka) ⟨true, tL, t⟩ hvg_f p.2)
    have hbranch : 𝒟[ckB tL t A] = 𝒟[(pure false : ProbComp Bool)] := by
      unfold CKA.branch; rw [hred]
      simp only [StateT.run'_eq, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
        map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
      exact evalDist_bind_false_of_support ($ᵗ KC) _ fun _ _ => OracleComp.evalDist_bind_const _ _
    rw [hbranch]; simp

end CryptoGames.SM.Construction.AuthL10
