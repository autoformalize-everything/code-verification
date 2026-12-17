/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgeBucketPRNGDefs -- proof-setup: allow-public-import
import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgeBucketPRNGHop2TopHooks
import Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGCommon
import VCVio.OracleComp.EvalDist.Measure

/-!
# Zero `PRFPRNG.advantage` for Inactive Bucket Epochs and `Main` Top Epoch (`qep + 1`)

Unifies the `NoChallPRNG` (`b`-independence) proof for:
1. `prng_advantage_redPRNGAuthDFPaperBucketMain_eq_zero_of_inactive_impl`
2. `prng_advantage_redPRNGAuthDFPaperBucketMain_top_eq_zero_impl`
3. `prng_advantage_redPRNGAuthDFPaperBucketForgedHdr_eq_zero_of_inactive_impl`
-/

public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped ENNReal
open OracleComp OracleSpec MeasureTheory
open CryptoGames CryptoGames.CKA CryptoGames.PRFPRNG CryptoGames.FSAEAD CryptoGames.SM
open CryptoGames.SM.Engine CryptoGames.SM.Construction

namespace CryptoGames.SM.Construction.DeliverForge

local macro "run_simp" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [StateT.run_bind, StateT.run_pure, StateT.run_get, StateT.run_modify,
    StateT.run_set, simulateQ_bind, simulateQ_pure, pure_bind, bind_assoc,
    Bool.false_eq_true, ↓reduceIte] $(loc)?)
local macro "run_simp" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [StateT.run_bind, StateT.run_pure, StateT.run_get, StateT.run_modify,
    StateT.run_set, simulateQ_bind, simulateQ_pure, pure_bind, bind_assoc,
    Bool.false_eq_true, ↓reduceIte, $xs,*] $(loc)?)

section NoChallPRNGProofs

variable {KC Γ CCoins T I KR Sig K SS RS M E : Type}

local notation "PRNGSpec" => unifSpec + PRFPRNG.spec Sig I K
local notation "EsB" => EState (VP Γ T (Option Sig) SS RS) M (Header T × E) (PRNGBucketState T Sig K I)

private def isChallPRNGQuery : (PRNGSpec).Domain → Bool
  | .inl _ => false
  | .inr (.inl (.inl (.inl _))) => false
  | .inr (.inr _) => false
  | _ => true

private inductive NoChallPRNG {α : Type} (post : α → Prop) : OracleComp PRNGSpec α → Prop where
  | pure {a : α} (ha : post a) : NoChallPRNG post (Pure.pure a)
  | query_bind {t : (PRNGSpec).Domain} {k : (PRNGSpec).Range t → OracleComp PRNGSpec α}
      (ht : isChallPRNGQuery (Sig := Sig) (I := I) (K := K) t = false)
      (hk : ∀ y, NoChallPRNG post (k y)) :
      NoChallPRNG post (liftM (OracleSpec.query t) >>= k)

private theorem NoChallPRNG.bind {α β : Type} {mid : α → Prop} {post : β → Prop}
    {mx : OracleComp PRNGSpec α} {f : α → OracleComp PRNGSpec β}
    (h : NoChallPRNG mid mx) (hf : ∀ a, mid a → NoChallPRNG post (f a)) :
    NoChallPRNG post (mx >>= f) := by
  induction h with
  | pure ha => rw [pure_bind]; exact hf _ ha
  | query_bind ht _ ih => rw [bind_assoc]; exact NoChallPRNG.query_bind ht ih

private theorem NoChallPRNG.query_false {t : (PRNGSpec).Domain}
    (ht : isChallPRNGQuery (Sig := Sig) (I := I) (K := K) t = false) :
    NoChallPRNG (Sig := Sig) (I := I) (K := K) (fun _ => True) (query (spec := PRNGSpec) t) := by
  have hq : (query (spec := PRNGSpec) t : OracleComp PRNGSpec _) = liftM (OracleSpec.query t) >>= Pure.pure := by
    rw [show (query (spec := PRNGSpec) t : OracleComp PRNGSpec _) = liftM (OracleSpec.query t) from rfl, bind_pure]
  rw [hq]; exact NoChallPRNG.query_bind ht fun _ => NoChallPRNG.pure trivial

private theorem NoChallPRNG.of_probComp {α : Type} (oa : ProbComp α) :
    NoChallPRNG (Sig := Sig) (I := I) (K := K) (fun _ => True) (liftM oa : OracleComp PRNGSpec α) := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact NoChallPRNG.pure trivial
  | query_bind t k ih =>
    change NoChallPRNG _ ((query (spec := PRNGSpec) (.inl t)) >>= fun u => (liftM (k u) : OracleComp PRNGSpec α))
    exact (NoChallPRNG.query_false rfl).bind fun u _ => ih u

private theorem NoChallPRNG.lift_sampleT {HS : Type} (α : Type) [SampleableType α] (h : HS) :
    NoChallPRNG (Sig := Sig) (I := I) (K := K) (fun z => z.2 = h)
      ((StateT.lift (sampleT (tspec := PRFPRNG.spec Sig I K) α)).run h) := by
  rw [StateT.run_lift]
  exact (NoChallPRNG.of_probComp ($ᵗ α : ProbComp α)).bind fun _ _ => NoChallPRNG.pure rfl

private theorem NoChallPRNG.liftPBucket_process (x : Option I) (h : PRNGBucketState T Sig K I) :
    NoChallPRNG (Sig := Sig) (I := I) (K := K) (fun z => z.2 = h)
      ((liftPBucket (PRFPRNG.processQuery (State := Sig) (Input := I) (Output := K) x)).run h) := by
  unfold liftPBucket PRFPRNG.processQuery; rw [StateT.run_lift]
  exact (NoChallPRNG.query_false rfl).bind fun _ _ => NoChallPRNG.pure rfl

private theorem NoChallPRNG.liftPBucket_corr (h : PRNGBucketState T Sig K I) :
    NoChallPRNG (Sig := Sig) (I := I) (K := K) (fun z => z.2 = h)
      ((liftPBucket (PRFPRNG.corrQuery (State := Sig) (Input := I) (Output := K))).run h) := by
  unfold liftPBucket PRFPRNG.corrQuery; rw [StateT.run_lift]
  exact (NoChallPRNG.query_false rfl).bind fun _ _ => NoChallPRNG.pure rfl

private theorem simulateQ_pImpl_b_indep [DecidableEq I] [SampleableType KR] [SampleableType I]
    [SampleableType K] (prng : PRFPRNG KR Sig I K) {α : Type}
    {m : OracleComp PRNGSpec α} (hm : NoChallPRNG (Sig := Sig) (I := I) (K := K) (fun _ => True) m)
    (σ : Sig) (corr prngF prf : Bool) (tab1 tab2 : List (I × K)) :
    Prod.fst <$> ((simulateQ (AuthL11.pImpl prng) m).run
        { σ := σ, b := false, corr := corr, prng := prngF, prf := prf, table := tab1 }) =
    Prod.fst <$> ((simulateQ (AuthL11.pImpl prng) m).run
        { σ := σ, b := true, corr := corr, prng := prngF, prf := prf, table := tab2 }) := by
  induction hm generalizing σ corr prngF prf tab1 tab2 with
  | pure _ => rfl
  | @query_bind t k ht _ ih =>
    simp only [simulateQ_query_bind, StateT.run_bind, map_eq_bind_pure_comp, bind_assoc]
    rcases t with q | (((x | x) | x) | ⟨⟩)
    · let k' : unifSpec.Range q → OracleComp PRNGSpec α := k
      change ((StateT.lift (liftM (OracleSpec.query q)) :
          StateT (PRFPRNG.GameState Sig I K) ProbComp (unifSpec.Range q)).run
            { σ := σ, b := false, corr := corr, prng := prngF, prf := prf, table := tab1 } >>= fun x =>
          ((simulateQ (AuthL11.pImpl prng) (k' x.1)).run x.2 >>= pure ∘ Prod.fst)) =
        ((StateT.lift (liftM (OracleSpec.query q)) :
          StateT (PRFPRNG.GameState Sig I K) ProbComp (unifSpec.Range q)).run
            { σ := σ, b := true, corr := corr, prng := prngF, prf := prf, table := tab2 } >>= fun x =>
          ((simulateQ (AuthL11.pImpl prng) (k' x.1)).run x.2 >>= pure ∘ Prod.fst))
      run_simp [StateT.run_lift]
      exact congrArg (Bind.bind _) (funext fun y => by
        simpa only [map_eq_bind_pure_comp] using ih y σ corr prngF prf tab1 tab2)
    · let k' : Option K → OracleComp PRNGSpec α := k
      change ((PRFPRNG.processImpl prng x).run
            { σ := σ, b := false, corr := corr, prng := prngF, prf := prf, table := tab1 } >>= fun z =>
          ((simulateQ (AuthL11.pImpl prng) (k' z.1)).run z.2 >>= pure ∘ Prod.fst)) =
        ((PRFPRNG.processImpl prng x).run
            { σ := σ, b := true, corr := corr, prng := prngF, prf := prf, table := tab2 } >>= fun z =>
          ((simulateQ (AuthL11.pImpl prng) (k' z.1)).run z.2 >>= pure ∘ Prod.fst))
      cases x with
      | some Ik =>
        rw [AuthL11.run_processImpl_some, AuthL11.run_processImpl_some]
        cases prf <;> run_simp
        · simpa only [map_eq_bind_pure_comp] using ih _ (prng.up σ Ik).1 corr prngF false tab1 tab2
        · simpa only [map_eq_bind_pure_comp] using ih _ σ corr prngF true tab1 tab2
      | none =>
        rw [AuthL11.run_processImpl_none, AuthL11.run_processImpl_none]
        cases prf <;> run_simp
        · exact congrArg (Bind.bind _) (funext fun Ir => by
            simpa only [map_eq_bind_pure_comp] using ih _ (prng.up σ Ir).1 false prngF false tab1 tab2)
        · simpa only [map_eq_bind_pure_comp] using ih _ σ corr prngF true tab1 tab2
    · simp [isChallPRNGQuery] at ht
    · simp [isChallPRNGQuery] at ht
    · let k' : Option Sig → OracleComp PRNGSpec α := k
      change ((PRFPRNG.corrImpl (State := Sig) (Input := I) (Output := K) ()).run
            { σ := σ, b := false, corr := corr, prng := prngF, prf := prf, table := tab1 } >>= fun z =>
          ((simulateQ (AuthL11.pImpl prng) (k' z.1)).run z.2 >>= pure ∘ Prod.fst)) =
        ((PRFPRNG.corrImpl (State := Sig) (Input := I) (Output := K) ()).run
            { σ := σ, b := true, corr := corr, prng := prngF, prf := prf, table := tab2 } >>= fun z =>
          ((simulateQ (AuthL11.pImpl prng) (k' z.1)).run z.2 >>= pure ∘ Prod.fst))
      rw [AuthL11.run_corrImpl, AuthL11.run_corrImpl]
      cases prf <;> run_simp
      · simpa only [map_eq_bind_pure_comp] using ih _ σ true prngF false tab1 tab2
      · simpa only [map_eq_bind_pure_comp] using ih _ σ corr prngF true tab1 tab2

private theorem prng_advantage_eq_zero_of_noChall [DecidableEq I] [SampleableType KR]
    [SampleableType I] [SampleableType K] (prng : PRFPRNG KR Sig I K)
    (B : PRFPRNG.Adversary Sig I K) (hB : NoChallPRNG (Sig := Sig) (I := I) (K := K) (fun _ => True) B) :
    PRFPRNG.advantage prng B = 0 := by
  have hpImpl : (QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (StateT (PRFPRNG.GameState Sig I K) ProbComp) + prng.oracleImpl = AuthL11.pImpl prng := rfl
  have hbr : PRFPRNG.branch prng false B = PRFPRNG.branch prng true B := by
    unfold PRFPRNG.branch; simp only [hpImpl, StateT.run'_eq]; congr 1; funext kr
    exact simulateQ_pImpl_b_indep prng hB (prng.init kr) false false false [] []
  rw [PRFPRNG.advantage_eq_boolDist, hbr, Measure.boolDist_self]

private theorem lookupPRNGBucketF_noChall [DecidableEq I] [SampleableType K]
    (ep : ℕ) (ik : I) (h : PRNGBucketState T Sig K I) :
    NoChallPRNG (Sig := Sig) (I := I) (K := K) (fun z => z.2.cache = h.cache)
      ((lookupPRNGBucketF (T := T) (Sig := Sig) ep ik).run h) := by
  unfold lookupPRNGBucketF; run_simp
  cases (h.fTable ep).lookup ik with
  | some k => simp only [StateT.run_pure]; exact NoChallPRNG.pure rfl
  | none =>
    rw [StateT.run_bind]
    exact (NoChallPRNG.lift_sampleT K h).bind fun ⟨_, h1⟩ hc1 => by
      dsimp only at hc1; subst h1; run_simp
      exact NoChallPRNG.pure rfl

private theorem rootPRNGBucketHybrid_noChall [DecidableEq I] [SampleableType K]
    (prng : PRFPRNG KR Sig I K) (Δbucket : ℕ) (tL : Option ℕ) (par : Bool)
    (t0 ep : ℕ) (pl : Bool) (ik0 : I) (σv0 : Option Sig) (h : PRNGBucketState T Sig K I)
    (hskip : ep = t0 → isActiveBucketEpoch Δbucket tL par t0 = false) :
    NoChallPRNG (Sig := Sig) (I := I) (K := K) (fun z => z.2.cache = h.cache)
      ((rootPRNGBucketHybrid (T := T) prng Δbucket tL par t0 ep pl ik0 σv0).run h) := by
  unfold rootPRNGBucketHybrid; dsimp only; run_simp
  split
  · cases resolveCorrRoot h (ep - 1) σv0 <;> simp only [StateT.run_pure] <;> exact NoChallPRNG.pure rfl
  · split
    · cases resolveCorrRoot h (ep - 1) σv0 with
      | some _ => simp only [StateT.run_pure]; exact NoChallPRNG.pure rfl
      | none =>
        rw [StateT.run_bind]
        exact (NoChallPRNG.liftPBucket_corr h).bind fun ⟨o, h1⟩ hc1 => by
          dsimp only at hc1; subst h1
          cases o <;> simp only [StateT.run_pure] <;> exact NoChallPRNG.pure rfl
    · by_cases heq : ep = t0
      · subst heq
        have hinact := hskip rfl
        simp only [isActiveBucketEpoch, Bool.or_eq_false_iff] at hinact
        run_simp [hinact.1, hinact.2]
        exact (NoChallPRNG.liftPBucket_process (some ik0) h).bind fun ⟨o1, h1⟩ hc1 => by
          dsimp only at hc1; subst h1
          cases o1 with
          | none => simp only [StateT.run_pure]; exact NoChallPRNG.pure rfl
          | some _ =>
            rw [StateT.run_bind]
            exact (NoChallPRNG.liftPBucket_corr h).bind fun ⟨o2, h2⟩ hc2 => by
              dsimp only at hc2; subst h2; cases o2 <;> simp only [StateT.run_pure] <;> exact NoChallPRNG.pure rfl
      · simp only [heq, ↓reduceIte]
        split
        · split
          · rw [StateT.run_bind]
            exact (NoChallPRNG.liftPBucket_process none h).bind fun ⟨o1, h1⟩ hc1 => by
              dsimp only at hc1; subst h1
              cases o1 with
              | none => simp only [StateT.run_pure]; exact NoChallPRNG.pure rfl
              | some _ =>
                rw [StateT.run_bind]
                exact (NoChallPRNG.lift_sampleT K h).bind fun ⟨_, h2⟩ hc2 => by
                  dsimp only at hc2; subst h2; simp only [StateT.run_pure]; exact NoChallPRNG.pure rfl
          · split
            · rw [StateT.run_bind]
              exact (NoChallPRNG.liftPBucket_process (some ik0) h).bind fun ⟨o1, h1⟩ hc1 => by
                dsimp only at hc1; subst h1
                cases o1 with
                | none => simp only [StateT.run_pure]; exact NoChallPRNG.pure rfl
                | some _ =>
                  rw [StateT.run_bind]
                  exact (lookupPRNGBucketF_noChall ep ik0 h).bind fun ⟨_, _⟩ hc2 => by
                    dsimp only at hc2; simp only [StateT.run_pure]; exact NoChallPRNG.pure hc2
            · rw [StateT.run_bind]
              exact (NoChallPRNG.liftPBucket_process (some ik0) h).bind fun ⟨o1, h1⟩ hc1 => by
                dsimp only at hc1; subst h1; cases o1 <;> simp only [StateT.run_pure] <;> exact NoChallPRNG.pure rfl
        · rw [StateT.run_bind]
          exact (NoChallPRNG.liftPBucket_process (some ik0) h).bind fun ⟨o1, h1⟩ hc1 => by
            dsimp only at hc1; subst h1
            cases o1 with
            | none => simp only [StateT.run_pure]; exact NoChallPRNG.pure rfl
            | some _ =>
              rw [StateT.run_bind]
              exact (NoChallPRNG.liftPBucket_corr h).bind fun ⟨o2, h2⟩ hc2 => by
                dsimp only at hc2; subst h2; cases o2 <;> simp only [StateT.run_pure] <;> exact NoChallPRNG.pure rfl

private structure InvLeQep (qep : ℕ) (es : EsB) : Prop where
  vp_id : ∀ P, (es.g.st P).id = P
  vp_tcur : ∀ P, (es.g.st P).tcur = es.g.epoch P
  ep_le : ∀ P, es.g.epoch P ≤ qep
  cache_gt : ∀ t', qep < t' → es.h.cache t' = none
  trans_le : ∀ r ∈ es.g.trans, r.pos.epoch ≤ qep ∧ r.ct.1.1 = r.pos.epoch

private def InvMode (gMain : Bool) (Δbucket qep : ℕ) (tL : Option ℕ) (par : Bool) (t0 : ℕ) (es : EsB) : Prop :=
  isActiveBucketEpoch Δbucket tL par t0 = false ∨ (gMain = true ∧ t0 = qep + 1 ∧ InvLeQep qep es)

private theorem liftH_noChall {α : Type} {post : α × PRNGBucketState T Sig K I → Prop}
    {m : HM (PRFPRNG.spec Sig I K) (PRNGBucketState T Sig K I) α}
    (es : EsB) (hm : NoChallPRNG (Sig := Sig) (I := I) (K := K) post (m.run es.h)) :
    NoChallPRNG (Sig := Sig) (I := I) (K := K) (fun z => post (z.1, z.2.h) ∧ z.2.g = es.g) ((liftH m).run es) := by
  rw [AuthL11.run_liftH]
  exact hm.bind fun ⟨_, _⟩ hp => NoChallPRNG.pure ⟨hp, rfl⟩

section ModeStep

variable [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
  [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I] [SampleableType K]
  (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
  (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep : ℕ) (tL : Option ℕ) (par : Bool) (t0 : ℕ)

private def hkMode (gMain : Bool) :
    Hooks (PRFPRNG.spec Sig I K) (PRNGBucketState T Sig K I) Γ T Sig SS RS M E CCoins Γ (Option Sig) SS RS :=
  if gMain then hooksPRNGBucketMain cka prng fs Δcka qep tL par t0
  else hooksPRNGBucketForgedHdr cka prng fs Δcka qep tL par t0

private theorem startSendMode_noChall (gMain : Bool) (ctx : Ctx Γ T (Option Sig) SS RS M E)
    (P : Party) (ep : ℕ) (γ0 : Γ) (σv0 : Option Sig) (r0 : Option CCoins) (h : PRNGBucketState T Sig K I)
    (hskip : ep = t0 → isActiveBucketEpoch (3 + Δcka) tL par t0 = false) :
    NoChallPRNG (Sig := Sig) (I := I) (K := K) (fun z => ∀ t', t' ≠ ep → z.2.cache t' = h.cache t')
      (((hkMode cka prng fs Δcka qep tL par t0 gMain).startSend ctx P ep γ0 σv0 r0).run h) := by
  have hcoins : ∀ (coins : CCoins) (h1 : PRNGBucketState T Sig K I) (_ : h1.cache = h.cache),
      NoChallPRNG (Sig := Sig) (I := I) (K := K) (fun z => ∀ t', t' ≠ ep → z.2.cache t' = h.cache t')
        ((do
          let c := cka.send γ0 coins
          match ← rootPRNGBucketHybrid prng (3 + Δcka) tL par t0 ep (postLeak tL ctx) c.2.2 σv0 with
          | none => return none
          | some (σ', kVal) =>
            modify fun s : PRNGBucketState T Sig K I =>
              { s with cache := Function.update s.cache ep (some (c.2.1, σ', kVal)) }
            return some (c.1, c.2.1, σ', fs.initSender kVal)).run h1) := by
    intro coins h1 hc1; rw [StateT.run_bind]
    exact (rootPRNGBucketHybrid_noChall prng (3 + Δcka) tL par t0 ep (postLeak tL ctx)
      (cka.send γ0 coins).2.2 σv0 h1 hskip).bind fun ⟨o, _⟩ hc2 => by
      dsimp only at hc2
      rcases o with _ | ⟨σ', kVal⟩
      · simp only [StateT.run_pure]; exact NoChallPRNG.pure fun t' _ => by rw [hc2, hc1]
      · run_simp
        exact NoChallPRNG.pure fun t' hne => by simp [Function.update_of_ne hne, hc2, hc1]
  have hst_eq : (hkMode cka prng fs Δcka qep tL par t0 gMain).startSend =
      (hooksPRNGBucketHybridGen cka prng fs (3 + Δcka) qep tL par t0).startSend := by
    cases gMain <;> rfl
  rw [hst_eq]; unfold hooksPRNGBucketHybridGen; dsimp only; run_simp
  split
  · run_simp
    cases r0 with
    | some c => exact hcoins c _ rfl
    | none =>
      rw [StateT.run_bind]
      exact (NoChallPRNG.lift_sampleT CCoins _).bind fun ⟨c, h1⟩ hc1 => by
        dsimp only at hc1; subst h1; exact hcoins c _ rfl
  · cases r0 with
    | some c => exact hcoins c h rfl
    | none =>
      rw [StateT.run_bind]
      exact (NoChallPRNG.lift_sampleT CCoins h).bind fun ⟨c, h1⟩ hc1 => by
        dsimp only at hc1; subst h1; exact hcoins c h rfl

private theorem vSendMode_noChall (gMain : Bool) (ctx : Ctx Γ T (Option Sig) SS RS M E)
    (P : Party) (vp : VP Γ T (Option Sig) SS RS) (m : M) (r0 : Option CCoins) (h : PRNGBucketState T Sig K I)
    (hskip : vp.id.sendsIn (vp.tcur + 1) = true → vp.tcur + 1 = t0 →
      isActiveBucketEpoch (3 + Δcka) tL par t0 = false) :
    NoChallPRNG (Sig := Sig) (I := I) (K := K)
      (fun z =>
        (∀ t', (vp.id.sendsIn (vp.tcur + 1) = true → t' ≠ vp.tcur + 1) → z.2.cache t' = h.cache t') ∧
        (∀ vp' ct, z.1 = some (vp', ct) →
          vp'.id = vp.id ∧ vp'.tcur = (if vp.id.sendsIn (vp.tcur + 1) then vp.tcur + 1 else vp.tcur) ∧
          ct.1.1 = vp'.tcur))
      ((vSend (hkMode cka prng fs Δcka qep tL par t0 gMain) ctx P vp m none r0).run h) := by
  have hfs_eq : ∀ P' ep ss hdr msg pr,
      (hkMode cka prng fs Δcka qep tL par t0 gMain).fsSend ctx P' ep ss hdr msg pr =
        pure (some (fs.send ss hdr msg)) := fun _ _ _ _ _ _ => by cases gMain <;> rfl
  unfold vSend
  by_cases hs : vp.id.sendsIn (vp.tcur + 1) = true
  · run_simp [hs]
    exact (startSendMode_noChall cka prng fs Δcka qep tL par t0 gMain ctx P (vp.tcur + 1)
      vp.γ vp.root r0 h (hskip hs)).bind fun ⟨o, _⟩ hc1 => by
      dsimp only at hc1
      rcases o with _ | ⟨γ', T', σ', ss⟩
      · run_simp
        exact NoChallPRNG.pure ⟨fun t' ht' => hc1 t' (ht' trivial), fun _ _ hf => by cases hf⟩
      · run_simp [hfs_eq]
        exact NoChallPRNG.pure ⟨fun t' ht' => hc1 t' (ht' trivial),
          fun vp' ct heq => by injection heq with heq; cases heq; exact ⟨rfl, rfl, rfl⟩⟩
  · run_simp [hs]
    cases vp.vS with
    | none =>
      simp only [StateT.run_pure]
      exact NoChallPRNG.pure ⟨fun _ _ => rfl, fun vp' ct heq => by injection heq with heq; cases heq; exact ⟨rfl, rfl, rfl⟩⟩
    | some v =>
      run_simp [hfs_eq]
      exact NoChallPRNG.pure ⟨fun _ _ => rfl, fun vp' ct heq => by injection heq with heq; cases heq; exact ⟨rfl, rfl, rfl⟩⟩

private theorem vRecvMode_noChall (gMain : Bool) (ctx : Ctx Γ T (Option Sig) SS RS M E)
    (P : Party) (vp : VP Γ T (Option Sig) SS RS) (c : Header T × E)
    (rec : Option (SM.Record M (Header T × E))) (h : PRNGBucketState T Sig K I)
    (hInact : gMain = false → isActiveBucketEpoch (3 + Δcka) tL par t0 = false) :
    NoChallPRNG (Sig := Sig) (I := I) (K := K)
      (fun z => z.2.cache = h.cache ∧
        ∀ vp' t' i' m', z.1 = some (some (vp', t', i', m')) →
          t' = c.1.1 ∧ c.1.1 ≤ vp.tcur + 1 ∧ vp'.id = vp.id ∧ vp'.tcur = max vp.tcur c.1.1 ∧
          (gMain = true → c.1.1 = vp.tcur + 1 → (h.cache c.1.1).isSome = true))
      ((vRecv (hkMode cka prng fs Δcka qep tL par t0 gMain) ctx P vp c rec).run h) := by
  have hfr_eq : ∀ P' ep rs hdr e r,
      (hkMode cka prng fs Δcka qep tL par t0 gMain).fsRecv ctx P' ep rs hdr e r =
        pure (some (fs.receive rs hdr e)) := fun _ _ _ _ _ _ => by cases gMain <;> rfl
  unfold vRecv; dsimp only
  by_cases hbad : (vp.id.sendsIn c.1.1 || decide (vp.tcur + 1 < c.1.1)) = true
  · run_simp [hbad]
    exact NoChallPRNG.pure ⟨rfl, fun _ _ _ _ hf => by cases hf⟩
  · have hle : c.1.1 ≤ vp.tcur + 1 := by simp only [Bool.or_eq_true, decide_eq_true_eq] at hbad; omega
    simp only [hbad, Bool.false_eq_true, ↓reduceIte]
    by_cases heq : c.1.1 = vp.tcur + 1
    · simp only [heq, ↓reduceIte]
      cases hc2 : c.1.2 with
      | none => run_simp; exact NoChallPRNG.pure ⟨rfl, fun _ _ _ _ hf => by cases hf⟩
      | some Tn =>
        have hsr : NoChallPRNG (Sig := Sig) (I := I) (K := K)
            (fun z => z.2.cache = h.cache ∧ (gMain = true → ∀ x, z.1 = some (some x) → (h.cache (vp.tcur + 1)).isSome = true))
            (((hkMode cka prng fs Δcka qep tL par t0 gMain).startRecv ctx P (vp.tcur + 1) vp.γ vp.root Tn).run h) := by
          cases gMain with
          | true =>
            run_simp [hkMode, hooksPRNGBucketMain, hooksPRNGBucketMainGen]
            cases hca : h.cache (vp.tcur + 1) with
            | none =>
              dsimp only; split <;> simp only [StateT.run_pure] <;>
                exact NoChallPRNG.pure ⟨rfl, fun _ _ h => by cases h⟩
            | some entry =>
              rcases entry with ⟨Tc, σc, kVal⟩; dsimp only
              by_cases hTc : Tc = Tn
              · run_simp [hTc]
                exact NoChallPRNG.pure ⟨rfl, fun _ _ _ => by simp⟩
              · simp only [hTc, ↓reduceIte]
                split <;> simp only [StateT.run_pure] <;>
                  exact NoChallPRNG.pure ⟨rfl, fun _ _ h => by cases h⟩
          | false =>
            have hin := hInact rfl
            run_simp [hkMode, hooksPRNGBucketForgedHdr, hooksPRNGBucketForgedHdrGen, hooksPRNGBucketHybridGen]
            split
            · simp only [StateT.run_pure]; exact NoChallPRNG.pure ⟨rfl, fun h => by cases h⟩
            · split_ifs with hGuard hTH hpl heq' hge
              · simp only [StateT.run_pure]; exact NoChallPRNG.pure ⟨rfl, fun h => by cases h⟩
              · cases resolveCorrRoot h (vp.tcur + 1 - 1) vp.root <;> simp only [StateT.run_pure] <;>
                  exact NoChallPRNG.pure ⟨rfl, fun h => by cases h⟩
              · exfalso; subst heq'
                simp only [isActiveBucketEpoch, inStage2BucketGen, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hin
                simp only [Bool.and_eq_true] at hGuard
                rcases hin.2 with h1 | h2
                · rw [hGuard.2.1] at h1; cases h1
                · rw [hGuard.2.2] at h2; cases h2
              · rw [StateT.run_bind]
                exact (lookupPRNGBucketF_noChall (vp.tcur + 1) _ h).bind fun ⟨_, _⟩ hc2 => by
                  dsimp only at hc2; simp only [StateT.run_pure]
                  exact NoChallPRNG.pure ⟨hc2, fun h => by cases h⟩
              · simp only [StateT.run_pure]; exact NoChallPRNG.pure ⟨rfl, fun h => by cases h⟩
              · simp only [StateT.run_pure]; exact NoChallPRNG.pure ⟨rfl, fun h => by cases h⟩
        rw [StateT.run_bind]
        exact hsr.bind fun ⟨res, h1⟩ ⟨hc1, hgm⟩ => by
          dsimp only at hc1 hgm
          rcases res with _ | _ | ⟨γ', σ', rs⟩
          · run_simp; exact NoChallPRNG.pure ⟨hc1, fun _ _ _ _ hf => by cases hf⟩
          · run_simp; exact NoChallPRNG.pure ⟨hc1, fun _ _ _ _ hf => by cases hf⟩
          · simp only [pure_bind, hfr_eq, Function.update_self]
            rcases fs.receive rs c.1 c.2 with _ | ⟨v', i', m'⟩
            · simp only [StateT.run_pure]; exact NoChallPRNG.pure ⟨hc1, fun _ _ _ _ hf => by cases hf⟩
            · simp only [StateT.run_pure]
              exact NoChallPRNG.pure ⟨hc1, fun vp' t' i1 m1 hok => by
                injection hok with hok; injection hok with hok; cases hok
                exact ⟨rfl, by omega, rfl, by dsimp only; omega, fun hg _ => hgm hg _ rfl⟩⟩
    · run_simp [heq]
      cases vp.vR c.1.1 with
      | none => simp only [StateT.run_pure]; exact NoChallPRNG.pure ⟨rfl, fun _ _ _ _ hf => by cases hf⟩
      | some v =>
        simp only [hfr_eq, pure_bind]
        rcases fs.receive v c.1 c.2 with _ | ⟨v', i', m'⟩
        · simp only [StateT.run_pure]; exact NoChallPRNG.pure ⟨rfl, fun _ _ _ _ hf => by cases hf⟩
        · simp only [StateT.run_pure]
          exact NoChallPRNG.pure ⟨rfl, fun vp' t' i1 m1 hok => by
            injection hok with hok; injection hok with hok; cases hok
            exact ⟨rfl, hle, rfl, by dsimp only; omega, fun _ hc => hc.elim⟩⟩

private theorem revealMode_noChall (gMain : Bool) (ctx : Ctx Γ T (Option Sig) SS RS M E)
    (P : Party) (vp : VP Γ T (Option Sig) SS RS) (h : PRNGBucketState T Sig K I) :
    NoChallPRNG (Sig := Sig) (I := I) (K := K) (fun z => z.2.cache = h.cache)
      (((hkMode cka prng fs Δcka qep tL par t0 gMain).reveal ctx P vp).run h) := by
  cases gMain with
  | false =>
    simp only [hkMode, Bool.false_eq_true, ↓reduceIte, hooksPRNGBucketForgedHdr, hooksPRNGBucketForgedHdrGen]
    split_ifs
    · simp only [StateT.run_pure]; exact NoChallPRNG.pure rfl
    · cases vp.root <;> simp only [StateT.run_pure] <;> exact NoChallPRNG.pure rfl
  | true =>
    run_simp [hkMode, hooksPRNGBucketMain, hooksPRNGBucketMainGen, hooksPRNGBucketHybridGen]
    cases resolveCorrRoot h vp.tcur vp.root with
    | some _ =>
      dsimp only
      by_cases hc1 : (!decide (vp.tcur < healEpoch tL) && h.corrRoot.isNone) = true
      · run_simp [hc1]
        split_ifs <;> run_simp <;>
          exact NoChallPRNG.pure rfl
      · simp only [hc1, Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> run_simp <;>
          exact NoChallPRNG.pure rfl
    | none =>
      dsimp only
      by_cases hcond : (!postLeak tL ctx && h.corrRoot.isNone && !decide (vp.tcur < healEpoch tL) &&
          (vp.tcur == max (ctx.epoch .A) (ctx.epoch .B))) = true
      · run_simp [hcond]
        exact (NoChallPRNG.liftPBucket_corr h).bind fun ⟨o, h1⟩ hc1 => by
          dsimp only at hc1; subst h1
          cases o with
          | none => simp only [StateT.run_pure]; exact NoChallPRNG.pure rfl
          | some _ =>
            run_simp
            split_ifs <;> run_simp <;>
              exact NoChallPRNG.pure rfl
      · run_simp [hcond]; exact NoChallPRNG.pure rfl

private theorem invLeQep_accept {es : EsB} {h1 : PRNGBucketState T Sig K I} {P : Party}
    {vp' : VP Γ T (Option Sig) SS RS} {pos : SM.Pos} {ab : Bool} (hes : InvLeQep qep es)
    (hh1 : h1.cache = es.h.cache) (hid : vp'.id = P)
    (htcur : vp'.tcur = max (es.g.epoch P) pos.epoch) (hpos_le : pos.epoch ≤ qep) :
    let s := es.g.accept P vp' pos
    InvLeQep qep { g := { s with st := Function.update s.st P vp' }, h := h1, abort := ab } := by
  intro s
  refine ⟨fun Q => ?_, fun Q => ?_, fun Q => ?_, fun t' ht' => hh1 ▸ hes.cache_gt t' ht',
    fun r hr => hes.trans_le r (List.mem_filter.mp hr).1⟩
  · dsimp only [s, SM.GameState.accept, SM.GameState.delete]
    by_cases hQ : Q = P
    · subst hQ; simp [hid]
    · simp [Function.update_of_ne hQ, hes.vp_id Q]
  · dsimp only [s, SM.GameState.accept, SM.GameState.delete]
    by_cases hQ : Q = P
    · subst hQ; simp [htcur]
    · simp [Function.update_of_ne hQ, hes.vp_tcur Q]
  · dsimp only [s, SM.GameState.accept, SM.GameState.delete]
    by_cases hQ : Q = P
    · subst hQ; simp [hes.ep_le Q, hpos_le]
    · simp [Function.update_of_ne hQ, hes.ep_le Q]

private theorem invMode_of_eq {gMain : Bool} {es es' : EsB}
    (hst : InvMode gMain (3 + Δcka) qep tL par t0 es)
    (hg : es'.g = es.g ∨ es'.g = { es.g with win := true }) (hh : es'.h.cache = es.h.cache) :
    InvMode gMain (3 + Δcka) qep tL par t0 es' :=
  hst.imp_right fun ⟨hgm, ht0, hes⟩ => ⟨hgm, ht0, by
    rcases hg with hge | hge
    · exact ⟨fun P => by rw [hge]; exact hes.vp_id P, fun P => by rw [hge]; exact hes.vp_tcur P,
        fun P => by rw [hge]; exact hes.ep_le P, fun t' ht' => hh ▸ hes.cache_gt t' ht',
        fun r hr => hes.trans_le r (hge ▸ hr)⟩
    · exact ⟨fun P => by rw [hge]; exact hes.vp_id P, fun P => by rw [hge]; exact hes.vp_tcur P,
        fun P => by rw [hge]; exact hes.ep_le P, fun t' ht' => hh ▸ hes.cache_gt t' ht',
        fun r hr => hes.trans_le r (by rw [hge] at hr; exact hr)⟩⟩

private theorem implMode_step_noChall (gMain : Bool)
    (q : (AuthL11.SMSpecDF Γ T Sig SS RS M CCoins E).Domain)
    (st : EsB × Option ℕ) (hst : InvMode gMain (3 + Δcka) qep tL par t0 st.1) :
    NoChallPRNG (Sig := Sig) (I := I) (K := K)
      (fun z => InvMode gMain (3 + Δcka) qep tL par t0 z.2.1)
      ((implEDFPaperBucketMode (hkMode cka prng fs Δcka qep tL par t0 gMain)
        (2 + Δcka) qep fs.maxSkip (bucketAuthCfg Δcka tL par) gMain isHonestHdrPRNGBucket q).run st) := by
  have hcom_eq : ∀ s P old new,
      (hkMode cka prng fs Δcka qep tL par t0 gMain).commit s P old new = pure (some new) :=
    fun _ _ _ _ => by cases gMain <;> rfl
  have hInact : gMain = false → isActiveBucketEpoch (3 + Δcka) tL par t0 = false := fun hgf => by
    rcases hst with hin | ⟨hgt, _⟩
    · exact hin
    · rw [hgf] at hgt; cases hgt
  have hraw : NoChallPRNG (Sig := Sig) (I := I) (K := K)
      (fun z => InvMode gMain (3 + Δcka) qep tL par t0 z.2)
      ((implEDFPaperBucketRaw (hkMode cka prng fs Δcka qep tL par t0 gMain)
        (2 + Δcka) qep fs.maxSkip (bucketAuthCfg Δcka tL par) q).run st.1) := by
    let es := st.1
    change NoChallPRNG _ ((implEDFPaperBucketRaw _ _ _ _ _ q).run es)
    have hst' : InvMode gMain (3 + Δcka) qep tL par t0 es := hst
    rcases q with n | (((((⟨P, m, r0⟩ | _) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩)
    · unfold implEDFPaperBucketRaw coinsE
      simp only [QueryImpl.add_apply, StateT.run_lift]
      exact (NoChallPRNG.query_false (t := .inl n) rfl).bind fun _ _ => NoChallPRNG.pure hst'
    · unfold implEDFPaperBucketRaw transmitEBucket
      run_simp [QueryImpl.add_apply]
      split_ifs
      · simp only [StateT.run_pure]; exact NoChallPRNG.pure hst'
      · cases hep : es.g.epMgmt (2 + Δcka) qep P r0.isSome with
        | none => simp only [StateT.run_pure]; exact NoChallPRNG.pure hst'
        | some s₁ =>
          obtain ⟨_, hs₁_st, hs₁_tr, hs₁_ep⟩ :=
            Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGCommon.epMgmt_win_st_trans_epoch hep
          have hskip : (s₁.st P).id.sendsIn ((s₁.st P).tcur + 1) = true → (s₁.st P).tcur + 1 = t0 →
              isActiveBucketEpoch (3 + Δcka) tL par t0 = false := fun hs heq => by
            rcases hst' with hin | ⟨_, ht0, hes⟩
            · exact hin
            · rw [hs₁_st, hes.vp_id P, hes.vp_tcur P] at hs
              rw [hs₁_st, hes.vp_tcur P] at heq
              have hq := (Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGCommon.epMgmt_le_qep hes.ep_le hep).2 hs
              omega
          rw [StateT.run_bind]
          exact (liftH_noChall es (vSendMode_noChall cka prng fs Δcka qep tL par t0 gMain
            s₁ P (s₁.st P) m r0 es.h hskip)).bind fun ⟨res, es1⟩ ⟨⟨hca, hvsp⟩, hg1⟩ => by
            dsimp only at hca hvsp hg1
            rcases res with _ | ⟨vp', ct⟩
            · run_simp [abortE]
              refine NoChallPRNG.pure (hst'.imp_right fun ⟨hgm, ht0, hes⟩ => ⟨hgm, ht0, ?_⟩)
              refine ⟨fun Q => by rw [hg1]; exact hes.vp_id Q, fun Q => by rw [hg1]; exact hes.vp_tcur Q,
                fun Q => by rw [hg1]; exact hes.ep_le Q, fun t' ht' => ?_, fun r hr => hes.trans_le r (hg1 ▸ hr)⟩
              have hne : (s₁.st P).id.sendsIn ((s₁.st P).tcur + 1) = true → t' ≠ (s₁.st P).tcur + 1 := fun hs => by
                rw [hs₁_st, hes.vp_id P, hes.vp_tcur P] at hs; rw [hs₁_st, hes.vp_tcur P]
                have hq := (Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGCommon.epMgmt_le_qep hes.ep_le hep).2 hs
                omega
              rw [hca t' hne, hes.cache_gt t' ht']
            · run_simp
              refine NoChallPRNG.pure (hst'.imp_right fun ⟨hgm, ht0, hes⟩ => ⟨hgm, ht0, ?_⟩)
              have hs₁_le := (Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGCommon.epMgmt_le_qep hes.ep_le hep).1
              obtain ⟨hid', htcur', hct_ep⟩ := hvsp vp' ct rfl
              rw [hs₁_st, hes.vp_id P] at hid'; rw [hs₁_st, hes.vp_id P, hes.vp_tcur P] at htcur'
              refine ⟨fun Q => ?_, fun Q => ?_, hs₁_le, fun t' ht' => ?_, fun r hr => ?_⟩
              · dsimp only [SM.GameState.record]; by_cases hQ : Q = P
                · subst hQ; simp [hid']
                · simp [Function.update_of_ne hQ, hs₁_st, hes.vp_id Q]
              · dsimp only [SM.GameState.record]; by_cases hQ : Q = P
                · subst hQ; simp [htcur', hs₁_ep]
                · simp [Function.update_of_ne hQ, hs₁_st, hs₁_ep, hes.vp_tcur Q]
              · have hne : (s₁.st P).id.sendsIn ((s₁.st P).tcur + 1) = true → t' ≠ (s₁.st P).tcur + 1 := fun hs => by
                  rw [hs₁_st, hes.vp_id P, hes.vp_tcur P] at hs; rw [hs₁_st, hes.vp_tcur P]
                  have := hs₁_le P; rw [hs₁_ep] at this; simp only [Function.update_self, hs, ↓reduceIte] at this; omega
                rw [hca t' hne, hes.cache_gt t' ht']
              · dsimp only [SM.GameState.record] at hr; rcases List.mem_cons.mp hr with rfl | hmem
                · refine ⟨hs₁_le P, ?_⟩; dsimp only; rw [hct_ep, htcur', hs₁_ep, Function.update_self]
                · exact hes.trans_le r (hs₁_tr ▸ hmem)
    · unfold implEDFPaperBucketRaw challEBucket; simp only [QueryImpl.add_apply, StateT.run_pure]
      exact NoChallPRNG.pure hst'
    · unfold implEDFPaperBucketRaw deliverE
      run_simp [QueryImpl.add_apply]
      split_ifs
      · simp only [StateT.run_pure]; exact NoChallPRNG.pure hst'
      · cases htr : es.g.inTransit P.other c with
        | none => simp only [StateT.run_pure]; exact NoChallPRNG.pure hst'
        | some r =>
          rw [StateT.run_bind]
          exact (liftH_noChall es (vRecvMode_noChall cka prng fs Δcka qep tL par t0 gMain
            es.g P (es.g.st P) c (some r) es.h hInact)).bind fun ⟨rv, es1⟩ ⟨⟨hc1, hvp⟩, hg1⟩ => by
            dsimp only at hc1 hvp hg1
            rcases rv with _ | _ | ⟨vp', t', i', m'⟩
            · run_simp [abortE]
              exact NoChallPRNG.pure (invMode_of_eq Δcka qep tL par t0 hst' (Or.inl hg1) hc1)
            · run_simp [bucketAuthCfg, Bool.false_and]
              exact NoChallPRNG.pure (invMode_of_eq Δcka qep tL par t0 hst' (Or.inl hg1) hc1)
            · run_simp [commitE, hcom_eq, AuthL11.run_liftH, bucketAuthCfg, Bool.false_and]
              refine NoChallPRNG.pure (hst'.imp_right fun ⟨hgm, ht0, hes⟩ => ⟨hgm, ht0, ?_⟩)
              obtain ⟨_, _, hid', htcur', _⟩ := hvp vp' t' i' m' rfl
              have hrmem := List.mem_of_find?_eq_some htr
              have hrct : r.ct = c := by have h := List.find?_some htr; simp at h; exact h.2
              have hrep := hes.trans_le r hrmem
              have hc_ep : c.1.1 = r.pos.epoch := hrct ▸ hrep.2
              rw [hes.vp_id P] at hid'; rw [hes.vp_tcur P, hc_ep] at htcur'
              exact invLeQep_accept qep hes hc1 hid' htcur' hrep.1
    · unfold implEDFPaperBucketRaw injectE
      run_simp [QueryImpl.add_apply]
      split_ifs
      · simp only [StateT.run_pure]; exact NoChallPRNG.pure hst'
      · rw [StateT.run_bind]
        exact (liftH_noChall es (vRecvMode_noChall cka prng fs Δcka qep tL par t0 gMain
          es.g P (es.g.st P) c none es.h hInact)).bind fun ⟨rv, es1⟩ ⟨⟨hc1, hvp⟩, hg1⟩ => by
          dsimp only at hc1 hvp hg1
          rcases rv with _ | _ | ⟨vp', t', i', m'⟩
          · run_simp [abortE]
            exact NoChallPRNG.pure (invMode_of_eq Δcka qep tL par t0 hst' (Or.inl hg1) hc1)
          · simp only [StateT.run_pure]
            exact NoChallPRNG.pure (invMode_of_eq Δcka qep tL par t0 hst' (Or.inl hg1) hc1)
          · dsimp only; split_ifs
            · simp only [StateT.run_pure]
              exact NoChallPRNG.pure (invMode_of_eq Δcka qep tL par t0 hst' (Or.inl hg1) hc1)
            · run_simp [commitE, hcom_eq, AuthL11.run_liftH]
              refine NoChallPRNG.pure (hst'.imp_right fun ⟨hgm, ht0, hes⟩ => ⟨hgm, ht0, ?_⟩)
              obtain ⟨rfl, hle, hid', htcur', hca_s⟩ := hvp vp' t' i' m' rfl
              rw [hes.vp_id P] at hid'; rw [hes.vp_tcur P] at hle htcur' hca_s
              have hc_le : c.1.1 ≤ qep := by
                by_cases hgt : qep < c.1.1
                · have hnew : c.1.1 = es.g.epoch P + 1 := by have := hes.ep_le P; omega
                  have hs := hca_s hgm hnew; rw [hes.cache_gt c.1.1 hgt] at hs; cases hs
                · omega
              exact invLeQep_accept (pos := ⟨P.other, c.1.1, i'⟩) qep hes hc1 hid' htcur' hc_le
            · run_simp
              exact NoChallPRNG.pure (invMode_of_eq Δcka qep tL par t0 hst' (Or.inr (by simp [hg1])) hc1)
            · simp only [StateT.run_pure]
              exact NoChallPRNG.pure (invMode_of_eq Δcka qep tL par t0 hst' (Or.inl hg1) hc1)
    · unfold implEDFPaperBucketRaw corrEPaperBucket
      run_simp [QueryImpl.add_apply]
      split_ifs
      · simp only [StateT.run_pure]; exact NoChallPRNG.pure hst'
      · rw [StateT.run_bind]
        exact (liftH_noChall es (revealMode_noChall cka prng fs Δcka qep tL par t0 gMain
          es.g P (es.g.st P) es.h)).bind fun ⟨rv, es1⟩ ⟨hc1, hg1⟩ => by
          dsimp only at hc1 hg1
          cases rv with
          | none =>
            run_simp [abortE]
            exact NoChallPRNG.pure (invMode_of_eq Δcka qep tL par t0 hst' (Or.inl hg1) hc1)
          | some _ =>
            run_simp
            refine NoChallPRNG.pure (hst'.imp_right fun ⟨hgm, ht0, hes⟩ => ⟨hgm, ht0, ?_⟩)
            dsimp only [SM.GameState.afterCorr, SM.GameState.leak]
            exact ⟨hes.vp_id, hes.vp_tcur, hes.ep_le, fun t' ht' => hc1 ▸ hes.cache_gt t' ht', hes.trans_le⟩
    · unfold implEDFPaperBucketRaw deliverForgeE
      run_simp [QueryImpl.add_apply]
      split_ifs
      · simp only [StateT.run_pure]; exact NoChallPRNG.pure hst'
      · cases htr : es.g.inTransit P.other c with
        | none => simp only [StateT.run_pure]; exact NoChallPRNG.pure hst'
        | some r =>
          dsimp only; split_ifs
          · simp only [StateT.run_pure]; exact NoChallPRNG.pure hst'
          · rw [StateT.run_bind]
            exact (liftH_noChall es (vRecvMode_noChall cka prng fs Δcka qep tL par t0 gMain
              es.g P (es.g.st P) c' none es.h hInact)).bind fun ⟨rv, es1⟩ ⟨⟨hc1, hvp⟩, hg1⟩ => by
              dsimp only at hc1 hvp hg1
              rcases rv with _ | _ | ⟨vp', t', i', m'⟩
              · run_simp [abortE]
                exact NoChallPRNG.pure (invMode_of_eq Δcka qep tL par t0 hst' (Or.inl hg1) hc1)
              · simp only [StateT.run_pure]
                exact NoChallPRNG.pure (invMode_of_eq Δcka qep tL par t0 hst' (Or.inl hg1) hc1)
              · dsimp only; split_ifs
                · simp only [StateT.run_pure]
                  exact NoChallPRNG.pure (invMode_of_eq Δcka qep tL par t0 hst' (Or.inl hg1) hc1)
                · run_simp [commitE, hcom_eq, AuthL11.run_liftH]
                  refine NoChallPRNG.pure (hst'.imp_right fun ⟨hgm, ht0, hes⟩ => ⟨hgm, ht0, ?_⟩)
                  obtain ⟨rfl, hle, hid', htcur', hca_s⟩ := hvp vp' t' i' m' rfl
                  rw [hes.vp_id P] at hid'; rw [hes.vp_tcur P] at hle htcur' hca_s
                  have hc_le : c'.1.1 ≤ qep := by
                    by_cases hgt : qep < c'.1.1
                    · have hnew : c'.1.1 = es.g.epoch P + 1 := by have := hes.ep_le P; omega
                      have hs := hca_s hgm hnew; rw [hes.cache_gt c'.1.1 hgt] at hs; cases hs
                    · omega
                  exact invLeQep_accept (pos := ⟨P.other, c'.1.1, i'⟩) qep hes hc1 hid' htcur' hc_le
                · run_simp
                  exact NoChallPRNG.pure (invMode_of_eq Δcka qep tL par t0 hst' (Or.inr (by simp [hg1])) hc1)
                · simp only [StateT.run_pure]
                  exact NoChallPRNG.pure (invMode_of_eq Δcka qep tL par t0 hst' (Or.inl hg1) hc1)
  unfold implEDFPaperBucketMode withWinEpDFMode
  cases gMain
  · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_mk]
    exact hraw.bind fun ⟨_, _⟩ hs' => NoChallPRNG.pure hs'
  · simp only [↓reduceIte, withWinEpDF, StateT.run_mk]
    exact hraw.bind fun ⟨_, _⟩ hs' => NoChallPRNG.pure hs'

private theorem simulateQ_mode_noChall (gMain : Bool) {α : Type}
    (oa : AuthL11.SMCompDF Γ T Sig SS RS M CCoins E α) (st : EsB × Option ℕ)
    (hst : InvMode gMain (3 + Δcka) qep tL par t0 st.1) :
    NoChallPRNG (Sig := Sig) (I := I) (K := K) (fun _ => True)
      ((simulateQ (implEDFPaperBucketMode (hkMode cka prng fs Δcka qep tL par t0 gMain)
        (2 + Δcka) qep fs.maxSkip (bucketAuthCfg Δcka tL par) gMain isHonestHdrPRNGBucket) oa).run st) := by
  induction oa using OracleComp.inductionOn generalizing st with
  | pure a => exact NoChallPRNG.pure trivial
  | query_bind q k ih =>
    simp only [simulateQ_query_bind, StateT.run_bind]
    exact (implMode_step_noChall cka prng fs Δcka qep tL par t0 gMain q st hst).bind fun ⟨u, st'⟩ hst' => ih u st' hst'

private theorem redMode_noChall (gMain : Bool) (lam : I)
    (out : Option (Bool × (EsB × Option ℕ)) → Bool)
    (hcond : isActiveBucketEpoch (3 + Δcka) tL par t0 = false ∨ (gMain = true ∧ t0 = qep + 1))
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    NoChallPRNG (Sig := Sig) (I := I) (K := K) (fun _ => True)
      (do
        let r ← engRunDFPaperBucketMode (hkMode cka prng fs Δcka qep tL par t0 gMain)
          (2 + Δcka) qep fs.maxSkip (bucketAuthCfg Δcka tL par) gMain isHonestHdrPRNGBucket
          (initPRNGBucketHybrid cka prng fs lam (3 + Δcka) tL par t0) {} false A
        return out r) := by
  have hskip0 : 0 = t0 → isActiveBucketEpoch (3 + Δcka) tL par t0 = false := fun h0 => by
    rcases hcond with hin | ⟨_, ht0⟩
    · exact hin
    · omega
  unfold engRunDFPaperBucketMode initPRNGBucketHybrid; run_simp
  refine (NoChallPRNG.lift_sampleT KC ({} : PRNGBucketState T Sig K I)).bind fun ⟨kc, h1⟩ hc1 => ?_
  dsimp only at hc1; subst h1
  refine (rootPRNGBucketHybrid_noChall prng (3 + Δcka) tL par t0 0 false lam none _ hskip0).bind
    fun ⟨o, h2⟩ hc2 => ?_
  dsimp only at hc2
  rcases o with _ | ⟨σ0, k0⟩
  · run_simp; exact NoChallPRNG.pure trivial
  · run_simp
    let g0 : Ctx Γ T (Option Sig) SS RS M E :=
      { st := fun P => match P with
          | .A => (mkParties (cka.initA kc) (cka.initB kc) σ0 (fs.initSender k0) (fs.initReceiver k0)).1
          | .B => (mkParties (cka.initA kc) (cka.initB kc) σ0 (fs.initSender k0) (fs.initReceiver k0)).2
        b := false }
    have hinit : InvMode (M := M) (E := E) gMain (3 + Δcka) qep tL par t0 { g := g0, h := h2 } :=
      hcond.imp_right fun ⟨hgm, ht0⟩ => ⟨hgm, ht0,
        ⟨fun P => by cases P <;> rfl, fun P => by cases P <;> rfl, fun _ => Nat.zero_le qep,
         fun t' _ => congrFun hc2 t', fun _ hr => by cases hr⟩⟩
    exact (simulateQ_mode_noChall cka prng fs Δcka qep tL par t0 gMain A (_, none) hinit).bind
      fun _ _ => NoChallPRNG.pure trivial

end ModeStep

theorem prng_advantage_redPRNGAuthDFPaperBucketMain_eq_zero_of_inactive_impl
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep : ℕ)
    (tL : Option ℕ) (par : Bool) (t0 : ℕ)
    (hInact : isActiveBucketEpoch (3 + Δcka) tL par t0 = false)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    PRFPRNG.advantage prng
      (redPRNGAuthDFPaperBucketMain cka prng fs lam Δcka qep tL par t0 A) = 0 :=
  prng_advantage_eq_zero_of_noChall prng _
    (redMode_noChall cka prng fs Δcka qep tL par t0 true lam
      (fun r => match r with | none => false | some (_, st) => authOutBucketPaperAt (2 + Δcka) tL t0 st)
      (Or.inl hInact) A)

theorem prng_advantage_redPRNGAuthDFPaperBucketMain_top_eq_zero_impl
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep : ℕ)
    (tL : Option ℕ) (par : Bool)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    PRFPRNG.advantage prng
      (redPRNGAuthDFPaperBucketMain cka prng fs lam Δcka qep tL par (qep + 1) A) = 0 :=
  prng_advantage_eq_zero_of_noChall prng _
    (redMode_noChall cka prng fs Δcka qep tL par (qep + 1) true lam
      (fun r => match r with | none => false | some (_, st) => authOutBucketPaperAt (2 + Δcka) tL (qep + 1) st)
      (Or.inr ⟨rfl, rfl⟩) A)

theorem prng_advantage_redPRNGAuthDFPaperBucketForgedHdr_eq_zero_of_inactive_impl
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep : ℕ)
    (tL : Option ℕ) (par : Bool) (t0 : ℕ)
    (hInact : isActiveBucketEpoch (3 + Δcka) tL par t0 = false)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    PRFPRNG.advantage prng
      (redPRNGAuthDFPaperBucketForgedHdr cka prng fs lam Δcka qep tL par t0 A) = 0 :=
  prng_advantage_eq_zero_of_noChall prng _
    (redMode_noChall cka prng fs Δcka qep tL par t0 false lam
      (fun r => match r with | none => false | some (_, st) => authOutBucketPaper (2 + Δcka) tL st)
      (Or.inl hInact) A)

end NoChallPRNGProofs

end CryptoGames.SM.Construction.DeliverForge
