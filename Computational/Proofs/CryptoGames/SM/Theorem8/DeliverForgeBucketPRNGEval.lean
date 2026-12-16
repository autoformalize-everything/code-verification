/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgeBucketPRNGDefs -- proof-setup: allow-public-import
import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgeBucketPRNGEvalHooks
import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgeBucketPRNGSplitEvalHooks
import Computational.Proofs.ReductionDsl.SM.DeliverForgeBucketSimEval
import Computational.Proofs.ReductionDsl.Bridge
import Computational.Proofs.ReductionDsl.Notation
import ProofLib.Solvers

set_option autoImplicit false
set_option linter.unusedSectionVars false

open OracleSpec OracleComp

namespace CryptoGames.SM.Construction

open ReductionDsl CryptoGames.CKA CryptoGames.PRFPRNG CryptoGames.FSAEAD CryptoGames.SM CryptoGames.SM.Engine
open CryptoGames.SM.Construction.DeliverForge
open scoped Computational.Proofs.ReductionDsl.Notation
open Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgeBucketPRNGSplitEvalHooks
  (initPRNGBucketRaw initPRNGBucketHybridEStateC_eval simulateQ_sampleT_run_bucket
   rootPRNGBucketHybrid_zero_support_some initPRNGBucketRaw_inv initPRNGBucketRaw_vrInv
   prngBucketHBoundedStep prngBucketHBoundedStep_mono hooksPRNGBucketSplitGen
   hooksPRNGBucketSplitPaperC_agrees_vr hooksPRNGBucketSplit_vrInv isHonestHdrPRNGBucketE_eval
   implEDFBucketRawChoice_bounded_of_hooks implEDFPaperBucketRaw_split_bounded)

section Helpers

variable {KC Γ CCoins T I KR RSt K SS RS M E : Type}
  {ckaInitA ckaInitB : KC → Γ} {ckaSend : Γ → CCoins → Γ × T × I}
  {ckaReceive : Γ → T → Γ × I} {prngInit : KR → RSt} {prngUp : RSt → I → RSt × K}
  {fsInitSender : K → SS} {fsInitReceiver : K → RS} {fsSend : SS → Header T → M → SS × E}
  {fsReceive : RS → Header T → E → Option (RS × ℕ × M)}
  {eqT : T → T → Bool} {eqI : I → I → Bool} {eqM : M → M → Bool} {eqE : E → E → Bool}
  {lam : I} {defaultE : E} {sampKR : ProbComp KR} {sampKC : ProbComp KC}
  {sampCCoins : ProbComp CCoins} {sampI : ProbComp I} {sampK : ProbComp K}

local notation "Sev" => prngSig KC Γ CCoins T I KR RSt K SS RS M E
local notation "OOev" =>
  prngOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE
local notation "IIev" =>
  prngIface KC Γ CCoins T I KR RSt K SS RS M E sampKR sampKC sampCCoins sampI sampK
local notation "pbEsTyEv" => @prngBucketEsTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "pbRedEsTyEv" => @prngBucketRedEsTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "EsPB" => EState (VP Γ T (Option RSt) SS RS) M (Header T × E) (PRNGBucketState T RSt K I)
local notation "CodDF" => ckaSMCodecDF KC Γ CCoins T I KR RSt K SS RS M E
local notation "hkSplitC" =>
  hooksPRNGBucketSplitPaperC (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
    (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
    (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
    (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
    (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
    (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK)
local notation "cfgPBC" =>
  bucketParPaperAuthCfgEC (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
    (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
    (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
    (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
    (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
local notation "dfSplitProgGen" =>
  redPRNGAuthDFPaperBucketSplitProgGen (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
    (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
    (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
    (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
    (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
    (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK)

private theorem prng_advantage_of_raw_eval
    [DecidableEq I] [SampleableType KR] [SampleableType KC] [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E)
    (Δcka : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ)
    (progEval : PRFPRNG.AdversaryComp RSt I K Bool) (kRun : EsPB → PRFPRNG.AdversaryComp RSt I K Bool)
    (hEval : progEval = (initPRNGBucketRaw cka prng fs lam (3 + Δcka) tL par t false >>= kRun)) :
    PRFPRNG.advantage prng progEval =
      PRFPRNG.advantage prng (show PRFPRNG.AdversaryComp RSt I K Bool from do
        let (vpOpt, h₁) ← (initPRNGBucketHybrid cka prng fs lam (3 + Δcka) tL par t).run {}
        match vpOpt with
        | none => pure false
        | some (vpA, vpB) =>
          kRun { g := { st := fun | .A => vpA | .B => vpB, b := false }, h := h₁, abort := false }) := by
  have hGame : PRFPRNG.game prng progEval =
      PRFPRNG.game prng (show PRFPRNG.AdversaryComp RSt I K Bool from do
        let (vpOpt, h₁) ← (initPRNGBucketHybrid cka prng fs lam (3 + Δcka) tL par t).run {}
        match vpOpt with
        | none => pure false
        | some (vpA, vpB) =>
          kRun { g := { st := fun | .A => vpA | .B => vpB, b := false }, h := h₁, abort := false }) := by
    unfold PRFPRNG.game; refine bind_congr fun b_prng => ?_
    have hBr : PRFPRNG.branch prng b_prng progEval =
        PRFPRNG.branch prng b_prng (show PRFPRNG.AdversaryComp RSt I K Bool from do
          let (vpOpt, h₁) ← (initPRNGBucketHybrid cka prng fs lam (3 + Δcka) tL par t).run {}
          match vpOpt with
          | none => pure false
          | some (vpA, vpB) =>
            kRun { g := { st := fun | .A => vpA | .B => vpB, b := false }, h := h₁, abort := false }) := by
      rw [hEval]; unfold PRFPRNG.branch initPRNGBucketHybrid initPRNGBucketRaw
      refine bind_congr fun kr => ?_
      rw [StateT.run'_eq, StateT.run'_eq]; refine congrArg (Prod.fst <$> ·) ?_
      simp only [StateT.run_bind, StateT.run_lift, simulateQ_bind, simulateQ_sampleT_run_bucket,
        bind_assoc, pure_bind]
      refine bind_congr fun kc => ?_
      refine OracleComp.bind_congr_of_forall_mem_support _ fun ⟨⟨step, h₀⟩, sp⟩ hmem => ?_
      obtain ⟨_, _, rfl⟩ := rootPRNGBucketHybrid_zero_support_some (T := T)
        prng (3 + Δcka) tL par t lam kr b_prng step h₀ sp hmem
      simp only [StateT.run_pure, simulateQ_pure, pure_bind]; rfl
    unfold PRFPRNG.branch at hBr; simp only [← bind_assoc]
    exact congrArg (· >>= fun b' => pure (b_prng == b')) hBr
  unfold PRFPRNG.advantage; rw [hGame]

private abbrev finEnv (tWin : ℕ) (b' : Bool) (es' : EsPB) :
    Env [.nat, pbRedEsTyEv, pbRedEsTyEv, .bool] :=
  Env.cons (t := .nat) tWin
    (Env.cons (t := pbRedEsTyEv) (esEnc prngVpEnc prngBucketHsEnc es', some tWin)
      (Env.cons (t := pbRedEsTyEv) (esEnc prngVpEnc prngBucketHsEnc es', some tWin)
        (Env.cons (t := (.bool : Ty Sev)) b' .nil)))

private theorem authOutBucketPaper_eval
    [DecidableEq T] [DecidableEq M] [DecidableEq E]
    (L Δcka tWin : ℕ) (tL : Option ℕ) (b' : Bool) (es' : EsPB)
    (hBnd' : SMStateBoundedEngine L es'.g) (lcB : Bool)
    (lcE : Expr OOev [.nat, pbRedEsTyEv, pbRedEsTyEv, .bool] .bool)
    (hlc : lcE.eval (finEnv tWin b' es') = lcB) :
    (Expr.and (Expr.and (Expr.and (Expr.not (esAbort (O' := OOev) (.fst .v1)))
        (cGsWin (O' := OOev) (esG (.fst .v1))))
        (cAuthOKE (O' := OOev) L (2 + Δcka) (optNatLit tL) (.var Var.zero) (esG (.fst .v1)))) lcE).eval
        (finEnv tWin b' es') =
      (authOutBucketPaper (2 + Δcka) tL (es', some tWin) && lcB) := by
  have hAuth := cAuthOKE_eval (vpEncFn := vpTblEnc) (O' := OOev) L (2 + Δcka)
    (optNatLit tL) (.var Var.zero) (esG (.fst .v1)) (finEnv tWin b' es') es'.g
    hBnd'.leaks_le hBnd'.corrs_le rfl
  have htL : (optNatLit (O' := OOev) tL).eval (finEnv tWin b' es') = tL := by cases tL <;> rfl
  unfold authOutBucketPaper authOutBucket authOut
  simp only [Expr.eval, show (esAbort (O' := OOev) (.fst .v1)).eval (finEnv tWin b' es') = es'.abort from rfl,
    show (cGsWin (O' := OOev) (esG (.fst .v1))).eval (finEnv tWin b' es') = es'.g.win from rfl, hAuth, htL,
    hlc, Bool.and_assoc]; rfl

private theorem lcCaseOpt_eval [DecidableEq T] [DecidableEq M] [DecidableEq E]
    (t tWin : ℕ) (b' : Bool) (es' : EsPB) :
    (Expr.caseOpt (prngBucketHsLc (O := OOev) (esH (.fst .v1))) (.bool true)
      (.not (.lt (.var Var.zero) (.nat t)))).eval (finEnv tWin b' es') =
      (match es'.h.lc with | none => true | some e => decide (t ≤ e)) := by
  simp only [Expr.eval, show (prngBucketHsLc (O := OOev) (esH (.fst .v1))).eval (finEnv tWin b' es') = es'.h.lc from rfl]
  rcases es'.h.lc with _ | e
  · rfl
  · change (!@decide (e < t) _) = decide (t ≤ e)
    by_cases h : e < t <;> simp [h, Nat.not_lt.mp]

private theorem mem_support_implEDFPaperBucketMode
    [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    (hk : Hooks (PRFPRNG.spec RSt I K) (PRNGBucketState T RSt K I)
      Γ T RSt SS RS M E CCoins Γ (Option RSt) SS RS)
    (Δ qep maxSkip : ℕ) (cfg : Config M) (gMain : Bool)
    (q : (unifSpec + specDF (PartyState Γ T RSt SS RS) M CCoins (Header T × E)).Domain)
    (s : EsPB) (winEp : Option ℕ)
    (u : (unifSpec + specDF (PartyState Γ T RSt SS RS) M CCoins (Header T × E)).Range q)
    (s₁ : EsPB) (winEp₁ : Option ℕ)
    (hmem : (u, (s₁, winEp₁)) ∈
      support ((implEDFPaperBucketMode hk Δ qep maxSkip cfg gMain isHonestHdrPRNGBucket q).run (s, winEp))) :
    (u, s₁) ∈ support ((implEDFPaperBucketRaw hk Δ qep maxSkip cfg q).run s) := by
  unfold implEDFPaperBucketMode withWinEpDFMode withWinEpDF at hmem
  cases gMain <;>
  · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_mk] at hmem
    rw [mem_support_bind_iff] at hmem; obtain ⟨⟨_, _⟩, hr, hp⟩ := hmem
    simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl, _⟩; exact hr

section SplitHandle

variable [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
  [SampleableType CCoins] [SampleableType K]
  (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
  (fs : FSAEADScheme K SS RS (Header T) M E)
  (L B Δcka Δbucket qep maxSkip : ℕ) (tL : Option ℕ) (par gMain : Bool) (t0 : ℕ)

private theorem rdecDF_splitHandle_inject_eval
    (cfg : Config M) (hCfg : ConfigECAgrees (cfgPBC Δbucket tL par) cfg)
    (heqT : eqT = (· == ·)) (heqE : eqE = (· == ·)) {m : ℕ} {VROk : RS → Prop}
    (hHk : HooksCAgrees prngBucketHsEnc (prngBucketHBoundedStep L (m + 1))
      (HBoundedPost := prngBucketHBoundedStep L m) (VROk := VROk)
      (hkSplitC L B Δbucket qep tL par gMain t0)
      (hooksPRNGBucketSplitGen cka prng fs Δbucket qep tL par gMain t0))
    (es : EsPB) (winEp : Option ℕ) (P : Party) (c : Header T × E)
    (hHB : prngBucketHBoundedStep L (m + 1) es.h) (hBound : SMStateBoundedEngine L es.g)
    (hVR : ∀ t v, (es.g.st P).vR t = some v → VROk v) :
    ((fun p => ((CodDF).rdec (.inl (.inl (.inr (P, c)))) p.1, p.2)) <$>
      ((dfSplitProgGen L B Δcka Δbucket qep maxSkip tL par gMain t0).handle).eval
        (.cons (esEnc prngVpEnc prngBucketHsEnc es, winEp)
          (.cons ((CodDF).qenc (.inl (.inl (.inr (P, c))))) .nil))) =
      Prod.map id (Prod.map (esEnc prngVpEnc prngBucketHsEnc) id) <$>
        ((implEDFPaperBucketMode (hooksPRNGBucketSplitGen cka prng fs Δbucket qep tL par gMain t0)
          (2 + Δcka) qep maxSkip cfg gMain isHonestHdrPRNGBucket) (.inr (.inl (.inl (.inr (P, c)))))).run (es, winEp) := by
  let hkC := hkSplitC L B Δbucket qep tL par gMain t0
  let hk := hooksPRNGBucketSplitGen cka prng fs Δbucket qep tL par gMain t0
  let cfgC := cfgPBC Δbucket tL par
  let ρ₀ : Env [.prod pbEsTyEv (.opt .nat), ckaSMQDF KC Γ CCoins T I KR RSt K SS RS M E] :=
    .cons (esEnc prngVpEnc prngBucketHsEnc es, winEp) (.cons ((CodDF).qenc (.inl (.inl (.inr (P, c))))) .nil)
  have hVpEnc : @vpTblEnc KC Γ CCoins T I KR RSt K SS RS M E
      (.base .γ) (.opt (.base .sig)) (.base .ss) (.base .rs) = prngVpEnc := rfl
  dsimp only [redPRNGAuthDFPaperBucketSplitProgGen]; rw [eval_bind_ret]
  rw [show (Expr.pair (.fst (Expr.v0 (O := OOev))) (.pair (.snd .v0) .v1)).eval ρ₀ =
      (esEnc prngVpEnc prngBucketHsEnc es, winEp, (CodDF).qenc (.inl (.inl (.inr (P, c))))) from rfl]
  rw [eval_caseSum_inl rfl, eval_caseSum_inl rfl, eval_caseSum_inr rfl, eval_bind]
  rw [injectEC_eval prngBucketHsEnc (prngBucketHBoundedStep L (m + 1)) hkC hk hHk
    L (2 + Δcka) qep cfgC cfg hCfg heqT heqE _ _ _ es P c hHB hBound hVR rfl rfl, hVpEnc]
  clear hHk; unfold implEDFPaperBucketMode withWinEpDFMode withWinEpDF
  cases gMain <;>
  · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_mk, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
    refine bind_congr fun ⟨out, es'⟩ => ?_
    have hOut : (CodDF).rdec (.inl (.inl (.inr (P, c)))) (.inl (.inl (.inr (Option.map smRrEnc out)))) = out := by
      rcases out with _ | (_ | ⟨_, _, _⟩) <;> rfl
    rw [eval_ret, pure_bind]; dsimp only [Function.comp_apply, Prod.map]
    rw [pair_eval, pair_eval,
      show (Expr.inl (.inl (.inr (.fst (Expr.v0 (O := OOev)))))).eval _ = Sum.inl (Sum.inl (Sum.inr (Option.map smRrEnc out))) from rfl,
      show (Expr.snd (Expr.v0 (O := OOev))).eval _ = esEnc prngVpEnc prngBucketHsEnc es' from rfl]
    refine congrArg pure (Prod.ext hOut (Prod.ext rfl ?_))
    rw [ite_eval, and_eval, and_eval, not_eval, orE_eval, and_eval, not_eval,
      isHonestHdrPRNGBucketE_eval heqT (esH (.fst (Expr.v4 (O := OOev)))) (.fst (.snd .v1)) _ es.h c.1 rfl rfl]
    cases P <;>
    · change (if ((!es.g.win && es'.g.win) && (_ || (decide (c.1.1 = (es.g.st _).tcur + 1) &&
          !isHonestHdrPRNGBucket es.h c.1))) = true then some c.1.1 else winEp) = _
      cases (!es.g.win && es'.g.win) <;>
        cases (decide (c.1.1 = (es.g.st _).tcur + 1) && !isHonestHdrPRNGBucket es.h c.1) <;> rfl

private theorem rdecDF_splitHandle_eval (hDefaultE : defaultE = default)
    (cfg : Config M) (hCfg : ConfigECAgrees (cfgPBC Δbucket tL par) cfg) (hCfgWin : cfg.deliverWin = false)
    (heqT : eqT = (· == ·)) (heqM : eqM = (· == ·)) (heqE : eqE = (· == ·))
    {m : ℕ} {VROk : RS → Prop}
    (hHk : HooksCAgrees prngBucketHsEnc (prngBucketHBoundedStep L (m + 1))
      (HBoundedPost := prngBucketHBoundedStep L m) (VROk := VROk)
      (hkSplitC L B Δbucket qep tL par gMain t0)
      (hooksPRNGBucketSplitGen cka prng fs Δbucket qep tL par gMain t0))
    (es : EsPB) (winEp : Option ℕ) (q : (SM.specDF (PartyState Γ T RSt SS RS) M CCoins (Header T × E)).Domain)
    (hHB : prngBucketHBoundedStep L (m + 1) es.h) (hBound : SMStateBoundedEngine L es.g)
    (hVR : ∀ P t v, (es.g.st P).vR t = some v → VROk v) :
    ((fun p => ((CodDF).rdec q p.1, p.2)) <$>
      ((dfSplitProgGen L B Δcka Δbucket qep maxSkip tL par gMain t0).handle).eval
        (.cons (esEnc prngVpEnc prngBucketHsEnc es, winEp) (.cons ((CodDF).qenc q) .nil))) =
      Prod.map id (Prod.map (esEnc prngVpEnc prngBucketHsEnc) id) <$>
        ((implEDFPaperBucketMode (hooksPRNGBucketSplitGen cka prng fs Δbucket qep tL par gMain t0)
          (2 + Δcka) qep maxSkip cfg gMain isHonestHdrPRNGBucket) (.inr q)).run (es, winEp) := by
  let hkC := hkSplitC L B Δbucket qep tL par gMain t0
  let hk := hooksPRNGBucketSplitGen cka prng fs Δbucket qep tL par gMain t0
  let cfgC := cfgPBC Δbucket tL par
  let splitH := (dfSplitProgGen L B Δcka Δbucket qep maxSkip tL par gMain t0).handle
  let ρ₀ : Env [.prod pbEsTyEv (.opt .nat), ckaSMQDF KC Γ CCoins T I KR RSt K SS RS M E] :=
    .cons (esEnc prngVpEnc prngBucketHsEnc es, winEp) (.cons ((CodDF).qenc q) .nil)
  have hPaper := Engine.rdecDF_bucketHandleDFPaperC_eval hDefaultE prngBucketHsEnc
    (prngBucketHBoundedStep L (m + 1)) hkC hk hHk L (2 + Δcka) qep maxSkip cfgC cfg hCfg hCfgWin
    heqT heqM heqE .v0 .v1 ρ₀ es winEp q hHB hBound hVR rfl rfl
  have hVpEnc : @vpTblEnc KC Γ CCoins T I KR RSt K SS RS M E
      (.base .γ) (.opt (.base .sig)) (.base .ss) (.base .rs) = prngVpEnc := rfl
  have hPair : (Expr.pair (.fst (Expr.v0 (O := OOev))) (.pair (.snd .v0) .v1)).eval ρ₀ =
      (esEnc prngVpEnc prngBucketHsEnc es, winEp, (CodDF).qenc q) := rfl
  have hWinEq : splitH.eval ρ₀ = (Engine.bucketHandleDFPaperC hkC L (2 + Δcka) qep maxSkip cfgC .v0 .v1).eval ρ₀ →
      (∀ out es', (out, es') ∈ support ((implEDFPaperBucketRaw hk (2 + Δcka) qep maxSkip cfg (.inr q)).run es) →
        es'.g.win = es.g.win) →
      ((fun p => ((CodDF).rdec q p.1, p.2)) <$> splitH.eval ρ₀) =
        Prod.map id (Prod.map (esEnc prngVpEnc prngBucketHsEnc) id) <$>
          ((implEDFPaperBucketMode hk (2 + Δcka) qep maxSkip cfg gMain isHonestHdrPRNGBucket) (.inr q)).run (es, winEp) :=
    fun hEq hwin => (congrArg _ hEq).trans (hPaper.trans (by
      by_cases hgm : gMain = true
      · simp only [implEDFPaperBucketMode, withWinEpDFMode, hgm, ↓reduceIte]; rfl
      · have hgf : gMain = false := Bool.eq_false_iff.mpr hgm
        unfold implEDFPaperBucketMode withWinEpDFMode implEDFPaperBucket withWinEpDF
        simp only [hgf, Bool.false_eq_true, ↓reduceIte, StateT.run_mk, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
        refine OracleComp.bind_congr_of_forall_mem_support _ fun ⟨out, es'⟩ hmem => ?_
        have hnf : (!es.g.win && es'.g.win) = false := by rw [hwin out es' hmem]; cases es.g.win <;> rfl
        simp [hnf]))
  rcases q with ((((⟨P, msg, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩
  · exact hWinEq (by
        dsimp only [splitH, redPRNGAuthDFPaperBucketSplitProgGen, Engine.bucketHandleDFPaperC, Engine.bucketHandleDFByCorrC, hkC, cfgC]
        rw [eval_bind_ret, eval_bind_ret, hPair, eval_caseSum_inl rfl, eval_caseSum_inl rfl, eval_caseSum_inl rfl,
          eval_caseSum_inl rfl, eval_caseSum_inl rfl, eval_caseSum_inl rfl, eval_caseSum_inl rfl, eval_caseSum_inl rfl,
          eval_caseSum_inl rfl, eval_caseSum_inl rfl])
      fun out es' hmem => Engine.transmitEBucket_win_eq hk (2 + Δcka) qep es (P, msg, r) (out, es') hmem
  · exact hWinEq (by
        dsimp only [splitH, redPRNGAuthDFPaperBucketSplitProgGen, Engine.bucketHandleDFPaperC, Engine.bucketHandleDFByCorrC, hkC, cfgC]
        rw [eval_bind_ret, eval_bind_ret, hPair, eval_caseSum_inl rfl, eval_caseSum_inl rfl, eval_caseSum_inl rfl,
          eval_caseSum_inl rfl, eval_caseSum_inr rfl, eval_caseSum_inl rfl, eval_caseSum_inl rfl, eval_caseSum_inl rfl,
          eval_caseSum_inl rfl, eval_caseSum_inr rfl])
      fun out es' hmem => by
        simp only [implEDFPaperBucketRaw, QueryImpl.add_apply, challEBucket, StateT.run_pure,
          support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem; rw [hmem.2]
  · exact hWinEq (by
        dsimp only [splitH, redPRNGAuthDFPaperBucketSplitProgGen, Engine.bucketHandleDFPaperC, Engine.bucketHandleDFByCorrC, hkC, cfgC]
        rw [eval_bind_ret, eval_bind_ret, hPair, eval_caseSum_inl rfl, eval_caseSum_inl rfl, eval_caseSum_inl rfl,
          eval_caseSum_inr rfl, eval_caseSum_inl rfl, eval_caseSum_inl rfl, eval_caseSum_inl rfl, eval_caseSum_inr rfl])
      fun out es' hmem => Engine.deliverE_win_eq_of_deliverWin_false hk cfg hCfgWin es (P, c) (out, es') hmem
  · exact rdecDF_splitHandle_inject_eval cka prng fs L B Δcka Δbucket qep maxSkip tL par gMain t0
      cfg hCfg heqT heqE hHk es winEp P c hHB hBound (hVR P)
  · exact hWinEq (by
        dsimp only [splitH, redPRNGAuthDFPaperBucketSplitProgGen, Engine.bucketHandleDFPaperC,
          Engine.bucketHandleDFByCorrC, hkC, cfgC, hooksPRNGBucketSplitPaperC]
        rw [eval_bind_ret, eval_bind_ret, hPair, eval_caseSum_inl rfl, eval_caseSum_inr rfl,
          eval_caseSum_inl rfl, eval_caseSum_inr rfl])
      fun out es' hmem => Engine.corrEPaperBucket_win_eq hk es P (out, es') hmem
  · dsimp only [redPRNGAuthDFPaperBucketSplitProgGen]; rw [eval_bind_ret, hPair]
    rw [eval_caseSum_inr rfl, eval_bind]
    rw [deliverForgeEC_eval prngBucketHsEnc (prngBucketHBoundedStep L (m + 1)) hkC hk hHk
      L (2 + Δcka) qep cfgC cfg hCfg heqT heqE _ _ _ es P c c' hHB hBound (hVR P) rfl rfl, hVpEnc]
    unfold implEDFPaperBucketMode withWinEpDFMode withWinEpDF
    clear hPaper hHk hWinEq; cases gMain <;>
    · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_mk, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
      refine bind_congr fun ⟨out, es'⟩ => ?_
      have hOut : (CodDF).rdec (.inr (P, c, c')) (.inr (Option.map smRrEnc out)) = out := by
        rcases out with _ | (_ | ⟨_, _, _⟩) <;> rfl
      rw [eval_ret, pure_bind]; dsimp only [Function.comp_apply, Prod.map]
      rw [pair_eval, pair_eval,
        show (Expr.inr (.fst (Expr.v0 (O := OOev)))).eval _ = Sum.inr (Option.map smRrEnc out) from rfl,
        show (Expr.snd (Expr.v0 (O := OOev))).eval _ = esEnc prngVpEnc prngBucketHsEnc es' from rfl]
      refine congrArg pure (Prod.ext hOut (Prod.ext rfl ?_))
      change (if ((!es.g.win && es'.g.win) && _) = true then some c'.1.1 else winEp) = _
      cases (!es.g.win && es'.g.win) <;> rfl

private theorem simulateQ_splitHandle_vr_eq (hDefaultE : defaultE = default) (B_q : ℕ)
    {VROkStep : ℕ → RS → Prop}
    (hHk : ∀ {m : ℕ}, HooksCAgrees prngBucketHsEnc (prngBucketHBoundedStep L (m + 1))
      (HBoundedPost := prngBucketHBoundedStep L m) (VROk := VROkStep B_q)
      (hkSplitC L B (3 + Δcka) qep tL par gMain t0)
      (hooksPRNGBucketSplitGen cka prng fs (3 + Δcka) qep tL par gMain t0))
    (hVRHk : HooksVRInv VROkStep (hooksPRNGBucketSplitGen cka prng fs (3 + Δcka) qep tL par gMain t0))
    (heqT : eqT = (· == ·)) (heqM : eqM = (· == ·)) (heqE : eqE = (· == ·)) :
    ∀ {α : Type} {oa : OracleComp (unifSpec + SM.specDF (PartyState Γ T RSt SS RS) M CCoins (Header T × E)) α} {qAdv : ℕ},
      oa.IsQueryBoundP (isGameQuery (G := SM.specDF (PartyState Γ T RSt SS RS) M CCoins (Header T × E))) qAdv →
      ∀ (es : EsPB) (winEp : Option ℕ),
        prngBucketHBoundedStep L qAdv es.h → SMEngineInv L B_q qAdv es.g → SMVRInv VROkStep B_q qAdv es.g →
        (simulateQ (handlerImpl (C := CodDF)
            ((dfSplitProgGen L B Δcka (3 + Δcka) qep fs.maxSkip tL par gMain t0).handle)) oa).run
          (esEnc prngVpEnc prngBucketHsEnc es, winEp) =
          (Prod.map id (Prod.map (esEnc prngVpEnc prngBucketHsEnc) id) <$>
            (simulateQ (implEDFPaperBucketMode (hooksPRNGBucketSplitGen cka prng fs (3 + Δcka) qep tL par gMain t0)
              (2 + Δcka) qep fs.maxSkip (bucketAuthCfg Δcka tL par) gMain isHonestHdrPRNGBucket) oa).run (es, winEp)) ∧
        ∀ res ∈ support ((simulateQ (implEDFPaperBucketMode
            (hooksPRNGBucketSplitGen cka prng fs (3 + Δcka) qep tL par gMain t0)
            (2 + Δcka) qep fs.maxSkip (bucketAuthCfg Δcka tL par) gMain isHonestHdrPRNGBucket) oa).run (es, winEp)),
          prngBucketHBoundedStep L 0 res.2.1.h ∧ SMEngineInv L B_q 0 res.2.1.g ∧ res.2.1.g.b = es.g.b := by
  let hk := hooksPRNGBucketSplitGen cka prng fs (3 + Δcka) qep tL par gMain t0
  let cfg := bucketAuthCfg (Msg := M) Δcka tL par
  let handleComp : Comp OOev IIev
      [.prod pbEsTyEv (.opt .nat), ckaSMQDF KC Γ CCoins T I KR RSt K SS RS M E]
      (.prod (ckaSMRDF KC Γ CCoins T I KR RSt K SS RS M E) (.prod pbEsTyEv (.opt .nat))) :=
    (dfSplitProgGen L B Δcka (3 + Δcka) qep fs.maxSkip tL par gMain t0).handle
  change ∀ {α : Type} {oa : OracleComp _ α} {qAdv : ℕ},
    oa.IsQueryBoundP (isGameQuery (G := SM.specDF (PartyState Γ T RSt SS RS) M CCoins (Header T × E))) qAdv →
    ∀ (es : EsPB) (winEp : Option ℕ),
      prngBucketHBoundedStep L qAdv es.h → SMEngineInv L B_q qAdv es.g → SMVRInv VROkStep B_q qAdv es.g →
      (simulateQ (handlerImpl (C := CodDF) handleComp) oa).run (esEnc prngVpEnc prngBucketHsEnc es, winEp) =
        (Prod.map id (Prod.map (esEnc prngVpEnc prngBucketHsEnc) id) <$>
          (simulateQ (implEDFPaperBucketMode hk (2 + Δcka) qep fs.maxSkip cfg gMain isHonestHdrPRNGBucket) oa).run (es, winEp)) ∧
      ∀ res ∈ support ((simulateQ (implEDFPaperBucketMode hk (2 + Δcka) qep fs.maxSkip cfg gMain isHonestHdrPRNGBucket)
          oa).run (es, winEp)),
        prngBucketHBoundedStep L 0 res.2.1.h ∧ SMEngineInv L B_q 0 res.2.1.g ∧ res.2.1.g.b = es.g.b
  intro α oa; induction oa using OracleComp.inductionOn with
  | pure _ =>
    intro qAdv _ es _ hHB hInv _
    refine ⟨by simp [simulateQ_pure, StateT.run_pure, Prod.map], fun res hmem => ?_⟩
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem; subst hmem
    exact ⟨prngBucketHBoundedStep_mono (Nat.zero_le qAdv) hHB, hInv.mono (Nat.zero_le qAdv), rfl⟩
  | query_bind q mx ih =>
    intro qAdv hq es winEp hHB hInv hVR
    rw [isQueryBoundP_query_bind_iff] at hq
    rw [OracleComp.run_simulateQ_query_bind, OracleComp.run_simulateQ_query_bind]
    cases q with
    | inl n =>
      have hCoinL : ((handlerImpl (C := CodDF) handleComp) (.inl n)).run (esEnc prngVpEnc prngBucketHsEnc es, winEp) =
          (fun u => (u, (esEnc prngVpEnc prngBucketHsEnc es, winEp))) <$> query (spec := unifSpec + PRFPRNG.spec RSt I K) (.inl n) := by
        simp [handlerImpl, StateT.run_lift, map_eq_bind_pure_comp]
      have hCoinR : ((implEDFPaperBucketMode hk (2 + Δcka) qep fs.maxSkip cfg gMain isHonestHdrPRNGBucket) (.inl n)).run (es, winEp) =
          (fun u => (u, (es, winEp))) <$> query (spec := unifSpec + PRFPRNG.spec RSt I K) (.inl n) := by
        have hw : (!es.g.win && es.g.win) = false := by cases es.g.win <;> rfl
        by_cases hgm : gMain = true
        · unfold implEDFPaperBucketMode withWinEpDFMode withWinEpDF
          simp only [hgm, ↓reduceIte, StateT.run_mk]
          change (do let x ← (coinsE n).run es; pure _) = _
          simp only [coinsE, StateT.run_lift, map_eq_bind_pure_comp, bind_assoc, pure_bind, hw, Bool.false_eq_true, ↓reduceIte]; rfl
        · have hgf : gMain = false := Bool.eq_false_iff.mpr hgm
          unfold implEDFPaperBucketMode withWinEpDFMode withWinEpDF
          simp only [hgf, Bool.false_eq_true, ↓reduceIte, StateT.run_mk]
          change (do let x ← (coinsE n).run es; pure _) = _
          simp only [coinsE, StateT.run_lift, map_eq_bind_pure_comp, bind_assoc, pure_bind, hw, Bool.false_eq_true, ↓reduceIte]; rfl
      rw [hCoinL, hCoinR, bind_map_left, bind_map_left, map_bind]
      refine ⟨bind_congr fun u => (ih u (hq.2 u) es winEp hHB hInv hVR).1, fun res hmem => ?_⟩
      rw [mem_support_bind_iff] at hmem; obtain ⟨u, _, hmem⟩ := hmem
      exact (ih u (hq.2 u) es winEp hHB hInv hVR).2 res hmem
    | inr t =>
      have hpos : 0 < qAdv := hq.1.resolve_left (by simp [isGameQuery])
      obtain ⟨m, rfl⟩ : ∃ m, qAdv = m + 1 := ⟨qAdv - 1, by bound_solve⟩
      have hqm : ∀ u, (mx u).IsQueryBoundP (isGameQuery (G := SM.specDF (PartyState Γ T RSt SS RS) M CCoins (Header T × E))) m :=
        fun u => by simpa [isGameQuery] using hq.2 u
      have hStepEval := rdecDF_splitHandle_eval cka prng fs L B Δcka (3 + Δcka) qep fs.maxSkip tL par gMain t0
        hDefaultE cfg (bucketParPaperAuthCfgEC_agrees Δcka tL par) rfl heqT heqM heqE hHk es winEp t hHB hInv.toBoundedEngine
        (fun P t₁ v hv => hVRHk.mono (Nat.sub_le B_q (m + 1)) (hVR P t₁ v hv))
      have hStep : ((handlerImpl (C := CodDF) handleComp) (.inr t)).run (esEnc prngVpEnc prngBucketHsEnc es, winEp) =
          Prod.map id (Prod.map (esEnc prngVpEnc prngBucketHsEnc) id) <$>
            ((implEDFPaperBucketMode hk (2 + Δcka) qep fs.maxSkip cfg gMain isHonestHdrPRNGBucket) (.inr t)).run (es, winEp) := by
        unfold handlerImpl; dsimp only [StateT.run_mk, handleComp]; rw [← hStepEval, map_eq_bind_pure_comp]; rfl
      rw [hStep, bind_map_left, map_bind]
      have hstepInv := fun u es₁ winEp₁ hmem =>
        have hmemRaw := mem_support_implEDFPaperBucketMode hk (2 + Δcka) qep fs.maxSkip cfg gMain (.inr t) es winEp u es₁ winEp₁ hmem
        And.intro
          (ih u (hqm u) es₁ winEp₁
            (implEDFPaperBucketRaw_split_bounded cka prng fs L B (2 + Δcka) (3 + Δcka) qep fs.maxSkip tL par gMain t0 cfg hHk t es hHB (u, es₁) hmemRaw)
            (Engine.implEDFPaperBucketRaw_inv hk cfg es t hInv (u, es₁) hmemRaw)
            (Engine.implEDFPaperBucketRaw_vrInv hk hVRHk cfg es t hInv hVR (u, es₁) hmemRaw))
          (Engine.implEDFPaperBucketRaw_b_eq hk cfg es t (u, es₁) hmemRaw)
      refine ⟨OracleComp.bind_congr_of_forall_mem_support _ fun ⟨u, es₁, winEp₁⟩ hmem => (hstepInv u es₁ winEp₁ hmem).1.1,
        fun res hmem => ?_⟩
      rw [mem_support_bind_iff] at hmem; obtain ⟨⟨u, es₁, winEp₁⟩, hmem₁, hmem₂⟩ := hmem
      have ⟨h2, hbEq⟩ := hstepInv u es₁ winEp₁ hmem₁
      obtain ⟨hHB₂, hInv₂, hb₂⟩ := h2.2 res hmem₂
      exact ⟨hHB₂, hInv₂, hb₂.trans hbEq⟩

end SplitHandle

private theorem prngBucketProg_eval_core
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E)
    (L B_q Δcka : ℕ) (tL : Option ℕ) (par useLc : Bool) (t0 : ℕ)
    {VROkStep : ℕ → RS → Prop}
    (hInitA : ckaInitA = cka.initA) (hInitB : ckaInitB = cka.initB)
    (hPrngUp : prngUp = prng.up) (heqI : eqI = (· == ·))
    (hFsInitS : fsInitSender = fs.initSender) (hFsInitR : fsInitReceiver = fs.initReceiver)
    (hSampKC : sampKC = ($ᵗ KC : ProbComp KC)) (hSampK : sampK = ($ᵗ K : ProbComp K))
    (hVRMono : ∀ {m₁ m₂ r}, m₁ ≤ m₂ → VROkStep m₁ r → VROkStep m₂ r)
    (hInitR : ∀ k, VROkStep 0 (fs.initReceiver k))
    (hB1 : B_q + 1 ≤ L) (hBB : B_q * B_q ≤ L * L)
    (A : SchemeAdversaryDF Γ T RSt SS RS M CCoins E) (qAdv : ℕ) (hqB : qAdv ≤ B_q)
    (handleC : Comp OOev IIev [pbRedEsTyEv, (CodDF).Q] (.prod (CodDF).R pbRedEsTyEv))
    (rawImpl : QueryImpl (unifSpec + SM.specDF (PartyState Γ T RSt SS RS) M CCoins (Header T × E))
      (StateT (EsPB × Option ℕ) (PRFPRNG.AdversaryComp RSt I K)))
    (hSimEq : ∀ es₀ : EsPB, prngBucketHBoundedStep L qAdv es₀.h → SMEngineInv L B_q qAdv es₀.g →
      SMVRInv VROkStep B_q qAdv es₀.g →
      (simulateQ (handlerImpl (C := CodDF) handleC) A).run (esEnc prngVpEnc prngBucketHsEnc es₀, none) =
        (Prod.map id (Prod.map (esEnc prngVpEnc prngBucketHsEnc) id) <$>
          (simulateQ rawImpl A).run (es₀, none)) ∧
      ∀ res ∈ support ((simulateQ rawImpl A).run (es₀, none)),
        prngBucketHBoundedStep L 0 res.2.1.h ∧ SMEngineInv L B_q 0 res.2.1.g ∧ res.2.1.g.b = es₀.g.b)
    (finC : Comp OOev IIev [pbRedEsTyEv, .bool] .bool)
    (hFinC : ∀ b' (es' : EsPB) (winEp' : Option ℕ), SMStateBoundedEngine L es'.g →
      finC.eval (.cons (esEnc prngVpEnc prngBucketHsEnc es', winEp') (.cons b' .nil)) =
        pure (if useLc then authOutBucketPaperAt (2 + Δcka) tL t0 (es', winEp')
          else authOutBucketPaper (2 + Δcka) tL (es', winEp'))) :
    ({ σ := pbRedEsTyEv
       init := rdsl [_] do es ← initPRNGBucketHybridEStateC L (raw (3 + Δcka)) tL par t0 false; return ((), (es, none))
       handle := handleC
       finish := finC } :
      CostedReduction OOev IIev (SM.specDF (PartyState Γ T RSt SS RS) M CCoins (Header T × E))
        (CodDF) .unit .unit .bool .bool).eval (fun _ => A) () =
      (initPRNGBucketRaw cka prng fs lam (3 + Δcka) tL par t0 false >>= fun es₀ => do
        let (_, st) ← (simulateQ rawImpl A).run (es₀, none)
        return if useLc then authOutBucketPaperAt (2 + Δcka) tL t0 st
          else authOutBucketPaper (2 + Δcka) tL st) := by
  have hInit := initPRNGBucketHybridEStateC_eval
    (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit)
    (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqM := eqM) (eqE := eqE)
    (lam := lam) (defaultE := defaultE) (sampKR := sampKR) (sampCCoins := sampCCoins) (sampI := sampI)
    cka prng fs hInitA hInitB hPrngUp heqI hFsInitS hFsInitR hSampKC hSampK
    L (3 + Δcka) tL par t0 (Expr.bool (O := OOev) false) (Env.cons (t := (.unit : Ty Sev)) () .nil)
  unfold CostedReduction.eval CostedReduction.impl; dsimp only; rw [eval_bind, hInit]
  simp only [bind_map_left, eval_ret, Expr.eval, Expr.v0, Env.get_cons_zero, bind_assoc, pure_bind]
  refine OracleComp.bind_congr_of_forall_mem_support _ fun es₀ hes₀ => ?_
  have ⟨hInv₀, _, hHB₀⟩ := initPRNGBucketRaw_inv cka prng fs lam (3 + Δcka) tL par t0 false hqB hB1 hBB es₀ hes₀
  have hVR₀ := initPRNGBucketRaw_vrInv (B := B_q) (qAdv := qAdv)
    cka prng fs lam (3 + Δcka) tL par t0 false (fun k => hVRMono (Nat.zero_le _) (hInitR k)) es₀ hes₀
  have ⟨hSim, hSimInv⟩ := hSimEq es₀ hHB₀ hInv₀ hVR₀
  refine Eq.trans (congrArg (fun m => m >>= _) hSim) ?_; rw [bind_map_left]
  refine OracleComp.bind_congr_of_forall_mem_support _ fun ⟨b', es', winEp'⟩ hes' => ?_
  obtain ⟨_, hInv', _⟩ := hSimInv (b', es', winEp') hes'
  dsimp only [Prod.map, id]; exact hFinC b' es' winEp' hInv'.toBoundedEngine

end Helpers

public section

section HooksPRNGBucketEval

variable {KC Γ CCoins T I KR RSt K SS RS M E : Type}
  {ckaInitA ckaInitB : KC → Γ} {ckaSend : Γ → CCoins → Γ × T × I}
  {ckaReceive : Γ → T → Γ × I} {prngInit : KR → RSt} {prngUp : RSt → I → RSt × K}
  {fsInitSender : K → SS} {fsInitReceiver : K → RS} {fsSend : SS → Header T → M → SS × E}
  {fsReceive : RS → Header T → E → Option (RS × ℕ × M)}
  {eqT : T → T → Bool} {eqI : I → I → Bool} {eqM : M → M → Bool} {eqE : E → E → Bool}
  {lam : I} {defaultE : E} {sampKR : ProbComp KR} {sampKC : ProbComp KC}
  {sampCCoins : ProbComp CCoins} {sampI : ProbComp I} {sampK : ProbComp K}

local notation "EsPB" => EState (VP Γ T (Option RSt) SS RS) M (Header T × E) (PRNGBucketState T RSt K I)

theorem redPRNGAuthDFPaperBucketHybridProg_advantage_vr_impl
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E)
    (L B B_q Δcka qep : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ)
    {VROkStep : ℕ → RS → Prop}
    (hInitA : ckaInitA = cka.initA) (hInitB : ckaInitB = cka.initB)
    (hSend : ckaSend = cka.send) (hRecv : ckaReceive = cka.receive) (hPrngUp : prngUp = prng.up)
    (hFsInitS : fsInitSender = fs.initSender) (hFsInitR : fsInitReceiver = fs.initReceiver)
    (hFsSend : fsSend = fs.send) (hFsRecv : fsReceive = fs.receive)
    (heqT : eqT = (· == ·)) (heqI : eqI = (· == ·)) (heqM : eqM = (· == ·)) (heqE : eqE = (· == ·))
    (hDefaultE : defaultE = default)
    (hSampKC : sampKC = ($ᵗ KC : ProbComp KC))
    (hSampCCoins : sampCCoins = ($ᵗ CCoins : ProbComp CCoins))
    (hSampK : sampK = ($ᵗ K : ProbComp K))
    (hVRHk : HooksVRInv VROkStep (hooksPRNGBucketHybrid cka prng fs Δcka qep tL par t))
    (hInitR : ∀ k, VROkStep 0 (fs.initReceiver k))
    (hFsB : ∀ rs hdr e rs' i m, VROkStep B_q rs → fs.receive rs hdr e = some (rs', i, m) → i ≤ B)
    (hB1 : B_q + 1 ≤ L) (hBB : B_q * B_q ≤ L * L)
    (A : SchemeAdversaryDF Γ T RSt SS RS M CCoins E) (qAdv : ℕ)
    (hA : MakesAtMostQueriesDF A qAdv) (hqB : qAdv ≤ B_q) :
    PRFPRNG.advantage prng
      ((redPRNGAuthDFPaperBucketHybridProg (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
        (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
        (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
        (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
        (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
        (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
        (sampI := sampI) (sampK := sampK) L B Δcka qep fs.maxSkip tL par t).eval (fun _ => A) ()) =
      PRFPRNG.advantage prng (redPRNGAuthDFPaperBucketHybrid cka prng fs lam Δcka qep tL par t A) := by
  let rawImpl := implEDFPaperBucket (hooksPRNGBucketHybrid cka prng fs Δcka qep tL par t)
    (2 + Δcka) qep fs.maxSkip (bucketAuthCfg Δcka tL par)
  let kRun : EsPB → PRFPRNG.AdversaryComp RSt I K Bool := fun es₀ => do
    let (_, st) ← (simulateQ rawImpl A).run (es₀, none); return authOutBucketPaperAt (2 + Δcka) tL t st
  have hTarget : redPRNGAuthDFPaperBucketHybrid cka prng fs lam Δcka qep tL par t A =
      (show PRFPRNG.AdversaryComp RSt I K Bool from do
        let (vpOpt, h₁) ← (initPRNGBucketHybrid cka prng fs lam (3 + Δcka) tL par t).run {}
        match vpOpt with
        | none => pure false
        | some (vpA, vpB) => kRun { g := { st := fun | .A => vpA | .B => vpB, b := false }, h := h₁, abort := false }) := by
    unfold redPRNGAuthDFPaperBucketHybrid redPRNGAuthDFPaperBucketHybridAt engRunDFPaperBucket
    simp only [bind_assoc]; refine bind_congr fun ⟨vpOpt, _⟩ => ?_
    cases vpOpt <;> simp only [pure_bind, bind_assoc, kRun, rawImpl]
    exact bind_congr fun _ => rfl
  rw [hTarget]; refine prng_advantage_of_raw_eval cka prng fs Δcka tL par t _ kRun ?_
  have hA' : A.IsQueryBoundP (isGameQuery (G := SM.specDF (PartyState Γ T RSt SS RS) M CCoins (Header T × E))) qAdv :=
    hA.of_imp fun x hx => by rcases x with _ | _ <;> simp_all [isGameQuery]
  have hHk : ∀ {m : ℕ}, HooksCAgrees prngBucketHsEnc (prngBucketHBoundedStep L (m + 1))
      (HBoundedPost := prngBucketHBoundedStep L m) (VROk := VROkStep B_q)
      (hooksPRNGBucketParPaperC (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
        (sampI := sampI) (sampK := sampK) L B (3 + Δcka) qep tL par t)
      (hooksPRNGBucketHybrid cka prng fs Δcka qep tL par t) :=
    fun {m} => hooksPRNGBucketParPaperC_agrees_vr
      (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (prngInit := prngInit)
      (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
      (sampKR := sampKR) (sampKC := sampKC) (sampI := sampI)
      cka prng fs L B (3 + Δcka) qep tL par t
      hSend hRecv hPrngUp hFsInitS hFsInitR hFsSend hFsRecv heqT heqI hSampCCoins hSampK
      (fun k => hVRHk.mono (Nat.zero_le B_q) (hInitR k)) hFsB
  have hBnd := fun {m} q es (hHB : prngBucketHBoundedStep L (m + 1) es.h) (_ : SMStateBoundedEngine L es.g) =>
    implEDFBucketRawChoice_bounded_of_hooks true L (2 + Δcka) qep fs.maxSkip (bucketAuthCfg Δcka tL par)
      (hHk (m := m))
      (fun _ _ _ _ _ _ _ _ _ hmem => by
        simp only [hooksPRNGBucketHybrid, hooksPRNGBucketHybridGen, StateT.run_pure,
          support_pure, Set.mem_singleton_iff] at hmem; exact (Prod.mk.inj hmem).2)
      (fun _ _ _ _ _ _ => by simp [commitE, hooksPRNGBucketHybrid, hooksPRNGBucketHybridGen])
      (fun g P h _ _ hrev => hooksPRNGBucketHybridGen_reveal_fTable_eq cka prng fs (3 + Δcka) qep tL par t g P h hrev) q es hHB
  unfold redPRNGAuthDFPaperBucketHybridProg redPRNGAuthDFPaperBucketHybridProgGen
  exact prngBucketProg_eval_core (VROkStep := VROkStep) cka prng fs L B_q Δcka tL par true t hInitA hInitB hPrngUp heqI
    hFsInitS hFsInitR hSampKC hSampK (fun hm h => hVRHk.mono hm h) hInitR hB1 hBB A qAdv hqB _ rawImpl
    (fun es₀ hHB₀ hInv₀ hVR₀ =>
      Engine.simulateQ_implEDFPaperBucket_vr_eq hDefaultE (fun _ => rfl)
        prngBucketHsEnc (prngBucketHBoundedStep L) (fun hm => prngBucketHBoundedStep_mono hm)
        (hooksPRNGBucketParPaperC L B (3 + Δcka) qep tL par t) (hooksPRNGBucketHybrid cka prng fs Δcka qep tL par t)
        L B_q (2 + Δcka) qep fs.maxSkip hHk hVRHk (bucketParPaperAuthCfgEC (3 + Δcka) tL par)
        (bucketAuthCfg Δcka tL par) (bucketParPaperAuthCfgEC_agrees Δcka tL par) rfl heqT heqM heqE
        hBnd hA' es₀ none hHB₀ hInv₀ hVR₀) _
    fun b' es' winEp' hBnd' => by
      rw [eval_bind_ret, eval_caseOpt]
      simp only [Expr.eval, Expr.v0, Env.get_cons_zero]
      rcases winEp' with _ | tWin
      · rfl
      · rw [eval_ret]; exact congrArg pure (authOutBucketPaper_eval L Δcka tWin tL b' es' hBnd' _ _ (lcCaseOpt_eval t tWin b' es'))

theorem redPRNGAuthDFPaperBucketSplitProg_advantage_vr_impl
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E)
    (L B B_q Δcka qep : ℕ) (tL : Option ℕ) (par gMain : Bool) (t0 : ℕ)
    {VROkStep : ℕ → RS → Prop}
    (hInitA : ckaInitA = cka.initA) (hInitB : ckaInitB = cka.initB)
    (hSend : ckaSend = cka.send) (hRecv : ckaReceive = cka.receive) (hPrngUp : prngUp = prng.up)
    (hFsInitS : fsInitSender = fs.initSender) (hFsInitR : fsInitReceiver = fs.initReceiver)
    (hFsSend : fsSend = fs.send) (hFsRecv : fsReceive = fs.receive)
    (heqT : eqT = (· == ·)) (heqI : eqI = (· == ·)) (heqM : eqM = (· == ·)) (heqE : eqE = (· == ·))
    (hDefaultE : defaultE = default)
    (hSampKC : sampKC = ($ᵗ KC : ProbComp KC))
    (hSampCCoins : sampCCoins = ($ᵗ CCoins : ProbComp CCoins))
    (hSampK : sampK = ($ᵗ K : ProbComp K))
    (hVRHk : HooksVRInv VROkStep (hooksPRNGBucketHybrid cka prng fs Δcka qep tL par t0))
    (hInitR : ∀ k, VROkStep 0 (fs.initReceiver k))
    (hFsB : ∀ rs hdr e rs' i m, VROkStep B_q rs → fs.receive rs hdr e = some (rs', i, m) → i ≤ B)
    (hB1 : B_q + 1 ≤ L) (hBB : B_q * B_q ≤ L * L)
    (A : SchemeAdversaryDF Γ T RSt SS RS M CCoins E) (qAdv : ℕ)
    (hA : MakesAtMostQueriesDF A qAdv) (hqB : qAdv ≤ B_q) :
    PRFPRNG.advantage prng
      ((redPRNGAuthDFPaperBucketSplitProg (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
        (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
        (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
        (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
        (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
        (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
        (sampI := sampI) (sampK := sampK) L B Δcka qep fs.maxSkip tL par gMain t0).eval (fun _ => A) ()) =
      PRFPRNG.advantage prng (redPRNGAuthDFPaperBucketSplit cka prng fs lam Δcka qep tL par gMain t0 A) := by
  let rawImpl := implEDFPaperBucketMode (hooksPRNGBucketSplitGen cka prng fs (3 + Δcka) qep tL par gMain t0)
    (2 + Δcka) qep fs.maxSkip (bucketAuthCfg Δcka tL par) gMain isHonestHdrPRNGBucket
  let kRun : EsPB → PRFPRNG.AdversaryComp RSt I K Bool := fun es₀ => do
    let (_, st) ← (simulateQ rawImpl A).run (es₀, none)
    return if gMain then authOutBucketPaperAt (2 + Δcka) tL t0 st else authOutBucketPaper (2 + Δcka) tL st
  have hTarget : redPRNGAuthDFPaperBucketSplit cka prng fs lam Δcka qep tL par gMain t0 A =
      (show PRFPRNG.AdversaryComp RSt I K Bool from do
        let (vpOpt, h₁) ← (initPRNGBucketHybrid cka prng fs lam (3 + Δcka) tL par t0).run {}
        match vpOpt with
        | none => pure false
        | some (vpA, vpB) => kRun { g := { st := fun | .A => vpA | .B => vpB, b := false }, h := h₁, abort := false }) := by
    cases gMain
    · unfold redPRNGAuthDFPaperBucketSplit redPRNGAuthDFPaperBucketForgedHdr engRunDFPaperBucketMode
      simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc]; refine bind_congr fun ⟨vpOpt, _⟩ => ?_
      cases vpOpt <;> simp only [kRun, rawImpl, hooksPRNGBucketSplitGen, hooksPRNGBucketForgedHdr,
        Bool.false_eq_true, ↓reduceIte, pure_bind, bind_assoc]
      exact bind_congr fun _ => rfl
    · unfold redPRNGAuthDFPaperBucketSplit redPRNGAuthDFPaperBucketMain engRunDFPaperBucket
      simp only [↓reduceIte, bind_assoc]; refine bind_congr fun ⟨vpOpt, _⟩ => ?_
      cases vpOpt <;> simp only [kRun, rawImpl, hooksPRNGBucketSplitGen, hooksPRNGBucketMain,
        implEDFPaperBucketMode, implEDFPaperBucket, withWinEpDFMode, ↓reduceIte, pure_bind, bind_assoc]
      exact bind_congr fun _ => rfl
  rw [hTarget]; refine prng_advantage_of_raw_eval cka prng fs Δcka tL par t0 _ kRun ?_
  have hA' : A.IsQueryBoundP (isGameQuery (G := SM.specDF (PartyState Γ T RSt SS RS) M CCoins (Header T × E))) qAdv :=
    hA.of_imp fun x hx => by rcases x with _ | _ <;> simp_all [isGameQuery]
  have hHk : ∀ {m : ℕ}, HooksCAgrees prngBucketHsEnc (prngBucketHBoundedStep L (m + 1))
      (HBoundedPost := prngBucketHBoundedStep L m) (VROk := VROkStep B_q)
      (hooksPRNGBucketSplitPaperC (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
        (sampI := sampI) (sampK := sampK) L B (3 + Δcka) qep tL par gMain t0)
      (hooksPRNGBucketSplitGen cka prng fs (3 + Δcka) qep tL par gMain t0) :=
    fun {m} => hooksPRNGBucketSplitPaperC_agrees_vr
      (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (prngInit := prngInit)
      (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
      (sampKR := sampKR) (sampKC := sampKC) (sampI := sampI)
      cka prng fs L B (3 + Δcka) qep tL par gMain t0
      hSend hRecv hPrngUp hFsInitS hFsInitR hFsSend hFsRecv heqT heqI hSampCCoins hSampK
      (fun k => hVRHk.mono (Nat.zero_le B_q) (hInitR k)) hFsB
  unfold redPRNGAuthDFPaperBucketSplitProg redPRNGAuthDFPaperBucketSplitProgGen
  exact prngBucketProg_eval_core (VROkStep := VROkStep) cka prng fs L B_q Δcka tL par gMain t0 hInitA hInitB hPrngUp heqI
    hFsInitS hFsInitR hSampKC hSampK (fun hm h => hVRHk.mono hm h) hInitR hB1 hBB A qAdv hqB _ rawImpl
    (fun es₀ hHB₀ hInv₀ hVR₀ =>
      simulateQ_splitHandle_vr_eq cka prng fs L B Δcka qep tL par gMain t0 hDefaultE B_q hHk
        (hooksPRNGBucketSplit_vrInv cka prng fs Δcka qep tL par gMain t0 hVRHk hInitR)
        heqT heqM heqE hA' es₀ none hHB₀ hInv₀ hVR₀) _
    fun b' es' winEp' hBnd' => by
      rw [eval_bind_ret, eval_caseOpt]
      simp only [Expr.eval, Expr.v0, Env.get_cons_zero]
      rcases winEp' with _ | tWin
      · cases gMain <;> rfl
      · cases gMain
        · dsimp only; rw [eval_ret]; congr 1
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine (authOutBucketPaper_eval L Δcka tWin tL b' es' hBnd' true _ ?_).trans (Bool.and_true _)
          rfl
        · dsimp only; rw [eval_ret]; congr 1
          simp only [↓reduceIte, authOutBucketPaperAt]
          refine authOutBucketPaper_eval L Δcka tWin tL b' es' hBnd' _ _ ?_
          rw [ite_eval]; exact lcCaseOpt_eval t0 tWin b' es'

end HooksPRNGBucketEval

end

end CryptoGames.SM.Construction
