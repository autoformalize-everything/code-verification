/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgeCKA -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.SM.Theorem8.Lemma11 -- proof-setup: allow-public-import
import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePRNG
import ProofLib.Solvers

/-!
# `DeliverForge` Lemma 11 and Generic Combinators

Provides shared post-`vRecv` (`recvPost`), parameterized `injectGen` / `deliverForgeGen` /
`implDFGen` Lemma 11 combinators for `SMCompDF`, and exports `lemma9_df` and `lemma10_df`.
-/

public section

open OracleComp OracleSpec ENNReal MeasureTheory

namespace CryptoGames.SM.Construction.AuthL11

open CryptoGames.SM.Construction
open CryptoGames.SM.Construction.DeliverForge
open Engine
open SM

attribute [local supp_simp]
  simulateQ_pure simulateQ_bind support_pure
  MonadAttach.mem_support_bind Set.mem_singleton_iff
  run_liftH abortE or_true true_or

local macro "st_simp" : tactic =>
  `(tactic| simp only [StateT.run_bind, StateT.run_pure, StateT.run_get, StateT.run_modify,
    run_liftH, pure_bind, bind_assoc, simulateQ_pure, simulateQ_bind, Bool.false_eq_true, ↓reduceIte])
local macro "st_simp" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [StateT.run_bind, StateT.run_pure, StateT.run_get, StateT.run_modify,
    run_liftH, pure_bind, bind_assoc, simulateQ_pure, simulateQ_bind, Bool.false_eq_true, ↓reduceIte, $xs,*])
local macro "st_pure" : tactic =>
  `(tactic| simp only [StateT.run_bind, StateT.run_pure, StateT.run_get, StateT.run_modify,
    pure_bind, bind_assoc, simulateQ_pure, Bool.false_eq_true, ↓reduceIte])
local macro "st_pure" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [StateT.run_bind, StateT.run_pure, StateT.run_get, StateT.run_modify,
    pure_bind, bind_assoc, simulateQ_pure, Bool.false_eq_true, ↓reduceIte, $xs,*])
local macro "st_get" : tactic =>
  `(tactic| simp only [StateT.run_bind, StateT.run_get, pure_bind])
local macro "st_get" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [StateT.run_bind, StateT.run_get, pure_bind, $xs,*])
local macro "st_qbind" : tactic =>
  `(tactic| simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
    OracleQuery.cont_query, Function.comp_apply, id_eq, StateT.run_bind,
    map_eq_bind_pure_comp, pure_bind, bind_assoc])
local macro "runL(" c:term ", " e:term ")" : term => `(simulateQ lImpl (($c).run $e))
local macro "runP(" p:term ", " c:term ", " e:term ", " s:term ")" : term =>
  `((simulateQ (pImpl $p) (($c).run $e)).run $s)
local macro "runF(" f:term ", " c:term ", " e:term ", " s:term ")" : term =>
  `((simulateQ (implFS $f) (($c).run $e)).run $s)
local macro "simL(" i:term ", " o:term ", " e:term ")" : term =>
  `(simulateQ lImpl ((simulateQ ($i) $o).run $e))
local macro "simP(" p:term ", " i:term ", " o:term ", " e:term ", " s:term ")" : term =>
  `((simulateQ (pImpl $p) ((simulateQ ($i) $o).run $e)).run $s)
local macro "simF(" f:term ", " i:term ", " o:term ", " e:term ", " s:term ")" : term =>
  `((simulateQ (implFS $f) ((simulateQ ($i) $o).run $e)).run $s)
local macro "dfFail(" q:term ", " ep:term ")" : term =>
  `(fun t' => (decide ($q + 1 < t') || t' != $ep) = true)

variable {ι : Type} {KC Γ CCoins T I : Type} {KR Sig K : Type} {SS RS M E : Type}
  [DecidableEq T] [DecidableEq M] [DecidableEq E] [DecidableEq I] [Inhabited E]
  [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I]
  [SampleableType K]

abbrev SMSpecDF (Γ T Sig SS RS M CCoins E : Type) :=
  unifSpec + specDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E)

abbrev SMCompDF (Γ T Sig SS RS M CCoins E : Type) :=
  AdversaryCompDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E)

local notation "CKAS" => CKAScheme KC Γ CCoins T I
local notation "PRNGS" => PRFPRNG KR Sig I K
local notation "FSS" => FSAEADScheme K SS RS (Header T) M E
local notation "SpecDF" => SMSpecDF Γ T Sig SS RS M CCoins E
local notation "DFDom" => OracleSpec.Domain SpecDF
local notation "DFRng" => OracleSpec.Range SpecDF
local notation "CompDF" => SMCompDF Γ T Sig SS RS M CCoins E
local notation "AdvDF" => SchemeAdversaryDF Γ T Sig SS RS M CCoins E
local notation "Ct" => Header T × E
local notation "DFArg" => Party × Ct × Ct
local notation "PS_L" => PartyState Γ T Sig (SS × Option ℕ) (RS × Option ℕ)
local notation "PS_F" => PartyState Γ T Sig (Option SS) (Option RS)
local notation "GS(" St ")" => GameState St M Ct
local notation "GS_L" => GS(PS_L)
local notation "GS_P" => GS(PartyState Γ T (Option Sig) SS RS)
local notation "GS_F" => GS(PS_F)
local notation "LS" => LState T Sig K I
local notation "SPSt" => PRFPRNG.GameState Sig I K
local notation "FSSt" => FSGameState SS RS T M E
local notation "FSComp" => FSAEAD.AdversaryComp SS RS (Header T) M E
local notation "EstP" => EStateP Γ T Sig SS RS M E K
local notation "EstL" => EStateL Γ T Sig SS RS M E K I
local notation "EstF" => EStateF Γ T Sig SS RS M E K I
local notation "Hk(" tspec ", " HS ", " Γv ", " Sv ", " SSv ", " RSv ")" =>
  Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv
local notation "HkL" => Hk(nilSpec, LS, Γ, Sig, SS × Option ℕ, RS × Option ℕ)
local notation "Est(" Γv ", " Sv ", " SSv ", " RSv ", " HS ")" => EState (VP Γv T Sv SSv RSv) M Ct HS
local notation "ImplP" => QueryImpl SpecDF (EM (PRFPRNG.spec Sig I K) Γ T (Option Sig) SS RS M E (PRNGState T Sig K))
local notation "ImplL" => QueryImpl SpecDF (EM nilSpec Γ T Sig (SS × Option ℕ) (RS × Option ℕ) M E LS)
local notation "ImplF" =>
  QueryImpl SpecDF (EM (FSAEAD.spec SS RS (Header T) M E) Γ T Sig (Option SS) (Option RS) M E (FSState T Sig K I SS RS E))

theorem party_receiverOf_of_sendsIn_false {P : Party} {t : ℕ} (h : P.sendsIn t = false) :
    P = Party.receiverOf t := by
  have h1 : P.other = Party.senderOf t :=
    eq_senderOf_of_sendsIn (by cases P <;> cases hb : Nat.beq (t % 2) 1 <;> simp_all [Party.other, Party.sendsIn])
  unfold Party.receiverOf; rw [← h1]; cases P <;> rfl

/-! ## Shared `recvPost`, `injectGen`, and `deliverForgeGen` abstraction -/

section RecvPost

set_option linter.unusedSectionVars false

/-- Post-`vRecv` continuation parameterized by triviality predicate and epoch failure check. -/
@[expose] def recvPost {tspec : OracleSpec.{0, 0} ι} {Γv Sv SSv RSv HS : Type}
    (hk : Hk(tspec, HS, Γv, Sv, SSv, RSv)) (isTriv : GS(VP Γv T Sv SSv RSv) → Pos → Bool)
    (cfg : SM.Config M) (P : Party) (failProp : ℕ → Prop) [∀ t', Decidable (failProp t')]
    (s : GS(VP Γv T Sv SSv RSv)) (res_vr : Option (Option (VP Γv T Sv SSv RSv × ℕ × ℕ × M))) :
    EM tspec Γv T Sv SSv RSv M E HS (Option (SM.RecvResult M)) :=
  match res_vr with
  | none => do abortE; return none
  | some none => return some .rejected
  | some (some (st', t', i', m')) => do
    if failProp t' then return some .rejected
    else if isTriv s ⟨P.other, t', i'⟩ then
      match ← commitE hk s P (s.st P) st' ⟨P.other, t', i'⟩ with
      | none => return none
      | some s₁ =>
        modify fun es => { es with g := s₁ }
        return some (.accepted t' i' (some m'))
    else if cfg.injectFull t' then
      modify fun es => { es with g := { es.g with win := true } }
      return some .rejected
    else return some .rejected

/-- Parameterized `inject` oracle factoring both `injectE` and `injectEB1`. -/
@[expose] def injectGen {tspec : OracleSpec.{0, 0} ι} {Γv Sv SSv RSv HS : Type}
    (hk : Hk(tspec, HS, Γv, Sv, SSv, RSv)) (isTriv : GS(VP Γv T Sv SSv RSv) → Pos → Bool)
    (Δ qep : ℕ) (cfg : SM.Config M) :
    QueryImpl ((Party × Ct) →ₒ Option (SM.RecvResult M)) (EM tspec Γv T Sv SSv RSv M E HS) :=
  fun ⟨P, c⟩ => do
    let es ← get
    let s := es.g
    if es.abort || s.win || (s.inTransit P.other c).isSome || !(s.safeInj Δ) then return none
    liftH (vRecv hk s P (s.st P) c none) >>= recvPost hk isTriv cfg P (fun t' => qep + 1 < t') s

/-- Parameterized `deliverForge` oracle factoring both `deliverForgeE` and `deliverForgeEB1`. -/
@[expose] def deliverForgeGen {tspec : OracleSpec.{0, 0} ι} {Γv Sv SSv RSv HS : Type}
    (hk : Hk(tspec, HS, Γv, Sv, SSv, RSv)) (isTriv : GS(VP Γv T Sv SSv RSv) → Pos → Bool)
    (qep : ℕ) (cfg : SM.Config M) :
    QueryImpl (DFArg →ₒ Option (SM.RecvResult M)) (EM tspec Γv T Sv SSv RSv M E HS) :=
  fun ⟨P, c, c'⟩ => do
    let es ← get
    let s := es.g
    if es.abort || s.win then return none
    match s.inTransit P.other c with
    | none => return none
    | some r =>
      if (s.inTransit P.other c').isSome || s.comp.contains r.pos || c.1 != c'.1 then return none
      liftH (vRecv hk s P (s.st P) c' none) >>= recvPost hk isTriv cfg P (dfFail(qep, r.pos.epoch)) s

private theorem injectE_eq_gen {tspec : OracleSpec.{0, 0} ι} {Γv Sv SSv RSv HS : Type}
    (hk : Hk(tspec, HS, Γv, Sv, SSv, RSv)) (Δ qep : ℕ) (cfg : SM.Config M) :
    injectE hk Δ qep cfg = injectGen hk (fun s pos => s.trivial Δ pos) Δ qep cfg := by
  funext ⟨P, c⟩; apply StateT.ext; intro es; unfold injectE injectGen; st_get
  split_ifs
  · rfl
  · simp only [StateT.run_bind, run_liftH, bind_assoc]; rfl

private theorem deliverForgeE_eq_gen {tspec : OracleSpec.{0, 0} ι} {Γv Sv SSv RSv HS : Type}
    (hk : Hk(tspec, HS, Γv, Sv, SSv, RSv)) (Δ qep : ℕ) (cfg : SM.Config M) :
    deliverForgeE hk Δ qep cfg = deliverForgeGen hk (fun s pos => s.trivial Δ pos) qep cfg := by
  funext ⟨P, c, c'⟩; apply StateT.ext; intro es; unfold deliverForgeE deliverForgeGen; st_get
  split_ifs
  · rfl
  · cases es.g.inTransit P.other c with
    | none => rfl
    | some r =>
      dsimp only; split_ifs
      · rfl
      · simp only [StateT.run_bind, run_liftH, bind_assoc]; rfl

private theorem deliverE_cfg_moT {tspec : OracleSpec.{0, 0} ι} {HS Γv Sv SSv RSv : Type}
    (hk : Hk(tspec, HS, Γv, Sv, SSv, RSv)) (maxSkip : ℕ) (mo : Mode) :
    deliverE hk maxSkip (Mode.mk true mo.tL mo.tStar).cfg = deliverE hk maxSkip mo.cfg := by
  funext arg; cases h : mo.auth <;> simp [deliverE, Mode.cfg, h, SM.Config.auth, SM.Config.priv]

theorem vRecvTail_recvPost_congr {tspec : OracleSpec.{0, 0} ι} {Γv Sv SSv RSv HS : Type}
    {hk₁ hk₂ : Hk(tspec, HS, Γv, Sv, SSv, RSv)} (hfr : hk₁.fsRecv = hk₂.fsRecv) (hc : hk₁.commit = hk₂.commit)
    (isTriv : GS(VP Γv T Sv SSv RSv) → Pos → Bool) (cfg : SM.Config M) (P : Party) (c : Ct)
    (s₁ : VP Γv T Sv SSv RSv) (failProp : ℕ → Prop) [∀ t', Decidable (failProp t')]
    (es : Est(Γv, Sv, SSv, RSv, HS)) :
    ((liftH (vRecvTail hk₁ es.g P s₁ c none) >>=
      fun res_vr => recvPost hk₁ isTriv cfg P failProp es.g res_vr).run es) =
    ((liftH (vRecvTail hk₂ es.g P s₁ c none) >>=
      fun res_vr => recvPost hk₂ isTriv cfg P failProp es.g res_vr).run es) := by
  unfold vRecvTail recvPost commitE; rw [hfr, hc]

private theorem vRecv_recvPost_eq_of_epoch {tspec : OracleSpec.{0, 0} ι} {Γv Sv SSv RSv HS : Type}
    (hk : Hk(tspec, HS, Γv, Sv, SSv, RSv)) (isTriv : GS(VP Γv T Sv SSv RSv) → Pos → Bool)
    (qep : ℕ) (cfg : SM.Config M) (P : Party) (c' : Ct) (r : Record M Ct)
    (hr_ep : r.pos.epoch = c'.1.1) (es : Est(Γv, Sv, SSv, RSv, HS)) :
    ((liftH (vRecv hk es.g P (es.g.st P) c' none) >>=
      fun res_vr => recvPost hk isTriv cfg P (dfFail(qep, r.pos.epoch)) es.g res_vr).run es) =
    ((liftH (vRecv hk es.g P (es.g.st P) c' none) >>=
      fun res_vr => recvPost hk isTriv cfg P (fun t' => qep + 1 < t') es.g res_vr).run es) := by
  by_cases hcond : ((es.g.st P).id.sendsIn c'.1.1 || decide ((es.g.st P).tcur + 1 < c'.1.1)) = true
  · simp [vRecv, hcond, recvPost]
  · have hcf := Bool.eq_false_iff.mpr hcond
    have htail : ∀ s₁ es₁,
        ((liftH (vRecvTail hk es.g P s₁ c' none) >>=
          fun res_vr => recvPost hk isTriv cfg P (dfFail(qep, r.pos.epoch)) es.g res_vr).run es₁) =
        ((liftH (vRecvTail hk es.g P s₁ c' none) >>=
          fun res_vr => recvPost hk isTriv cfg P (fun t' => qep + 1 < t') es.g res_vr).run es₁) := by
      intro s₁ es₁; dsimp only [vRecvTail]
      cases s₁.vR c'.1.1 with
      | none => rfl
      | some v =>
        simp only [StateT.run_bind, run_liftH, bind_assoc]; congr 1; funext ⟨res, h'⟩
        rcases res with _ | _ | ⟨v', i, m⟩
        · rfl
        · rfl
        · have hne_ep : (c'.1.1 != r.pos.epoch) = false := by simp [hr_ep]
          simp only [StateT.run_pure, pure_bind, recvPost, hne_ep, Bool.or_false, decide_eq_true_eq]
    by_cases heq : c'.1.1 = (es.g.st P).tcur + 1
    · cases hTn : c'.1.2 with
      | none => simp [vRecv, heq, hTn, recvPost]
      | some Tc =>
        rw [vRecv_eq_bind_vRecvTail_of_eq hk es.g P (es.g.st P) c' none Tc hcf heq hTn]
        simp only [run_liftH, StateT.run_bind, bind_assoc]; congr 1; funext ⟨res, h'⟩
        rcases res with _ | _ | ⟨γ', σ', rs⟩
        · rfl
        · rfl
        · simpa only [StateT.run_bind, run_liftH, bind_assoc] using htail _ { es with h := h' }
    · rw [vRecv_eq_vRecvTail_of_ne hk es.g P (es.g.st P) c' none hcf heq]
      exact htail (es.g.st P) es

private theorem mem_support_recvPost {hk : HkL} (hcommit : ∀ s P v v', hk.commit s P v v' = pure (some v'))
    {isTriv : GS_L → Pos → Bool} {cfg : SM.Config M} {P : Party}
    {failProp : ℕ → Prop} [∀ t', Decidable (failProp t')]
    {esL : EstL} {h' : LS} {res_vr : Option (Option (PS_L × ℕ × ℕ × M))}
    {r : Option (SM.RecvResult M) × EstL}
    (hr : r ∈ support (runL(recvPost hk isTriv cfg P failProp esL.g res_vr, { esL with h := h' }))) :
    (res_vr = none ∧ r = (none, { esL with h := h', abort := true })) ∨
    r.2 = { esL with h := h' } ∨
    (∃ st' t' i' m', res_vr = some (some (st', t', i', m')) ∧ ¬ failProp t' ∧
      isTriv esL.g ⟨P.other, t', i'⟩ = true ∧
      r = (some (.accepted t' i' (some m')),
        { esL with g := esL.g.accept P st' ⟨P.other, t', i'⟩, h := h' })) ∨
    (∃ st' t' i' m', res_vr = some (some (st', t', i', m')) ∧ ¬ failProp t' ∧
      isTriv esL.g ⟨P.other, t', i'⟩ = false ∧ cfg.injectFull t' = true ∧
      r = (some .rejected, { esL with g := { esL.g with win := true }, h := h' })) := by
  rcases res_vr with _ | (_ | ⟨st', t', i', m'⟩)
  · supp_solve [recvPost]
  · supp_solve [recvPost]
  · simp only [recvPost] at hr
    by_cases hf : failProp t'
    · supp_solve [hf]
    · by_cases htr : isTriv esL.g ⟨P.other, t', i'⟩ = true
      · simp only [hf, htr, ↓reduceIte, commitE, hcommit] at hr
        supp_norm; exact Or.inr (Or.inl ⟨st', t', i', m', by simp [hf, htr]⟩)
      · have htrF : isTriv esL.g ⟨P.other, t', i'⟩ = false := by cond_solve
        by_cases hfull : cfg.injectFull t' = true
        · simp only [hf, htrF, hfull, Bool.false_eq_true, ↓reduceIte] at hr
          supp_norm; exact Or.inr (Or.inr ⟨st', t', i', m', by simp [hf, htrF, hfull]⟩)
        · have hfullF : cfg.injectFull t' = false := by cond_solve
          supp_solve [hf, htrF, hfullF]

private theorem mem_support_injectGen {hk : HkL} {isTriv : GS_L → Pos → Bool} {Δ qep : ℕ}
    {cfg : SM.Config M} {P : Party} {c : Ct} {esL : EstL} {r : Option (SM.RecvResult M) × EstL}
    (hr : r ∈ support (runL(injectGen hk isTriv Δ qep cfg (P, c), esL))) :
    r.2 = esL ∨
    (esL.abort = false ∧ esL.g.win = false ∧ ∃ res_vr h',
      (res_vr, h') ∈ support (runL(vRecv hk esL.g P (esL.g.st P) c none, esL.h)) ∧
      r ∈ support (runL(recvPost hk isTriv cfg P (fun t' => qep + 1 < t') esL.g res_vr,
        { esL with h := h' }))) := by
  supp_norm [injectGen]
  split at hr
  · supp_solve
  · rename_i hnot
    have habw : esL.abort = false ∧ esL.g.win = false := by
      cases h1 : esL.abort <;> cases h2 : esL.g.win <;> simp_all
    simp only [StateT.run_bind, run_liftH, bind_assoc, pure_bind, simulateQ_bind,
      MonadAttach.mem_support_bind] at hr
    rcases hr with ⟨⟨res_vr, h'⟩, hvr, hr2⟩
    exact Or.inr ⟨habw.1, habw.2, res_vr, h', hvr, hr2⟩

private theorem mem_support_deliverForgeGen {hk : HkL} {isTriv : GS_L → Pos → Bool} {qep : ℕ}
    {cfg : SM.Config M} {arg : DFArg} {esL : EstL} {r : Option (SM.RecvResult M) × EstL}
    (hr : r ∈ support (runL(deliverForgeGen hk isTriv qep cfg arg, esL))) :
    r = (none, esL) ∨
    (esL.abort = false ∧ esL.g.win = false ∧ ∃ r_in res_vr h',
      esL.g.inTransit arg.1.other arg.2.1 = some r_in ∧
      (res_vr, h') ∈ support (runL(vRecv hk esL.g arg.1 (esL.g.st arg.1) arg.2.2 none, esL.h)) ∧
      r ∈ support (runL(recvPost hk isTriv cfg arg.1 (dfFail(qep, r_in.pos.epoch)) esL.g res_vr,
        { esL with h := h' }))) := by
  rcases arg with ⟨P, c, c'⟩; supp_norm [deliverForgeGen]
  split at hr
  · supp_solve
  · rename_i hnot_abw
    cases htr : esL.g.inTransit P.other c with
    | none => supp_solve [htr]
    | some r_in =>
      simp only [htr] at hr
      split at hr
      · supp_solve
      · simp only [StateT.run_bind, run_liftH, bind_assoc, pure_bind, simulateQ_bind,
          MonadAttach.mem_support_bind] at hr
        rcases hr with ⟨⟨res_vr, h'⟩, hvr, hr2⟩
        have habw : esL.abort = false ∧ esL.g.win = false := by
          cases h1 : esL.abort <;> cases h2 : esL.g.win <;> simp_all
        exact Or.inr ⟨habw.1, habw.2, r_in, res_vr, h', rfl, hvr, hr2⟩

private theorem mem_support_deliverE_auth {hk : HkL}
    (hcommit : ∀ s P v v', hk.commit s P v v' = pure (some v'))
    {maxSkip tStar : ℕ} {P : Party} {c : Ct} {esL : EstL} {r : Option (SM.RecvResult M) × EstL}
    (hr : r ∈ support (runL(deliverE hk maxSkip (SM.Config.auth tStar) (P, c), esL))) :
    r.2 = esL ∨
    (esL.abort = false ∧ esL.g.win = false ∧ ∃ r_in res_vr h',
      esL.g.inTransit P.other c = some r_in ∧
      (res_vr, h') ∈ support (runL(vRecv hk esL.g P (esL.g.st P) c (some r_in), esL.h)) ∧
      ((res_vr = none ∧ r.2 = { esL with h := h', abort := true }) ∨
       (res_vr = some none ∧ r.2 = { esL with h := h' }) ∨
       (∃ st' t' i' m', res_vr = some (some (st', t', i', m')) ∧
         r.2 = { esL with g := esL.g.accept P st' r_in.pos, h := h' }))) := by
  supp_norm [deliverE, SM.Config.auth]
  split at hr
  · supp_solve
  · rename_i hnot
    have habw : esL.abort = false ∧ esL.g.win = false := by
      cases h1 : esL.abort <;> cases h2 : esL.g.win <;> simp_all
    cases htr : esL.g.inTransit P.other c with
    | none => supp_solve [htr]
    | some r_in =>
      simp only [htr, StateT.run_bind, run_liftH, bind_assoc, pure_bind, simulateQ_bind,
        MonadAttach.mem_support_bind] at hr
      rcases hr with ⟨⟨res_vr, h'⟩, hvr, hr2⟩
      refine Or.inr ⟨habw.1, habw.2, r_in, res_vr, h', rfl, hvr, ?_⟩
      rcases res_vr with _ | (_ | ⟨st', t', i', m'⟩)
      · supp_solve
      · supp_solve
      · simp only [commitE, hcommit] at hr2; supp_norm; exact ⟨st', t', i', m', by simp⟩

abbrev VRRel (mo : Mode) (j : ℕ) (st : FSSt) (s₁L : PS_L) (s₁F : PS_F) (t : ℕ) : Prop :=
  (s₁L.vR t = none ∧ s₁F.vR t = none) ∨
  (∃ rs idx?, s₁L.vR t = some (rs, idx?) ∧ s₁F.vR t = some (some rs) ∧ idx? ≠ some j) ∨
  (t = mo.tStar ∧ s₁L.vR t = some (st.receiverState, some j) ∧ s₁F.vR t = some none)

/-- Bundled pre-tail synchronization hypotheses for `vRecvTail` / `injectTail*` coupling. -/
structure TailStateRel (fs : FSS) (Δcka qep : ℕ) (mo : Mode) (j : ℕ) (k_fs : K) (P : Party) (c : Ct)
    (esL : EstL) (esF : EstF) (st : FSSt) (s₁L : PS_L) (s₁F : PS_F) : Prop where
  hs : SyncLFS fs Δcka qep mo j k_fs esL esF st
  hin : esL.g.inTransit P.other c = none
  hsends_f : P.sendsIn c.1.1 = false
  ht_le : c.1.1 ≤ (esL.g.st P).tcur + 1
  hidL : s₁L.id = P
  hidF : s₁F.id = P
  hγ : s₁L.γ = s₁F.γ
  hroot : s₁L.root = s₁F.root
  hTcurL : s₁L.curCkaMsg = (esL.g.st P).curCkaMsg
  hTcurF : s₁F.curCkaMsg = (esF.g.st P).curCkaMsg
  htcurL : s₁L.tcur = max (esL.g.st P).tcur c.1.1
  htcurF : s₁F.tcur = max (esF.g.st P).tcur c.1.1
  hvSL : s₁L.vS = (esL.g.st P).vS
  hvSF : s₁F.vS = (esF.g.st P).vS
  hvR_other : ∀ t', t' ≠ c.1.1 → s₁L.vR t' = (esL.g.st P).vR t' ∧ s₁F.vR t' = (esF.g.st P).vR t'
  hvR_c : VRRel mo j st s₁L s₁F c.1.1

theorem leComp_deliverForgeTail (cka : CKAS) (prng : PRNGS) (fs : FSS) (Δcka qep : ℕ) (mo : Mode)
    (j : ℕ) (k_fs : K) (hauth : mo.auth = true) (P : Party) (c' : Ct)
    {esL : EstL} {esF : EstF} {st : FSSt} {s₁L : PS_L} {s₁F : PS_F}
    (ht : TailStateRel fs Δcka qep mo j k_fs P c' esL esF st s₁L s₁F) :
    LeComp (StepRelFS fs Δcka qep mo j k_fs)
      (simulateQ lImpl (injectTail Δcka qep mo (hooksLocalFixed cka prng fs mo j k_fs) P c' s₁L esL))
      ((simulateQ (implFS fs) (injectTail Δcka qep mo (hooksFS cka prng fs Δcka mo j) P c' s₁F esF)).run st) :=
  leComp_injectTail cka prng fs Δcka qep mo j k_fs hauth P c' ht.hs ht.hin ht.hsends_f ht.ht_le
    s₁L s₁F ht.hidL ht.hidF ht.hγ ht.hroot ht.hTcurL ht.hTcurF ht.htcurL ht.htcurF ht.hvSL ht.hvSF
    ht.hvR_other ht.hvR_c

section ImplicitHelpers

variable {cka : CKAScheme KC Γ CCoins T I} {prng : PRFPRNG KR Sig I K}
  {fs : FSAEADScheme K SS RS (Header T) M E} {lam : I} {Δcka qep : ℕ} {mo : Mode}

local notation "hkP" => hooksPRNG cka prng fs mo
local notation "hkL" => hooksLocal cka prng fs mo
local notation "hkLF" => hooksLocalFixed cka prng fs mo
local notation "hkF" => hooksFS cka prng fs Δcka mo
local notation "moT" => Mode.mk true (Mode.tL mo) (Mode.tStar mo)

private theorem syncPL_vRecv_keep {esP : EstP} {sp sp1 : SPSt} {esL : EstL} {hL1 : LS}
    (hsync : SyncPL Δcka mo esP sp esL)
    (hc1 : hL1.cache = esL.h.cache) (hb1 : sp1.b = true) (htab1 : sp1.table = hL1.table)
    (hcorr1 : mo.tL.isSome = true → mo.tStar = mo.tH → sp1.corr = true) (hσ1 : sp1.σ = sp.σ) :
    SyncPL Δcka mo esP sp1 { esL with h := hL1 } :=
  ⟨hsync.abort_eq, hsync.g_eq, hsync.vp_rel,
    fun t' => by rw [hc1]; exact hsync.cache_rel t', hb1, htab1, hcorr1, hsync.comp_inv,
    hsync.trans_epoch, hsync.epoch_le, hsync.epoch_sends,
    fun Q h1 h2 => (hsync.root_max Q h1 h2).trans hσ1.symm,
    fun hpos Q h1 h2 => (hsync.root_pred hpos Q h1 h2).trans hσ1.symm,
    fun Tc σc k idx? h1 h2 => (hsync.cache_max Tc σc k idx? (hc1 ▸ h1) h2).trans hσ1.symm⟩

private theorem sessInv_dec {q rem : ℕ} {esL : EstL} (hS : SessInv mo q rem esL) :
    SessInv mo q (rem - 1) esL := by
  refine ⟨hS.vR_idx, hS.cache_idx, ?_⟩
  rcases hS.bound with hwin | ⟨hnw, ⟨ht0, hle1, _⟩ | hpos⟩
  · exact Or.inl hwin
  · exact Or.inr ⟨hnw, Or.inl ⟨ht0, hle1, by bound_solve⟩⟩
  · exact Or.inr ⟨hnw, Or.inr ⟨hpos.1, by bound_solve⟩⟩

private theorem deliverE_run_eq_of_cache {tspec : OracleSpec.{0, 0} ι} {Γv Sv SSv RSv HS : Type}
    {hk₁ hk₂ : Hk(tspec, HS, Γv, Sv, SSv, RSv)} (hfr : hk₁.fsRecv = hk₂.fsRecv) (hc : hk₁.commit = hk₂.commit)
    (maxSkip : ℕ) (cfg : SM.Config M) (P : Party) (c : Ct) (es : Est(Γv, Sv, SSv, RSv, HS))
    (hstart : ∀ r, (es.abort || es.g.win) = false → es.g.inTransit P.other c = some r →
      c.1.1 = (es.g.st P).tcur + 1 → ∀ Tc, c.1.2 = some Tc →
      (hk₁.startRecv es.g P c.1.1 (es.g.st P).γ (es.g.st P).root Tc).run es.h =
      (hk₂.startRecv es.g P c.1.1 (es.g.st P).γ (es.g.st P).root Tc).run es.h) :
    (deliverE hk₁ maxSkip cfg (P, c)).run es = (deliverE hk₂ maxSkip cfg (P, c)).run es := by
  unfold deliverE; st_get
  by_cases habw : (es.abort || es.g.win) = true
  · simp only [habw, ↓reduceIte]
  · have habwF := Bool.eq_false_iff.mpr habw
    simp only [habwF, Bool.false_eq_true, ↓reduceIte]
    cases htr : es.g.inTransit P.other c with
    | none => rfl
    | some r =>
      have hv : (vRecv hk₁ es.g P (es.g.st P) c (some r)).run es.h =
          (vRecv hk₂ es.g P (es.g.st P) c (some r)).run es.h := by
        by_cases hcond : ((es.g.st P).id.sendsIn c.1.1 || decide ((es.g.st P).tcur + 1 < c.1.1)) = true
        · simp [vRecv, hcond]
        · have hcf := Bool.eq_false_iff.mpr hcond
          by_cases heq : c.1.1 = (es.g.st P).tcur + 1
          · cases hTn : c.1.2 with
            | none => simp [vRecv, heq, hTn]
            | some Tc =>
              rw [vRecv_eq_bind_vRecvTail_of_eq hk₁ es.g P (es.g.st P) c (some r) Tc hcf heq hTn,
                  vRecv_eq_bind_vRecvTail_of_eq hk₂ es.g P (es.g.st P) c (some r) Tc hcf heq hTn]
              simp only [StateT.run_bind, hstart r habwF htr heq Tc hTn]; congr 1; funext ⟨res, h'⟩
              rcases res with _ | _ | ⟨_, _, _⟩ <;> simp only [vRecvTail, hfr]
          · rw [vRecv_eq_vRecvTail_of_ne hk₁ es.g P (es.g.st P) c (some r) hcf heq,
                vRecv_eq_vRecvTail_of_ne hk₂ es.g P (es.g.st P) c (some r) hcf heq]
            simp only [vRecvTail, hfr]
      simp only [StateT.run_bind, run_liftH, bind_assoc, hv]; congr 1; funext ⟨res, h'⟩
      rcases res with _ | _ | ⟨_, _, _, _⟩ <;> simp only [commitE, hc]

private theorem injectTail_eq_recvPost {tspec : OracleSpec.{0, 0} ι} {Γv Sv SSv RSv HS : Type}
    (hk : Hk(tspec, HS, Γv, Sv, SSv, RSv)) (P : Party) (c : Ct) (s₁ : VP Γv T Sv SSv RSv)
    (es : Est(Γv, Sv, SSv, RSv, HS)) :
    injectTail Δcka qep mo hk P c s₁ es =
      ((liftH (vRecvTail hk es.g P s₁ c none) >>=
        fun res_vr => recvPost hk (fun s pos => s.trivial (2 + Δcka) pos) mo.cfg P
          (fun t' => qep + 1 < t') es.g res_vr).run es) := by
  unfold injectTail; simp only [StateT.run_bind, run_liftH, bind_assoc]; rfl

include cka prng fs mo

private theorem leComp_vRecv_recvPost_PRNG_local {isTrivP : GS_P → Pos → Bool}
    {isTrivL : GS_L → Pos → Bool} {cfg : SM.Config M} {P : Party} {c : Ct}
    {failProp : ℕ → Prop} [∀ t', Decidable (failProp t')]
    {esP : EstP} {sp : SPSt} {esL : EstL} (hsync : SyncPL Δcka mo esP sp esL)
    (hisTriv : ∀ pos, isTrivP esP.g pos = isTrivL esL.g pos)
    (hnew_le : ∀ i', c.1.1 = esL.g.epoch P + 1 → isTrivL esL.g ⟨P.other, c.1.1, i'⟩ = true →
      c.1.1 ≤ esL.g.epoch P.other) :
    LeComp (StepRel Δcka mo)
      (runP(prng, liftH (vRecv hkP esP.g P (esP.g.st P) c none) >>=
          fun res_vr => recvPost hkP isTrivP cfg P failProp esP.g res_vr, esP, sp))
      (runL(liftH (vRecv hkL esL.g P (esL.g.st P) c none) >>=
          fun res_vr => recvPost hkL isTrivL cfg P failProp esL.g res_vr, esL)) := by
  simp only [StateT.run_bind, run_liftH, simulateQ_bind, bind_assoc]
  have hσ_tStar : P.sendsIn (esL.g.epoch P + 1) = false → esL.g.epoch P + 1 = mo.tStar →
      ¬ (mo.tL.isSome = true ∧ mo.tStar = mo.tH) → sp.σ = (esL.g.st P).root := by
    intro _ he1 hnot_th; exact (hsync.root_pred (by bound_solve) P (by bound_solve) hnot_th).symm
  refine (leComp_vRecv_PRNG_local cka prng fs mo (hsync.vp_rel P) hsync.cache_rel
    hsync.sp_b hsync.table_eq hsync.corr_tH hσ_tStar).bind ?_
  rintro ⟨⟨res_vrP, hP1⟩, sp1⟩ ⟨res_vrL, hL1⟩ hvr
  rcases hvr with hnone | ⟨hP_none, hL_none, hhP1, hc1, hb1, htab1, hcorr1, hσ1⟩ |
    ⟨vpP', vpL', i', m', hP_some, hL_some, htle, hns, hvp', hhP1, hc1, hb1, htab1, hcorr1,
      hσ1, hroot_le, hcache_e1⟩
  · dsimp only at hnone; subst hnone; st_pure [recvPost, abortE]
    exact LeComp.pure_left _ _ fun _ _ => Or.inl rfl
  · dsimp only at hP_none hL_none hhP1; subst hP_none hL_none hhP1; st_pure [recvPost]
    exact LeComp.pure (Or.inr ⟨rfl, syncPL_vRecv_keep hsync hc1 hb1 htab1 hcorr1 hσ1⟩)
  · dsimp only at hP_some hL_some hhP1; subst hP_some hL_some hhP1; st_pure [recvPost]
    have hKeep := syncPL_vRecv_keep hsync hc1 hb1 htab1 hcorr1 hσ1
    by_cases hfail : failProp c.1.1
    · st_pure [hfail]; exact LeComp.pure (Or.inr ⟨rfl, hKeep⟩)
    · simp only [hfail, ↓reduceIte, hisTriv]
      by_cases htriv : isTrivL esL.g ⟨P.other, c.1.1, i'⟩ = true
      · st_pure [htriv, run_commitE_PRNG, run_commitE_local]
        let pos : Pos := ⟨P.other, c.1.1, i'⟩
        have hacc_ep : (esL.g.accept P vpL' pos).epoch =
            Function.update esL.g.epoch P (max (esL.g.epoch P) c.1.1) := rfl
        have hmax_le : ∀ (hnew : c.1.1 = esL.g.epoch P + 1),
            esL.g.epoch P.other = esL.g.epoch P + 1 ∧
            max (esL.g.epoch .A) (esL.g.epoch .B) = esL.g.epoch P + 1 ∧
            max (Function.update esL.g.epoch P (max (esL.g.epoch P) c.1.1) .A)
              (Function.update esL.g.epoch P (max (esL.g.epoch P) c.1.1) .B) = esL.g.epoch P + 1 := by
          intro hnew
          have hc_le_o := hnew_le i' hnew htriv
          have heq_other : esL.g.epoch P.other = esL.g.epoch P + 1 := by
            have := hsync.epoch_le P.other; rw [Party.other_other] at this; bound_solve
          refine ⟨heq_other, by cases P <;> simp [Party.other] at heq_other ⊢ <;> bound_solve, ?_⟩
          rw [hnew]; exact max_epoch_accept_succ (by bound_solve) (by bound_solve)
        have hmax_eq : max (Function.update esL.g.epoch P (max (esL.g.epoch P) c.1.1) .A)
            (Function.update esL.g.epoch P (max (esL.g.epoch P) c.1.1) .B) =
            max (esL.g.epoch .A) (esL.g.epoch .B) := by
          by_cases hnew : c.1.1 = esL.g.epoch P + 1
          · obtain ⟨_, h1, h2⟩ := hmax_le hnew; rw [h1, h2]
          · rw [Nat.max_eq_left (by bound_solve : c.1.1 ≤ esL.g.epoch P), Function.update_eq_self]
        have hroot_P : max (esL.g.epoch P) c.1.1 < mo.tStar →
            (esL.g.epoch P = max (esL.g.epoch P) c.1.1 → (esL.g.st P).root = sp.σ) →
            vpL'.root = sp.σ := fun hlt hold => by
          by_cases hnew : c.1.1 = esL.g.epoch P + 1
          · obtain ⟨_, hmax_old, _⟩ := hmax_le hnew
            obtain ⟨Tc, k, idx?, hc_eq⟩ := hcache_e1 hnew (by bound_solve)
            exact hsync.cache_max Tc vpL'.root k idx? (hmax_old.symm ▸ hc_eq) (by bound_solve)
          · have hle : c.1.1 ≤ esL.g.epoch P := by bound_solve
            rw [hroot_le hle]; exact hold (Nat.max_eq_left hle).symm
        refine LeComp.pure (Or.inr ⟨rfl, ⟨hsync.abort_eq,
          eraseSt_accept hsync.g_eq P vpP' vpL' pos, ?_,
          fun t' => by rw [hc1]; exact hsync.cache_rel t', hb1, htab1, hcorr1,
          comp_inv_accept esL.g (2 + Δcka) P vpL' pos hsync.comp_inv,
          ?_, ?_, ?_, ?_, ?_, ?_⟩⟩)
        · intro Q; dsimp only [SM.GameState.accept]
          by_cases hQ : Q = P
          · subst Q; simp only [Function.update_self]; exact hvp'
          · simp only [Function.update_of_ne hQ]; exact hsync.vp_rel Q
        · intro r' hr'; dsimp only at hr' ⊢; rw [hacc_ep]
          simp only [SM.GameState.accept, SM.GameState.delete, List.mem_filter] at hr' ⊢
          obtain ⟨h1, h2⟩ := hsync.trans_epoch r' hr'.1
          refine ⟨?_, h2⟩
          by_cases hQ : r'.pos.sender = P
          · rw [hQ, Function.update_self]; rw [hQ] at h1; bound_solve
          · rw [Function.update_of_ne hQ]; exact h1
        · intro Q; dsimp only; rw [hacc_ep]
          by_cases hnew : c.1.1 = esL.g.epoch P + 1
          · obtain ⟨heq_other, _, _⟩ := hmax_le hnew
            have hle_P := hsync.epoch_le P; have hle_o := hsync.epoch_le P.other
            cases Q <;> cases P <;> simp [Party.other, hnew] at heq_other hle_P hle_o ⊢ <;> bound_solve
          · rw [Nat.max_eq_left (by bound_solve), Function.update_eq_self]; exact hsync.epoch_le Q
        · intro Q hlt_Q; dsimp only at hlt_Q ⊢; rw [hacc_ep] at hlt_Q ⊢
          by_cases hnew : c.1.1 = esL.g.epoch P + 1
          · obtain ⟨heq_other, _, _⟩ := hmax_le hnew
            cases Q <;> cases P <;> simp [Party.other, hnew] at heq_other hlt_Q <;> bound_solve
          · rw [Nat.max_eq_left (by bound_solve), Function.update_eq_self] at hlt_Q ⊢
            exact hsync.epoch_sends Q hlt_Q
        · intro Q hQ_max hQ_lt; dsimp only at hQ_max hQ_lt ⊢
          rw [hacc_ep, hmax_eq] at hQ_max; rw [hacc_ep] at hQ_lt; rw [hσ1]
          dsimp only [SM.GameState.accept] at hQ_max hQ_lt ⊢
          by_cases hQ : Q = P
          · subst Q; simp only [Function.update_self] at hQ_max hQ_lt ⊢
            exact hroot_P hQ_lt (fun he => hsync.root_max P (he.trans hQ_max) (he.trans_lt hQ_lt))
          · simp only [Function.update_of_ne hQ] at hQ_max hQ_lt ⊢; exact hsync.root_max Q hQ_max hQ_lt
        · intro hpos Q hQ_pred hnot_th; dsimp only at hQ_pred ⊢
          rw [hacc_ep] at hQ_pred; rw [hσ1]; dsimp only [SM.GameState.accept] at hQ_pred ⊢
          by_cases hQ : Q = P
          · subst Q; simp only [Function.update_self] at hQ_pred ⊢
            exact hroot_P (by bound_solve) (fun he => hsync.root_pred hpos P (he.trans hQ_pred) hnot_th)
          · simp only [Function.update_of_ne hQ] at hQ_pred ⊢; exact hsync.root_pred hpos Q hQ_pred hnot_th
        · intro Tc σc k idx? hc_max hmax_lt; dsimp only at hc_max hmax_lt ⊢
          rw [hacc_ep, hc1, hmax_eq] at hc_max; rw [hacc_ep, hmax_eq] at hmax_lt; rw [hσ1]
          exact hsync.cache_max Tc σc k idx? hc_max hmax_lt
      · simp only [htriv, Bool.false_eq_true, ↓reduceIte]
        by_cases hfull : cfg.injectFull c.1.1 = true
        · st_pure [hfull]
          refine LeComp.pure (Or.inr ⟨rfl, { hKeep with g_eq := ?_ }⟩)
          have hg := hsync.g_eq
          simp [eraseSt, eraseSt_epoch hg, eraseSt_idx hg, eraseSt_tL hg, eraseSt_trans hg,
            eraseSt_chall hg, eraseSt_comp hg, eraseSt_maxAcc hg, eraseSt_b hg,
            eraseSt_leaks hg, eraseSt_corrs hg]
        · st_pure [hfull]; exact LeComp.pure (Or.inr ⟨rfl, hKeep⟩)

private theorem sessInv_vRecv_step {q rem : ℕ} {P : Party} {c : Ct} {rec : Option (Record M Ct)}
    {esL : EstL} (hS : SessInv mo q rem esL) (hnw : esL.g.win = false) (hrem : 0 < rem)
    {res_vr : Option (Option (PS_L × ℕ × ℕ × M))} {h' : LS}
    (hvr : (res_vr, h') ∈ support (runL(vRecv hkL esL.g P (esL.g.st P) c rec, esL.h))) :
    (∀ ab : Bool, SessInv mo q (rem - 1) { esL with h := h', abort := ab }) ∧
    (∀ st' t' i' m' pos, res_vr = some (some (st', t', i', m')) →
      SessInv mo q (rem - 1) { esL with g := esL.g.accept P st' pos, h := h' }) ∧
    (∀ st' t' i' m', res_vr = some (some (st', t', i', m')) → t' = mo.tStar →
      SessInv mo q (rem - 1) { esL with g := { esL.g with win := true }, h := h' }) := by
  rcases hS.bound with ⟨hwin, _⟩ | ⟨_, hlen_bound⟩
  · rw [hwin] at hnw; cases hnw
  obtain ⟨hl1, hl2, h0, hcache', hvp'⟩ := mem_support_vRecv_local cka prng fs mo hvr (hS.vR_idx P) hS.cache_idx
  have hbound' : (esL.g.win = true ∧ ∃ j, j < q ∧ h'.lastIdx = some j) ∨
      (esL.g.win = false ∧ ((mo.tStar = 0 ∧ h'.sessions.length ≤ 1 ∧ rem - 1 ≤ q) ∨
        (0 < mo.tStar ∧ h'.sessions.length + (rem - 1) ≤ q))) := by
    refine Or.inr ⟨hnw, ?_⟩
    rcases hlen_bound with ⟨ht0, hle1, _⟩ | ⟨htpos, _⟩
    · exact Or.inl ⟨ht0, by rw [h0 ht0]; exact hle1, by bound_solve⟩
    · exact Or.inr ⟨htpos, by bound_solve⟩
  have hc' : ∀ Tc σ k idx?, h'.cache mo.tStar = some (Tc, σ, k, idx?) →
      ∃ idx, idx < h'.sessions.length ∧ idx? = some idx := fun Tc σ k idx? hc => by
    rw [hcache'] at hc; obtain ⟨idx, hlt, heq⟩ := hS.cache_idx Tc σ k idx? hc
    exact ⟨idx, lt_of_lt_of_le hlt hl1, heq⟩
  have hvR' : ∀ Q rsv, (esL.g.st Q).vR mo.tStar = some rsv →
      ∃ idx, idx < h'.sessions.length ∧ rsv.2 = some idx :=
    fun Q rsv hq => let ⟨i, h1, h2⟩ := hS.vR_idx Q rsv hq; ⟨i, lt_of_lt_of_le h1 hl1, h2⟩
  refine ⟨fun _ => ⟨hvR', hc', hbound'⟩, fun st' t' i' m' pos hres => ?_, fun st' t' i' m' hres ht' => ?_⟩
  · obtain ⟨_, hvR_st', _⟩ := hvp' st' t' i' m' hres
    exact ⟨fun Q rsv hq => hS.mono_sessions mo hl1 hvR_st' Q rsv hq, hc', hbound'⟩
  · obtain ⟨_, _, hlast_tStar⟩ := hvp' st' t' i' m' hres
    obtain ⟨idx, hidx_lt, hlast_eq⟩ := hlast_tStar ht'
    have hidx_q : idx < q := by
      rcases hlen_bound with ⟨ht0, hle1, _⟩ | ⟨_, _⟩
      · rw [h0 ht0] at hidx_lt; bound_solve
      · bound_solve
    exact ⟨hvR', hc', Or.inl ⟨rfl, ⟨idx, hidx_q, hlast_eq⟩⟩⟩

private theorem sessInv_vRecv_recvPost {q rem : ℕ} {isTriv : GS_L → Pos → Bool}
    {cfg : SM.Config M} (hcfg : cfg.injectFull = fun t => t == mo.tStar)
    {P : Party} {c : Ct} {rec : Option (Record M Ct)} {esL : EstL} (hS : SessInv mo q rem esL)
    (hnw : esL.g.win = false) (hrem : 0 < rem)
    {res_vr : Option (Option (PS_L × ℕ × ℕ × M))} {h' : LS}
    (hvr : (res_vr, h') ∈ support (runL(vRecv hkL esL.g P (esL.g.st P) c rec, esL.h)))
    {failProp : ℕ → Prop} [∀ t', Decidable (failProp t')]
    {r : Option (SM.RecvResult M) × EstL}
    (hr2 : r ∈ support (runL(recvPost hkL isTriv cfg P failProp esL.g res_vr, { esL with h := h' }))) :
    SessInv mo q (rem - 1) r.2 := by
  obtain ⟨hkeep, hacc, hwin⟩ := sessInv_vRecv_step hS hnw hrem hvr
  rcases mem_support_recvPost (fun _ _ _ _ => rfl) hr2 with
    ⟨_, hEq⟩ | hEq | ⟨st', t', i', m', hres, _, _, hEq⟩ | ⟨st', t', i', m', hres, _, _, hfull, hEq⟩
  · rw [hEq]; exact hkeep true
  · rw [hEq]; exact hkeep esL.abort
  · rw [hEq]; exact hacc st' t' i' m' _ hres
  · rw [hEq]; exact hwin st' t' i' m' hres (by rw [hcfg] at hfull; cond_solve)

private theorem sessions_le_vRecv_recvPost {isTriv : GS_L → Pos → Bool}
    {cfg : SM.Config M} {P : Party} {c : Ct} {esL : EstL}
    {failProp : ℕ → Prop} [∀ t', Decidable (failProp t')]
    {res_vr : Option (Option (PS_L × ℕ × ℕ × M))} {h' : LS}
    (hvr : (res_vr, h') ∈ support (runL(vRecv hkL esL.g P (esL.g.st P) c none, esL.h)))
    {r : Option (SM.RecvResult M) × EstL}
    (hr2 : r ∈ support (runL(recvPost hkL isTriv cfg P failProp esL.g res_vr, { esL with h := h' }))) :
    esL.h.sessions.length ≤ r.2.h.sessions.length := by
  have hl := mem_support_vRecv_sessions_le cka prng fs mo hvr
  rcases mem_support_recvPost (fun _ _ _ _ => rfl) hr2 with
    ⟨_, hEq⟩ | hEq | ⟨_, _, _, _, _, _, _, hEq⟩ | ⟨_, _, _, _, _, _, _, _, hEq⟩ <;>
    (rw [hEq]; exact hl)

private theorem shiftLe_vRecv_recvPost {j : ℕ} {isTriv : GS_L → Pos → Bool}
    {cfg : SM.Config M} {P : Party} {c : Ct} {esL : EstL}
    {failProp : ℕ → Prop} [∀ t', Decidable (failProp t')]
    (hle : esL.h.sessions.length ≤ j) (hinv : TabSessInv mo esL.h) :
    ShiftLe mo j (fun r => r.2.h)
      (runL(liftH (vRecv hkL esL.g P (esL.g.st P) c none) >>=
        fun res_vr => recvPost hkL isTriv cfg P failProp esL.g res_vr, esL))
      (fun k_fs => runL(liftH (vRecv (hkLF j k_fs) esL.g P (esL.g.st P) c none) >>=
        fun res_vr => recvPost (hkLF j k_fs) isTriv cfg P failProp esL.g res_vr, esL)) := by
  simp only [StateT.run_bind, run_liftH, bind_assoc, pure_bind, simulateQ_bind]
  refine (shiftLe_vRecv cka prng fs mo esL.g P (esL.g.st P) c none hle hinv).post mo _ ?_
  rintro ⟨res_vr, h'⟩ b hb
  rcases mem_support_recvPost (fun _ _ _ _ => rfl) hb with
    ⟨_, hEq⟩ | hEq | ⟨_, _, _, _, _, _, _, hEq⟩ | ⟨_, _, _, _, _, _, _, _, hEq⟩ <;>
    exact ⟨by rw [hEq], by rw [hEq]⟩

private theorem lhsDead_accept_vRecv {j : ℕ} {k_fs : K} {P : Party} {c : Ct}
    {rec : Option (Record M Ct)} {esL : EstL} (hab : esL.abort = false) (hwin : esL.g.win = false)
    (hid : ∀ Q, (esL.g.st Q).id = Q) (hR : RWrongSession moT j esL)
    {out : Option (Option (PS_L × ℕ × ℕ × M)) × LS}
    (hout : out ∈ support (runL(vRecv (hkLF j k_fs) esL.g P (esL.g.st P) c rec, esL.h)))
    (vp' : PS_L) (t' i' : ℕ) (m' : M) (hres : out.1 = some (some (vp', t', i', m'))) :
    (∀ pos, LHSDead Δcka moT j { esL with g := esL.g.accept P vp' pos, h := out.2 }) ∧
    (t' = mo.tStar → LHSDead Δcka moT j { esL with g := { esL.g with win := true }, h := out.2 }) := by
  obtain ⟨hid', hR', hlast⟩ := vRecv_LFixed_preserves_RWrongSession cka prng fs mo j k_fs esL.g P
    (esL.g.st P) c rec esL.h (hid P) (fun hPR => by subst hPR; simpa [RWrongSession] using hR)
    out hout vp' t' i' m' hres
  refine ⟨fun pos => Or.inr ⟨hab, hwin, fun Q => ?_, ?_⟩,
    fun ht' => LHSDead.of_win_ne Δcka moT j rfl (hlast ht')⟩
  · by_cases hQP : Q = P
    · subst hQP; simp [GameState.accept, GameState.delete, Function.update_self, hid']
    · simp [GameState.accept, GameState.delete, Function.update_of_ne hQP, hid]
  · unfold RWrongSession at hR ⊢
    by_cases hRP : Party.receiverOf (moT).tStar = P
    · simp only [GameState.accept, GameState.delete, hRP, Function.update_self]; exact hR' hRP.symm
    · simp only [GameState.accept, GameState.delete, Function.update_of_ne hRP]; exact hR

private theorem lhsDead_vRecv_recvPost {isTriv : GS_L → Pos → Bool}
    {cfg : SM.Config M} (hcfg : cfg.injectFull = fun t => t == mo.tStar)
    {j : ℕ} {k_fs : K} {P : Party} {c : Ct} {rec : Option (Record M Ct)}
    {esL : EstL} (hab : esL.abort = false) (hwin : esL.g.win = false)
    (hid : ∀ Q, (esL.g.st Q).id = Q) (hR : RWrongSession moT j esL)
    {failProp : ℕ → Prop} [∀ t', Decidable (failProp t')]
    {out : Option (Option (PS_L × ℕ × ℕ × M)) × LS}
    (hout : out ∈ support (runL(vRecv (hkLF j k_fs) esL.g P (esL.g.st P) c rec, esL.h)))
    {r : Option (SM.RecvResult M) × EstL}
    (hr : r ∈ support (runL(recvPost (hkLF j k_fs) isTriv cfg P failProp esL.g out.1,
      { esL with h := out.2 }))) :
    LHSDead Δcka moT j r.2 := by
  rcases mem_support_recvPost (fun _ _ _ _ => rfl) hr with
    ⟨_, hEq⟩ | hEq | ⟨vp', t', i', m', hres, _, _, hEq⟩ | ⟨vp', t', i', m', hres, _, _, hfull, hEq⟩
  · rw [hEq]; exact LHSDead.of_abort Δcka moT j rfl
  · rw [hEq]; exact Or.inr ⟨hab, hwin, hid, hR⟩
  · rw [hEq]; exact (lhsDead_accept_vRecv hab hwin hid hR hout vp' t' i' m' hres).1 _
  · rw [hEq]; rw [hcfg] at hfull
    exact (lhsDead_accept_vRecv hab hwin hid hR hout vp' t' i' m' hres).2 (by cond_solve)

private theorem leComp_vRecv_to_tail {j : ℕ} {k_fs : K}
    {isTrivL : GS_L → Pos → Bool} {isTrivF : GS_F → Pos → Bool} {P : Party} {c : Ct}
    {esL : EstL} {esF : EstF} {st : FSSt} (hs : SyncLFS fs Δcka qep moT j k_fs esL esF st)
    (hin : esL.g.inTransit P.other c = none)
    (htail : ∀ (esL' : EstL) (esF' : EstF) (s₁L : PS_L) (s₁F : PS_F),
      TailStateRel fs Δcka qep moT j k_fs P c esL' esF' st s₁L s₁F →
      LeComp (StepRelFS fs Δcka qep moT j k_fs)
        (runL(liftH (vRecvTail (hkLF j k_fs) esL'.g P s₁L c none) >>=
          fun res_vr => recvPost (hkLF j k_fs) isTrivL (moT).cfg P (fun t' => qep + 1 < t') esL'.g res_vr, esL'))
        (runF(fs, liftH (vRecvTail (hkF j) esF'.g P s₁F c none) >>=
          fun res_vr => recvPost (hkF j) isTrivF (moT).cfg P (fun t' => qep + 1 < t') esF'.g res_vr, esF', st))) :
    LeComp (StepRelFS fs Δcka qep moT j k_fs)
      (runL(liftH (vRecv (hkLF j k_fs) esL.g P (esL.g.st P) c none) >>=
        fun res_vr => recvPost (hkLF j k_fs) isTrivL (moT).cfg P (fun t' => qep + 1 < t') esL.g res_vr, esL))
      (runF(fs, liftH (vRecv (hkF j) esF.g P (esF.g.st P) c none) >>=
        fun res_vr => recvPost (hkF j) isTrivF (moT).cfg P (fun t' => qep + 1 < t') esF.g res_vr, esF, st)) := by
  have hcond_eq :
      ((esF.g.st P).id.sendsIn c.1.1 || decide ((esF.g.st P).tcur + 1 < c.1.1)) =
        ((esL.g.st P).id.sendsIn c.1.1 || decide ((esL.g.st P).tcur + 1 < c.1.1)) := by
    rw [hs.hidF P, hs.hidL P, ← hs.htcur P]
  by_cases hcondL : ((esL.g.st P).id.sendsIn c.1.1 || decide ((esL.g.st P).tcur + 1 < c.1.1)) = true
  · have hcondF := hcond_eq.trans hcondL
    dsimp only [vRecv]; st_simp [hcondL, hcondF, recvPost]
    exact LeComp.pure (Or.inr (Or.inr ⟨rfl, hs⟩))
  · have hcondL_f := Bool.eq_false_iff.mpr hcondL
    have hcondF_f := hcond_eq.trans hcondL_f
    have hsends_f : P.sendsIn c.1.1 = false := by rw [hs.hidL P] at hcondL_f; cond_solve
    have ht_le : c.1.1 ≤ (esL.g.st P).tcur + 1 := by
      have h := hcondL_f; rw [Bool.or_eq_false_iff, decide_eq_false_iff_not] at h; bound_solve
    have hP_recv := party_receiverOf_of_sendsIn_false hsends_f
    by_cases heq : c.1.1 = (esL.g.st P).tcur + 1
    · have heqF : c.1.1 = (esF.g.st P).tcur + 1 := by rw [← hs.htcur P]; exact heq
      cases hTn : c.1.2 with
      | none =>
        have hvL : vRecv (hkLF j k_fs) esL.g P (esL.g.st P) c none = pure (some none) := by simp [vRecv, heq, hTn]
        have hvF : vRecv (hkF j) esF.g P (esF.g.st P) c none = pure (some none) := by simp [vRecv, heqF, hTn]
        st_simp [hvL, hvF, recvPost]; exact LeComp.pure (Or.inr (Or.inr ⟨rfl, hs⟩))
      | some Tc =>
        have hvRecvL := vRecv_eq_bind_vRecvTail_of_eq (hkLF j k_fs) esL.g P (esL.g.st P) c none Tc hcondL_f heq hTn
        have hvRecvF := vRecv_eq_bind_vRecvTail_of_eq (hkF j) esF.g P (esF.g.st P) c none Tc hcondF_f heqF hTn
        simp only [hvRecvL, hvRecvF, run_liftH, StateT.run_bind, bind_assoc, simulateQ_bind]
        rw [← hs.hγ P, ← hs.hroot P]
        refine LeComp.bind (leComp_startRecv cka prng fs Δcka mo j k_fs esL.g esF.g P c.1.1
          (esL.g.st P).γ (esL.g.st P).root Tc hs.hbs st) ?_
        intro rL rF ⟨hr_st, hr_cL, hr_cF, hr_tr, hr_cnt, hr_sc, hr_ex, hr_bs, hcases⟩
        rw [hr_st]
        rcases hcases with ⟨hL_none, hF_none⟩ | ⟨hL_snone, hF_snone, hr_sess⟩ |
          ⟨σ', kL, kF, idx?, ext, hL_some, hF_some, hext_eq, h_eq_j, h_ne_j, _, h_origin⟩
        · st_pure [hL_none, hF_none, recvPost, abortE]
          exact LeComp.pure (Or.inl (lhsDead_of_abort Δcka moT j _))
        · st_pure [hL_snone, hF_snone, recvPost]
          exact LeComp.pure (Or.inr (Or.inr ⟨rfl,
            syncLFS_with_book fs Δcka qep moT j k_fs hs rL.2 rF.1.2 hr_bs hr_cL
              (fun _ _ => hr_sess) hr_ex hr_cnt hr_tr hr_sc⟩))
        · simp only [hL_some, hF_some]
          have hs₁ : SyncLFS fs Δcka qep moT j k_fs { esL with h := rL.2 } { esF with h := rF.1.2 } st := by
            refine syncLFS_with_book fs Δcka qep moT j k_fs hs rL.2 rF.1.2 hr_bs hr_cL ?_
              hr_ex hr_cnt hr_tr hr_sc
            intro h1 h2
            rcases h_origin with ⟨_, _, _, hsess⟩ | ⟨_, hnot, _, _⟩
            · exact hsess
            · exact absurd ⟨h1, h2⟩ hnot
          let s₁L : PS_L := { esL.g.st P with
            tcur := c.1.1, γ := (cka.receive (esL.g.st P).γ Tc).1, root := σ',
            vR := Function.update (esL.g.st P).vR c.1.1 (some (fs.initReceiver kL, idx?)) }
          let s₁F : PS_F := { esF.g.st P with
            tcur := c.1.1, γ := (cka.receive (esL.g.st P).γ Tc).1, root := σ',
            vR := Function.update (esF.g.st P).vR c.1.1
              (some (if ext then none else some (fs.initReceiver kF))) }
          have hvR_c : VRRel moT j st s₁L s₁F c.1.1 := by
            by_cases hj : idx? = some j
            · obtain ⟨hkL', ht_star⟩ := h_eq_j hj; right; right
              have hlt_tstar : (esL.g.st (Party.receiverOf mo.tStar)).tcur < mo.tStar := by
                rw [← ht_star, ← hP_recv]; bound_solve
              have hrs_init := (hs.hvR_target_lt hlt_tstar).2.2
              have hext_true : ext = true := by rw [hext_eq, hj, beq_self_eq_true]
              refine ⟨ht_star, ?_, ?_⟩
              · dsimp only [s₁L]; rw [Function.update_self, hj, hkL', hrs_init]
              · dsimp only [s₁F]; rw [Function.update_self, hext_true]; rfl
            · right; left
              have hkL' := h_ne_j hj
              have hext_false : ext = false := by rw [hext_eq]; cond_solve
              refine ⟨fs.initReceiver kL, idx?, by dsimp only [s₁L]; rw [Function.update_self],
                by dsimp only [s₁F]; rw [Function.update_self, hext_false, hkL']; rfl, hj⟩
          have ht := htail { esL with h := rL.2 } { esF with h := rF.1.2 } s₁L s₁F
            ⟨hs₁, hin, hsends_f, ht_le, hs.hidL P, hs.hidF P, rfl, rfl, rfl, rfl,
              by dsimp only [s₁L]; bound_solve, by dsimp only [s₁F]; have := hs.htcur P; bound_solve,
              rfl, rfl, fun t' ht' => ⟨by dsimp only [s₁L]; rw [Function.update_of_ne ht'],
                by dsimp only [s₁F]; rw [Function.update_of_ne ht']⟩, hvR_c⟩
          simpa only [StateT.run_bind, run_liftH, bind_assoc, simulateQ_bind] using ht
    · have heqF : c.1.1 ≠ (esF.g.st P).tcur + 1 := by rw [← hs.htcur P]; exact heq
      have ht_le_cur : c.1.1 ≤ (esL.g.st P).tcur := by bound_solve
      rw [vRecv_eq_vRecvTail_of_ne (hkLF j k_fs) esL.g P (esL.g.st P) c none hcondL_f heq,
          vRecv_eq_vRecvTail_of_ne (hkF j) esF.g P (esF.g.st P) c none hcondF_f heqF]
      have hvR_c : VRRel moT j st (esL.g.st P) (esF.g.st P) c.1.1 := by
        by_cases ht_star : c.1.1 = mo.tStar
        · right; right
          have hP_tstar : P = Party.receiverOf mo.tStar := ht_star ▸ hP_recv
          have hge : mo.tStar ≤ (esL.g.st (Party.receiverOf mo.tStar)).tcur := by
            rw [← hP_tstar, ← ht_star]; exact ht_le_cur
          obtain ⟨_, h1, h2⟩ := hs.hvR_target_ge hge
          exact ⟨ht_star, ht_star ▸ hP_tstar ▸ h1, ht_star ▸ hP_tstar ▸ h2⟩
        · rcases hs.hvR_other P c.1.1 (fun h => ht_star (congrArg Prod.snd h)) with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
      exact htail esL esF (esL.g.st P) (esF.g.st P)
        ⟨hs, hin, hsends_f, ht_le, hs.hidL P, hs.hidF P, hs.hγ P, hs.hroot P, rfl, rfl,
          by bound_solve, by have := hs.htcur P; bound_solve, rfl, rfl, fun _ _ => ⟨rfl, rfl⟩, hvR_c⟩

private theorem leComp_deliverE_moT {j : ℕ} {k_fs : K} (q : Party × Ct)
    {esL : EstL} {esF : EstF} {st : FSSt} (hs : SyncLFS fs Δcka qep moT j k_fs esL esF st) :
    LeComp (StepRelFS fs Δcka qep moT j k_fs)
      (runL(deliverE (hkLF j k_fs) fs.maxSkip (moT).cfg q, esL))
      (runF(fs, deliverE (hkF j) fs.maxSkip (moT).cfg q, esF, st)) := by
  rcases q with ⟨P, c⟩
  have hcache : ∀ r, esL.g.inTransit P.other c = some r → c.1.1 = (esL.g.st P).tcur + 1 →
      ∀ Tc, c.1.2 = some Tc → ∃ σc k_c idx_c, esL.h.cache c.1.1 = some (Tc, σc, k_c, idx_c) := by
    intro r hin heq Tc hTn
    obtain ⟨hmem, hct, _, _, _, _⟩ := inTransit_some_props fs Δcka qep moT hs P c r hin
    obtain ⟨hepoch_r, _, _, hcache_r, _⟩ := hs.htrans_wf r hmem
    have hepoch_c : r.pos.epoch = c.1.1 := by rw [hepoch_r, hct]
    obtain ⟨Tc', σc, k_c, idx_c, hc_eq, hct1⟩ := hcache_r (by bound_solve)
    have hTc : Tc' = Tc := by
      have : c.1.2 = some Tc' := by rw [← hct, hct1]
      rw [hTn] at this; exact (Option.some.inj this).symm
    exact ⟨σc, k_c, idx_c, hTc ▸ hepoch_c ▸ hc_eq⟩
  have hL : (deliverE (hkLF j k_fs) fs.maxSkip (moT).cfg (P, c)).run esL =
      (deliverE (hooksLocalFixed cka prng fs moT j k_fs) fs.maxSkip (moT).cfg (P, c)).run esL :=
    deliverE_run_eq_of_cache (hk₁ := hkLF j k_fs) (hk₂ := hooksLocalFixed cka prng fs moT j k_fs)
      rfl rfl fs.maxSkip (moT).cfg P c esL fun r _ hin heq Tc hTn => by
        obtain ⟨_, _, _, hcL⟩ := hcache r hin heq Tc hTn
        simp [hooksLocalFixed, StateT.run_bind, StateT.run_get, hcL]
  have hF : (deliverE (hkF j) fs.maxSkip (moT).cfg (P, c)).run esF =
      (deliverE (hooksFS cka prng fs Δcka moT j) fs.maxSkip (moT).cfg (P, c)).run esF :=
    deliverE_run_eq_of_cache (hk₁ := hkF j) (hk₂ := hooksFS cka prng fs Δcka moT j)
      rfl rfl fs.maxSkip (moT).cfg P c esF fun r _ hinF heqF Tc hTn => by
        have hinL : esL.g.inTransit P.other c = some r := by
          simpa only [GameState.inTransit, hs.htrans] using hinF
        obtain ⟨_, _, _, hcL⟩ := hcache r hinL (by rw [hs.htcur P]; exact heqF) Tc hTn
        by_cases hct : c.1.1 = mo.tStar
        · rcases hs.hbs.2.2.2.2 with ⟨h1, _⟩ | ⟨_, _, _, _, _, h1, h2, _, _⟩
          · rw [← hct, hcL] at h1; cases h1
          · rw [← hct] at h1 h2; rw [hcL] at h1; cases h1; simp [hooksFS, StateT.run_bind, StateT.run_get, h2]
        · rcases hs.hbs.2.2.2.1 c.1.1 hct with ⟨h1, _⟩ | ⟨_, _, _, h1, h2⟩
          · rw [hcL] at h1; cases h1
          · rw [hcL] at h1; cases h1; simp [hooksFS, StateT.run_bind, StateT.run_get, h2]
  rw [hL, hF]; exact leComp_deliverE cka prng fs Δcka qep moT j k_fs rfl (P, c) hs

private theorem leComp_deliverForgeGen_PRNG_local {isTrivP : GS_P → Pos → Bool}
    {isTrivL : GS_L → Pos → Bool} {cfg : SM.Config M} (arg : DFArg)
    {esP : EstP} {sp : SPSt} {esL : EstL} (hsync : SyncPL Δcka mo esP sp esL)
    (hisTriv : ∀ pos, isTrivP esP.g pos = isTrivL esL.g pos) :
    LeComp (StepRel Δcka mo)
      (runP(prng, deliverForgeGen hkP isTrivP qep cfg arg, esP, sp))
      (runL(deliverForgeGen hkL isTrivL qep cfg arg, esL)) := by
  rcases arg with ⟨P, c, c'⟩
  unfold deliverForgeGen; st_simp
  rw [hsync.abort_eq, eraseSt_win hsync.g_eq]
  by_cases habw : (esL.abort || esL.g.win) = true
  · st_simp [habw]; exact LeComp.pure (Or.inr ⟨rfl, hsync⟩)
  · st_simp [habw, eraseSt_inTransit hsync.g_eq]
    cases htr : esL.g.inTransit P.other c with
    | none => st_simp; exact LeComp.pure (Or.inr ⟨rfl, hsync⟩)
    | some r =>
      dsimp only; rw [eraseSt_comp hsync.g_eq]
      have hr_mem : r ∈ esL.g.trans ∧ r.pos.sender = P.other ∧ r.ct = c := by
        unfold SM.GameState.inTransit at htr
        have hfind := List.find?_some htr
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hfind
        exact ⟨List.mem_of_find?_eq_some htr, hfind.1, hfind.2⟩
      by_cases hguard : ((esL.g.inTransit P.other c').isSome || esL.g.comp.contains r.pos || c.1 != c'.1) = true
      · st_simp [hguard]; exact LeComp.pure (Or.inr ⟨rfl, hsync⟩)
      · simp only [hguard, Bool.false_eq_true, ↓reduceIte]
        have hhdr : c.1 = c'.1 := by
          simp only [Bool.not_eq_true, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hguard; exact hguard.2
        have hr_ep := hsync.trans_epoch r hr_mem.1
        have hr_pos_ep : r.pos.epoch = c'.1.1 := by rw [← hhdr, ← hr_ep.2, hr_mem.2.2]
        have hc_le_other : c'.1.1 ≤ esL.g.epoch P.other := by
          rw [← hr_pos_ep, ← hr_mem.2.1]; exact hr_ep.1
        exact leComp_vRecv_recvPost_PRNG_local hsync hisTriv (fun _ _ _ => hc_le_other)

private theorem leComp_deliverForgeGen_LFS {j : ℕ} {k_fs : K}
    {isTrivL : GS_L → Pos → Bool} {isTrivF : GS_F → Pos → Bool} (q : DFArg)
    {esL : EstL} {esF : EstF} {st : FSSt} (hs : SyncLFS fs Δcka qep moT j k_fs esL esF st)
    (hvRecv : ∀ (P : Party) (c' : Ct), esL.g.inTransit P.other c' = none →
      LeComp (StepRelFS fs Δcka qep moT j k_fs)
        (runL(liftH (vRecv (hkLF j k_fs) esL.g P (esL.g.st P) c' none) >>=
          fun res_vr => recvPost (hkLF j k_fs) isTrivL (moT).cfg P (fun t' => qep + 1 < t') esL.g res_vr, esL))
        (runF(fs, liftH (vRecv (hkF j) esF.g P (esF.g.st P) c' none) >>=
          fun res_vr => recvPost (hkF j) isTrivF (moT).cfg P (fun t' => qep + 1 < t') esF.g res_vr, esF, st))) :
    LeComp (StepRelFS fs Δcka qep moT j k_fs)
      (runL(deliverForgeGen (hkLF j k_fs) isTrivL qep (moT).cfg q, esL))
      (runF(fs, deliverForgeGen (hkF j) isTrivF qep (moT).cfg q, esF, st)) := by
  rcases q with ⟨P, c, c'⟩
  unfold deliverForgeGen; st_simp [hs.habortL, hs.habortF, hs.hwinL, hs.hwinF, Bool.false_or]
  have hin_eq : ∀ x, esF.g.inTransit P.other x = esL.g.inTransit P.other x := fun x => by
    simp only [GameState.inTransit, hs.htrans]
  rw [hin_eq c]
  cases hin_c : esL.g.inTransit P.other c with
  | none => st_simp; exact LeComp.pure (Or.inr (Or.inr ⟨rfl, hs⟩))
  | some r =>
    dsimp only; rw [hin_eq c', ← hs.hcomp]
    by_cases hguard : ((esL.g.inTransit P.other c').isSome || esL.g.comp.contains r.pos || c.1 != c'.1) = true
    · st_simp [hguard]; exact LeComp.pure (Or.inr (Or.inr ⟨rfl, hs⟩))
    · simp only [hguard, Bool.false_eq_true, ↓reduceIte]
      simp only [Bool.not_eq_true, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hguard
      have hin : esL.g.inTransit P.other c' = none := by
        cases h : esL.g.inTransit P.other c' with | none => rfl | some _ => simp [h] at hguard
      obtain ⟨_, _, hpos_eq, _, _, _⟩ := inTransit_some_props fs Δcka qep moT hs P c r hin_c
      have hr_ep : r.pos.epoch = c'.1.1 := by rw [hpos_eq, hguard.2]
      rw [vRecv_recvPost_eq_of_epoch (hkLF j k_fs) isTrivL qep _ P c' r hr_ep esL,
          vRecv_recvPost_eq_of_epoch (hkF j) isTrivF qep _ P c' r hr_ep esF]
      exact hvRecv P c' hin

end ImplicitHelpers

end RecvPost

/-! ## Generic `implEDFG` / `implDFGen` Lemma 11 combinators -/

section GenericDF

set_option linter.unusedSectionVars false

@[expose] def corrEG {tspec : OracleSpec.{0, 0} ι} {HS Γv Sv SSv RSv : Type}
    (corrAllow : ∀ {St : Type}, GS(St) → Party → Bool) (afterC : ∀ {St : Type}, GS(St) → Party → GS(St))
    (hk : Hk(tspec, HS, Γv, Sv, SSv, RSv)) (π : Policy) :
    QueryImpl (Party →ₒ Option (PartyState Γ T Sig SS RS))
      (EM tspec Γv T Sv SSv RSv M E HS) := fun P => do
  let es ← get
  if es.abort || es.g.win || !(corrAllow es.g P) then return none
  let s₁ := afterC es.g P
  if π.leakDoom es.g s₁ || π.corrDoom es.g P then
    abortE; return none
  match ← liftH (hk.reveal es.g P (es.g.st P)) with
  | none => abortE; return none
  | some st => modify fun es => { es with g := s₁ }; return some st

@[expose] def implEDFG {tspec : OracleSpec.{0, 0} ι} {HS Γv Sv SSv RSv : Type}
    (corrAllow : ∀ {St : Type}, GS(St) → Party → Bool) (afterC : ∀ {St : Type}, GS(St) → Party → GS(St))
    (hk : Hk(tspec, HS, Γv, Sv, SSv, RSv)) (Δ qep maxSkip : ℕ) (cfg : Config M) (π : Policy) :
    QueryImpl SpecDF (EM tspec Γv T Sv SSv RSv M E HS) :=
  let i₀ : QueryImpl unifSpec (EM tspec Γv T Sv SSv RSv M E HS) := coinsE
  let i₁ : QueryImpl (SM.spec (PartyState Γ T Sig SS RS) M CCoins Ct)
      (EM tspec Γv T Sv SSv RSv M E HS) :=
    HAdd.hAdd (HAdd.hAdd (HAdd.hAdd (HAdd.hAdd (transmitE hk Δ qep π) (challE hk Δ qep cfg π))
      (deliverE hk maxSkip cfg)) (injectE hk Δ qep cfg)) (corrEG corrAllow afterC hk π)
  let i₂ : QueryImpl (DFArg →ₒ Option (RecvResult M)) (EM tspec Γv T Sv SSv RSv M E HS) :=
    deliverForgeE hk Δ qep cfg
  HAdd.hAdd i₀ (HAdd.hAdd i₁ i₂)

/-- Unified DF query implementation parameterized by `corrAllow`, `afterC`, `isTriv`, and `injΔ`. -/
@[expose] def implDFGen {tspec : OracleSpec.{0, 0} ι} {HS Γv Sv SSv RSv : Type}
    (corrAllow : ∀ {St : Type}, GS(St) → Party → Bool) (afterC : ∀ {St : Type}, GS(St) → Party → GS(St))
    (isTriv : GS(VP Γv T Sv SSv RSv) → Pos → Bool) (hk : Hk(tspec, HS, Γv, Sv, SSv, RSv))
    (Δ injΔ qep maxSkip : ℕ) (cfg : Config M) (π : Policy) :
    QueryImpl SpecDF (EM tspec Γv T Sv SSv RSv M E HS) :=
  let i₀ : QueryImpl unifSpec (EM tspec Γv T Sv SSv RSv M E HS) := coinsE
  let i₁ : QueryImpl (SM.spec (PartyState Γ T Sig SS RS) M CCoins Ct)
      (EM tspec Γv T Sv SSv RSv M E HS) :=
    HAdd.hAdd (HAdd.hAdd (HAdd.hAdd (HAdd.hAdd (transmitE hk Δ qep π) (challE hk Δ qep cfg π))
      (deliverE hk maxSkip cfg)) (injectGen hk isTriv injΔ qep cfg)) (corrEG corrAllow afterC hk π)
  let i₂ : QueryImpl (DFArg →ₒ Option (RecvResult M)) (EM tspec Γv T Sv SSv RSv M E HS) :=
    deliverForgeGen hk isTriv qep cfg
  HAdd.hAdd i₀ (HAdd.hAdd i₁ i₂)

private theorem implEDFG_eq_gen {tspec : OracleSpec.{0, 0} ι} {HS Γv Sv SSv RSv : Type}
    (corrAllow : ∀ {St : Type}, GS(St) → Party → Bool) (afterC : ∀ {St : Type}, GS(St) → Party → GS(St))
    (hk : Hk(tspec, HS, Γv, Sv, SSv, RSv)) (Δ qep maxSkip : ℕ) (cfg : Config M) (π : Policy) :
    implEDFG corrAllow afterC hk Δ qep maxSkip cfg π =
      implDFGen corrAllow afterC (fun s pos => s.trivial Δ pos) hk Δ Δ qep maxSkip cfg π := by
  unfold implEDFG implDFGen; rw [injectE_eq_gen, deliverForgeE_eq_gen]

abbrev prngAuthG (cka : CKAS) (prng : PRNGS) (fs : FSS) (lam : I) (Δcka : ℕ) (mo : Mode)
    (implP : ImplP) (π : Policy) (A : AdvDF) : PRFPRNG.AdversaryComp Sig I K Bool := do
  let (vpOpt, h₁) ← (initPRNG cka prng fs lam mo).run {}
  match vpOpt with
  | none => pure false
  | some (vpA, vpB) => do
    let g₀ : Ctx Γ T (Option Sig) SS RS M E := { st := fun | .A => vpA | .B => vpB, b := false }
    let res ← (simulateQ implP A).run { g := g₀, h := h₁, abort := false }
    pure (authOut (2 + Δcka) π res.2)

abbrev runLocWith (init : HM nilSpec LS (Option (PS_L × PS_L)))
    (impl : ImplL) (out : EstL → Bool) (A : AdvDF) : ProbComp Bool := do
  let (vs, h) ← runL(init, {})
  match vs with
  | none => pure false
  | some (vA, vB) =>
    let g : Ctx Γ T Sig (SS × Option ℕ) (RS × Option ℕ) M E :=
      { st := fun P => match P with | .A => vA | .B => vB, b := false }
    let r ← simL(impl, A, { g, h })
    pure (out r.2)

abbrev locAuthG (cka : CKAS) (prng : PRNGS) (fs : FSS) (lam : I) (Δcka : ℕ) (mo : Mode)
    (implL : ImplL) (π : Policy) (A : AdvDF) : ProbComp Bool :=
  runLocWith (initLocal cka prng fs lam mo) implL (authOut (2 + Δcka) π) A

abbrev locAuthAtG (cka : CKAS) (prng : PRNGS) (fs : FSS) (lam : I) (Δcka : ℕ) (mo : Mode)
    (implL : ImplL) (π : Policy) (j : ℕ) (A : AdvDF) : ProbComp Bool :=
  runLocWith (initLocal cka prng fs lam mo) implL
    (fun es => authOut (2 + Δcka) π es && (es.h.lastIdx == some j)) A

abbrev locAuthAtFixedG (cka : CKAS) (prng : PRNGS) (fs : FSS) (lam : I) (Δcka : ℕ) (mo : Mode)
    (implLF : ImplL) (π : Policy) (j : ℕ) (k_fs : K) (A : AdvDF) : ProbComp Bool :=
  runLocWith (initLocalFixed cka prng fs lam mo j k_fs) implLF
    (fun es => authOut (2 + Δcka) π es && (es.h.lastIdx == some j)) A

abbrev runFSG (cka : CKAS) (prng : PRNGS) (fs : FSS) (lam : I) (mo : Mode)
    (implF : ImplF) (j : ℕ) (A : AdvDF) : FSComp (Option (Bool × EstF)) := do
  let (vpOpt, h₁) ← (initFS cka prng fs lam mo j).run {}
  match vpOpt with
  | none => pure none
  | some (vpA, vpB) => do
    let g₀ : Ctx Γ T Sig (Option SS) (Option RS) M E := { st := fun | .A => vpA | .B => vpB, b := false }
    let res ← (simulateQ implF A).run { g := g₀, h := h₁, abort := false }
    pure (some res)

/-- Structural facts for a custom `corr` oracle `(corrAllow, afterC)` needed by `implEDFG`/`implDFGen`. -/
structure CorrGFacts (Δcka : ℕ)
    (corrAllow : ∀ {St : Type}, GS(St) → Party → Bool)
    (afterC : ∀ {St : Type}, GS(St) → Party → GS(St)) : Prop where
  erase_allow : ∀ {St₁ St₂ : Type} {s₁ : GS(St₁)} {s₂ : GS(St₂)},
    eraseSt s₁ = eraseSt s₂ → ∀ P, corrAllow s₁ P = corrAllow s₂ P
  erase_after : ∀ {St₁ St₂ : Type} {s₁ : GS(St₁)} {s₂ : GS(St₂)},
    eraseSt s₁ = eraseSt s₂ → ∀ P, eraseSt (afterC s₁ P) = eraseSt (afterC s₂ P)
  st_eq : ∀ {St : Type} (s : GS(St)) (P : Party), (afterC s P).st = s.st
  epoch_eq : ∀ {St : Type} (s : GS(St)) (P : Party), (afterC s P).epoch = s.epoch
  trans_eq : ∀ {St : Type} (s : GS(St)) (P : Party), (afterC s P).trans = s.trans
  win_eq : ∀ {St : Type} (s : GS(St)) (P : Party), (afterC s P).win = s.win
  comp_inv : ∀ {St : Type} (s : GS(St)) (P : Party),
    (∀ r ∈ s.trans, r.pos.epoch ≤ s.epoch r.pos.sender) →
    (∀ pos ∈ s.comp, healedBy s.tL (2 + Δcka) pos.epoch = false) →
    ∀ pos ∈ (afterC s P).comp, healedBy (afterC s P).tL (2 + Δcka) pos.epoch = false

/-- `SyncLFS`-preservation facts for a custom `corr` oracle `(corrAllow, afterC)`. -/
structure CorrGLFSFacts (fs : FSS) (Δcka qep : ℕ)
    (corrAllow : ∀ {St : Type}, GS(St) → Party → Bool)
    (afterC : ∀ {St : Type}, GS(St) → Party → GS(St)) : Prop where
  allow_eq : ∀ (mo : Mode) (j : ℕ) (k_fs : K) (P : Party) {esL : EstL} {esF : EstF} {st : FSSt},
    SyncLFS fs Δcka qep mo j k_fs esL esF st → corrAllow esF.g P = corrAllow esL.g P
  doom_eq : ∀ (mo : Mode) (j : ℕ) (k_fs : K) (P : Party) {esL : EstL} {esF : EstF} {st : FSSt},
    SyncLFS fs Δcka qep mo j k_fs esL esF st →
    (mo.policy.leakDoom esF.g (afterC esF.g P) || mo.policy.corrDoom esF.g P) =
      (mo.policy.leakDoom esL.g (afterC esL.g P) || mo.policy.corrDoom esL.g P)
  sync_loc : ∀ (mo : Mode) (j : ℕ) (k_fs : K) (P : Party) {esL : EstL} {esF : EstF} {st : FSSt},
    SyncLFS fs Δcka qep mo j k_fs esL esF st →
    SyncLFS fs Δcka qep mo j k_fs { esL with g := afterC esL.g P } { esF with g := afterC esF.g P } st
  corr_heal : ∀ (mo : Mode) (P : Party) (s : GS_L),
    mo.tStar ≤ s.epoch P → healedBy (afterC s P).tL (2 + Δcka) mo.tStar = false
  trans_eq : ∀ (P : Party) (s : GS_L), (afterC s P).trans = s.trans

section RunInductions

variable {cka : CKAScheme KC Γ CCoins T I} {prng : PRFPRNG KR Sig I K}
  {fs : FSAEADScheme K SS RS (Header T) M E} {lam : I} {Δcka qep : ℕ} {mo : Mode}

local notation "moT" => Mode.mk true (Mode.tL mo) (Mode.tStar mo)

private theorem runPDFG_abort {implP : ImplP} {π : Policy}
    (hstep : ∀ q (esP : EstP) sp, esP.abort = true →
      ∀ r ∈ support (runP(prng, implP q, esP, sp)), r.1.2.abort = true)
    (oa : CompDF Bool) {esP : EstP} {sp : SPSt} (hab : esP.abort = true) :
    𝒟[simP(prng, implP, oa, esP, sp) >>= fun r => pure (authOut (2 + Δcka) π r.1.2)] {true} = 0 := by
  induction oa using OracleComp.inductionOn generalizing esP sp with
  | pure b' => simp [authOut, hab, map_eq_bind_pure_comp]
  | query_bind q k ih =>
    st_qbind; exact evalDist_bind_eq_zero _ _ fun r hr => ih r.1.1 (hstep q esP sp hab r hr)

private theorem runPDFG_le_runLocDFG {implP : ImplP} {implL : ImplL} {π : Policy}
    (hstep_ab : ∀ q (esP : EstP) sp, esP.abort = true →
      ∀ r ∈ support (runP(prng, implP q, esP, sp)), r.1.2.abort = true)
    (hstep_le : ∀ q esP sp esL, SyncPL Δcka mo esP sp esL →
      LeComp (StepRel Δcka mo) (runP(prng, implP q, esP, sp)) (runL(implL q, esL)))
    (oa : CompDF Bool) {esP : EstP} {sp : SPSt} {esL : EstL} (hsync : SyncPL Δcka mo esP sp esL) :
    𝒟[simP(prng, implP, oa, esP, sp) >>= fun r => pure (authOut (2 + Δcka) π r.1.2)] {true} ≤
      𝒟[simL(implL, oa, esL) >>= fun r => pure (authOut (2 + Δcka) π r.2)] {true} := by
  induction oa using OracleComp.inductionOn generalizing esP sp esL with
  | pure b' =>
    simp only [simulateQ_pure, StateT.run_pure, pure_bind]
    have hout : authOut (2 + Δcka) π esP = authOut (2 + Δcka) π esL := by
      unfold authOut
      rw [hsync.abort_eq, eraseSt_win hsync.g_eq, eraseSt_authOK hsync.g_eq (2 + Δcka) π.tL π.tStar]
    rw [hout]
  | query_bind q k ih =>
    st_qbind; refine hstep_le q esP sp esL hsync _ _ ?_
    rintro ⟨⟨uP, esP'⟩, sp'⟩ ⟨uL, esL'⟩ (hab | ⟨rfl, hsync'⟩)
    · rw [runPDFG_abort hstep_ab (k uP) hab]; exact zero_le
    · exact ih uP hsync'

private theorem runLocDFG_le_sum_runLocAtDFG {implL : ImplL} {π : Policy} {q rem : ℕ}
    (hstep : ∀ {rem'} (q_sm : DFDom) (esL : EstL), SessInv mo q rem' esL →
      (∀ t, q_sm = .inl t → ∀ r ∈ support (runL(implL (.inl t), esL)), SessInv mo q rem' r.2) ∧
      (∀ q_inr, q_sm = .inr q_inr → 0 < rem' →
        ∀ r ∈ support (runL(implL (.inr q_inr), esL)), SessInv mo q (rem' - 1) r.2))
    {p : DFDom → Prop} [DecidablePred p] (hp_inl : ∀ t, ¬ p (.inl t)) (hp_inr : ∀ t, p (.inr t))
    (oa : CompDF Bool) (hq : oa.IsQueryBoundP p rem) (esL : EstL) (hS : SessInv mo q rem esL) :
    𝒟[simL(implL, oa, esL) >>= fun r => pure (authOut (2 + Δcka) π r.2)] {true} ≤
      ∑ j ∈ Finset.range q, 𝒟[simL(implL, oa, esL) >>=
        fun r => pure (authOut (2 + Δcka) π r.2 && (r.2.h.lastIdx == some j))] {true} := by
  induction oa using OracleComp.inductionOn generalizing rem esL with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, pure_bind, evalDist_pure]
    by_cases hwin : authOut (2 + Δcka) π esL = true
    · rw [hwin]; simp only [Bool.true_and]
      have hwin_g : esL.g.win = true := by unfold authOut at hwin; cond_solve
      rcases hS.bound with ⟨_, j, hj, hlast⟩ | ⟨hnw, _⟩
      · refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_range.mpr hj))
        simp [hlast]
      · rw [hwin_g] at hnw; cases hnw
    · simp [Bool.eq_false_iff.mpr hwin]
  | query_bind t r ih =>
    rw [isQueryBoundP_query_bind_iff] at hq; st_qbind
    refine evalDist_bind_le_sum _ _ _ _ fun x hx => ?_
    have hs := hstep t esL hS
    cases t with
    | inl c => exact ih x.1 (by simpa [hp_inl c] using hq.2 x.1) x.2 (hs.1 c rfl x hx)
    | inr q_sm =>
      have hpos : 0 < rem := hq.1.resolve_left (not_not.mpr (hp_inr q_sm))
      exact ih x.1 (by simpa [hp_inr q_sm] using hq.2 x.1) x.2 (hs.2 q_sm rfl hpos x hx)

private theorem initLocal_sessInv {q : ℕ} {vA vB : PS_L} {h : LS}
    (hx : (some (vA, vB), h) ∈ support (runL(initLocal cka prng fs lam mo, {}))) :
    SessInv mo q q ({ g := { st := fun P => match P with | .A => vA | .B => vB, b := false }, h } : EstL) := by
  simp only [initLocal, StateT.run_bind, simulateQ_bind, simulateQ_lImpl_run_lift_sampleT,
    MonadAttach.mem_support_bind] at hx
  rcases hx with ⟨⟨kr, s1⟩, ⟨_, _, hs1⟩, ⟨kc, s2⟩, ⟨_, _, hs2⟩,
    ⟨⟨σ, k, sid⟩, s3⟩, hroot, ⟨idx?, s4⟩, hreg, hpure⟩
  injection hs1 with _ hs1; subst hs1; injection hs2 with _ hs2; subst hs2
  supp_norm
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj ‹(vA, vB) = _›
  obtain ⟨hl_r, hc_r, _, hsid_r1, hsid_r2⟩ := mem_support_rootL prng mo hroot
  obtain ⟨hnone_reg, hsome_reg⟩ := mem_support_regSessOf hreg
  refine ⟨?_, ?_, Or.inr ⟨rfl, ?_⟩⟩
  · intro P rsv hrsv; cases P <;> dsimp only [mkParties] at hrsv
    · split at hrsv
      · rename_i ht0; injection hrsv with hrsv; subst hrsv
        obtain ⟨I', hsid_some⟩ := hsid_r1 ht0.symm
        obtain ⟨⟨idx, hlt, heq⟩, _⟩ := hsome_reg I' hsid_some; exact ⟨idx, hlt, heq⟩
      · cases hrsv
    · cases hrsv
  · intro Tc σ' k' idx' hc; rcases sid with _ | Ik
    · obtain ⟨_, hs4⟩ := hnone_reg rfl; rw [hs4, hc_r] at hc; cases hc
    · obtain ⟨_, _, _, hc_reg, _⟩ := hsome_reg Ik rfl; rw [hc_reg, hc_r] at hc; cases hc
  · by_cases ht0 : mo.tStar = 0
    · refine Or.inl ⟨ht0, ?_, le_rfl⟩
      obtain ⟨I', hsid_some⟩ := hsid_r1 ht0.symm
      obtain ⟨_, _, hl2, _, _⟩ := hsome_reg I' hsid_some
      dsimp only; rw [hl_r] at hl2; exact hl2
    · obtain ⟨_, hs4⟩ := hnone_reg (hsid_r2 (Ne.symm ht0))
      have hlen0 : h.sessions.length = 0 := by rw [hs4, hl_r]; rfl
      exact Or.inr ⟨Nat.pos_of_ne_zero ht0, by rw [hlen0, Nat.zero_add]⟩

private theorem evalDist_runLocAtDFG_eq_fixed_of_lt {implL : ImplL} {implLF : K → ImplL}
    {π : Policy} {j : ℕ} (k_fs : K)
    (heq_lt : ∀ q esL, j < esL.h.sessions.length → runL(implLF k_fs q, esL) = runL(implL q, esL))
    (hsess : ∀ q esL r, r ∈ support (runL(implL q, esL)) → esL.h.sessions.length ≤ r.2.h.sessions.length)
    (oa : CompDF Bool) {esL : EstL} (hlt : j < esL.h.sessions.length) :
    𝒟[simL(implL, oa, esL) >>= fun r => pure (authOut (2 + Δcka) π r.2 && (r.2.h.lastIdx == some j))] {true} =
      𝒟[simL(implLF k_fs, oa, esL) >>=
        fun r => pure (authOut (2 + Δcka) π r.2 && (r.2.h.lastIdx == some j))] {true} := by
  induction oa using OracleComp.inductionOn generalizing esL with
  | pure b' => simp [map_eq_bind_pure_comp]
  | query_bind q k ih =>
    st_qbind; rw [heq_lt q esL hlt]
    exact evalDist_bind_congr_true _ _ _ fun r hr => ih r.1 (lt_of_lt_of_le hlt (hsess q esL r hr))

private theorem evalDist_runLocAtDFG_le_fixed {implL : ImplL} {implLF : K → ImplL} {π : Policy} {j : ℕ}
    (heq_lt : ∀ k_fs q esL, j < esL.h.sessions.length → runL(implLF k_fs q, esL) = runL(implL q, esL))
    (hsess : ∀ q esL r, r ∈ support (runL(implL q, esL)) → esL.h.sessions.length ≤ r.2.h.sessions.length)
    (hshift : ∀ q esL, esL.h.sessions.length ≤ j → TabSessInv mo esL.h →
      ShiftLe mo j (fun r => r.2.h) (runL(implL q, esL)) (fun k_fs => runL(implLF k_fs q, esL)))
    (oa : CompDF Bool) {esL : EstL} (hle : esL.h.sessions.length ≤ j) (hinv : TabSessInv mo esL.h) :
    𝒟[simL(implL, oa, esL) >>= fun r => pure (authOut (2 + Δcka) π r.2 && (r.2.h.lastIdx == some j))] {true} ≤
      𝒟[($ᵗ K : ProbComp K) >>= fun k_fs => simL(implLF k_fs, oa, esL) >>=
        fun r => pure (authOut (2 + Δcka) π r.2 && (r.2.h.lastIdx == some j))] {true} := by
  induction oa using OracleComp.inductionOn generalizing esL with
  | pure b' =>
    simp only [simulateQ_pure, StateT.run_pure, pure_bind, OracleComp.evalDist_bind_const, le_rfl]
  | query_bind q k ih =>
    st_qbind
    exact hshift q esL hle hinv _ _
      (fun r hlt k_fs => (evalDist_runLocAtDFG_eq_fixed_of_lt k_fs (heq_lt k_fs) hsess (k r.1) hlt).le)
      (fun r hle' hinv' => ih r.1 hle' hinv')

private theorem evalDist_runLocAtFixedDFG_eq_zero_of_dead {implLF : ImplL} {j : ℕ}
    (hstep : ∀ q esL, LHSDead Δcka mo j esL → ∀ r ∈ support (runL(implLF q, esL)), LHSDead Δcka mo j r.2)
    (oa : CompDF Bool) (esL : EstL) (hdead : LHSDead Δcka mo j esL) :
    𝒟[simL(implLF, oa, esL) >>=
        fun r => pure (authOut (2 + Δcka) mo.policy r.2 && (r.2.h.lastIdx == some j))] {true} = 0 := by
  induction oa using OracleComp.inductionOn generalizing esL with
  | pure b' =>
    simp only [simulateQ_pure, StateT.run_pure, pure_bind]
    rcases hdead with ⟨_, hout⟩ | ⟨_, hwin, _, _⟩
    · simp [hout]
    · simp [authOut, hwin]
  | query_bind q k ih =>
    st_qbind; exact evalDist_bind_eq_zero _ _ fun r hr => ih r.1 r.2 (hstep q esL hdead r hr)

private theorem runLocAtFixedDFG_le_runFDFG {implLF : ImplL} {implF : ImplF} {j : ℕ} {k_fs : K}
    (hdead_step : ∀ q esL, LHSDead Δcka mo j esL →
      ∀ r ∈ support (runL(implLF q, esL)), LHSDead Δcka mo j r.2)
    (hstep : ∀ q esL esF st, SyncLFS fs Δcka qep mo j k_fs esL esF st →
      LeComp (StepRelFS fs Δcka qep mo j k_fs) (runL(implLF q, esL)) (runF(fs, implF q, esF, st)))
    (oa : CompDF Bool) {esL : EstL} {esF : EstF} {st : FSSt}
    (hs : SyncLFS fs Δcka qep mo j k_fs esL esF st) :
    𝒟[simL(implLF, oa, esL) >>=
        fun r => pure (authOut (2 + Δcka) mo.policy r.2 && (r.2.h.lastIdx == some j))] {true} ≤
      𝒟[simF(fs, implF, oa, esF, st) >>= fun r => pure r.2.win] {true} := by
  induction oa using OracleComp.inductionOn generalizing esL esF st with
  | pure b' =>
    have hout : (authOut (2 + Δcka) mo.policy esL && (esL.h.lastIdx == some j)) = false := by
      simp [authOut, hs.hwinL]
    simp [hout]
  | query_bind q k ih =>
    st_qbind; refine hstep q esL esF st hs _ _ ?_
    rintro rL rF (hdead | hwin | ⟨heq_ans, hs'⟩)
    · rw [evalDist_runLocAtFixedDFG_eq_zero_of_dead hdead_step (k rL.1) rL.2 hdead]; exact zero_le
    · have hone : 𝒟[simF(fs, implF, k rF.1.1, rF.1.2, rF.2) >>= fun r => pure r.2.win] {true} = 1 :=
        evalDist_bind_eq_one _ _ fun r hr => by
          rw [simulateQ_implFS_preserves_win fs _ rF.2 hwin r hr]; simp
      rw [hone]; exact prob_le_one
    · rw [heq_ans]; exact ih rF.1.1 hs'

private theorem localAuthAtFixedDFG_le_runFSDFG {moInit : Mode} {j : ℕ} {k_fs : K} {b_fs : Bool}
    {implLF : ImplL} {implF : ImplF} (htL_eq : moInit.tL = mo.tL) (htS_eq : moInit.tStar = mo.tStar)
    (hdead_step : ∀ q esL, LHSDead Δcka mo j esL →
      ∀ r ∈ support (runL(implLF q, esL)), LHSDead Δcka mo j r.2)
    (hstep : lastLeakGuessAdmissible (2 + Δcka) mo.tL mo.tStar = true →
      ∀ q esL esF st, SyncLFS fs Δcka qep mo j k_fs esL esF st →
        LeComp (StepRelFS fs Δcka qep mo j k_fs) (runL(implLF q, esL)) (runF(fs, implF q, esF, st)))
    (A : AdvDF) :
    𝒟[locAuthAtFixedG cka prng fs lam Δcka moInit implLF mo.policy j k_fs A] {true} ≤
      𝒟[(simulateQ (implFS fs) (runFSG cka prng fs lam moInit implF j A)).run
          (FSAEAD.initState fs k_fs b_fs) >>= fun (_, st) => pure st.win] {true} := by
  by_cases hvg : lastLeakGuessAdmissible (2 + Δcka) mo.tL mo.tStar = true
  · simp only [simulateQ_bind, StateT.run_bind, bind_assoc]
    refine leComp_init cka prng fs lam Δcka qep moInit j k_fs b_fs _ _ ?_
    rintro ⟨vsL, hL⟩ ⟨⟨vsF, hF⟩, stF⟩ ⟨vAL, vBL, vAF, vBF, rfl, rfl, hdead | hs⟩
    · let esL₀ : EstL := { g := { st := fun P => match P with | .A => vAL | .B => vBL, b := false }, h := hL }
      have hdead' : LHSDead Δcka mo j esL₀ := by
        rcases hdead with ⟨habw, _⟩ | ⟨hab, hwin, hid, hR⟩
        · cases habw
        · refine Or.inr ⟨hab, hwin, hid, ?_⟩; unfold RWrongSession at hR ⊢; rwa [← htS_eq]
      exact le_of_eq_of_le (evalDist_runLocAtFixedDFG_eq_zero_of_dead hdead_step A esL₀ hdead') zero_le
    · have hs' : SyncLFS fs Δcka qep mo j k_fs
          { g := { st := fun P => match P with | .A => vAL | .B => vBL, b := false }, h := hL }
          { g := { st := fun P => match P with | .A => vAF | .B => vBF, b := false }, h := hF } stF := by
        rcases moInit with ⟨_, _, _⟩; rcases mo with ⟨_, _, _⟩
        dsimp only at htL_eq htS_eq; subst htL_eq htS_eq; exact { hs with }
      refine le_trans (runLocAtFixedDFG_le_runFDFG hdead_step (hstep hvg) A hs')
        (le_of_eq (congrArg (fun p => 𝒟[p] {true}) ?_))
      simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind]
  · have hvg_f : lastLeakGuessAdmissible (2 + Δcka) mo.tL mo.tStar = false := by cond_solve
    have hzero : 𝒟[locAuthAtFixedG cka prng fs lam Δcka moInit implLF mo.policy j k_fs A] {true} = 0 := by
      refine evalDist_bind_eq_zero _ _ fun r _ => ?_
      rcases r with ⟨_ | ⟨vA, vB⟩, h⟩
      · simp
      · exact evalDist_bind_eq_zero _ _ fun r _ => by
          have h : authOut (2 + Δcka) mo.policy r.2 = false := by
            simp [authOut, authLosingConditionsAvoided, Mode.policy, hvg_f]
          simp [h]
    rw [hzero]; exact zero_le

private theorem syncLFS_corrDoom_true_of_vR_eq_some_none {j : ℕ} {k_fs : K}
    (hvg : lastLeakGuessAdmissible (2 + Δcka) mo.tL mo.tStar = true) (P : Party)
    {esL : EstL} {esF : EstF} {st : FSSt}
    (hs : SyncLFS fs Δcka qep moT j k_fs esL esF st) (hvR : (esF.g.st P).vR mo.tStar = some none) :
    P = Party.receiverOf mo.tStar ∧ mo.tStar ≤ esF.g.epoch P ∧ (moT).policy.corrDoom esF.g P = true := by
  have hP : P = Party.receiverOf mo.tStar := by
    by_contra hP
    have hne : (P, mo.tStar) ≠ (Party.receiverOf mo.tStar, mo.tStar) := fun h => hP (Prod.ext_iff.mp h).1
    rcases hs.hvR_other P mo.tStar hne with ⟨_, hF⟩ | ⟨_, _, _, hF, _⟩ <;> (rw [hF] at hvR; cases hvR)
  subst hP
  have hge : mo.tStar ≤ esF.g.epoch (Party.receiverOf mo.tStar) := by
    rw [← hs.hepoch, ← hs.htcur_epoch]
    by_contra hlt; rw [(hs.hvR_target_lt (Nat.lt_of_not_le hlt)).2.1] at hvR; cases hvR
  exact ⟨rfl, hge, corrDoom_true_of_ge Δcka moT rfl hvg esF.g hge⟩

private theorem localAuthAtDFG_le_fsWinDFG {α : Type} (locAt : ProbComp Bool)
    (locFixed : K → ProbComp Bool) (runFS : FSComp α)
    (h1 : 𝒟[locAt] {true} ≤ 𝒟[($ᵗ K : ProbComp K) >>= fun k_fs => locFixed k_fs] {true})
    (h2 : ∀ k_fs b_fs, 𝒟[locFixed k_fs] {true} ≤
      𝒟[(simulateQ (implFS fs) runFS).run (FSAEAD.initState fs k_fs b_fs) >>= fun (_, st) => pure st.win] {true}) :
    𝒟[locAt] {true} ≤ FSAEAD.advantage fs (show FSComp Bool from runFS >>= fun _ => sampleT Bool) := by
  rw [advantage_bind_sampleT_bool]
  refine le_trans h1 ?_
  unfold fsWin
  rw [← OracleComp.evalDist_bind_const ($ᵗ Bool) (($ᵗ K : ProbComp K) >>= fun k_fs => locFixed k_fs)]
  exact evalDist_bind_mono ($ᵗ Bool) _ _ fun b_fs _ => evalDist_bind_mono ($ᵗ K) _ _ fun k_fs _ => h2 k_fs b_fs

end RunInductions

/-! ## Unified `implDFGen` step lemmas & full Lemma 11 assembly -/

section ImplDFGenSteps

variable {cka : CKAScheme KC Γ CCoins T I} {prng : PRFPRNG KR Sig I K}
  {fs : FSAEADScheme K SS RS (Header T) M E} {lam : I} {Δcka qep : ℕ} {mo : Mode}
  {corrAllow : ∀ {St : Type}, GameState St M (Header T × E) → Party → Bool}
  {afterC : ∀ {St : Type}, GameState St M (Header T × E) → Party → GameState St M (Header T × E)}

local notation "hkP" => hooksPRNG cka prng fs mo
local notation "hkL" => hooksLocal cka prng fs mo
local notation "hkLF" => hooksLocalFixed cka prng fs mo
local notation "hkF" => hooksFS cka prng fs Δcka mo
local notation "moT" => Mode.mk true (Mode.tL mo) (Mode.tStar mo)
local notation "CGF" => CorrGFacts (M := M) (T := T) (E := E) Δcka corrAllow afterC
local notation "CGLFS" => CorrGLFSFacts (Γ := Γ) (Sig := Sig) (I := I) fs Δcka qep corrAllow afterC
local notation "implGen(" isTriv ", " hk ", " injΔ ")" =>
  (implDFGen corrAllow afterC isTriv hk (2 + Δcka) injΔ qep (FSAEADScheme.maxSkip fs)
    (Mode.cfg (Mode.mk true (Mode.tL mo) (Mode.tStar mo)))
    (Mode.policy (Mode.mk true (Mode.tL mo) (Mode.tStar mo))))

private theorem syncPL_moT {esP : EstP} {sp : SPSt} {esL : EstL} :
    SyncPL Δcka moT esP sp esL ↔ SyncPL Δcka mo esP sp esL :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10, h.11, h.12, h.13, h.14⟩,
   fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10, h.11, h.12, h.13, h.14⟩⟩

private theorem stepRel_moT {α : Type} :
    StepRel (Γ := Γ) (T := T) (Sig := Sig) (SS := SS) (RS := RS) (M := M) (E := E) (K := K) (I := I)
      (α := α) Δcka moT = StepRel Δcka mo := by
  funext rP rL; exact propext (or_congr_right (and_congr_right fun _ => syncPL_moT))

private theorem sessInv_moT {q rem : ℕ} {esL : EstL} :
    SessInv moT q rem esL ↔ SessInv mo q rem esL :=
  ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩⟩

private theorem mem_support_corrEG {hk : HkL} (hrev : ∀ g P vp, ∃ st, hk.reveal g P vp = pure (some st))
    {P : Party} {esL : EstL} {r : Option (PartyState Γ T Sig SS RS) × EstL}
    (hr : r ∈ support (runL(corrEG corrAllow afterC hk (moT).policy P, esL))) :
    r.2 = esL ∨
    (esL.abort = false ∧ esL.g.win = false ∧ r.2 = { esL with abort := true }) ∨
    (esL.abort = false ∧ esL.g.win = false ∧ r.2 = { esL with g := afterC esL.g P }) := by
  obtain ⟨st, hst⟩ := hrev esL.g P (esL.g.st P)
  supp_norm [corrEG]
  split at hr
  · supp_solve
  · rename_i hnot
    have habw : esL.abort = false ∧ esL.g.win = false := by
      cases h1 : esL.abort <;> cases h2 : esL.g.win <;> simp_all
    split at hr
    · supp_norm [habw.1, habw.2]; exact Or.inr (Or.inl trivial)
    · supp_norm [hst, habw.1, habw.2]; exact Or.inr (Or.inr trivial)

include fs Δcka qep mo corrAllow afterC in
private theorem implDFGen_q12_eq {tspec : OracleSpec.{0, 0} ι} {HS Γv Sv SSv RSv : Type}
    {isTriv : GS(VP Γv T Sv SSv RSv) → Pos → Bool} (hk₁ hk₂ : Hk(tspec, HS, Γv, Sv, SSv, RSv))
    (h1 : hk₁.startSend = hk₂.startSend) (h2 : hk₁.fsSend = hk₂.fsSend) {injΔ : ℕ}
    (q12 : (Party × M × Option CCoins) ⊕ (Party × M × M × Option CCoins)) :
    implGen(isTriv, hk₁, injΔ) (.inr (.inl (.inl (.inl (.inl q12))))) =
      implE hk₂ (2 + Δcka) qep fs.maxSkip (moT).cfg (moT).policy (.inr (.inl (.inl (.inl q12)))) := by
  cases q12
  · unfold implDFGen implE; simp only [QueryImpl.add_apply]; unfold transmitE vSend; rw [h1, h2]
  · unfold implDFGen implE; simp only [QueryImpl.add_apply]; unfold challE vSend; rw [h1, h2]

include cka prng fs Δcka mo corrAllow afterC

private theorem leComp_corrEG_PRNG_local (P : Party) {esP : EstP} {sp : SPSt} {esL : EstL}
    (hsync : SyncPL Δcka mo esP sp esL)
    (hallow : corrAllow esP.g P = corrAllow esL.g P)
    (hac_er : eraseSt (afterC esP.g P) = eraseSt (afterC esL.g P))
    (hstP : (afterC esP.g P).st = esP.g.st) (hstL : (afterC esL.g P).st = esL.g.st)
    (hepL : (afterC esL.g P).epoch = esL.g.epoch) (htrL : (afterC esL.g P).trans = esL.g.trans)
    (hcomp : ∀ pos ∈ (afterC esL.g P).comp, healedBy (afterC esL.g P).tL (2 + Δcka) pos.epoch = false) :
    LeComp (StepRel Δcka mo)
      (runP(prng, corrEG corrAllow afterC hkP (moT).policy P, esP, sp))
      (runL(corrEG corrAllow afterC hkL (moT).policy P, esL)) := by
  unfold corrEG; st_get; rw [hsync.abort_eq, eraseSt_win hsync.g_eq, hallow]
  by_cases hguard : (esL.abort || esL.g.win || !(corrAllow esL.g P)) = true
  · st_pure [hguard]; exact LeComp.pure (Or.inr ⟨rfl, hsync⟩)
  · simp only [hguard, Bool.false_eq_true, ↓reduceIte]
    rw [eraseSt_leakDoom hsync.g_eq hac_er (moT).policy, eraseSt_corrDoom hsync.g_eq (moT).policy P]
    by_cases hdoom : ((moT).policy.leakDoom esL.g (afterC esL.g P) || (moT).policy.corrDoom esL.g P) = true
    · st_pure [hdoom, abortE]; exact LeComp.pure (Or.inl rfl)
    · simp only [hdoom, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, run_liftH, hooksPRNG, hooksLocal]
      have hvp := hsync.vp_rel P
      rcases hrootP : (esP.g.st P).root with _ | σ
      · st_pure [abortE]; exact LeComp.pure (Or.inl rfl)
      · have hσ_eq : σ = (esL.g.st P).root := hvp.root_eq σ hrootP
        subst hσ_eq; simp only [StateT.run_pure, pure_bind]
        refine LeComp.pure (Or.inr ⟨?_, ⟨hsync.abort_eq, hac_er,
          fun Q => by rw [hstP, hstL, hepL]; exact hsync.vp_rel Q, hsync.cache_rel, hsync.sp_b,
          hsync.table_eq, hsync.corr_tH, hcomp,
          fun r hr => by rw [htrL] at hr; rw [hepL]; exact hsync.trans_epoch r hr,
          fun Q => by rw [hepL]; exact hsync.epoch_le Q,
          fun Q hlt => by rw [hepL] at hlt ⊢; exact hsync.epoch_sends Q hlt,
          fun Q h1 h2 => by rw [hepL] at h1 h2; rw [hstL]; exact hsync.root_max Q h1 h2,
          fun hpos Q h1 h2 => by rw [hepL] at h1; rw [hstL]; exact hsync.root_pred hpos Q h1 h2,
          fun Tc σc k idx? h1 h2 => by rw [hepL] at h1 h2; exact hsync.cache_max Tc σc k idx? h1 h2⟩⟩)
        dsimp only [realParty]
        rw [hvp.id_P, hvp.id_L, hvp.γ_eq, hvp.Tcur_eq, hvp.tcur_P, hvp.tcur_L, hvp.vS_eq]
        congr 3; funext t'; exact hvp.vR_eq t'

include qep

private theorem leComp_corrEG_LFS {j : ℕ} {k_fs : K}
    (hvg : lastLeakGuessAdmissible (2 + Δcka) mo.tL mo.tStar = true) (P : Party)
    {esL : EstL} {esF : EstF} {st : FSSt} (hs : SyncLFS fs Δcka qep moT j k_fs esL esF st)
    (hallow : corrAllow esF.g P = corrAllow esL.g P)
    (hdoom_eq : ((moT).policy.leakDoom esF.g (afterC esF.g P) || (moT).policy.corrDoom esF.g P) =
      ((moT).policy.leakDoom esL.g (afterC esL.g P) || (moT).policy.corrDoom esL.g P))
    (hsync_loc : SyncLFS fs Δcka qep moT j k_fs { esL with g := afterC esL.g P } { esF with g := afterC esF.g P } st)
    (hcorr_heal : mo.tStar ≤ esL.g.epoch P → healedBy (afterC esL.g P).tL (2 + Δcka) mo.tStar = false)
    (hcorr_trans : (afterC esL.g P).trans = esL.g.trans) :
    LeComp (StepRelFS fs Δcka qep moT j k_fs)
      (runL(corrEG corrAllow afterC (hkLF j k_fs) (moT).policy P, esL))
      (runF(fs, corrEG corrAllow afterC (hkF j) (moT).policy P, esF, st)) := by
  unfold corrEG; st_get [hs.habortL, hs.habortF, hs.hwinL, hs.hwinF, Bool.false_or, hallow]
  by_cases hallowT : corrAllow esL.g P = true
  · simp only [hallowT, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hdoom_eq]
    by_cases hdoom : ((moT).policy.leakDoom esL.g (afterC esL.g P) || (moT).policy.corrDoom esL.g P) = true
    · simp only [hdoom, ↓reduceIte, abortE]
      exact LeComp.pure (Or.inl (lhsDead_of_abort Δcka moT j esL))
    · simp only [hdoom, Bool.false_eq_true, ↓reduceIte]
      have hnot_cdoom : (moT).policy.corrDoom esL.g P = false := by
        cases h : (moT).policy.corrDoom esL.g P <;> simp_all
      have hvR_tStar : (esF.g.st P).vR mo.tStar ≠ some none := fun hvR => by
        have hc := (syncLFS_corrDoom_true_of_vR_eq_some_none hvg P hs hvR).2.2
        have hce : (moT).policy.corrDoom esL.g P = true := by
          simpa [Policy.corrDoom, Mode.policy, ← hs.hepoch, ← hs.htL] using hc
        rw [hce] at hnot_cdoom; cases hnot_cdoom
      have hrevF : (hkF j).reveal esF.g P (esF.g.st P) =
          (hooksFS cka prng fs Δcka moT j).reveal esF.g P (esF.g.st P) := by
        unfold hooksFS; dsimp only
        cases h : (esF.g.st P).vR mo.tStar with
        | none => rfl
        | some val => cases val with | none => exact absurd h hvR_tStar | some _ => rfl
      rw [hrevF]
      have hvR_eq : ∀ t,
          (match (esF.g.st P).vR t with | some (some rs) => some rs | some none => none | none => none) =
          ((esL.g.st P).vR t).map Prod.fst := fun t => by
        by_cases hPt : (P, t) = (Party.receiverOf mo.tStar, mo.tStar)
        · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hPt
          have hlt : (esL.g.st (Party.receiverOf mo.tStar)).tcur < mo.tStar := by
            rw [hs.htcur_epoch]; by_contra hge
            have := corrDoom_true_of_ge Δcka moT rfl hvg esL.g (Nat.le_of_not_lt hge)
            rw [this] at hnot_cdoom; cases hnot_cdoom
          obtain ⟨hL, hF, _⟩ := hs.hvR_target_lt hlt; rw [hL, hF]; rfl
        · rcases hs.hvR_other P t hPt with ⟨hL, hF⟩ | ⟨_, _, hL, hF, _⟩ <;> (rw [hL, hF]; rfl)
      have hreal : ∀ (vS : Option SS),
          some (realParty (esL.g.st P) (esL.g.st P).γ (esL.g.st P).root vS
            (fun t => ((esL.g.st P).vR t).map Prod.fst)) =
          some (realParty (esF.g.st P) (esF.g.st P).γ (esF.g.st P).root vS
            (fun t => match (esF.g.st P).vR t with
              | some (some rs) => some rs | some none => none | none => none)) := fun vS => by
        dsimp only [realParty]
        congr 2 <;>
          first
          | exact (hs.hidL P).trans (hs.hidF P).symm | exact hs.hroot P | exact hs.hγ P
          | exact hs.hTcur P | exact hs.htcur P | (funext t; exact (hvR_eq t).symm)
      rcases hs.hvS P with ⟨hvSL, hvSF⟩ | ⟨ss, idx?, hvSL, hvSF, _, _⟩ |
          ⟨hP_s, hle_tcur, hqep_s, hsend_s, hsJ, hvSL, hvSF⟩
      · st_pure [run_liftH, hooksLocalFixed, hooksFS, hvSL, hvSF, Option.map_none]
        exact LeComp.pure (Or.inr (Or.inr ⟨hreal none, hsync_loc⟩))
      · st_pure [run_liftH, hooksLocalFixed, hooksFS, hvSL, hvSF, Option.map_some]
        exact LeComp.pure (Or.inr (Or.inr ⟨hreal (some ss), hsync_loc⟩))
      · st_simp [hooksLocalFixed, hooksFS, hvSL, hvSF, Option.map_some, hs.hextF,
          simulateQ_implFS_corruptSenderQuery, FSAEAD.corruptSender, hs.hendedFS]
        refine LeComp.pure (Or.inr (Or.inr ⟨hreal (some _), { hsync_loc with
          hendedFS := rfl, hextF := rfl, hfsSCorr := rfl,
          hnot_senderJ := fun hnot => False.elim (hnot hsJ), hcorr_sync := ?_ }⟩))
        intro corrAt hcorr; dsimp only at hcorr; injection hcorr with hcorr_eq; subst hcorr_eq
        have hep : mo.tStar ≤ esL.g.epoch P := by rwa [← hs.htcur_epoch P]
        refine ⟨hsJ, hqep_s, hcorr_heal hep, fun r hr hepoch_r hlt_r => ?_⟩
        cases hsc : st.senderCorruptedAt with
        | none =>
          rw [hsc, Option.getD_none] at hlt_r
          have hle_idx := (hs.htrans_wf r (hcorr_trans ▸ hr)).2.2.2.2 hepoch_r hsJ; bound_solve
        | some c₀ =>
          rw [hsc, Option.getD_some] at hlt_r
          exact (hsync_loc.hcorr_sync c₀ hsc).2.2.2 r hr hepoch_r hlt_r
  · st_simp [Bool.eq_false_iff.mpr hallowT, Bool.not_false]
    exact LeComp.pure (Or.inr (Or.inr ⟨rfl, hs⟩))

private theorem stepPDFGen_abort {isTrivP : GS_P → Pos → Bool} {injΔ : ℕ} (q : DFDom)
    (esP : EstP) (sp : SPSt) (hab : esP.abort = true) :
    ∀ r ∈ support (runP(prng, implGen(isTrivP, hkP, injΔ) q, esP, sp)), r.1.2.abort = true := by
  intro r hr
  rcases q with n | ((((q12 | q3) | q4) | P) | df)
  · exact stepP_abort cka prng fs Δcka qep moT (.inl n) esP sp hab r hr
  · rw [implDFGen_q12_eq hkP (hooksPRNG cka prng fs moT) rfl rfl] at hr
    exact stepP_abort cka prng fs Δcka qep moT (.inr (.inl (.inl (.inl q12)))) esP sp hab r hr
  all_goals
    simp only [implDFGen, QueryImpl.add_apply, deliverE, injectGen, corrEG, deliverForgeGen,
      StateT.run_bind, StateT.run_get, pure_bind, hab, Bool.true_or, ↓reduceIte] at hr
    supp_solve

private theorem leComp_stepPDFGen_stepLDFGen (hf : CGF)
    {isTrivP : GS_P → Pos → Bool} {isTrivL : GS_L → Pos → Bool} {injΔ : ℕ}
    (hisTriv : ∀ (esP : EstP) (esL : EstL), eraseSt esP.g = eraseSt esL.g →
      ∀ pos, isTrivP esP.g pos = isTrivL esL.g pos)
    (hnew_le : ∀ (esL : EstL) (P : Party) (c : Ct) (i' : ℕ),
      esL.g.safeInj injΔ = true → (∀ pos ∈ esL.g.comp, healedBy esL.g.tL (2 + Δcka) pos.epoch = false) →
      c.1.1 = esL.g.epoch P + 1 → isTrivL esL.g ⟨P.other, c.1.1, i'⟩ = true →
      c.1.1 ≤ esL.g.epoch P.other)
    (q : DFDom) {esP : EstP} {sp : SPSt} {esL : EstL} (hsync : SyncPL Δcka mo esP sp esL) :
    LeComp (StepRel Δcka mo)
      (runP(prng, implGen(isTrivP, hkP, injΔ) q, esP, sp)) (runL(implGen(isTrivL, hkL, injΔ) q, esL)) := by
  rcases q with n | ((((q12 | q3) | ⟨P, c⟩) | P) | df)
  · rw [← stepRel_moT]
    exact leComp_stepP_stepL cka prng fs Δcka qep moT rfl (.inl n) (syncPL_moT.mpr hsync)
  · rw [← stepRel_moT,
      implDFGen_q12_eq hkP (hooksPRNG cka prng fs moT) rfl rfl,
      implDFGen_q12_eq hkL (hooksLocal cka prng fs moT) rfl rfl]
    exact leComp_stepP_stepL cka prng fs Δcka qep moT rfl (.inr (.inl (.inl (.inl q12)))) (syncPL_moT.mpr hsync)
  · simp only [implDFGen, QueryImpl.add_apply, deliverE_cfg_moT]
    exact leComp_deliverE_PRNG_local (cka := cka) (prng := prng) (fs := fs) (Δcka := Δcka) (mo := mo) q3 hsync
  · change LeComp _ (runP(prng, injectGen hkP isTrivP injΔ qep (moT).cfg (P, c), esP, sp))
      (runL(injectGen hkL isTrivL injΔ qep (moT).cfg (P, c), esL))
    unfold injectGen; st_get
    rw [hsync.abort_eq, eraseSt_win hsync.g_eq, eraseSt_inTransit hsync.g_eq, eraseSt_safeInj hsync.g_eq]
    by_cases hguard : (esL.abort || esL.g.win || (esL.g.inTransit P.other c).isSome || !esL.g.safeInj injΔ) = true
    · st_pure [hguard]; exact LeComp.pure (Or.inr ⟨rfl, hsync⟩)
    · have hguardF := Bool.eq_false_iff.mpr hguard
      simp only [hguardF, Bool.false_eq_true, ↓reduceIte]
      have hsafe : esL.g.safeInj injΔ = true := by
        simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hguardF; exact hguardF.2
      exact leComp_vRecv_recvPost_PRNG_local hsync (hisTriv esP esL hsync.g_eq)
        (fun i' heq htr => hnew_le esL P c i' hsafe hsync.comp_inv heq htr)
  · exact leComp_corrEG_PRNG_local P hsync
      (hf.erase_allow hsync.g_eq P) (hf.erase_after hsync.g_eq P)
      (hf.st_eq _ P) (hf.st_eq _ P) (hf.epoch_eq _ P) (hf.trans_eq _ P)
      (hf.comp_inv esL.g P (fun r hr => (hsync.trans_epoch r hr).1) hsync.comp_inv)
  · exact leComp_deliverForgeGen_PRNG_local df hsync (hisTriv esP esL hsync.g_eq)

private theorem stepLDFGen_sessInv (hf : CGF) {isTriv : GS_L → Pos → Bool} {injΔ q rem : ℕ}
    (q_sm : DFDom) (esL : EstL) (hS : SessInv mo q rem esL) :
    (∀ t, q_sm = .inl t → ∀ r ∈ support (runL(implGen(isTriv, hkL, injΔ) (.inl t), esL)), SessInv mo q rem r.2) ∧
    (∀ q_inr, q_sm = .inr q_inr → 0 < rem →
      ∀ r ∈ support (runL(implGen(isTriv, hkL, injΔ) (.inr q_inr), esL)), SessInv mo q (rem - 1) r.2) := by
  refine ⟨fun t _ r hr => sessInv_moT.mp ((stepL_sessInv cka prng fs Δcka qep moT rfl (.inl t) esL
    (sessInv_moT.mpr hS)).1 t rfl r hr), ?_⟩
  intro q_inr _ hrem r hr
  rcases q_inr with ((((q12 | ⟨P, c⟩) | ⟨P, c⟩) | P) | df)
  · rw [implDFGen_q12_eq hkL (hooksLocal cka prng fs moT) rfl rfl] at hr
    exact sessInv_moT.mp ((stepL_sessInv cka prng fs Δcka qep moT rfl (.inr (.inl (.inl (.inl q12))))
      esL (sessInv_moT.mpr hS)).2 _ rfl hrem r hr)
  · rcases mem_support_deliverE_auth (fun _ _ _ _ => rfl) hr with
      hEq | ⟨_, hnw, r_in, _, _, _, hvr, hcase⟩
    · rw [hEq]; exact sessInv_dec hS
    · obtain ⟨hkeep, hacc, _⟩ := sessInv_vRecv_step hS hnw hrem hvr
      rcases hcase with ⟨_, hEq⟩ | ⟨_, hEq⟩ | ⟨st', t', i', m', hres, hEq⟩
      · rw [hEq]; exact hkeep true
      · rw [hEq]; exact hkeep esL.abort
      · rw [hEq]; exact hacc st' t' i' m' _ hres
  · rcases mem_support_injectGen hr with hEq | ⟨_, hnw, _, _, hvr, hr2⟩
    · rw [hEq]; exact sessInv_dec hS
    · exact sessInv_vRecv_recvPost rfl hS hnw hrem hvr hr2
  · have hS' := sessInv_dec hS
    rcases mem_support_corrEG (fun _ _ _ => ⟨_, rfl⟩) hr with hEq | ⟨_, _, hEq⟩ | ⟨_, _, hEq⟩
    · rw [hEq]; exact hS'
    · rw [hEq]; exact ⟨hS'.vR_idx, hS'.cache_idx, hS'.bound⟩
    · rw [hEq]
      exact ⟨fun Q rsv hq => hS'.vR_idx Q rsv (by simpa [hf.st_eq _ P] using hq),
        hS'.cache_idx, by simpa [hf.win_eq _ P] using hS'.bound⟩
  · rcases mem_support_deliverForgeGen hr with rfl | ⟨_, hnw, r_in, _, _, _, hvr, hr2⟩
    · exact sessInv_dec hS
    · exact sessInv_vRecv_recvPost rfl hS hnw hrem hvr hr2

private theorem stepLFixedDFGen_eq_of_lt {isTriv : GS_L → Pos → Bool} {injΔ j : ℕ}
    (k_fs : K) (q : DFDom) {esL : EstL} (hlt : j < esL.h.sessions.length) :
    runL(implGen(isTriv, hkLF j k_fs, injΔ) q, esL) = runL(implGen(isTriv, hkL, injΔ) q, esL) := by
  rcases q with n | ((((q12 | q3) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩)
  · exact stepLFixed_eq_of_lt cka prng fs Δcka qep moT k_fs (.inl n) hlt
  · rw [implDFGen_q12_eq (hkLF j k_fs) (hooksLocalFixed cka prng fs moT j k_fs) rfl rfl,
        implDFGen_q12_eq hkL (hooksLocal cka prng fs moT) rfl rfl]
    exact stepLFixed_eq_of_lt cka prng fs Δcka qep moT k_fs (.inr (.inl (.inl (.inl q12)))) hlt
  · simp only [implDFGen, QueryImpl.add_apply, deliverE_cfg_moT]
    exact stepLFixed_eq_of_lt cka prng fs Δcka qep mo k_fs (.inr (.inl (.inl (.inr q3)))) hlt
  · st_get [implDFGen, QueryImpl.add_apply, injectGen]
    split
    · rfl
    · simp only [StateT.run_bind, run_liftH,
        vRecv_fixed_eq_of_lt cka prng fs mo k_fs esL.g P (esL.g.st P) c none hlt]; rfl
  · simp [implDFGen, QueryImpl.add_apply, corrEG, hooksLocalFixed, hooksLocal,
      StateT.run_bind, StateT.run_get, pure_bind]
  · st_get [implDFGen, QueryImpl.add_apply, deliverForgeGen]
    split_ifs
    · rfl
    · cases esL.g.inTransit P.other c with
      | none => rfl
      | some r_in =>
        dsimp only; split_ifs
        · rfl
        · simp only [StateT.run_bind, run_liftH,
            vRecv_fixed_eq_of_lt cka prng fs mo k_fs esL.g P (esL.g.st P) c' none hlt]; rfl

private theorem mem_support_stepLDFGen_sessions_le {isTriv : GS_L → Pos → Bool} {injΔ : ℕ}
    (q : DFDom) (esL : EstL) {r : DFRng q × EstL}
    (hr : r ∈ support (runL(implGen(isTriv, hkL, injΔ) q, esL))) :
    esL.h.sessions.length ≤ r.2.h.sessions.length := by
  rcases q with n | ((((q12 | q3) | ⟨P, c⟩) | P) | df)
  · exact mem_support_stepL_sessions_le cka prng fs Δcka qep moT (.inl n) esL hr
  · rw [implDFGen_q12_eq hkL (hooksLocal cka prng fs moT) rfl rfl] at hr
    exact mem_support_stepL_sessions_le cka prng fs Δcka qep moT (.inr (.inl (.inl (.inl q12)))) esL hr
  · simp only [implDFGen, QueryImpl.add_apply, deliverE_cfg_moT] at hr
    exact mem_support_stepL_sessions_le cka prng fs Δcka qep mo (.inr (.inl (.inl (.inr q3)))) esL hr
  · rcases mem_support_injectGen hr with hEq | ⟨_, _, _, _, hvr, hr2⟩
    · rw [hEq]
    · exact sessions_le_vRecv_recvPost hvr hr2
  · rcases mem_support_corrEG (fun _ _ _ => ⟨_, rfl⟩) hr with hEq | ⟨_, _, hEq⟩ | ⟨_, _, hEq⟩ <;> rw [hEq]
  · rcases mem_support_deliverForgeGen hr with rfl | ⟨_, _, r_in, _, _, _, hvr, hr2⟩
    · exact le_rfl
    · exact sessions_le_vRecv_recvPost hvr hr2

private theorem shiftLe_stepLDFGen {isTriv : GS_L → Pos → Bool} {injΔ j : ℕ} (q : DFDom)
    {esL : EstL} (hle : esL.h.sessions.length ≤ j) (hinv : TabSessInv mo esL.h) :
    ShiftLe mo j (fun r => r.2.h) (runL(implGen(isTriv, hkL, injΔ) q, esL))
      (fun k_fs => runL(implGen(isTriv, hkLF j k_fs, injΔ) q, esL)) := by
  rcases q with n | ((((q12 | q3) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩)
  · exact shiftLe_stepL cka prng fs Δcka qep moT (.inl n) hle hinv
  · simp only [implDFGen_q12_eq hkL (hooksLocal cka prng fs moT) rfl rfl]
    exact shiftLe_stepL cka prng fs Δcka qep moT (.inr (.inl (.inl (.inl q12)))) hle hinv
  · simp only [implDFGen, QueryImpl.add_apply, deliverE_cfg_moT]
    exact shiftLe_stepL cka prng fs Δcka qep mo (.inr (.inl (.inl (.inr q3)))) hle hinv
  · st_get [implDFGen, QueryImpl.add_apply, injectGen]
    by_cases hguard : (esL.abort || esL.g.win || (esL.g.inTransit P.other c).isSome || !esL.g.safeInj injΔ) = true
    · st_pure [hguard]; exact ShiftLe.pure mo _ hle hinv
    · simp only [Bool.eq_false_iff.mpr hguard, Bool.false_eq_true, ↓reduceIte]
      exact shiftLe_vRecv_recvPost hle hinv
  · st_get [implDFGen, QueryImpl.add_apply, corrEG, hooksLocal, hooksLocalFixed]
    split
    · st_pure; exact ShiftLe.pure mo _ hle hinv
    · split
      · st_pure [abortE]; exact ShiftLe.pure mo _ hle hinv
      · simp only [StateT.run_bind]; exact ShiftLe.pure mo _ hle hinv
  · st_get [implDFGen, QueryImpl.add_apply, deliverForgeGen]
    by_cases habw : (esL.abort || esL.g.win) = true
    · st_simp [habw]; exact ShiftLe.pure mo _ hle hinv
    · st_simp [habw]
      cases esL.g.inTransit P.other c with
      | none => st_simp; exact ShiftLe.pure mo _ hle hinv
      | some r_in =>
        dsimp only
        by_cases hguard : ((esL.g.inTransit P.other c').isSome || esL.g.comp.contains r_in.pos || c.1 != c'.1) = true
        · st_simp [hguard]; exact ShiftLe.pure mo _ hle hinv
        · simp only [hguard, Bool.false_eq_true, ↓reduceIte]
          exact shiftLe_vRecv_recvPost hle hinv

private theorem stepLFixedDFGen_preserves_LHSDead (hf : CGF)
    {isTriv : GS_L → Pos → Bool} {injΔ j : ℕ} {k_fs : K} (q : DFDom) (esL : EstL)
    (hdead : LHSDead Δcka moT j esL) :
    ∀ r ∈ support (runL(implGen(isTriv, hkLF j k_fs, injΔ) q, esL)), LHSDead Δcka moT j r.2 := by
  intro r hr
  rcases q with n | ((((q12 | ⟨P, c⟩) | ⟨P, c⟩) | P) | df)
  · exact stepLFixed_preserves_LHSDead cka prng fs Δcka qep moT rfl j k_fs (.inl n) esL hdead r hr
  · rw [implDFGen_q12_eq (hkLF j k_fs) (hooksLocalFixed cka prng fs moT j k_fs) rfl rfl] at hr
    exact stepLFixed_preserves_LHSDead cka prng fs Δcka qep moT rfl j k_fs
      (.inr (.inl (.inl (.inl q12)))) esL hdead r hr
  · rcases mem_support_deliverE_auth (fun _ _ _ _ => rfl) hr with
      hEq | ⟨hab, hwin, r_in, _, _, _, hvr, hcase⟩
    · rw [hEq]; exact hdead
    · rcases hdead with ⟨habw, _⟩ | ⟨_, _, hid, hR⟩
      · simp [hab, hwin] at habw
      rcases hcase with ⟨_, hEq⟩ | ⟨_, hEq⟩ | ⟨vp', t', i', m', hres, hEq⟩
      · rw [hEq]; exact LHSDead.of_abort Δcka moT j rfl
      · rw [hEq]; exact Or.inr ⟨hab, hwin, hid, hR⟩
      · rw [hEq]; exact (lhsDead_accept_vRecv hab hwin hid hR hvr vp' t' i' m' hres).1 _
  · rcases mem_support_injectGen hr with hEq | ⟨hab, hwin, _, _, hvr, hr2⟩
    · rw [hEq]; exact hdead
    · rcases hdead with ⟨habw, _⟩ | ⟨_, _, hid, hR⟩
      · simp [hab, hwin] at habw
      · exact lhsDead_vRecv_recvPost rfl hab hwin hid hR hvr hr2
  · rcases mem_support_corrEG (fun _ _ _ => ⟨_, rfl⟩) hr with hEq | ⟨_, _, hEq⟩ | ⟨hab, hwin0, hEq⟩
    · rw [hEq]; exact hdead
    · rw [hEq]; exact LHSDead.of_abort Δcka moT j rfl
    · rw [hEq]
      rcases hdead with ⟨habw, _⟩ | ⟨_, _, hid, hR⟩
      · simp [hab, hwin0] at habw
      · exact Or.inr ⟨hab, by simpa [hf.win_eq _ P] using hwin0,
          fun Q => by simpa [hf.st_eq _ P] using hid Q, by simpa [RWrongSession, hf.st_eq _ P] using hR⟩
  · rcases mem_support_deliverForgeGen hr with rfl | ⟨hab, hwin, r_in, _, _, _, hvr, hr2⟩
    · exact hdead
    · rcases hdead with ⟨habw, _⟩ | ⟨_, _, hid, hR⟩
      · simp [hab, hwin] at habw
      · exact lhsDead_vRecv_recvPost rfl hab hwin hid hR hvr hr2

private theorem leComp_stepLFixedDFGen_stepFDFGen (hlfs : CGLFS)
    {isTrivL : GS_L → Pos → Bool} {isTrivF : GS_F → Pos → Bool} {injΔ j : ℕ} {k_fs : K}
    (hvg : lastLeakGuessAdmissible (2 + Δcka) mo.tL mo.tStar = true)
    (htail : ∀ (P : Party) (c : Ct) (esL' : EstL) (esF' : EstF) (st' : FSSt) (s₁L : PS_L) (s₁F : PS_F),
      TailStateRel fs Δcka qep moT j k_fs P c esL' esF' st' s₁L s₁F →
      LeComp (StepRelFS fs Δcka qep moT j k_fs)
        (runL(liftH (vRecvTail (hkLF j k_fs) esL'.g P s₁L c none) >>=
          fun res_vr => recvPost (hkLF j k_fs) isTrivL (moT).cfg P (fun t' => qep + 1 < t') esL'.g res_vr, esL'))
        (runF(fs, liftH (vRecvTail (hkF j) esF'.g P s₁F c none) >>=
          fun res_vr => recvPost (hkF j) isTrivF (moT).cfg P (fun t' => qep + 1 < t') esF'.g res_vr, esF', st')))
    (q : DFDom) {esL : EstL} {esF : EstF} {st : FSSt} (hs : SyncLFS fs Δcka qep moT j k_fs esL esF st) :
    LeComp (StepRelFS fs Δcka qep moT j k_fs)
      (runL(implGen(isTrivL, hkLF j k_fs, injΔ) q, esL))
      (runF(fs, implGen(isTrivF, hkF j, injΔ) q, esF, st)) := by
  rcases q with n | ((((q12 | q3) | ⟨P, c⟩) | P) | df)
  · exact leComp_stepLFixed_stepF cka prng fs Δcka qep moT j k_fs rfl hvg (.inl n) hs
  · rw [implDFGen_q12_eq (hkLF j k_fs) (hooksLocalFixed cka prng fs moT j k_fs) rfl rfl,
        implDFGen_q12_eq (hkF j) (hooksFS cka prng fs Δcka moT j) rfl rfl]
    exact leComp_stepLFixed_stepF cka prng fs Δcka qep moT j k_fs rfl hvg
      (.inr (.inl (.inl (.inl q12)))) hs
  · exact leComp_deliverE_moT q3 hs
  · change LeComp _ (runL(injectGen (hkLF j k_fs) isTrivL injΔ qep (moT).cfg (P, c), esL))
      (runF(fs, injectGen (hkF j) isTrivF injΔ qep (moT).cfg (P, c), esF, st))
    unfold injectGen
    have hin_eq : esF.g.inTransit P.other c = esL.g.inTransit P.other c := by simp only [GameState.inTransit, hs.htrans]
    have hsafe_eq : esF.g.safeInj injΔ = esL.g.safeInj injΔ := by simp only [GameState.safeInj, hs.htL, hs.hepoch]
    st_get [hs.habortL, hs.habortF, hs.hwinL, hs.hwinF, hin_eq, hsafe_eq, Bool.false_or]
    by_cases hguard : ((esL.g.inTransit P.other c).isSome || !esL.g.safeInj injΔ) = true
    · st_pure [hguard]; exact LeComp.pure (Or.inr (Or.inr ⟨rfl, hs⟩))
    · have hguardF := Bool.eq_false_iff.mpr hguard
      simp only [hguardF, Bool.false_eq_true, ↓reduceIte]
      have hin : esL.g.inTransit P.other c = none := by
        simp only [Bool.or_eq_false_iff] at hguardF
        cases h : esL.g.inTransit P.other c with | none => rfl | some _ => simp [h] at hguardF
      exact leComp_vRecv_to_tail hs hin (fun esL' esF' s₁L s₁F ht => htail P c esL' esF' st s₁L s₁F ht)
  · exact leComp_corrEG_LFS hvg P hs
      (hlfs.allow_eq moT j k_fs P hs) (hlfs.doom_eq moT j k_fs P hs)
      (hlfs.sync_loc moT j k_fs P hs) (hlfs.corr_heal moT P esL.g) (hlfs.trans_eq P esL.g)
  · exact leComp_deliverForgeGen_LFS df hs
      fun P c' hin => leComp_vRecv_to_tail hs hin (fun esL' esF' s₁L s₁F ht => htail P c' esL' esF' st s₁L s₁F ht)

end ImplDFGenSteps

/-! ### Top-level unified Lemma 11 combinators -/

section TopLevel

variable (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
  (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep : ℕ) (mo : Mode)
  (corrAllow : ∀ {St : Type}, GameState St M (Header T × E) → Party → Bool)
  (afterC : ∀ {St : Type}, GameState St M (Header T × E) → Party → GameState St M (Header T × E))

local notation "hkP" => hooksPRNG cka prng fs mo
local notation "hkL" => hooksLocal cka prng fs mo
local notation "hkLF" => hooksLocalFixed cka prng fs mo
local notation "hkF" => hooksFS cka prng fs Δcka mo
local notation "moT" => Mode.mk true (Mode.tL mo) (Mode.tStar mo)
local notation "CGF" => CorrGFacts (M := M) (T := T) (E := E) Δcka corrAllow afterC
local notation "CGLFS" => CorrGLFSFacts (Γ := Γ) (Sig := Sig) (I := I) fs Δcka qep corrAllow afterC
local notation "implG(" hk ")" =>
  (implEDFG corrAllow afterC hk (2 + Δcka) qep (FSAEADScheme.maxSkip fs) (Mode.cfg mo) (Mode.policy mo))
local notation "implGen(" isTriv ", " hk ", " injΔ ")" =>
  (implDFGen corrAllow afterC isTriv hk (2 + Δcka) injΔ qep (FSAEADScheme.maxSkip fs)
    (Mode.cfg (Mode.mk true (Mode.tL mo) (Mode.tStar mo)))
    (Mode.policy (Mode.mk true (Mode.tL mo) (Mode.tStar mo))))

include cka prng fs Δcka qep mo corrAllow afterC

theorem evalDist_runLocAtFixedDFGen_eq_zero_of_dead (hf : CGF) (isTriv : GS_L → Pos → Bool)
    (injΔ j : ℕ) (k_fs : K) (oa : CompDF Bool) (esL : EstL) (hdead : LHSDead Δcka moT j esL) :
    𝒟[simL(implGen(isTriv, hkLF j k_fs, injΔ), oa, esL) >>=
        fun r => pure (authOut (2 + Δcka) (moT).policy r.2 && (r.2.h.lastIdx == some j))] {true} = 0 :=
  evalDist_runLocAtFixedDFG_eq_zero_of_dead
    (fun q esL' hd => stepLFixedDFGen_preserves_LHSDead hf q esL' hd) oa esL hdead

include lam

theorem branch_initPRNG_le_localAuthDFGen (hf : CGF)
    (isTrivP : GS_P → Pos → Bool) (isTrivL : GS_L → Pos → Bool) (injΔ : ℕ)
    (hisTriv : ∀ (esP : EstP) (esL : EstL), eraseSt esP.g = eraseSt esL.g →
      ∀ pos, isTrivP esP.g pos = isTrivL esL.g pos)
    (hnew_le : ∀ (esL : EstL) (P : Party) (c : Ct) (i' : ℕ),
      esL.g.safeInj injΔ = true → (∀ pos ∈ esL.g.comp, healedBy esL.g.tL (2 + Δcka) pos.epoch = false) →
      c.1.1 = esL.g.epoch P + 1 → isTrivL esL.g ⟨P.other, c.1.1, i'⟩ = true →
      c.1.1 ≤ esL.g.epoch P.other) (A : AdvDF) :
    𝒟[PRFPRNG.branch prng true
        (prngAuthG cka prng fs lam Δcka mo implGen(isTrivP, hkP, injΔ) (moT).policy A)] {true} ≤
      𝒟[locAuthG cka prng fs lam Δcka mo implGen(isTrivL, hkL, injΔ) (moT).policy A] {true} := by
  have hpImpl : (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT SPSt ProbComp) +
      prng.oracleImpl = pImpl prng := rfl
  unfold PRFPRNG.branch prngAuthG locAuthG runLocWith initPRNG initLocal
  simp only [hpImpl, StateT.run'_eq, map_eq_bind_pure_comp, StateT.run_bind, simulateQ_bind,
    bind_assoc, simulateQ_pImpl_run_lift_sampleT, simulateQ_lImpl_run_lift_sampleT, pure_bind]
  refine evalDist_bind_mono ($ᵗ KR) _ _ fun kr _ => evalDist_bind_mono ($ᵗ KC) _ _ fun kc _ => ?_
  have hroot0 := leComp_rootPRNG_rootL prng mo (t := 0) (Ik := lam) (σv := none) (σ := prng.init kr)
    (hP := ({} : PRNGState T Sig K)) (sp := { σ := prng.init kr, b := true }) (hL := ({} : LS)) rfl rfl
    (fun h1 _ => Or.inr (by cases htl : mo.tL <;> simp [Mode.tH, healEpoch, htl] at h1 ⊢))
    (by bound_solve) (fun _ => rfl)
  refine hroot0 _ _ ?_
  rintro ⟨⟨res0, hP0⟩, sp0⟩ ⟨⟨σL, kL, sid0⟩, hL0⟩ hrel0
  rcases hrel0 with hnone | ⟨σP, hres_eq, hhP0, hb0, htab0, hcorr0', hc0, _, hσ_rel, hlt0, _⟩
  · dsimp only at hnone; subst hnone; simp
  · dsimp only at hres_eq hhP0; subst hres_eq hhP0
    have hreg_det : ∃ (idx? : Option ℕ) (hL1 : LS),
        runL(regSessOf (T := T) (Sig := Sig) (K := K) sid0, hL0) = pure (idx?, hL1) ∧
          hL1.table = hL0.table ∧ hL1.cache = hL0.cache := by
      cases sid0 with
      | none => exact ⟨none, hL0, rfl, rfl, rfl⟩
      | some Ik =>
        unfold regSessOf regSess; st_get [StateT.run_map]
        split
        · exact ⟨some (hL0.sessions.idxOf Ik), hL0, rfl, rfl, rfl⟩
        · exact ⟨some hL0.sessions.length, { hL0 with sessions := hL0.sessions ++ [Ik] }, rfl, rfl, rfl⟩
    obtain ⟨idx?, hL1, hreg_eq, htab1, hc1⟩ := hreg_det
    simp only [StateT.run_pure, simulateQ_pure, StateT.run_bind, simulateQ_bind, hreg_eq,
      pure_bind, bind_assoc, Function.comp_apply]
    refine runPDFG_le_runLocDFG stepPDFGen_abort
      (fun q _ _ _ hs' => leComp_stepPDFGen_stepLDFGen hf hisTriv hnew_le q hs') A
      ⟨rfl, rfl, ?_, (fun t' => by rw [hc1, hc0]; exact Or.inl ⟨rfl, rfl⟩),
        hb0, htab0.trans htab1.symm, hcorr0', (fun _ h => by cases h), (fun _ h => by cases h),
        (fun P => by simp), (fun P h => by simp at h), (fun P _ h => by cases P <;> exact (hlt0 h).symm),
        (fun h P _ _ => by cases P <;> exact (hlt0 h).symm),
        (fun _ _ _ _ hc_eq _ => by rw [hc1, hc0] at hc_eq; cases hc_eq)⟩
    intro P; cases P
    · refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun t' => ?_, hσ_rel⟩
      dsimp only [mkParties]; split <;> rfl
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, hσ_rel⟩

theorem localAuthDFGen_le_sum_localAuthAtDFGen (hf : CGF) (isTriv : GS_L → Pos → Bool)
    (injΔ : ℕ) {q : ℕ} (A : AdvDF) (hq : MakesAtMostQueriesDF A q) :
    𝒟[locAuthG cka prng fs lam Δcka mo implGen(isTriv, hkL, injΔ) (moT).policy A] {true} ≤
      ∑ j ∈ Finset.range q, 𝒟[locAuthAtG cka prng fs lam Δcka mo
        implGen(isTriv, hkL, injΔ) (moT).policy j A] {true} := by
  rw [MakesAtMostQueriesDF] at hq
  refine evalDist_bind_le_sum (runL(initLocal cka prng fs lam mo, {})) q _ _ fun x hx => ?_
  rcases x with ⟨_ | ⟨vA, vB⟩, h⟩
  · simp
  · exact runLocDFG_le_sum_runLocAtDFG (fun q_sm esL hS => stepLDFGen_sessInv hf q_sm esL hS)
      (fun _ => by simp) (fun _ => by simp) A hq _ (initLocal_sessInv hx)

theorem localAuthAtDFGen_le_localAuthAtFixedDFGen (isTriv : GS_L → Pos → Bool) (injΔ j : ℕ) (A : AdvDF) :
    𝒟[locAuthAtG cka prng fs lam Δcka mo implGen(isTriv, hkL, injΔ) (moT).policy j A] {true} ≤
      𝒟[($ᵗ K : ProbComp K) >>= fun k_fs =>
        locAuthAtFixedG cka prng fs lam Δcka mo implGen(isTriv, hkLF j k_fs, injΔ) (moT).policy j k_fs A] {true} := by
  refine shiftLe_initLocal cka prng fs lam mo (Nat.zero_le j) (fun _ _ => rfl) _ _ ?_ ?_
  · rintro ⟨_ | ⟨vA, vB⟩, h⟩ hlt k_fs
    · exact le_rfl
    · dsimp only at hlt ⊢
      exact le_of_eq (evalDist_runLocAtDFG_eq_fixed_of_lt
        (implL := implGen(isTriv, hkL, injΔ)) (implLF := fun k => implGen(isTriv, hkLF j k, injΔ)) k_fs
        (fun q _ hlt' => stepLFixedDFGen_eq_of_lt k_fs q hlt')
        (fun q esL _ hr => mem_support_stepLDFGen_sessions_le q esL hr) A hlt)
  · rintro ⟨_ | ⟨vA, vB⟩, h⟩ hle hinv
    · simp
    · exact evalDist_runLocAtDFG_le_fixed
        (fun k q _ hlt => stepLFixedDFGen_eq_of_lt k q hlt)
        (fun q esL _ hr => mem_support_stepLDFGen_sessions_le q esL hr)
        (fun q _ hle' hinv' => shiftLe_stepLDFGen q hle' hinv') A hle hinv

theorem localAuthDFGen_le_sum_fsWinDFGen (hf : CGF) (hlfs : CGLFS)
    (isTrivL : GS_L → Pos → Bool) (isTrivF : GS_F → Pos → Bool) (injΔ : ℕ)
    (htail : ∀ (j : ℕ) (k_fs : K) (P : Party) (c : Ct) (esL' : EstL) (esF' : EstF) (st' : FSSt)
      (s₁L : PS_L) (s₁F : PS_F),
      TailStateRel fs Δcka qep moT j k_fs P c esL' esF' st' s₁L s₁F →
      LeComp (StepRelFS fs Δcka qep moT j k_fs)
        (runL(liftH (vRecvTail (hkLF j k_fs) esL'.g P s₁L c none) >>=
          fun res_vr => recvPost (hkLF j k_fs) isTrivL (moT).cfg P (fun t' => qep + 1 < t') esL'.g res_vr, esL'))
        (runF(fs, liftH (vRecvTail (hkF j) esF'.g P s₁F c none) >>=
          fun res_vr => recvPost (hkF j) isTrivF (moT).cfg P (fun t' => qep + 1 < t') esF'.g res_vr, esF', st')))
    {q : ℕ} (A : AdvDF) (hq : MakesAtMostQueriesDF A q) :
    𝒟[locAuthG cka prng fs lam Δcka mo implGen(isTrivL, hkL, injΔ) (moT).policy A] {true} ≤
      ∑ j ∈ Finset.range q, FSAEAD.advantage fs (show FSComp Bool from
        runFSG cka prng fs lam mo implGen(isTrivF, hkF j, injΔ) j A >>= fun _ => sampleT Bool) := by
  refine le_trans (localAuthDFGen_le_sum_localAuthAtDFGen cka prng fs lam Δcka qep mo corrAllow afterC hf isTrivL injΔ A hq) ?_
  refine Finset.sum_le_sum fun j _ => localAuthAtDFG_le_fsWinDFG (fs := fs) _ _ _
    (localAuthAtDFGen_le_localAuthAtFixedDFGen cka prng fs lam Δcka qep mo corrAllow afterC isTrivL injΔ j A)
    fun k_fs b_fs => localAuthAtFixedDFG_le_runFSDFG (moInit := mo) (mo := moT) (b_fs := b_fs)
      (implLF := implGen(isTrivL, hkLF j k_fs, injΔ)) (implF := implGen(isTrivF, hkF j, injΔ)) rfl rfl
      (fun q esL' hd => stepLFixedDFGen_preserves_LHSDead (mo := mo) (isTriv := isTrivL) (injΔ := injΔ) hf q esL' hd)
      (fun hvg q _ _ _ hs => leComp_stepLFixedDFGen_stepFDFGen (mo := mo) (isTrivL := isTrivL)
        (isTrivF := isTrivF) (injΔ := injΔ) hlfs hvg (htail j k_fs) q hs) A

/-- Full `implEDFG` PRNG-to-local bound for a custom `(corrAllow, afterC)`. -/
theorem branch_initPRNG_le_localAuthDFG_of_corr (hf : CGF) (hauth : mo.auth = true) (A : AdvDF) :
    𝒟[PRFPRNG.branch prng true (prngAuthG cka prng fs lam Δcka mo implG(hkP) mo.policy A)] {true} ≤
      𝒟[locAuthG cka prng fs lam Δcka mo implG(hkL) mo.policy A] {true} := by
  rcases mo with ⟨_ | _, tL, tStar⟩
  · cases hauth
  simp only [implEDFG_eq_gen]
  exact branch_initPRNG_le_localAuthDFGen cka prng fs lam Δcka qep ⟨true, tL, tStar⟩ corrAllow afterC hf
    (fun s pos => s.trivial (2 + Δcka) pos) (fun s pos => s.trivial (2 + Δcka) pos) (2 + Δcka)
    (fun _ _ hg pos => eraseSt_trivial hg (2 + Δcka) pos)
    (fun esL P c i' hsafe hci heq htriv => by
      rw [heq, trivial_false_of_safeInj esL.g (2 + Δcka) P i' hsafe hci] at htriv; cases htriv) A

/-- Full `implEDFG` local-to-FS-AEAD-sum bound for a custom `(corrAllow, afterC)`. -/
theorem localAuthDFG_le_sum_fsWinDFG_of_corr (hf : CGF) (hlfs : CGLFS)
    (hauth : mo.auth = true) {q : ℕ} (A : AdvDF) (hq : MakesAtMostQueriesDF A q) :
    𝒟[locAuthG cka prng fs lam Δcka mo implG(hkL) mo.policy A] {true} ≤
      ∑ j ∈ Finset.range q, FSAEAD.advantage fs (show FSComp Bool from
        runFSG cka prng fs lam mo implG(hkF j) j A >>= fun _ => sampleT Bool) := by
  rcases mo with ⟨_ | _, tL, tStar⟩
  · cases hauth
  simp only [implEDFG_eq_gen]
  exact localAuthDFGen_le_sum_fsWinDFGen cka prng fs lam Δcka qep ⟨true, tL, tStar⟩ corrAllow afterC hf hlfs
    (fun s pos => s.trivial (2 + Δcka) pos) (fun s pos => s.trivial (2 + Δcka) pos) (2 + Δcka)
    (fun j k_fs P c esL' esF' st' s₁L s₁F ht => by
      rw [← injectTail_eq_recvPost _ P c s₁L esL', ← injectTail_eq_recvPost _ P c s₁F esF']
      exact leComp_deliverForgeTail cka prng fs Δcka qep ⟨true, tL, tStar⟩ j k_fs rfl P c ht) A hq

end TopLevel

end GenericDF

end CryptoGames.SM.Construction.AuthL11

namespace CryptoGames.SM.Construction.DeliverForge

variable {KC Γ CCoins T I : Type} {KR Sig K : Type} {SS RS M E : Type}
  [DecidableEq T] [DecidableEq M] [DecidableEq E] [DecidableEq I] [Inhabited E]
  [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I]
  [SampleableType K]

variable (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
  (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep : ℕ)

theorem lemma9_df (hc : cka.Correct) (tL : Option ℕ) (t : ℕ)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    forgeGuessedAdvantage (scheme cka prng fs lam) (2 + Δcka) qep sameHdrScheme tL t A ≤
      𝒟[CKA.branch cka Δcka (healEpoch tL) false
        (redCKAAuthDF cka prng fs lam Δcka qep tL t A)] {true} :=
  AuthL9DF.lemma9_df cka prng fs lam Δcka qep hc tL t A

theorem lemma10_df (hc : cka.Correct) (tL : Option ℕ) (t : ℕ)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    𝒟[CKA.branch cka Δcka (healEpoch tL) true
        (redCKAAuthDF cka prng fs lam Δcka qep tL t A)] {true} ≤
      𝒟[PRFPRNG.branch prng false (redPRNGAuthDF cka prng fs lam Δcka qep tL t A)] {true} :=
  AuthL10DF.lemma10_df cka prng fs lam Δcka qep hc tL t A

end CryptoGames.SM.Construction.DeliverForge
