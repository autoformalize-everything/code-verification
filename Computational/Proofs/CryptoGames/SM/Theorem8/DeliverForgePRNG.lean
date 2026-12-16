/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForge -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.SM.Theorem8.Lemma10Aux -- proof-setup: allow-public-import
import Computational.Proofs.CryptoGames.SM.Theorem8.Lemma10
import VCVio.OracleComp.EvalDist.Measure

/-!
# `DeliverForge` Lemma 10

**Checked by Lean.** Lifts Lemma 10 (hop H1 → H2) to the extended `DeliverForge` oracle
specification `specDF`: with a uniform CKA key in epoch `t_heal`, the simulation of `redCKAAuthDF`
is bounded by that of `redPRNGAuthDF` with the real root RNG.
-/

public section

open OracleComp OracleSpec ENNReal MeasureTheory

namespace CryptoGames.SM.Construction.DeliverForge

open CryptoGames.SM CryptoGames.SM.Engine CryptoGames.SM.Construction.AuthL10

namespace AuthL10DF

set_option linter.unusedSectionVars false

variable {KC Γ CCoins T I : Type} {KR Sig K : Type} {SS RS M E : Type}
  [DecidableEq T] [DecidableEq M] [DecidableEq E] [DecidableEq I] [Inhabited E]
  [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I]
  [SampleableType K]

variable (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
  (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep : ℕ)

abbrev SMSpecDF (Γ T Sig SS RS M CCoins E : Type) :=
  unifSpec + specDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E)

abbrev SMCompDF (Γ T Sig SS RS M CCoins E : Type) :=
  AdversaryCompDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E)

local notation "ESC" => EStateC Γ T Sig SS RS M E I
local notation "ESP" => EStateP Γ T Sig SS RS M E K
local notation "SC" => CKA.GameState Γ T
local notation "SP" => PRFPRNG.GameState Sig I K
local notation "SSDF" => SMSpecDF Γ T Sig SS RS M CCoins E
local notation "SCDF" => SMCompDF Γ T Sig SS RS M CCoins E

@[expose] def stepCDF (mo : Mode) (q : (SSDF).Domain) (esC : ESC) (sc : SC) :
    ProbComp (((SSDF).Range q × ESC) × SC) :=
  (simulateQ (cImpl cka Δcka mo.tH)
    ((implEDF (hooksCKA cka prng fs Δcka mo) (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy q).run
      esC)).run sc

@[expose] def stepPDF (mo : Mode) (q : (SSDF).Domain) (esP : ESP) (sp : SP) :
    ProbComp (((SSDF).Range q × ESP) × SP) :=
  (simulateQ (pImpl prng)
    ((implEDF (hooksPRNG cka prng fs mo) (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy q).run
      esP)).run sp

private def runLDF (mo : Mode) (oa : SCDF Bool) (esC : ESC) (sc : SC) : ProbComp Bool := do
  let r ← (simulateQ (cImpl cka Δcka mo.tH)
    ((simulateQ (implEDF (hooksCKA cka prng fs Δcka mo) (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy)
      oa).run esC)).run sc
  pure (authOut (2 + Δcka) mo.policy r.1.2)

private def runRDF (mo : Mode) (oa : SCDF Bool) (esP : ESP) (sp : SP) : ProbComp Bool := do
  let r ← (simulateQ (pImpl prng)
    ((simulateQ (implEDF (hooksPRNG cka prng fs mo) (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy)
      oa).run esP)).run sp
  pure (authOut (2 + Δcka) mo.policy r.1.2)

private theorem runLDF_pure (mo : Mode) (b' : Bool) (esC : ESC) (sc : SC) :
    runLDF cka prng fs Δcka qep mo (pure b') esC sc = pure (authOut (2 + Δcka) mo.policy esC) := by
  simp [runLDF, map_eq_bind_pure_comp]

private theorem runRDF_pure (mo : Mode) (b' : Bool) (esP : ESP) (sp : SP) :
    runRDF cka prng fs Δcka qep mo (pure b') esP sp = pure (authOut (2 + Δcka) mo.policy esP) := by
  simp [runRDF, map_eq_bind_pure_comp]

private theorem runLDF_query_bind (mo : Mode) (q : (SSDF).Domain)
    (k : (SSDF).Range q → SCDF Bool) (esC : ESC) (sc : SC) :
    runLDF cka prng fs Δcka qep mo (liftM (OracleSpec.query q) >>= k) esC sc =
      stepCDF cka prng fs Δcka qep mo q esC sc >>= fun r =>
        runLDF cka prng fs Δcka qep mo (k r.1.1) r.1.2 r.2 := by
  simp [runLDF, stepCDF, simulateQ_bind, StateT.run_bind, map_eq_bind_pure_comp, bind_assoc]

private theorem runRDF_query_bind (mo : Mode) (q : (SSDF).Domain)
    (k : (SSDF).Range q → SCDF Bool) (esP : ESP) (sp : SP) :
    runRDF cka prng fs Δcka qep mo (liftM (OracleSpec.query q) >>= k) esP sp =
      stepPDF cka prng fs Δcka qep mo q esP sp >>= fun r =>
        runRDF cka prng fs Δcka qep mo (k r.1.1) r.1.2 r.2 := by
  simp [runRDF, stepPDF, simulateQ_bind, StateT.run_bind, map_eq_bind_pure_comp, bind_assoc]

theorem stepCDF_abort (mo : Mode) (q : (SSDF).Domain) (esC : ESC) (sc : SC) (hab : esC.abort = true) :
    ∀ r ∈ support (stepCDF cka prng fs Δcka qep mo q esC sc), r.1.2.abort = true := by
  intro r hr
  rcases q with n | (q_base | ⟨P, c, c'⟩)
  · exact stepC_abort cka prng fs Δcka qep mo (.inl n) esC sc hab r hr
  · exact stepC_abort cka prng fs Δcka qep mo (.inr q_base) esC sc hab r hr
  · simp only [stepCDF, implEDF, QueryImpl.add_apply, deliverForgeE, StateT.run_bind, StateT.run_get,
      pure_bind, hab, Bool.true_or, ↓reduceIte, StateT.run_pure, simulateQ_pure, support_pure,
      Set.mem_singleton_iff] at hr
    subst hr; exact hab

private theorem runLDF_abort (mo : Mode) (oa : SCDF Bool) {esC : ESC} {sc : SC} (hab : esC.abort = true) :
    𝒟[runLDF cka prng fs Δcka qep mo oa esC sc] = 𝒟[(pure false : ProbComp Bool)] := by
  induction oa using OracleComp.inductionOn generalizing esC sc with
  | pure _ => rw [runLDF_pure]; simp [authOut, hab]
  | query_bind q k ih =>
    rw [runLDF_query_bind]
    exact evalDist_bind_false_of_support _ _ fun r hr =>
      ih r.1.1 (stepCDF_abort cka prng fs Δcka qep mo q esC sc hab r hr)

theorem step_deliverForgeE_DF_le_gen (mo : Mode) (_hauth : mo.auth = true)
    (P : Party) (c c' : Header T × E)
    (contL : Option (SM.RecvResult M) → ESC → SC → ProbComp Bool)
    (contR : Option (SM.RecvResult M) → ESP → SP → ProbComp Bool)
    {esC : ESC} {sc : SC} {esP : ESP} {sp : SP} (hS : Sync prng Δcka mo esC sc esP sp)
    (ih : ∀ u {esC' sc' esP' sp'},
      Sync prng Δcka mo esC' sc' esP' sp' →
      𝒟[contL u esC' sc'] {true} ≤ 𝒟[contR u esP' sp'] {true}) :
    𝒟[stepCDF cka prng fs Δcka qep mo (.inr (.inr (P, c, c'))) esC sc >>= fun r =>
        contL r.1.1 r.1.2 r.2] {true} ≤
      𝒟[stepPDF cka prng fs Δcka qep mo (.inr (.inr (P, c, c'))) esP sp >>= fun r =>
        contR r.1.1 r.1.2 r.2] {true} := by
  have hwin : esP.g.win = esC.g.win := eraseSt_win hS.g_eq
  have htrans_c : esP.g.inTransit P.other c = esC.g.inTransit P.other c := eraseSt_inTransit hS.g_eq P.other c
  have htrans_c' : esP.g.inTransit P.other c' = esC.g.inTransit P.other c' := eraseSt_inTransit hS.g_eq P.other c'
  have hcomp : esP.g.comp = esC.g.comp := eraseSt_comp hS.g_eq
  have hesC_eq : ({ g := esC.g, h := esC.h, abort := false } : ESC) = esC := estate_mk_abort_false hS.abort_C
  have hesP_eq : ({ g := esP.g, h := esP.h, abort := false } : ESP) = esP := estate_mk_abort_false hS.abort_P
  have hacc_upd : ∀ {St : Type} (g : GameState St M (Header T × E)) (st st' : St) (p : SM.Pos),
      { g.accept P st p with st := Function.update (g.accept P st p).st P st' } = g.accept P st' p :=
    fun _ _ _ _ => by simp [GameState.accept, Function.update_idem]
  have hstep : ∀ (u : Option (SM.RecvResult M)) (esC' : ESC) (sc' : SC) (esP' : ESP) (sp' : SP),
      stepCDF cka prng fs Δcka qep mo (.inr (.inr (P, c, c'))) esC sc = pure ((u, esC'), sc') →
      stepPDF cka prng fs Δcka qep mo (.inr (.inr (P, c, c'))) esP sp = pure ((u, esP'), sp') →
      Sync prng Δcka mo esC' sc' esP' sp' →
      𝒟[stepCDF cka prng fs Δcka qep mo (.inr (.inr (P, c, c'))) esC sc >>= fun r =>
          contL r.1.1 r.1.2 r.2] {true} ≤
        𝒟[stepPDF cka prng fs Δcka qep mo (.inr (.inr (P, c, c'))) esP sp >>= fun r =>
          contR r.1.1 r.1.2 r.2] {true} :=
    fun _ _ _ _ _ hC hP hS' => by rw [hC, hP, pure_bind, pure_bind]; exact ih _ hS'
  by_cases hwin0 : esC.g.win = true
  · exact hstep none esC sc esP sp (by simp [stepCDF, implEDF, deliverForgeE, hS.abort_C, hwin0])
      (by simp [stepPDF, implEDF, deliverForgeE, hS.abort_P, hwin, hwin0]) hS
  · simp only [Bool.not_eq_true] at hwin0
    cases hr : esC.g.inTransit P.other c with
    | none =>
      exact hstep none esC sc esP sp (by simp [stepCDF, implEDF, deliverForgeE, hS.abort_C, hwin0, hr])
        (by simp [stepPDF, implEDF, deliverForgeE, hS.abort_P, hwin, hwin0, htrans_c, hr]) hS
    | some r =>
      by_cases hguard : ((esC.g.inTransit P.other c').isSome || esC.g.comp.contains r.pos || c.1 != c'.1) = true
      · simp only [Bool.or_eq_true, List.contains_iff_mem, bne_iff_ne] at hguard
        exact hstep none esC sc esP sp (by simp [stepCDF, implEDF, deliverForgeE, hS.abort_C, hwin0, hr, hguard, StateT.run_pure])
          (by simp [stepPDF, implEDF, deliverForgeE, hS.abort_P, hwin, hwin0, htrans_c, hr, htrans_c', hcomp, hguard, StateT.run_pure]) hS
      · simp only [Bool.not_eq_true, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hguard
        rcases hguard with ⟨⟨htrans0, hcomp0⟩, hhdr⟩
        have hhdr' : c'.1 = c.1 := hhdr.symm
        obtain ⟨hmem, hsender, hct⟩ := inTransit_some_props hr
        obtain ⟨ht1, hsend_other, hle_other, _⟩ := hS.trans_inv r hmem
        rw [hct] at ht1; rw [hsender] at hsend_other hle_other
        have hsend0 : P.sendsIn c'.1.1 = false := by
          rw [hhdr', ht1]; have h1 := sendsIn_other P r.pos.epoch; rw [hsend_other] at h1; simpa using h1.symm
        have hmax_bound : esC.g.epoch P.other ≤ esC.g.epoch P + 1 := by
          rcases hS.ping_pong with ⟨hR, _⟩ | ⟨_, hR, _⟩
          · have := epoch_eq_of_synced hS.epoch_S hR P; have := epoch_eq_of_synced hS.epoch_S hR P.other; omega
          · let epM := max (esC.g.epoch .A) (esC.g.epoch .B)
            rcases party_cases_of_epoch epM P with hP | hP
            · have hO : P.other = Party.receiverOf epM := by rw [hP, senderOf_other]
              have := hS.epoch_S; rw [← hP] at this; rw [← hO] at hR; omega
            · have hO : P.other = Party.senderOf epM := by rw [hP, receiverOf_other]
              have := hS.epoch_S; rw [← hO] at this; rw [← hP] at hR; omega
        have hle : ¬ (esC.g.epoch P + 1 < c'.1.1) := by rw [hhdr', ht1]; omega
        simp only [stepCDF, stepPDF, implEDF, QueryImpl.add_apply, deliverForgeE, StateT.run_bind,
          StateT.run_get, pure_bind, hS.abort_C, hS.abort_P, hwin, hwin0, htrans_c, hr,
          htrans_c', htrans0, hcomp, hcomp0, hhdr, Bool.or_self, Bool.false_eq_true,
          bne_self_eq_false, ↓reduceIte, run_liftH, simulateQ_bind, bind_assoc]
        by_cases hnew : c'.1.1 = esC.g.epoch P + 1
        · have hnew_c : c.1.1 = esC.g.epoch P + 1 := by rw [hhdr, hnew]
          have hsend0' : P.sendsIn (esC.g.epoch P + 1) = false := hnew ▸ hsend0
          obtain ⟨hr_ep, _, _, hO_ep, _, Tm, Im, hct2, hcC, _, hSroot, hcP, hlast⟩ := hS.deliver_new_info hr hnew_c
          have hc'2 : c'.1.2 = some Tm := by rw [hhdr', hct2]
          let p := prng.up (esC.g.st P).root Im
          have hp1 : (prng.up (esC.g.st P).root Im).1 = (esC.g.st P.other).root := hSroot.symm
          let γP' := (cka.receive (esP.g.st P).γ Tm).1
          have hstartC := fun ctx γv => hooksCKA_startRecv_honest cka prng fs Δcka mo ctx P (esC.g.epoch P + 1) γv (esC.g.st P).root Tm Im esC.h hcC
          have hstartP : (simulateQ (pImpl prng) (((hooksPRNG cka prng fs mo).startRecv esP.g P (esC.g.epoch P + 1)
              (esP.g.st P).γ (esP.g.st P).root Tm).run esP.h)).run sp =
              pure ((some (some (γP', (esP.g.st P.other).root, fs.initReceiver p.2)), esP.h), sp) := by
            simp [hooksPRNG, hcP, p, γP', StateT.run_bind, StateT.run_get, StateT.run_pure, simulateQ_pure]
          have hp2 : (prng.up (esC.g.st P).root Im).2 = p.2 := rfl
          simp only [vRecv, hS.id_C P, hS.id_P P, hS.tcur_C P, hS.tcur_P P, hnew, hsend0', lt_irrefl,
            decide_false, Bool.or_self, Bool.false_eq_true, eq_self, ↓reduceIte, hc'2,
            StateT.run_bind, simulateQ_bind, bind_assoc, hstartC, hstartP,
            pure_bind, hp1, hp2, Function.update_self]
          simp only [hooksCKA, hooksPRNG, pure_bind]
          cases hfs : fs.receive (fs.initReceiver p.2) c'.1 c'.2 with
          | none =>
            simp only [StateT.run_pure, simulateQ_pure, pure_bind, hesC_eq, hesP_eq]
            exact ih (some .rejected) hS
          | some vim =>
            rcases vim with ⟨v', i', m'⟩; let m := esC.g.epoch P + 1
            have hne_ep : (m != r.pos.epoch) = false := by simp [m, hr_ep]
            simp only [StateT.run_pure, simulateQ_pure, pure_bind, show esC.g.epoch P + 1 = m from rfl, hne_ep, Bool.or_false]
            by_cases hqep : qep + 1 < m
            · simp only [hqep, decide_true, ↓reduceIte, StateT.run_pure, simulateQ_pure, pure_bind, hesC_eq, hesP_eq]
              exact ih (some .rejected) hS
            · simp only [hqep, decide_false, Bool.false_eq_true, ↓reduceIte]
              let pos : SM.Pos := ⟨P.other, m, i'⟩
              have htriv_eq : esP.g.trivial (2 + Δcka) pos = esC.g.trivial (2 + Δcka) pos := eraseSt_trivial hS.g_eq (2 + Δcka) pos
              rw [show (⟨P.other, m, i'⟩ : SM.Pos) = pos from rfl, htriv_eq]
              by_cases htriv : esC.g.trivial (2 + Δcka) pos
              · let vR' := Function.update (Function.update (esC.g.st P).vR m (some (fs.initReceiver p.2))) m (some v')
                have hvRP : (esP.g.st P).vR = (esC.g.st P).vR := hS.vR_eq P
                have hstP_eq : (⟨P, (esP.g.st P.other).root, (esP.g.st P).vS,
                    Function.update (Function.update (esC.g.st P).vR m (some (fs.initReceiver p.2))) m (some v'),
                    γP', (esP.g.st P).curCkaMsg, m⟩ : VP Γ T (Option Sig) SS RS) =
                    { esP.g.st P with tcur := m, γ := γP', root := (esP.g.st P.other).root, vR := vR' } := by
                  simp [vR', hS.id_P P]
                have hstC_eq : ∀ g, (⟨P, (esC.g.st P.other).root, (esC.g.st P).vS,
                    Function.update (Function.update (esC.g.st P).vR m (some (fs.initReceiver p.2))) m (some v'),
                    g, (esC.g.st P).curCkaMsg, m⟩ : VP (Option Γ) T Sig SS RS) =
                    { esC.g.st P with tcur := m, γ := g, root := (esC.g.st P.other).root, vR := vR' } :=
                  fun _ => by simp [vR', hS.id_C P]
                simp only [htriv, ↓reduceIte, commitE, hvRP, run_liftH, StateT.run_bind,
                  StateT.run_modify, StateT.run_pure, simulateQ_bind, simulateQ_pure, pure_bind,
                  bind_assoc, hesC_eq, hesP_eq, hacc_upd, hstP_eq]
                by_cases hloc : localCKA mo Δcka (esC.g.epoch P) = true
                · have hloc_m : localCKA mo Δcka m = true := by
                    simp only [localCKA, Bool.or_eq_true, decide_eq_true_eq] at hloc ⊢
                    exact hloc.elim Or.inl fun h2 => Or.inr (by omega)
                  have hγC : (esC.g.st P).γ = some (esP.g.st P).γ := by rw [hS.γ_C P, hloc]; rfl
                  simp only [hγC, Option.isNone_some, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
                    Option.map_some, StateT.run_bind, StateT.run_pure, StateT.run_modify,
                    simulateQ_pure, pure_bind, hstC_eq,
                    show (cka.receive (esP.g.st P).γ Tm).1 = γP' from rfl]
                  have hacc := hS.accept_new P γP' vR' pos rfl hO_ep hS.b_C fun h => by simp [m, hloc_m] at h
                  have hloc_m' : localCKA mo Δcka (esC.g.epoch P + 1) = true := hloc_m
                  simp only [hloc_m', ↓reduceIte] at hacc
                  exact ih _ hacc
                · simp only [Bool.not_eq_true] at hloc
                  have hγC : (esC.g.st P).γ = none := by rw [hS.γ_C P, hloc]; rfl
                  obtain ⟨hsc_stP, hsc_epP⟩ := hS.cka_st P (Or.inl hloc)
                  obtain ⟨hsc_stO, hsc_epO⟩ := hS.cka_st P.other (Or.inr (by simpa using hloc))
                  have hcanR : sc.canReceive P = true := by simp [CKA.GameState.canReceive, hsc_epO, hsc_epP, hO_ep]
                  have hlast_eq : sc.lastMsg = some Tm := hlast hloc
                  have htL_none : mo.tL.isNone = false := by unfold localCKA at hloc; exact (Bool.or_eq_false_iff.mp hloc).1
                  have hlt_m : esC.g.epoch P < m := Nat.lt_succ_self _
                  let sc' := sc.afterReceive P γP'
                  have hγP'_eq : (cka.receive (esP.g.st P).γ Tm).1 = γP' := rfl
                  have hsq : ∀ (so : QueryImpl (unifSpec + CKA.spec Γ CCoins T I) (StateT SC ProbComp)) t,
                      simulateQ so (query t) = so t := fun _ _ => by simp [OracleSpec.query]
                  by_cases hfin : mo.tH + Δcka ≤ m
                  · have hloc_m : localCKA mo Δcka m = true := by simp [localCKA, hfin]
                    have hfin_sc : sc'.finished Δcka mo.tH P = true := by
                      simp [sc', CKA.GameState.finished, CKA.GameState.afterReceive, hsc_epP, hfin, m]
                    have hst_sc : sc'.st P = γP' := by simp [sc', CKA.GameState.afterReceive]
                    simp only [hγC, hS.tcur_C P, hlt_m, decide_true, Option.isNone_none,
                      Bool.and_self, ↓reduceIte, liftC, CKA.receiveQuery, CKA.corrQuery,
                      hsq, cImpl, QueryImpl.add_apply, CKA.oracleImpl, CKA.receiveImpl, CKA.corrImpl,
                      hcanR, hlast_eq, hsc_stP, hfin, hγP'_eq, show sc.afterReceive P γP' = sc' from rfl,
                      hfin_sc, hst_sc, Bool.not_true, Bool.false_eq_true, simulateQ_bind, simulateQ_pure,
                      StateT.run_lift, StateT.run_bind, StateT.run_get,
                      StateT.run_set, StateT.run_modify, StateT.run_pure, pure_bind, bind_assoc,
                      Bool.or_true, hstC_eq]
                    have hacc := hS.accept_new (sc' := sc') P γP' vR' pos rfl hO_ep hS.b_C fun h => by simp [m, hloc_m] at h
                    have hloc_m' : localCKA mo Δcka (esC.g.epoch P + 1) = true := hloc_m
                    simp only [hloc_m', ↓reduceIte] at hacc
                    exact ih _ hacc
                  · have hloc_m : localCKA mo Δcka m = false := by simp [localCKA, htL_none, hfin]
                    simp only [hγC, hS.tcur_C P, hlt_m, decide_true, Option.isNone_none,
                      Bool.and_self, ↓reduceIte, Option.map_none, liftC, CKA.receiveQuery, hsq, cImpl,
                      QueryImpl.add_apply, CKA.oracleImpl, CKA.receiveImpl, hcanR, hlast_eq, hsc_stP, hfin,
                      hγP'_eq, show sc.afterReceive P γP' = sc' from rfl, Bool.not_true,
                      Bool.false_eq_true, simulateQ_bind, simulateQ_pure,
                      StateT.run_lift, StateT.run_bind, StateT.run_get, StateT.run_set,
                      StateT.run_modify, StateT.run_pure, pure_bind, bind_assoc, hstC_eq]
                    have hacc := hS.accept_new (sc' := sc') P γP' vR' pos rfl hO_ep hS.b_C fun _ => by
                      simp [sc', CKA.GameState.afterReceive, Party.other_ne, hsc_epP, hsc_stO, hsc_epO, hO_ep]
                    have hloc_m' : localCKA mo Δcka (esC.g.epoch P + 1) = false := hloc_m
                    simp only [hloc_m', Bool.false_eq_true, ↓reduceIte] at hacc
                    exact ih _ hacc
              · simp only [htriv, Bool.false_eq_true, ↓reduceIte]
                by_cases hinj : (mo.cfg (M := M)).injectFull m
                · simp only [hinj, ↓reduceIte, StateT.run_bind, StateT.run_modify, StateT.run_pure,
                    simulateQ_pure, pure_bind, hesC_eq, hesP_eq]
                  exact ih (some .rejected) (hS.set_win_prf true sp.prf (Or.inl rfl))
                · simp only [hinj, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, simulateQ_pure, pure_bind, hesC_eq, hesP_eq]
                  exact ih (some .rejected) hS
        · have hle_ep : c'.1.1 ≤ esC.g.epoch P := by omega
          have hvRP : (esP.g.st P).vR c'.1.1 = (esC.g.st P).vR c'.1.1 := by rw [hS.vR_eq P]
          simp only [vRecv, hS.id_C P, hS.id_P P, hS.tcur_C P, hS.tcur_P P, hsend0, hle, hnew,
            decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, pure_bind, hvRP]
          cases hvR : (esC.g.st P).vR c'.1.1 with
          | none =>
            simp only [StateT.run_pure, simulateQ_pure, pure_bind, hesC_eq, hesP_eq]
            exact ih (some .rejected) hS
          | some v =>
            simp only [hooksCKA, hooksPRNG, pure_bind]
            cases hfs : fs.receive v c'.1 c'.2 with
            | none =>
              simp only [StateT.run_pure, simulateQ_pure, pure_bind, hesC_eq, hesP_eq]
              exact ih (some .rejected) hS
            | some vim =>
              rcases vim with ⟨v', i', m'⟩
              have heq_ep : r.pos.epoch = c'.1.1 := by rw [hhdr', ht1]
              simp only [heq_ep, bne_self_eq_false, Bool.or_false, StateT.run_pure, simulateQ_pure, pure_bind]
              by_cases hqep : qep + 1 < c'.1.1
              · simp only [hqep, decide_true, ↓reduceIte, StateT.run_pure, simulateQ_pure, pure_bind, hesC_eq, hesP_eq]
                exact ih (some .rejected) hS
              · simp only [hqep, decide_false, Bool.false_eq_true, ↓reduceIte]
                let pos : SM.Pos := ⟨P.other, c'.1.1, i'⟩
                have htriv_eq : esP.g.trivial (2 + Δcka) pos = esC.g.trivial (2 + Δcka) pos := eraseSt_trivial hS.g_eq (2 + Δcka) pos
                rw [show (⟨P.other, c'.1.1, i'⟩ : SM.Pos) = pos from rfl, htriv_eq]
                by_cases htriv : esC.g.trivial (2 + Δcka) pos
                · let vR' := Function.update (esC.g.st P).vR c'.1.1 (some v')
                  have hvR'_eq : Function.update (esP.g.st P).vR c'.1.1 (some v') = vR' := by simp [vR', hS.vR_eq P]
                  have hstC_eq : (⟨P, (esC.g.st P).root, (esC.g.st P).vS,
                      Function.update (esC.g.st P).vR c'.1.1 (some v'), (esC.g.st P).γ,
                      (esC.g.st P).curCkaMsg, esC.g.epoch P⟩ : VP (Option Γ) T Sig SS RS) =
                      { esC.g.st P with vR := vR' } := by simp [vR', hS.id_C P, hS.tcur_C P]
                  have hstP_eq : (⟨P, (esP.g.st P).root, (esP.g.st P).vS, vR', (esP.g.st P).γ,
                      (esP.g.st P).curCkaMsg, esC.g.epoch P⟩ : VP Γ T (Option Sig) SS RS) =
                      { esP.g.st P with vR := vR' } := by simp [hS.id_P P, hS.tcur_P P]
                  simp only [htriv, ↓reduceIte, commitE, run_liftH, hS.tcur_C P, lt_irrefl,
                    decide_false, Bool.false_and, Bool.false_eq_true, hvR'_eq, StateT.run_bind,
                    StateT.run_modify, StateT.run_pure, simulateQ_pure, pure_bind,
                    bind_assoc, hesC_eq, hesP_eq, hacc_upd, hstP_eq]
                  rw [hstC_eq]
                  exact ih _ (hS.accept_old P vR' pos hle_ep)
                · simp only [htriv, Bool.false_eq_true, ↓reduceIte]
                  by_cases hinj : (mo.cfg (M := M)).injectFull c'.1.1
                  · simp only [hinj, ↓reduceIte, StateT.run_bind, StateT.run_modify, StateT.run_pure,
                      simulateQ_pure, pure_bind, hesC_eq, hesP_eq]
                    exact ih (some .rejected) (hS.set_win_prf true sp.prf (Or.inl rfl))
                  · simp only [hinj, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, simulateQ_pure, pure_bind, hesC_eq, hesP_eq]
                    exact ih (some .rejected) hS

private theorem runLDF_le_runRDF (mo : Mode) (hauth : mo.auth = true)
    (hvalid : SM.lastLeakGuessAdmissible (2 + Δcka) mo.tL mo.tStar = true)
    (oa : SCDF Bool) {esC : ESC} {sc : SC} {esP : ESP} {sp : SP} (hS : Sync prng Δcka mo esC sc esP sp) :
    𝒟[runLDF cka prng fs Δcka qep mo oa esC sc] {true} ≤
      𝒟[runRDF cka prng fs Δcka qep mo oa esP sp] {true} := by
  induction oa using OracleComp.inductionOn generalizing esC sc esP sp with
  | pure _ => rw [runLDF_pure, runRDF_pure, hS.authOut_eq]
  | query_bind q k ih =>
    rw [runLDF_query_bind, runRDF_query_bind]
    have hab : ∀ {u} {esC' : ESC} {sc' : SC} (rhs : ℝ≥0∞), esC'.abort = true →
        𝒟[runLDF cka prng fs Δcka qep mo (k u) esC' sc'] {true} ≤ rhs :=
      fun _ h => by rw [runLDF_abort cka prng fs Δcka qep mo _ h]; simp
    rcases q with n | (((((⟨P, m_msg, r⟩ | q_ch) | ⟨P, c⟩) | q_inj) | P) | ⟨P, c, c'⟩)
    · exact step_coinsE_le cka prng fs Δcka qep mo n (fun u => runLDF cka prng fs Δcka qep mo (k u))
        (fun u => runRDF cka prng fs Δcka qep mo (k u)) hS @ih
    · exact step_transmitE_le cka prng fs Δcka qep mo hvalid P m_msg r
        (fun u => runLDF cka prng fs Δcka qep mo (k u)) (fun u => runRDF cka prng fs Δcka qep mo (k u))
        (fun rhs h => hab rhs h) hS @ih
    · exact step_challE_le cka prng fs Δcka qep mo hauth q_ch
        (fun u => runLDF cka prng fs Δcka qep mo (k u)) (fun u => runRDF cka prng fs Δcka qep mo (k u)) hS @ih
    · exact step_deliverE_le cka prng fs Δcka qep mo hauth P c
        (fun u => runLDF cka prng fs Δcka qep mo (k u)) (fun u => runRDF cka prng fs Δcka qep mo (k u)) hS @ih
    · exact step_injectE_le cka prng fs Δcka qep mo hauth q_inj
        (fun u => runLDF cka prng fs Δcka qep mo (k u)) (fun u => runRDF cka prng fs Δcka qep mo (k u))
        (fun rhs h => hab rhs h) hS @ih
    · exact step_corrE_le cka prng fs Δcka qep mo hauth P
        (fun u => runLDF cka prng fs Δcka qep mo (k u)) (fun u => runRDF cka prng fs Δcka qep mo (k u))
        (fun rhs h => hab rhs h) hS @ih
    · exact step_deliverForgeE_DF_le_gen cka prng fs Δcka qep mo hauth P c c'
        (fun u => runLDF cka prng fs Δcka qep mo (k u)) (fun u => runRDF cka prng fs Δcka qep mo (k u)) hS @ih

/-- Lemma 10 for `DeliverForge`: with a uniform CKA key in epoch `t_heal`, the simulation of
`redCKAAuthDF` is bounded by that of `redPRNGAuthDF` with the real root RNG. -/
theorem lemma10_df (_hc : cka.Correct) (tL : Option ℕ) (t : ℕ)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    𝒟[CKA.branch cka Δcka (healEpoch tL) true
        (redCKAAuthDF cka prng fs lam Δcka qep tL t A)] {true} ≤
      𝒟[PRFPRNG.branch prng false (redPRNGAuthDF cka prng fs lam Δcka qep tL t A)] {true} := by
  by_cases hvg : SM.lastLeakGuessAdmissible (2 + Δcka) tL t = true
  · cases htL : tL with
    | none =>
      subst htL
      have hL : CKA.branch cka Δcka (healEpoch none) true (redCKAAuthDF cka prng fs lam Δcka qep none t A) =
          ($ᵗ KC >>= fun kc_ext => $ᵗ KR >>= fun kr => $ᵗ KC >>= fun kc =>
            runLDF cka prng fs Δcka qep ⟨true, none, t⟩ A (initES_C cka prng fs lam none kr kc)
              (CKA.initState cka kc_ext true)) := by
        unfold CKA.branch redCKAAuthDF authSimDF engRunDF initCKA runLDF initES_C
        simp only [cImpl, Mode.tH, Mode.policy, StateT.run'_eq, StateT.run_lift, StateT.run_bind,
          StateT.run_pure, simulateQ_bind, simulateQ_pure, simulateQ_sampleT_run,
          map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]; rfl
      have hnone : ∀ (fES : KR → KC → ESP) (fSP : KR → SP),
          PRFPRNG.branch prng false (redPRNGAuthDF cka prng fs lam Δcka qep none t A) =
            ($ᵗ KR >>= fun kr => $ᵗ KC >>= fun kc =>
              runRDF cka prng fs Δcka qep ⟨true, none, t⟩ A (fES kr kc) (fSP kr)) →
          (∀ kc_ext kr kc, Sync prng Δcka ⟨true, none, t⟩
            (initES_C cka prng fs lam none kr kc) (CKA.initState cka kc_ext true) (fES kr kc) (fSP kr)) →
          𝒟[CKA.branch cka Δcka (healEpoch none) true (redCKAAuthDF cka prng fs lam Δcka qep none t A)] {true} ≤
            𝒟[PRFPRNG.branch prng false (redPRNGAuthDF cka prng fs lam Δcka qep none t A)] {true} :=
        fun fES fSP hR hsync => by
          rw [hL, hR]; conv_rhs => rw [← OracleComp.evalDist_bind_const ($ᵗ KC)]
          refine OracleComp.evalDist_bind_apply_mono_of_support _ _ _ (MeasurableSet.singleton true) fun kc_ext _ =>
            OracleComp.evalDist_bind_apply_mono_of_support _ _ _ (MeasurableSet.singleton true) fun kr _ =>
              OracleComp.evalDist_bind_apply_mono_of_support _ _ _ (MeasurableSet.singleton true) fun kc _ =>
                runLDF_le_runRDF cka prng fs Δcka qep ⟨true, none, t⟩ rfl hvg A (hsync kc_ext kr kc)
      rcases Nat.eq_zero_or_pos t with rfl | ht
      · exact hnone (fun kr kc => initES_P cka prng fs lam (some (prng.up (prng.init kr) lam).1) kr kc)
          (initSP_zero prng)
          (by unfold PRFPRNG.branch redPRNGAuthDF authSimDF engRunDF runRDF initES_P
              simp only [pImpl, Mode.policy, StateT.run'_eq, StateT.run_bind, simulateQ_bind,
                initPRNG_run_none_zero cka prng fs lam, map_eq_bind_pure_comp, bind_assoc, pure_bind,
                simulateQ_pure, StateT.run_pure, Function.comp_apply]; rfl)
          (fun kc_ext kr kc => sync_init_none_zero cka prng fs lam Δcka kr kc kc_ext)
      · exact hnone (fun kr kc => initES_P cka prng fs lam none kr kc) (initSP prng lam none)
          (by unfold PRFPRNG.branch redPRNGAuthDF authSimDF engRunDF runRDF initES_P
              simp only [pImpl, Mode.policy, StateT.run'_eq, StateT.run_bind, simulateQ_bind,
                initPRNG_run_none_pos cka prng fs lam t ht, map_eq_bind_pure_comp, bind_assoc, pure_bind,
                simulateQ_pure, StateT.run_pure, Function.comp_apply]; rfl)
          (fun kc_ext kr kc => sync_init_none_pos cka prng fs lam Δcka t ht kr kc kc_ext)
    | some l =>
      subst htL
      have hL : CKA.branch cka Δcka (healEpoch (some l)) true (redCKAAuthDF cka prng fs lam Δcka qep (some l) t A) =
          ($ᵗ KC >>= fun kc => $ᵗ KR >>= fun kr =>
            runLDF cka prng fs Δcka qep ⟨true, some l, t⟩ A (initES_C cka prng fs lam (some l) kr kc)
              (CKA.initState cka kc true)) := by
        unfold CKA.branch redCKAAuthDF authSimDF engRunDF initCKA runLDF initES_C
        simp only [cImpl, Mode.tH, Mode.policy, StateT.run'_eq, StateT.run_lift, StateT.run_bind,
          StateT.run_pure, simulateQ_bind, simulateQ_pure, simulateQ_sampleT_run,
          map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]; rfl
      have hR : PRFPRNG.branch prng false (redPRNGAuthDF cka prng fs lam Δcka qep (some l) t A) =
          ($ᵗ KR >>= fun kr => $ᵗ KC >>= fun kc =>
            runRDF cka prng fs Δcka qep ⟨true, some l, t⟩ A
              (initES_P cka prng fs lam (some (prng.up (prng.init kr) lam).1) kr kc) (initSP prng lam (some l) kr)) := by
        unfold PRFPRNG.branch redPRNGAuthDF authSimDF engRunDF runRDF initES_P
        simp only [pImpl, Mode.policy, StateT.run'_eq, StateT.run_bind, simulateQ_bind,
          initPRNG_run_some cka prng fs lam Δcka l t hvg, map_eq_bind_pure_comp, bind_assoc,
          pure_bind, simulateQ_pure, StateT.run_pure, Function.comp_apply]; rfl
      rw [hL, hR, OracleComp.evalDist_bind_bind_swap ($ᵗ KR) ($ᵗ KC)]
      exact OracleComp.evalDist_bind_apply_mono_of_support _ _ _ (MeasurableSet.singleton true) fun kc _ =>
        OracleComp.evalDist_bind_apply_mono_of_support _ _ _ (MeasurableSet.singleton true) fun kr _ =>
          runLDF_le_runRDF cka prng fs Δcka qep ⟨true, some l, t⟩ rfl hvg A
            (sync_init_some cka prng fs lam Δcka l t hvg kr kc)
  · have hvg_f : SM.lastLeakGuessAdmissible (2 + Δcka) tL t = false := Bool.eq_false_iff.mpr hvg
    have hred : redCKAAuthDF cka prng fs lam Δcka qep tL t A =
        (engRunDF (hooksCKA cka prng fs Δcka ⟨true, tL, t⟩) (2 + Δcka) qep fs.maxSkip
          (Config.auth t) ⟨true, tL, t⟩ (initCKA cka prng fs lam ⟨true, tL, t⟩) {} false A >>=
          fun _ => pure false) := by
      dsimp only [redCKAAuthDF, authSimDF]; congr 1; funext r
      cases r with
      | none => rfl
      | some p => exact congrArg pure (authOut_of_validGuess_false (2 + Δcka) ⟨true, tL, t⟩ hvg_f p.2)
    have hbranch : 𝒟[CKA.branch cka Δcka (healEpoch tL) true
        (redCKAAuthDF cka prng fs lam Δcka qep tL t A)] = 𝒟[(pure false : ProbComp Bool)] := by
      unfold CKA.branch; rw [hred]
      simp only [StateT.run'_eq, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
        map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
      exact evalDist_bind_false_of_support ($ᵗ KC) _ fun _ _ => OracleComp.evalDist_bind_const _ _
    rw [hbranch]; simp

end AuthL10DF

end CryptoGames.SM.Construction.DeliverForge

