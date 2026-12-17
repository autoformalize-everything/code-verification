/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgeBucketPRNGDefs -- proof-setup: allow-public-import
import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperCKA
import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperFS
import Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGCommon
import Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthHop2aStep
import ProofLib.Solvers
import VCVio.OracleComp.EvalDist.Measure

/-!
# Hop-2 Base (`t = healEpoch tL`) for `(tL, par)` Bucket `DeliverForge` PRNG Hybrid

Thin instantiation of `BucketPRNGAuthHop2aStep`'s shared `SyncBaseGen` / `BaseHooksSpec` engine
for the 6-oracle paper `DeliverForge` bucket engine (`redCKAAuthDFPaperBucket` vs
`redPRNGAuthDFPaperBucketHybrid` at `t = healEpoch tL`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

public section

open OracleSpec OracleComp ENNReal MeasureTheory
open CryptoGames CryptoGames.CKA CryptoGames.PRFPRNG CryptoGames.FSAEAD CryptoGames.SM
open CryptoGames.SM.Engine CryptoGames.SM.Construction
open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGCommon
  (twoLayer_sync_le healEpoch_none_eq healEpoch_some_eq)
open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthHop2aStep
  (BaseStOps localCKA_tH_lt esPGen_mk_abort_false SyncBaseGen StepRelBaseGen BaseHooksSpec
   hooksCKABucketGen run_commitE_hkC_old run_commitE_hkP_gen run_commitE_CKABucket_new
   vRecv_base_gen leComp_deliverE_base_gen leComp_injectE_base_gen
   leComp_corrRaw_base_gen leComp_transmitRaw_base_gen base_branch_le_of_run)

namespace CryptoGames.SM.Construction.DeliverForge

section BaseCoupling

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

local macro "run_simp" "[" xs:Lean.Parser.Tactic.simpLemma,* "]"
    loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [StateT.run_bind, StateT.run_pure, StateT.run_get, StateT.run_modify,
    StateT.run_set, simulateQ_bind, simulateQ_pure, pure_bind, bind_assoc,
    Bool.false_eq_true, ↓reduceIte, $xs,*] $(loc)?)

variable {KC Γ CCoins T I KR Sig K SS RS M E : Type}

local notation "EsC" => AuthL10.EStateC Γ T Sig SS RS M E I
local notation "EsB" =>
  EState (VP Γ T (Option Sig) SS RS) M (Header T × E) (PRNGBucketState T Sig K I)
local notation "CKAGs" => CKA.GameState Γ T
local notation "PRNGGs" => PRFPRNG.GameState Sig I K
local notation "SMSpec" => unifSpec + SM.specDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E)

/-! ### 1. `DeliverForge` Base State Ops & Hooks Instantiation -/

private def dfBaseOps (tL : Option ℕ) : BaseStOps (PRNGBucketState T Sig K I) T Sig K I where
  cache := PRNGBucketState.cache
  corrRoot := PRNGBucketState.corrRoot
  updCache h e v := { h with cache := Function.update h.cache e v }
  extraInv h := ∀ e, h.lc = some e → healEpoch tL ≤ e
  cache_updCache _ _ _ := rfl
  corrRoot_updCache _ _ _ := rfl
  extraInv_updCache _ _ _ hlc := hlc

private def startSendBBucket_body [DecidableEq I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka : ℕ) (tL : Option ℕ) (par : Bool)
    (m : ℕ) (pl : Bool) (γ : Γ) (σv : Option Sig) (coins : CCoins) :
    HM (PRFPRNG.spec Sig I K) (PRNGBucketState T Sig K I) (Option (Γ × T × Option Sig × SS)) := do
  let c := cka.send γ coins
  match ← rootPRNGBucketHybrid prng (3 + Δcka) tL par (healEpoch tL) m pl c.2.2 σv with
  | none => return none
  | some (σ', kVal) =>
    modify fun s => { s with cache := Function.update s.cache m (some (c.2.1, σ', kVal)) }
    return some (c.1, c.2.1, σ', fs.initSender kVal)

private def preLcSend (tL : Option ℕ) (m : ℕ) (pl : Bool) (h : PRNGBucketState T Sig K I) :
    PRNGBucketState T Sig K I :=
  if pl && h.lc.isNone && decide (healEpoch tL < m) then { h with lc := some (m - 1) } else h

private def dfBaseHooksSpec [DecidableEq T] [DecidableEq I]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep : ℕ) (tL : Option ℕ) (par : Bool) :
    BaseHooksSpec (M := M) (E := E) (dfBaseOps tL) cka prng fs Δcka qep tL
      (inStage2Bucket Δcka tL par)
      (hooksPRNGBucketHybrid cka prng fs Δcka qep tL par (healEpoch tL)) where
  hkP_fsSend _ _ _ _ _ _ _ := rfl
  hkP_fsRecv _ _ _ _ _ _ _ := rfl
  hkP_commit _ _ _ _ := rfl
  hkP_startRecv_honest _ _ _ _ _ _ _ _ _ hc hσc := by
    dsimp only [dfBaseOps] at hc; rcases hσc with ⟨σ, rfl⟩
    simp [hooksPRNGBucketHybrid, hooksPRNGBucketHybridGen, resolveCorrRoot, hc,
      StateT.run_bind, StateT.run_get, StateT.run_pure]
  hkP_startRecv_miss_acc _ _ ep _ _ Tn h hc hleP hvg hloc := by
    dsimp only [dfBaseOps] at hc
    have hguard_eq : (lastLeakGuessAdmissible (3 + Δcka) tL (ep + 1) && (partyPar (Party.senderOf (ep + 1)) == par)) =
        inStage2Bucket Δcka tL par (ep + 1) := rfl
    have hnq : ¬ (qep + 1 < ep + 1) := by bound_solve
    have hgt := localCKA_tH_lt hloc
    have hnot_eq : ¬ (tL.isSome = true ∧ ep + 1 = healEpoch tL) := fun _ => by bound_solve
    rcases hcm : h.cache (ep + 1) with _ | ⟨Tc, σc, kVal⟩
    · run_simp [hooksPRNGBucketHybrid, hooksPRNGBucketHybridGen, hcm, hguard_eq, resolveCorrRoot]
      simp [hvg, hnq, hgt, hnot_eq]
    · have hne : Tc ≠ Tn := fun heq => hc σc kVal (heq ▸ hcm)
      run_simp [hooksPRNGBucketHybrid, hooksPRNGBucketHybridGen, hcm, hne, hguard_eq, resolveCorrRoot]
      simp [hvg, hnq, hgt, hnot_eq]
  hkP_startRecv_miss_rej _ _ ep _ _ Tn h hc hvg := by
    dsimp only [dfBaseOps] at hc
    have hguard_eq : (lastLeakGuessAdmissible (3 + Δcka) tL (ep + 1) && (partyPar (Party.senderOf (ep + 1)) == par)) =
        inStage2Bucket Δcka tL par (ep + 1) := rfl
    rcases hcm : h.cache (ep + 1) with _ | ⟨Tc, σc, kVal⟩
    · run_simp [hooksPRNGBucketHybrid, hooksPRNGBucketHybridGen, hcm, hguard_eq, resolveCorrRoot]
      simp [hvg]
    · have hne : Tc ≠ Tn := fun heq => hc σc kVal (heq ▸ hcm)
      run_simp [hooksPRNGBucketHybrid, hooksPRNGBucketHybridGen, hcm, hne, hguard_eq, resolveCorrRoot]
      simp [hvg]
  hkP_reveal ctx _ vp σ h hroot hlc := by
    dsimp only [dfBaseOps] at hlc ⊢
    let h1 := if !(vp.tcur < healEpoch tL) && h.corrRoot.isNone then
      { h with corrRoot := some (vp.tcur, σ) } else h
    let h' := if !(postLeak tL ctx) && h.lc.isNone && !(vp.tcur < healEpoch tL) then
      { h1 with lc := some vp.tcur } else h1
    refine ⟨h', ?_, ?_, ?_, ?_⟩
    · dsimp only [hooksPRNGBucketHybrid, hooksPRNGBucketHybridGen, h', h1]
      rw [hroot]; dsimp only [resolveCorrRoot]; run_simp []
      split_ifs <;> run_simp [StateT.run_map, map_pure]
    · dsimp only [h', h1]; split_ifs <;> rfl
    · intro hlt; dsimp only [h', h1]; simp [hlt]
    · intro e he; dsimp only [h'] at he
      split_ifs at he with hc
      · simp only [Option.some.injEq] at he; subst he
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hc
        exact Nat.le_of_not_lt hc.2
      · have hlc1 : h1.lc = h.lc := by dsimp only [h1]; split_ifs <;> rfl
        rw [hlc1] at he; exact hlc e he
  preSend := preLcSend tL
  preSend_props m pl h hlc := by
    dsimp only [dfBaseOps] at hlc ⊢; unfold preLcSend; split_ifs with hc
    · refine ⟨rfl, rfl, fun e he => ?_⟩
      simp only [Option.some.injEq] at he
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; bound_solve
    · exact ⟨rfl, rfl, hlc⟩
  startSendBody := startSendBBucket_body cka prng fs Δcka tL par
  hkP_startSend_some ctx _ _ _ _ _ _ := by
    dsimp only [hooksPRNGBucketHybrid, hooksPRNGBucketHybridGen, startSendBBucket_body, preLcSend,
      Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.postLeak, postLeak]
    cases ctx.tL <;> run_simp [StateT.run_bind, StateT.run_modify] <;>
      split_ifs with hc <;> run_simp [hc, StateT.run_bind, StateT.run_modify] <;> rfl
  hkP_startSend_none ctx P m γ σv h sp := by
    have hpre : (((hooksPRNGBucketHybrid cka prng fs Δcka qep tL par (healEpoch tL)).startSend
        ctx P m γ σv none).run h) =
        ((StateT.lift (sampleT CCoins) >>= fun coins =>
          startSendBBucket_body cka prng fs Δcka tL par m
            (Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.postLeak tL ctx) γ σv coins).run
            (preLcSend tL m (Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.postLeak tL ctx) h)) := by
      dsimp only [hooksPRNGBucketHybrid, hooksPRNGBucketHybridGen, startSendBBucket_body, preLcSend,
        Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs.postLeak, postLeak]
      cases ctx.tL <;> run_simp [StateT.run_bind, StateT.run_modify, StateT.run_lift, map_eq_bind_pure_comp] <;>
        split_ifs with hc <;>
        run_simp [hc, StateT.run_bind, StateT.run_modify, StateT.run_lift, map_eq_bind_pure_comp] <;> rfl
    rw [hpre]
    have hsamp : simulateQ (AuthL10.pImpl prng) (sampleT CCoins) =
        StateT.lift ($ᵗ CCoins : ProbComp CCoins) :=
      AuthL10.simulateQ_liftM_unif (PRFPRNG.oracleImpl prng) ($ᵗ CCoins)
    run_simp [StateT.run_lift, hsamp, map_eq_bind_pure_comp]
  startSendBody_gt _ _ _ _ _ _ _ hgt := by
    run_simp [startSendBBucket_body, rootPRNGBucketHybrid, resolveCorrRoot, dfBaseOps, hgt]
  startSendBody_lt m _ _ _ _ _ _ hlt hpl hcr hσ hb hcorr hprng hprf := by
    dsimp only [dfBaseOps] at hcr
    have hgt : ¬ (healEpoch tL < m) := by bound_solve
    have hne : m ≠ healEpoch tL := by bound_solve
    simp [startSendBBucket_body, rootPRNGBucketHybrid, resolveCorrRoot, dfBaseOps, hgt, hne, hlt,
      hpl, hcr, liftPBucket, PRFPRNG.processQuery, PRFPRNG.corrQuery, AuthL10.pImpl,
      PRFPRNG.oracleImpl, PRFPRNG.processImpl, PRFPRNG.corrImpl, PRFPRNG.samIfNec,
      hb, hcorr, hprng, hprf, hσ, StateT.lift, simulateQ_bind, simulateQ_query, simulateQ_pure,
      map_eq_bind_pure_comp, StateT.run_bind, StateT.run_get, StateT.run_pure, StateT.run_modify]
  startSendBody_eq m _ _ _ _ _ _ htL heq hpl hcr hσ hb hcorr hprng hprf := by
    dsimp only [dfBaseOps] at hcr
    have hgt : ¬ (healEpoch tL < m) := by bound_solve
    simp [startSendBBucket_body, rootPRNGBucketHybrid, resolveCorrRoot, dfBaseOps, hgt, heq, htL,
      hpl, hcr, liftPBucket, PRFPRNG.challPrngQuery, PRFPRNG.corrQuery, AuthL10.pImpl,
      PRFPRNG.oracleImpl, PRFPRNG.challPrngImpl, PRFPRNG.corrImpl, PRFPRNG.samIfNec, PRFPRNG.up,
      hb, hcorr, hprng, hprf, hσ, StateT.lift, simulateQ_bind, simulateQ_query, simulateQ_pure,
      map_eq_bind_pure_comp, StateT.run_bind, StateT.run_get, StateT.run_pure, StateT.run_modify,
      bind_assoc]

/-! ### 2. `deliverForgeE` Step, 6-Oracle Dispatcher & Two-Layer Bridge -/

section Steps

variable [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
  [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I] [SampleableType K]
  (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
  (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep : ℕ) (tL : Option ℕ) (par : Bool)

local notation "hkC" => hooksCKABucket cka prng fs Δcka tL par
local notation "hkB" => hooksPRNGBucketHybrid cka prng fs Δcka qep tL par (healEpoch tL)
local notation "cfg" => (bucketAuthCfg Δcka tL par : SM.Config M)
local notation "cImpl" => AuthL10.cImpl cka Δcka (healEpoch tL)
local notation "pImpl" => AuthL10.pImpl prng

private theorem leComp_deliverForgeE_base_sync (df : Party × (Header T × E) × (Header T × E))
    {esC : EsC} {sc : CKAGs} {esB : EsB} {sp : PRNGGs}
    (hSB : SyncBaseGen (dfBaseOps tL) prng Δcka qep tL esC sc esB sp) :
    AuthL11.LeComp (StepRelBaseGen (dfBaseOps tL) prng Δcka qep tL)
      ((simulateQ cImpl ((deliverForgeE hkC (2 + Δcka) qep cfg df).run esC)).run sc)
      ((simulateQ pImpl ((deliverForgeE hkB (2 + Δcka) qep cfg df).run esB)).run sp) := by
  let hSpec := dfBaseHooksSpec (M := M) (E := E) cka prng fs Δcka qep tL par
  have hhkC : hkC = hooksCKABucketGen cka prng fs Δcka tL (inStage2Bucket Δcka tL par) := rfl
  rw [hhkC]
  rcases df with ⟨P, c, c'⟩
  have hS := hSB.sync; have hg_eq : AuthL10.eraseSt esB.g = AuthL10.eraseSt esC.g := hS.g_eq
  have habC := hS.abort_C; have habB : esB.abort = false := hS.abort_P
  have hwin := AuthL10.eraseSt_win hg_eq
  have htrans_c := AuthL10.eraseSt_inTransit hg_eq P.other c
  have htrans_c' := AuthL10.eraseSt_inTransit hg_eq P.other c'
  have hcomp := AuthL10.eraseSt_comp hg_eq
  have hesC := AuthL10.estate_mk_abort_false habC; have hesB := esPGen_mk_abort_false habB
  by_cases hwin0 : esC.g.win = true
  · run_simp [deliverForgeE, habC, habB, hwin, hwin0, Bool.or_true]
    exact AuthL11.LeComp.pure (Or.inr ⟨rfl, hSB⟩)
  · simp only [Bool.not_eq_true] at hwin0
    cases hr : esC.g.inTransit P.other c with
    | none =>
      run_simp [deliverForgeE, habC, habB, hwin, hwin0, htrans_c, hr, Bool.or_self]
      exact AuthL11.LeComp.pure (Or.inr ⟨rfl, hSB⟩)
    | some r =>
      by_cases hguard : ((esC.g.inTransit P.other c').isSome || esC.g.comp.contains r.pos || c.1 != c'.1) = true
      · run_simp [deliverForgeE, habC, habB, hwin, hwin0, htrans_c, hr, htrans_c', hcomp, hguard, Bool.or_self]
        exact AuthL11.LeComp.pure (Or.inr ⟨rfl, hSB⟩)
      · have hhdr : c.1 = c'.1 := by
          simp only [Bool.not_eq_true, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hguard; exact hguard.2
        obtain ⟨hmem, hsender, hct⟩ := AuthL10.inTransit_some_props hr
        obtain ⟨ht1, hsend_o, _, _⟩ := hS.trans_inv r hmem
        have hr_ep_c' : r.pos.epoch = c'.1.1 := by rw [← hhdr, ← hct, ht1]
        have hqep_le : esC.g.epoch P ≤ qep := hSB.epoch_le_qep P
        rcases vRecv_base_gen hSpec hSB P c' none with
          ⟨hvrC, hvrB⟩ | hvrAb | ⟨v', i', m', hle_ep, hvrC, hvrB⟩ |
          ⟨Tn, γC', σC', γB', σB', vR', i', m', hnew, hTn, hvrC, hvrB, hhon⟩
        · run_simp [deliverForgeE, habC, habB, hwin, hwin0, htrans_c, hr, htrans_c', hcomp, hguard,
            Bool.or_self, AuthL11.run_liftH, hvrC, hvrB, hesC, hesB]
          exact AuthL11.LeComp.pure (Or.inr ⟨rfl, hSB⟩)
        · run_simp [deliverForgeE, abortE, habC, hwin0, hr, hguard, Bool.or_self, AuthL11.run_liftH,
            hvrAb, hesC]
          exact AuthL11.LeComp.pure_left _ _ fun _ _ => Or.inl rfl
        · have hno_rej : (decide (qep + 1 < c'.1.1) || (c'.1.1 != r.pos.epoch)) = false := by
            simp [hr_ep_c', show ¬ (qep + 1 < c'.1.1) by bound_solve]
          let pos : SM.Pos := ⟨P.other, c'.1.1, i'⟩
          have htriv_eq := AuthL10.eraseSt_trivial hg_eq (2 + Δcka) pos
          run_simp [deliverForgeE, habC, habB, hwin, hwin0, htrans_c, hr, htrans_c', hcomp, hguard,
            Bool.or_self, AuthL11.run_liftH, hvrC, hvrB, hno_rej, hesC, hesB]
          by_cases htriv : esC.g.trivial (2 + Δcka) pos = true
          · dsimp only [pos] at htriv htriv_eq
            run_simp [htriv_eq, htriv, run_commitE_hkC_old, run_commitE_hkP_gen hSpec]
            exact AuthL11.LeComp.pure (Or.inr ⟨rfl, by simpa only [habC, habB] using hSB.accept_old P _ pos hle_ep⟩)
          · simp only [Bool.not_eq_true] at htriv; dsimp only [pos] at htriv htriv_eq
            run_simp [htriv_eq, htriv]; split_ifs
            · exact AuthL11.LeComp.pure (Or.inr ⟨rfl, hSB.set_win⟩)
            · exact AuthL11.LeComp.pure (Or.inr ⟨rfl, hSB⟩)
        · have hno_rej : (decide (qep + 1 < c'.1.1) || (c'.1.1 != r.pos.epoch)) = false := by
            simp [hr_ep_c', show ¬ (qep + 1 < c'.1.1) by bound_solve]
          let pos : SM.Pos := ⟨P.other, c'.1.1, i'⟩
          have htriv_eq := AuthL10.eraseSt_trivial hg_eq (2 + Δcka) pos
          run_simp [deliverForgeE, habC, habB, hwin, hwin0, htrans_c, hr, htrans_c', hcomp, hguard,
            Bool.or_self, AuthL11.run_liftH, hvrC, hvrB, hno_rej, hesC, hesB]
          by_cases htriv : esC.g.trivial (2 + Δcka) pos = true
          · dsimp only [pos] at htriv htriv_eq
            have hnew_c : c.1.1 = esC.g.epoch P + 1 := by rw [hhdr, hnew]
            obtain ⟨hr_ep, _, _, hO_ep, _, Tm, Im, hct2, hcC, _, hSroot, _, hlast⟩ :=
              hS.deliver_new_info hr hnew_c
            rw [hhdr, hTn] at hct2; cases hct2; obtain ⟨rfl, rfl, rfl, rfl⟩ := hhon Im hcC
            have hsend_other : Party.senderOf (esC.g.epoch P + 1) = P.other := by
              have hso : P.other.sendsIn (esC.g.epoch P + 1) = true := by rw [← hr_ep, ← hsender]; exact hsend_o
              cases P <;> simp [Party.sendsIn, Party.senderOf, Party.other] at hso ⊢ <;> bound_solve
            obtain ⟨sc', hcommitC, hS'⟩ :=
              run_commitE_CKABucket_new cka fs (inStage2Bucket Δcka tL par) hS P Tn vR' pos hnew hO_ep hlast
            have hpos_qep : (⟨P.other, esC.g.epoch P + 1, i'⟩ : SM.Pos).epoch ≤ qep := by
              dsimp only; rw [← hO_ep]; exact hSB.epoch_le_qep P.other
            run_simp [htriv_eq, htriv]; dsimp only [pos] at hcommitC hS'
            rw [hnew] at hcommitC hS' ⊢; rw [← hSroot, hcommitC]
            run_simp [run_commitE_hkP_gen hSpec, hsend_other]
            exact AuthL11.LeComp.pure (Or.inr ⟨rfl,
              by simpa only [habC, habB] using hSB.accept_new_of_sync hpos_qep hS'⟩)
          · simp only [Bool.not_eq_true] at htriv; dsimp only [pos] at htriv htriv_eq
            run_simp [htriv_eq, htriv]; split_ifs
            · exact AuthL11.LeComp.pure (Or.inr ⟨rfl, hSB.set_win⟩)
            · exact AuthL11.LeComp.pure (Or.inr ⟨rfl, hSB⟩)

private theorem leComp_implEDFPaperBucketRaw_base (q : (SMSpec).Domain)
    {esC : EsC} {sc : CKAGs} {esB : EsB} {sp : PRNGGs}
    (hSB : SyncBaseGen (dfBaseOps tL) prng Δcka qep tL esC sc esB sp) :
    AuthL11.LeComp (StepRelBaseGen (dfBaseOps tL) prng Δcka qep tL)
      ((simulateQ cImpl ((implEDFPaperBucketRaw hkC (2 + Δcka) qep fs.maxSkip cfg q).run esC)).run sc)
      ((simulateQ pImpl ((implEDFPaperBucketRaw hkB (2 + Δcka) qep fs.maxSkip cfg q).run esB)).run sp) := by
  let hSpec := dfBaseHooksSpec (M := M) (E := E) cka prng fs Δcka qep tL par
  rcases q with n | (((((arg | arg) | arg) | arg) | P) | df)
  · simp [implEDFPaperBucketRaw, coinsE, AuthL10.cImpl, AuthL10.pImpl, StateT.run_lift,
      simulateQ_bind, simulateQ_query, map_eq_bind_pure_comp, bind_assoc]
    exact AuthL11.LeComp.sample_bind _ fun _ _ => AuthL11.LeComp.pure (Or.inr ⟨rfl, hSB⟩)
  · exact leComp_transmitRaw_base_gen hSpec arg hSB
  · run_simp [implEDFPaperBucketRaw, QueryImpl.add_apply, challEBucket]
    exact AuthL11.LeComp.pure (Or.inr ⟨rfl, hSB⟩)
  · exact leComp_deliverE_base_gen hSpec cfg rfl arg hSB
  · exact leComp_injectE_base_gen hSpec cfg arg hSB
  · exact leComp_corrRaw_base_gen hSpec SM.GameState.corrAllowedPaper SM.GameState.corrAllowedPaper
      P hSB (AuthL11.eraseSt_corrAllowedPaper (show AuthL10.eraseSt esB.g = AuthL10.eraseSt esC.g from hSB.sync.g_eq) P)
  · exact leComp_deliverForgeE_base_sync cka prng fs Δcka qep tL par df hSB

private theorem deadStep_dfBase (q : (SMSpec).Domain) (stC : EsC × Option ℕ) (sc : CKAGs)
    (hab : stC.1.abort = true) :
    ∀ r ∈ support ((simulateQ cImpl
        ((implEDFPaperBucket hkC (2 + Δcka) qep fs.maxSkip cfg q).run stC)).run sc),
      r.1.2.1.abort = true := by
  intro r hr; rcases stC with ⟨esC, winEpC⟩; dsimp only at hab
  rcases q with n | (((((q | q) | q) | q) | P) | df)
  · simp [implEDFPaperBucket, withWinEpDF, implEDFPaperBucketRaw, coinsE, AuthL10.cImpl,
      StateT.run_lift, simulateQ_bind, simulateQ_query, map_eq_bind_pure_comp, bind_assoc] at hr
    rcases hr with ⟨_, _, rfl⟩; exact hab
  · simp [implEDFPaperBucket, withWinEpDF, implEDFPaperBucketRaw, transmitEBucket, hab] at hr
    rcases hr with rfl; exact hab
  · simp [implEDFPaperBucket, withWinEpDF, implEDFPaperBucketRaw, challEBucket] at hr
    rcases hr with rfl; exact hab
  all_goals
    simp [implEDFPaperBucket, withWinEpDF, implEDFPaperBucketRaw,
      deliverE, injectE, corrEPaperBucket, deliverForgeE, hab] at hr
    rcases hr with rfl; exact hab

private theorem runCBucketBase_le_runBBucketBase (oa : OracleComp SMSpec Bool)
    {stC : EsC × Option ℕ} {sc : CKAGs} {stB : EsB × Option ℕ} {sp : PRNGGs}
    (hwinEp : stC.2 = stB.2) (hSB : SyncBaseGen (dfBaseOps tL) prng Δcka qep tL stC.1 sc stB.1 sp) :
    𝒟[(simulateQ cImpl ((simulateQ (implEDFPaperBucket hkC (2 + Δcka) qep fs.maxSkip cfg) oa).run stC)).run sc >>=
        fun r => pure (authOutBucketPaper (2 + Δcka) tL r.1.2)] {true} ≤
      𝒟[(simulateQ pImpl ((simulateQ (implEDFPaperBucket hkB (2 + Δcka) qep fs.maxSkip cfg) oa).run stB)).run sp >>=
        fun r => pure (authOutBucketPaperAt (2 + Δcka) tL (healEpoch tL) r.1.2)] {true} := by
  let SyncW : (EsC × Option ℕ) → CKAGs → (EsB × Option ℕ) → PRNGGs → Prop :=
    fun stC sc stB sp => stC.2 = stB.2 ∧ SyncBaseGen (dfBaseOps tL) prng Δcka qep tL stC.1 sc stB.1 sp
  refine twoLayer_sync_le cImpl (implEDFPaperBucket hkC (2 + Δcka) qep fs.maxSkip cfg)
    pImpl (implEDFPaperBucket hkB (2 + Δcka) qep fs.maxSkip cfg)
    (fun stC _ => stC.1.abort = true) SyncW (deadStep_dfBase cka prng fs Δcka qep tL par)
    (fun q ⟨esC, winEpC⟩ sc' ⟨esB, winEpB⟩ sp' cL cR ⟨hwe, hS'⟩ hDead ih => by
      dsimp only at hwe hS'; subst hwe
      have hstep : AuthL11.LeComp
          (fun x y => x.1.2.1.abort = true ∨ (x.1.1 = y.1.1 ∧ SyncW x.1.2 x.2 y.1.2 y.2))
          ((simulateQ cImpl ((implEDFPaperBucket hkC (2 + Δcka) qep fs.maxSkip cfg q).run (esC, winEpC))).run sc')
          ((simulateQ pImpl ((implEDFPaperBucket hkB (2 + Δcka) qep fs.maxSkip cfg q).run (esB, winEpC))).run sp') := by
        unfold implEDFPaperBucket withWinEpDF; run_simp [StateT.run_mk]
        refine (leComp_implEDFPaperBucketRaw_base cka prng fs Δcka qep tL par q hS').bind ?_
        rintro ⟨⟨uC, esC'⟩, sc''⟩ ⟨⟨uB, esB'⟩, sp''⟩ (hab | ⟨hu, hS''⟩)
        · exact AuthL11.LeComp.pure (Or.inl hab)
        · dsimp only at hu hS''; subst hu; dsimp only
          rw [AuthL10.eraseSt_win (show AuthL10.eraseSt esB.g = AuthL10.eraseSt esC.g from hS'.sync.g_eq),
              AuthL10.eraseSt_win (show AuthL10.eraseSt esB'.g = AuthL10.eraseSt esC'.g from hS''.sync.g_eq)]
          exact AuthL11.LeComp.pure (Or.inr ⟨rfl, rfl, hS''⟩)
      exact hstep (fun r => cL r.1.1 r.1.2 r.2) (fun r => cR r.1.1 r.1.2 r.2) fun a b hab => by
        rcases hab with hab | ⟨heq, hS''⟩
        · rw [hDead _ _ _ hab]; simp
        · rw [heq]; exact ih _ _ _ _ _ hS'')
    oa (fun _ stC _ => pure (authOutBucketPaper (2 + Δcka) tL stC))
    (fun _ stB _ => pure (authOutBucketPaperAt (2 + Δcka) tL (healEpoch tL) stB))
    (fun _ ⟨esC, w⟩ _ hab => by dsimp only at hab; cases w <;> simp [authOutBucketPaper, authOutBucket, authOut, hab])
    (fun _ ⟨esC, wC⟩ _ ⟨esB, wB⟩ _ ⟨hwe, hS'⟩ => by
      dsimp only at hwe hS'; subst hwe
      have hg_eq : AuthL10.eraseSt esB.g = AuthL10.eraseSt esC.g := hS'.sync.g_eq
      have houtBase : authOutBucket (2 + Δcka) tL (esC, wC) = authOutBucket (2 + Δcka) tL (esB, wC) := by
        cases wC with
        | none => rfl
        | some tWin =>
          simp only [authOutBucket, authOut]
          rw [hS'.sync.abort_C, (show esB.abort = false from hS'.sync.abort_P),
            AuthL10.eraseSt_win hg_eq, AuthL10.eraseSt_authOK hg_eq (2 + Δcka) tL tWin]
      have hout : authOutBucketPaper (2 + Δcka) tL (esC, wC) =
          authOutBucketPaperAt (2 + Δcka) tL (healEpoch tL) (esB, wC) := by
        simp only [authOutBucketPaperAt, authOutBucketPaper, houtBase]
        cases h : esB.h.lc with
        | none => simp
        | some e => simp [hS'.extra e h]
      rw [hout]) ⟨hwinEp, hSB⟩

end Steps

/-! ### 3. Initialization & Public Hop-2 Base Theorem -/

private def initES_B (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (σv : Option Sig) (kr : KR) (kc : KC) : EsB :=
  let out := prng.up (prng.init kr) lam
  let vp := mkParties (T := T) (cka.initA kc) (cka.initB kc) σv (fs.initSender out.2) (fs.initReceiver out.2)
  { g := { st := fun P => match P with | .A => vp.1 | .B => vp.2, b := false }, h := {} }

private def initSP_none_bucket (prng : PRFPRNG KR Sig I K) (lam : I)
    (Δbucket : ℕ) (par : Bool) (kr : KR) : PRNGGs :=
  if inStage2BucketGen Δbucket none par 0 then AuthL10.initSP_zero prng kr
  else AuthL10.initSP prng lam (some 0) kr

private theorem initPRNGBucketHybrid_run_none [DecidableEq I] [SampleableType KC]
    [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δbucket : ℕ) (par : Bool) (kr : KR) :
    (simulateQ (AuthL10.pImpl prng)
      ((initPRNGBucketHybrid (T := T) cka prng fs lam Δbucket none par 0).run {})).run
        { σ := prng.init kr, b := false } =
    (($ᵗ KC : ProbComp KC) >>= fun kc =>
      let out := prng.up (prng.init kr) lam
      pure ((some (mkParties (cka.initA kc) (cka.initB kc) (some out.1)
        (fs.initSender out.2) (fs.initReceiver out.2)), {}),
        initSP_none_bucket prng lam Δbucket par kr)) := by
  run_simp [initPRNGBucketHybrid, StateT.run_lift, map_eq_bind_pure_comp, AuthL10.simulateQ_sampleT_pImpl]
  by_cases hb : inStage2BucketGen Δbucket none par 0 = true <;>
    simp [AuthL10.pImpl, rootPRNGBucketHybrid, resolveCorrRoot, liftPBucket, initSP_none_bucket,
      hb, PRFPRNG.challPrfQuery, PRFPRNG.processQuery, PRFPRNG.corrQuery, PRFPRNG.oracleImpl,
      PRFPRNG.challPrfImpl, PRFPRNG.processImpl, PRFPRNG.corrImpl, PRFPRNG.samIfNec,
      AuthL10.initSP_zero, AuthL10.initSP, StateT.run_bind, StateT.run_pure, StateT.run_get,
      StateT.run_set, StateT.run_lift, simulateQ_bind, simulateQ_query, simulateQ_pure,
      map_eq_bind_pure_comp, bind_assoc]

private theorem initPRNGBucketHybrid_run_some [DecidableEq I] [SampleableType KC]
    [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δbucket : ℕ) (par : Bool) (l : ℕ) (kr : KR) :
    (simulateQ (AuthL10.pImpl prng)
      ((initPRNGBucketHybrid (T := T) cka prng fs lam Δbucket (some l) par (l + 2)).run {})).run
        { σ := prng.init kr, b := false } =
    (($ᵗ KC : ProbComp KC) >>= fun kc =>
      let out := prng.up (prng.init kr) lam
      pure ((some (mkParties (cka.initA kc) (cka.initB kc) (some out.1)
        (fs.initSender out.2) (fs.initReceiver out.2)), {}),
        AuthL10.initSP prng lam (some l) kr)) := by
  run_simp [initPRNGBucketHybrid, StateT.run_lift, map_eq_bind_pure_comp, AuthL10.simulateQ_sampleT_pImpl]
  simp [AuthL10.pImpl, rootPRNGBucketHybrid, resolveCorrRoot, liftPBucket, healEpoch_some_eq,
    show ¬ (l + 2 < 0) by bound_solve, show ¬ (0 = l + 2) by bound_solve, show 0 < l + 2 by bound_solve,
    PRFPRNG.processQuery, PRFPRNG.corrQuery, PRFPRNG.oracleImpl, PRFPRNG.processImpl,
    PRFPRNG.corrImpl, PRFPRNG.samIfNec, AuthL10.initSP, StateT.run_bind, StateT.run_pure,
    StateT.run_get, StateT.run_set, StateT.run_lift, simulateQ_bind, simulateQ_query,
    simulateQ_pure, map_eq_bind_pure_comp, bind_assoc]

/-- Hop-2 base (`t = healEpoch tL`, `b = false`, paper engine): ideal CKA at `healEpoch tL` is
bounded by the real PRF-PRNG world of `redPRNGAuthDFPaperBucketHybrid` at `t = healEpoch tL`. -/
theorem cka_branch_true_redCKAAuthDFPaperBucket_le_prng_false_impl
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep : ℕ)
    (tL : Option ℕ) (par : Bool)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    𝒟[CKA.branch cka Δcka (healEpoch tL) true
        (redCKAAuthDFPaperBucket cka prng fs lam Δcka qep tL par A)] {true} ≤
      𝒟[PRFPRNG.branch prng false
        (redPRNGAuthDFPaperBucketHybrid cka prng fs lam Δcka qep tL par (healEpoch tL) A)] {true} := by
  have hcImpl : (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT CKAGs ProbComp) +
      CKA.oracleImpl cka Δcka (healEpoch tL) = AuthL10.cImpl cka Δcka (healEpoch tL) := rfl
  have hpImpl : (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT PRNGGs ProbComp) +
      PRFPRNG.oracleImpl prng = AuthL10.pImpl prng := rfl
  have hR_gen : ∀ (sp0 : KR → PRNGGs)
      (hInit : ∀ kr, (simulateQ (AuthL10.pImpl prng)
        ((initPRNGBucketHybrid (T := T) cka prng fs lam (3 + Δcka) tL par (healEpoch tL)).run {})).run
          { σ := prng.init kr, b := false } =
        (($ᵗ KC : ProbComp KC) >>= fun kc =>
          let out := prng.up (prng.init kr) lam
          pure ((some (mkParties (cka.initA kc) (cka.initB kc) (some out.1)
            (fs.initSender out.2) (fs.initReceiver out.2)), {}), sp0 kr))),
      PRFPRNG.branch prng false
        (redPRNGAuthDFPaperBucketHybrid cka prng fs lam Δcka qep tL par (healEpoch tL) A) =
        (($ᵗ KR : ProbComp KR) >>= fun kr => ($ᵗ KC : ProbComp KC) >>= fun kc =>
          (simulateQ (AuthL10.pImpl prng)
            ((simulateQ (implEDFPaperBucket
              (hooksPRNGBucketHybrid cka prng fs Δcka qep tL par (healEpoch tL))
              (2 + Δcka) qep fs.maxSkip (bucketAuthCfg Δcka tL par)) A).run
              (initES_B cka prng fs lam (some (prng.up (prng.init kr) lam).1) kr kc, none))).run
            (sp0 kr) >>=
            fun r => pure (authOutBucketPaperAt (2 + Δcka) tL (healEpoch tL) r.1.2)) := fun sp0 hInit => by
    unfold PRFPRNG.branch redPRNGAuthDFPaperBucketHybrid redPRNGAuthDFPaperBucketHybridAt
      engRunDFPaperBucket initES_B
    run_simp [hpImpl, StateT.run'_eq, hInit, map_eq_bind_pure_comp, Function.comp_apply]
    rfl
  refine base_branch_le_of_run (dfBaseOps tL) cka prng fs lam Δcka qep tL {} rfl rfl
    (fun _ h => by cases h) (initSP_none_bucket prng lam (3 + Δcka) par)
    (fun _ => by unfold initSP_none_bucket; split_ifs <;> rfl)
    (fun esC sc => (simulateQ (AuthL10.cImpl cka Δcka (healEpoch tL))
      ((simulateQ (implEDFPaperBucket (hooksCKABucket cka prng fs Δcka tL par)
        (2 + Δcka) qep fs.maxSkip (bucketAuthCfg Δcka tL par)) A).run (esC, none))).run sc >>=
      fun r => pure (authOutBucketPaper (2 + Δcka) tL r.1.2))
    (fun esB sp => (simulateQ (AuthL10.pImpl prng)
      ((simulateQ (implEDFPaperBucket
        (hooksPRNGBucketHybrid cka prng fs Δcka qep tL par (healEpoch tL))
        (2 + Δcka) qep fs.maxSkip (bucketAuthCfg Δcka tL par)) A).run (esB, none))).run sp >>=
      fun r => pure (authOutBucketPaperAt (2 + Δcka) tL (healEpoch tL) r.1.2))
    (fun esC sc esB sp hS => runCBucketBase_le_runBBucketBase cka prng fs Δcka qep tL par A rfl hS) _ _
    (fun htL => by
      subst htL
      unfold CKA.branch redCKAAuthDFPaperBucket engRunDFPaperBucket initCKA AuthL10.initES_C
      run_simp [hcImpl, StateT.run'_eq, StateT.run_lift, AuthL10.simulateQ_sampleT_run,
        map_eq_bind_pure_comp, Function.comp_apply, healEpoch_none_eq]
      rfl)
    (fun l htL => by
      subst htL
      unfold CKA.branch redCKAAuthDFPaperBucket engRunDFPaperBucket initCKA AuthL10.initES_C
      run_simp [hcImpl, StateT.run'_eq, StateT.run_lift, AuthL10.simulateQ_sampleT_run,
        map_eq_bind_pure_comp, Function.comp_apply, healEpoch_some_eq]
      rfl)
    (fun htL => by
      subst htL
      exact hR_gen (initSP_none_bucket prng lam (3 + Δcka) par)
        (initPRNGBucketHybrid_run_none cka prng fs lam (3 + Δcka) par))
    (fun l htL => by
      subst htL
      exact hR_gen (AuthL10.initSP prng lam (some l))
        (initPRNGBucketHybrid_run_some cka prng fs lam (3 + Δcka) par l))

end BaseCoupling

end CryptoGames.SM.Construction.DeliverForge
