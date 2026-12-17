/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopShallow -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.FSAEAD.Theorem5On -- proof-setup: allow-public-import
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.ProstCodec.MsgAeadCorrect

/-!
# Halted/Doomed Exits & Per-Session `ActiveSessInv` Step Lemmas for `BucketFSAuthBridgeHop`

1. Halted (`abort || win`), lookahead-win (`lfWin`), and receiver-corrupted zero-win exits.
2. Per-session active invariant `ActiveSessInv` coupling `mkRState`, `FSMultiBook`, `SyncRM`,
   and `SyncRML`, together with its step preservation lemmas.-/

set_option autoImplicit false

namespace Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopHalt

public section

open scoped ENNReal MeasureTheory
open OracleSpec OracleComp
open _root_.CryptoGames (PRFPRNG CKAScheme FSAEADScheme Party)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.FSAEAD (RatchetSenderState RatchetReceiverState fromAEADPRG ReceiveResult
  transmitImpl corruptSenderImpl deliverImpl injectImpl)
open _root_.CryptoGames.FSAEAD.Thm5 (HSt HState hInit hp DG transmitHWith corruptSenderH deliverH
  injectH SpecialOps)
open _root_.CryptoGames.FSAEAD.Thm5.Ends (WFSeed SyncRM SyncRML syncRML_init mkRState keyAt
  transmit_syncRM transmit_syncRML corruptSender_syncRM
  inject_syncRM_of_not_lookahead inject_syncRML_of_not_lookahead
  injectH_run_of_wfSeed_not_lookahead deliverH_run_of_wfSeed isCompromised_of_wfState_lt)
open _root_.CryptoGames.FSAEAD.Thm5On (InTransitOk inTransitOk_hInit inTransitOk_of_transmitH
  inTransitOk_of_corruptSenderH deliver_syncRM_on deliver_syncRML_on
  inTransitOk_of_injectH_not_lookahead inTransitOk_of_injectH_lookahead_none pure_eq_iff)
open _root_.CryptoGames.SM (GameState authLosingConditionsAvoided canon ltOpt)
open _root_.CryptoGames.SM.Construction (Header PartyState SchemeAdversary FSMultiSpec FSMultiBook)
open _root_.CryptoGames.SM.Construction.AuthL11 (lImpl nilSpec)
open _root_.CryptoGames.SM.Engine (Hooks EState VP abortE commitE deliverE injectE)
open _root_.CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart LibsignalCiphertextWithSalt32
  lAead lAeadR lChainPRG lIdeal lFS lPubOf)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey IdentityKey SignalRoundTripShort
  maxForwardJumps rustLenBound)
open _root_.CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open _root_.CryptoGames.LibsignalSM.Proofs.ProstMsgAeadCorrect (lAeadR_correctOn_short_proof
  lPubOf_enc_short_proof)
open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs (LocalBucketAuthState
  hooksLocalBucketAuth hooksLocalBucketAuthMain implLocalBucketAuthGen)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthShallowBase (FSMultiBucketAuthState
  implFSMultiBucketAuth)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopShallow (LeOne leOne_bind
  lFS_initSender_eq lFS_initReceiver_eq lFS_send_eq lFS_receive_eq
  injectL_lookahead_some_accepted)

/-! ### 1. Halted (`abort || win`), Lookahead-Win (`lfWin`), and Receiver-Corr Exits -/

theorem authLosingConditionsAvoided_congr {St₁ St₂ Msg C : Type} (Δ : ℕ) (tLStar : Option ℕ)
    (tStar : ℕ) (g₁ : GameState St₁ Msg C) (g₂ : GameState St₂ Msg C)
    (hleaks : g₁.leaks = g₂.leaks) (hcorrs : g₁.corrs = g₂.corrs) :
    authLosingConditionsAvoided Δ tLStar tStar g₁ = authLosingConditionsAvoided Δ tLStar tStar g₂ := by
  simp [authLosingConditionsAvoided, canon, hleaks, hcorrs]

@[expose] def mainParOut {St Msg C HS : Type} (Δ : ℕ) (tL : Option ℕ) (par : Bool)
    (es : EState St Msg C HS) (winEp : Option ℕ) : Bool :=
  match winEp with
  | none => false
  | some tWin => !es.abort && es.g.win && authLosingConditionsAvoided Δ tL tWin es.g &&
      (decide (Party.senderOf tWin == Party.A) == par)

private def smNone {St Msg Coins C : Type} :
    ∀ q : (_root_.CryptoGames.SM.spec St Msg Coins C).Domain,
      (_root_.CryptoGames.SM.spec St Msg Coins C).Range q
  | .inl (.inl (.inl (.inl _))) | .inl (.inl (.inl (.inr _)))
  | .inl (.inl (.inr _)) | .inl (.inr _) | .inr _ => none

private theorem implLocalBucketAuthGen_halted {Γ T Sig SS RS M E CCoins K I : Type}
    [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    (hkLoc : Hooks nilSpec (LocalBucketAuthState T Sig K I) Γ T Sig SS RS M E CCoins Γ Sig SS RS)
    (Δcka qep maxSkip : ℕ) (tL : Option ℕ) (onlyNewForged : Bool)
    (es : EState (VP Γ T Sig SS RS) M (Header T × E) (LocalBucketAuthState T Sig K I))
    (winEp : Option ℕ) (hhalt : (es.abort || es.g.win) = true)
    (q : (_root_.CryptoGames.SM.spec (PartyState Γ T Sig SS RS) M CCoins (Header T × E)).Domain) :
    (implLocalBucketAuthGen hkLoc Δcka qep maxSkip tL onlyNewForged (.inr q)).run (es, winEp) =
      pure (smNone q, (es, winEp)) := by
  have hh := (Bool.or_eq_true _ _).mp hhalt
  rcases q with (((⟨_, _, _⟩ | ⟨_, _, _, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) | _ <;>
    simp [implLocalBucketAuthGen, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
      deliverE, injectE, smNone, hh]

private theorem implFSMultiBucketAuth_halted {Γ T Sig SS RS M E CCoins K I : Type}
    [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    (hkM : Hooks (FSMultiSpec SS RS T M E) (FSMultiBucketAuthState T Sig K I E)
      Γ T Sig SS RS M E CCoins Γ Sig (SS ⊕ ℕ) (RS ⊕ ℕ))
    (Δcka qep maxSkip : ℕ) (gMain : Bool) (tL : Option ℕ)
    (es : EState (VP Γ T Sig (SS ⊕ ℕ) (RS ⊕ ℕ)) M (Header T × E) (FSMultiBucketAuthState T Sig K I E))
    (winEp : Option ℕ) (hhalt : (es.abort || es.g.win) = true)
    (q : (_root_.CryptoGames.SM.spec (PartyState Γ T Sig SS RS) M CCoins (Header T × E)).Domain) :
    (implFSMultiBucketAuth hkM Δcka qep maxSkip gMain tL (.inr q)).run (es, winEp) =
      pure (smNone q, (es, winEp)) := by
  have hh := (Bool.or_eq_true _ _).mp hhalt
  rcases q with (((⟨_, _, _⟩ | ⟨_, _, _, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) | _ <;>
    simp [implFSMultiBucketAuth, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
      deliverE, injectE, smNone, hh]

theorem halted_leOne {Γ T Sig SS RS M E CCoins K I σM : Type} [DecidableEq T] [DecidableEq M]
    [DecidableEq E] [Inhabited E]
    (hkLoc : Hooks nilSpec (LocalBucketAuthState T Sig K I) Γ T Sig SS RS M E CCoins Γ Sig SS RS)
    (hkM : Hooks (FSMultiSpec SS RS T M E) (FSMultiBucketAuthState T Sig K I E)
      Γ T Sig SS RS M E CCoins Γ Sig (SS ⊕ ℕ) (RS ⊕ ℕ))
    (Δcka qep maxSkip : ℕ) (gMain : Bool) (tL : Option ℕ) (par : Bool)
    (implM : QueryImpl (unifSpec + FSMultiSpec SS RS T M E) (StateT σM ProbComp))
    (hImplM_inl : ∀ (n : ℕ) (s : σM), (implM (.inl n)).run s =
      ((liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp (Fin (n + 1))) >>=
        fun u => pure (u, s)))
    (oa : SchemeAdversary Γ T Sig SS RS M CCoins E)
    (esLoc : EState (VP Γ T Sig SS RS) M (Header T × E) (LocalBucketAuthState T Sig K I))
    (esM : EState (VP Γ T Sig (SS ⊕ ℕ) (RS ⊕ ℕ)) M (Header T × E) (FSMultiBucketAuthState T Sig K I E))
    (winEp : Option ℕ) (sM : σM)
    (hhalt : (esLoc.abort || esLoc.g.win) = true) (habort : esM.abort = esLoc.abort)
    (hwin : esM.g.win = esLoc.g.win) (hleaks : esM.g.leaks = esLoc.g.leaks)
    (hcorrs : esM.g.corrs = esLoc.g.corrs) :
    LeOne
      (simulateQ lImpl do
        let (_, es, we) ← (simulateQ (implLocalBucketAuthGen hkLoc Δcka qep maxSkip tL (!gMain)) oa).run
          (esLoc, winEp)
        return mainParOut (2 + Δcka) tL par es we)
      (Prod.fst <$> (simulateQ implM do
        let (_, es, we) ← (simulateQ (implFSMultiBucketAuth hkM Δcka qep maxSkip gMain tL) oa).run
          (esM, winEp)
        return mainParOut (2 + Δcka) tL par es we).run sM) := by
  have hhaltM : (esM.abort || esM.g.win) = true := by rw [habort, hwin]; exact hhalt
  induction oa using OracleComp.inductionOn generalizing sM with
  | pure _ =>
    simp only [simulateQ_pure, StateT.run_pure, pure_bind, map_pure, LeOne]
    cases winEp with
    | none => rfl
    | some tWin =>
      dsimp only [mainParOut]
      rw [habort, hwin, authLosingConditionsAvoided_congr (2 + Δcka) tL tWin esLoc.g esM.g
        hleaks.symm hcorrs.symm]
  | query_bind q _ ih =>
    rw [simulateQ_query_bind, simulateQ_query_bind]
    dsimp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift]
    rw [StateT.run_bind, StateT.run_bind, bind_assoc, bind_assoc,
      simulateQ_bind, simulateQ_bind, StateT.run_bind, map_bind]
    rcases q with n | qsm
    · rw [show (implLocalBucketAuthGen hkLoc Δcka qep maxSkip tL (!gMain) (.inl n)).run (esLoc, winEp) =
            (liftM (OracleSpec.query (spec := unifSpec + nilSpec) (.inl n)) >>=
              fun u => pure (u, (esLoc, winEp))) from by
            simp [implLocalBucketAuthGen, QueryImpl.add_apply_inl],
          show (implFSMultiBucketAuth hkM Δcka qep maxSkip gMain tL (.inl n)).run (esM, winEp) =
            (liftM (OracleSpec.query (spec := unifSpec + FSMultiSpec SS RS T M E) (.inl n)) >>=
              fun u => pure (u, (esM, winEp))) from by
            simp [implFSMultiBucketAuth, QueryImpl.add_apply_inl],
          simulateQ_query_bind, simulateQ_query_bind]
      simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift,
        lImpl, QueryImpl.add_apply_inl, QueryImpl.ofLift_apply, simulateQ_pure,
        StateT.run_bind, StateT.run_pure, hImplM_inl, bind_assoc, pure_bind]
      exact leOne_bind (liftM (OracleSpec.query (spec := unifSpec) n)) fun u _ => ih u sM
    · rw [implLocalBucketAuthGen_halted hkLoc Δcka qep maxSkip tL (!gMain) esLoc winEp hhalt qsm,
          implFSMultiBucketAuth_halted hkM Δcka qep maxSkip gMain tL esM winEp hhaltM qsm]
      simp only [simulateQ_pure, StateT.run_pure, pure_bind]; exact ih (smNone qsm) sM

theorem lfWin_aborted_eq_one {Γ T Sig SS RS M E CCoins K I σL : Type}
    [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    (hkL : Hooks (FSMultiSpec SS RS T M E) (FSMultiBucketAuthState T Sig K I E)
      Γ T Sig SS RS M E CCoins Γ Sig (SS ⊕ ℕ) (RS ⊕ ℕ))
    (Δcka qep maxSkip : ℕ) (gMain : Bool) (tL : Option ℕ)
    (implL : QueryImpl (unifSpec + FSMultiSpec SS RS T M E) (StateT σL ProbComp))
    (hImplL_inl : ∀ (n : ℕ) (s : σL), (implL (.inl n)).run s =
      ((liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp (Fin (n + 1))) >>=
        fun u => pure (u, s)))
    (oa : SchemeAdversary Γ T Sig SS RS M CCoins E)
    (esL : EState (VP Γ T Sig (SS ⊕ ℕ) (RS ⊕ ℕ)) M (Header T × E) (FSMultiBucketAuthState T Sig K I E))
    (winEpL : Option ℕ) (sL : σL) (habort : esL.abort = true) (hlf : esL.h.lfWin = true) :
    𝒟[Prod.fst <$> (simulateQ implL do
        let (_, es, _) ← (simulateQ (implFSMultiBucketAuth hkL Δcka qep maxSkip gMain tL) oa).run
          (esL, winEpL)
        return es.h.lfWin).run sL] {true} = 1 := by
  have hhalt : (esL.abort || esL.g.win) = true := by simp [habort]
  induction oa using OracleComp.inductionOn generalizing winEpL sL with
  | pure _ => simp [simulateQ_pure, StateT.run_pure, hlf]
  | query_bind q _ ih =>
    rw [simulateQ_query_bind]
    dsimp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift]
    rw [StateT.run_bind, bind_assoc, simulateQ_bind, StateT.run_bind, map_bind]
    rcases q with n | qsm
    · rw [show (implFSMultiBucketAuth hkL Δcka qep maxSkip gMain tL (.inl n)).run (esL, winEpL) =
            (liftM (OracleSpec.query (spec := unifSpec + FSMultiSpec SS RS T M E) (.inl n)) >>=
              fun u => pure (u, (esL, winEpL))) from by
            simp [implFSMultiBucketAuth, QueryImpl.add_apply_inl],
          simulateQ_query_bind]
      simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift,
        simulateQ_pure, StateT.run_bind, StateT.run_pure, hImplL_inl, bind_assoc, pure_bind]
      rw [evalDist_bind_of_discrete, MeasureTheory.Measure.bind_apply MeasurableSet.of_discrete
        Measurable.of_discrete.aemeasurable]
      trans ∫⁻ (_ : Fin (n + 1)), (1 : ℝ≥0∞) ∂𝒟[(liftM (OracleSpec.query (spec := unifSpec) n) :
          ProbComp (Fin (n + 1)))]
      · exact MeasureTheory.lintegral_congr fun u => ih u winEpL sL
      · rw [MeasureTheory.lintegral_const, MeasureTheory.IsProbabilityMeasure.measure_univ, mul_one]
    · rw [implFSMultiBucketAuth_halted hkL Δcka qep maxSkip gMain tL esL winEpL hhalt qsm]
      simp only [simulateQ_pure, StateT.run_pure, pure_bind]; exact ih (smNone qsm) winEpL sL

theorem corrs_sub_epMgmt {St Msg C : Type} (s s₁ : GameState St Msg C) (Δ qep : ℕ)
    (P : Party) (bad : Bool) (h : s.epMgmt Δ qep P bad = some s₁) :
    ∀ pe ∈ s.corrs, pe ∈ s₁.corrs := by
  intro pe hpe; unfold GameState.epMgmt GameState.leak at h
  split at h <;> split at h <;> cases h
  · split <;> exact hpe
  · exact hpe

private theorem liftH_support_g_eq {Γ T Sig SS RS M E HS α : Type}
    {m : _root_.CryptoGames.SM.Engine.HM nilSpec HS α}
    {es0 es1 : EState (VP Γ T Sig SS RS) M (Header T × E) HS} {v : α}
    (hv : (v, es1) ∈ support (simulateQ lImpl ((_root_.CryptoGames.SM.Engine.liftH m).run es0))) :
    es1.g = es0.g := by
  change (v, es1) ∈ support (simulateQ _ (m.run es0.h >>= fun p => pure (p.1, { es0 with h := p.2 }))) at hv
  simp only [simulateQ_bind, simulateQ_pure, mem_support_bind_iff, support_pure,
    Set.mem_singleton_iff] at hv
  rcases hv with ⟨_, _, hv_eq⟩; rcases Prod.mk.inj hv_eq with ⟨_, rfl⟩; rfl

theorem cLoc_zero_of_receiver_corr
    {KC KR Γ T Sig SS RS M E CCoins K I : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E)
    (Δcka qep : ℕ) (tL : Option ℕ) (par : Bool) (P_bad : Party) (ep_bad : ℕ)
    (oa : SchemeAdversary Γ T Sig SS RS M CCoins E)
    (esLoc : EState (VP Γ T Sig SS RS) M (Header T × E) (LocalBucketAuthState T Sig K I))
    (hmem : (P_bad, ep_bad) ∈ esLoc.g.corrs) (hlt : ltOpt tL ep_bad = true)
    (hrecv : ∀ tWin : ℕ, (decide (Party.senderOf tWin == Party.A) == par) = true →
      P_bad = Party.receiverOf tWin)
    (winEp : Option ℕ) (hwe : winEp = none) :
    𝒟[simulateQ lImpl do
        let (_, es, we) ← (simulateQ (implLocalBucketAuthGen
          (hooksLocalBucketAuthMain cka prng fs Δcka qep tL) Δcka qep fs.maxSkip tL false) oa).run
          (esLoc, winEp)
        return mainParOut (2 + Δcka) tL par es we] {true} = 0 := by
  subst hwe
  suffices hgen : ∀ (oa' : SchemeAdversary Γ T Sig SS RS M CCoins E)
      (es0 : EState (VP Γ T Sig SS RS) M (Header T × E) (LocalBucketAuthState T Sig K I))
      (we0 : Option ℕ), (P_bad, ep_bad) ∈ es0.g.corrs →
      true ∉ support (simulateQ lImpl do
        let (_, es, we) ← (simulateQ (implLocalBucketAuthGen
          (hooksLocalBucketAuthMain cka prng fs Δcka qep tL) Δcka qep fs.maxSkip tL false) oa').run
          (es0, we0)
        return mainParOut (2 + Δcka) tL par es we) by
    rw [← bind_pure (simulateQ _ _)]
    exact _root_.CryptoGames.SM.Construction.AuthL11.evalDist_bind_eq_zero _ pure fun b hb => by
      cases b with | false => simp | true => exact False.elim (hgen oa esLoc none hmem hb)
  intro oa'; induction oa' using OracleComp.inductionOn with
  | pure _ =>
    intro es0 we0 hmem0 hsup
    simp only [simulateQ_pure, StateT.run_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hsup
    cases we0 with
    | none => exact Bool.false_ne_true hsup.symm
    | some tWin =>
      dsimp only [mainParOut] at hsup
      by_cases hpar : (decide (Party.senderOf tWin == Party.A) == par) = true
      · have hall : es0.g.corrs.all (fun pe => !(pe.1 == Party.receiverOf tWin && ltOpt tL pe.2)) = false :=
          List.all_eq_false.mpr ⟨(P_bad, ep_bad), hmem0, by simp [hrecv tWin hpar, hlt]⟩
        simp only [authLosingConditionsAvoided, hall, Bool.and_false, Bool.false_and] at hsup
        exact Bool.false_ne_true hsup.symm
      · simp only [Bool.eq_false_iff.mpr hpar, Bool.and_false] at hsup
        exact Bool.false_ne_true hsup.symm
  | query_bind q _ ih =>
    intro es0 we0 hmem0 hsup
    rw [simulateQ_query_bind] at hsup
    dsimp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift] at hsup
    rw [StateT.run_bind, bind_assoc, simulateQ_bind, mem_support_bind_iff] at hsup
    rcases hsup with ⟨⟨out, es1, we1⟩, hstep, hu⟩
    have hmem1 : (P_bad, ep_bad) ∈ es1.g.corrs := by
      rcases q with n | ((((⟨P, m, r⟩ | ⟨_, _, _, _⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P)
      · dsimp only [implLocalBucketAuthGen, QueryImpl.add_apply_inl] at hstep
        simp only [StateT.run_lift, simulateQ_bind, simulateQ_pure, mem_support_bind_iff,
          support_pure, Set.mem_singleton_iff] at hstep
        rcases hstep with ⟨_, _, hp⟩; rcases Prod.mk.inj (Prod.mk.inj hp).2 with ⟨rfl, _⟩; exact hmem0
      · dsimp only [implLocalBucketAuthGen, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl] at hstep
        rw [StateT.run_bind, StateT.run_get, pure_bind] at hstep
        cases hg : es0.abort || es0.g.win
        · simp only [hg, Bool.false_eq_true, ↓reduceIte] at hstep
          cases hep : es0.g.epMgmt (2 + Δcka) qep P r.isSome with
          | none => simp [hep] at hstep; rcases hstep with ⟨_, rfl, _⟩; exact hmem0
          | some s₁ =>
            simp only [hep, StateT.run_lift, StateT.run_bind, bind_assoc, pure_bind, simulateQ_bind,
              mem_support_bind_iff] at hstep
            rcases hstep with ⟨⟨res, _⟩, _, hs2⟩
            cases res <;> (simp [GameState.record] at hs2; rcases hs2 with ⟨_, rfl, _⟩)
            · exact hmem0
            · exact corrs_sub_epMgmt es0.g s₁ (2 + Δcka) qep P r.isSome hep _ hmem0
        · simp [hg] at hstep; rcases hstep with ⟨_, rfl, _⟩; exact hmem0
      · simp [implLocalBucketAuthGen, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl] at hstep
        rcases hstep with ⟨_, rfl, _⟩; exact hmem0
      · dsimp only [implLocalBucketAuthGen, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl] at hstep
        simp only [StateT.run_lift, StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure,
          bind_assoc, pure_bind, simulateQ_bind, simulateQ_pure, mem_support_bind_iff, support_pure,
          Set.mem_singleton_iff] at hstep
        rcases hstep with ⟨⟨_, _⟩, hs1, hp⟩; rcases Prod.mk.inj (Prod.mk.inj hp).2 with ⟨rfl, _⟩
        dsimp only [deliverE] at hs1; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hs1
        split at hs1
        · simp at hs1; rcases hs1 with ⟨_, rfl⟩; exact hmem0
        · split at hs1
          · simp at hs1; rcases hs1 with ⟨_, rfl⟩; exact hmem0
          · simp only [StateT.run_bind, simulateQ_bind, mem_support_bind_iff] at hs1
            rcases hs1 with ⟨⟨vout, _⟩, hv, hs2⟩; have hg := liftH_support_g_eq hv
            rcases vout with _ | (_ | ⟨_, _, _, _⟩) <;> dsimp only [StateT.run] at hs2
            · simp [abortE, modify, modifyGet, MonadStateOf.modifyGet] at hs2
              rcases hs2 with ⟨_, rfl⟩; simp [hg, hmem0]
            · split at hs2 <;> simp [modify, modifyGet, MonadStateOf.modifyGet] at hs2 <;>
                rcases hs2 with ⟨_, rfl⟩ <;> simp [hg, hmem0]
            · simp [commitE, hooksLocalBucketAuthMain, hooksLocalBucketAuth, modify, modifyGet,
                MonadStateOf.modifyGet] at hs2
              rcases hs2 with ⟨_, rfl⟩; split <;> exact hmem0
      · dsimp only [implLocalBucketAuthGen, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl] at hstep
        simp only [StateT.run_lift, StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure,
          bind_assoc, pure_bind, simulateQ_bind, simulateQ_pure, mem_support_bind_iff, support_pure,
          Set.mem_singleton_iff] at hstep
        rcases hstep with ⟨⟨_, _⟩, hs1, hp⟩; rcases Prod.mk.inj (Prod.mk.inj hp).2 with ⟨rfl, _⟩
        dsimp only [injectE] at hs1; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hs1
        split at hs1
        · simp at hs1; rcases hs1 with ⟨_, rfl⟩; exact hmem0
        · simp only [StateT.run_bind, simulateQ_bind, mem_support_bind_iff] at hs1
          rcases hs1 with ⟨⟨rv, _⟩, hv, hs3⟩; have hg := liftH_support_g_eq hv
          rcases rv with _ | (_ | ⟨_, t', i', _⟩) <;> dsimp only [StateT.run] at hs3
          · simp [abortE, modify, modifyGet, MonadStateOf.modifyGet] at hs3
            rcases hs3 with ⟨_, rfl⟩; simp [hg, hmem0]
          · simp at hs3; rcases hs3 with ⟨_, rfl⟩; simp [hg, hmem0]
          · by_cases hq : qep + 1 < t'
            · simp [hq] at hs3; rcases hs3 with ⟨_, rfl⟩; simp [hg, hmem0]
            · simp only [hq, ↓reduceIte] at hs3
              by_cases htriv : es0.g.trivial (2 + Δcka) ⟨P.other, t', i'⟩
              · simp [htriv, commitE, hooksLocalBucketAuthMain, hooksLocalBucketAuth, modify,
                  modifyGet, MonadStateOf.modifyGet] at hs3
                rcases hs3 with ⟨_, rfl⟩; exact hmem0
              · simp only [htriv, Bool.false_eq_true, ↓reduceIte] at hs3
                split at hs3 <;> simp [modify, modifyGet, MonadStateOf.modifyGet] at hs3 <;>
                  rcases hs3 with ⟨_, rfl⟩ <;> simp [hg, hmem0]
      · dsimp only [implLocalBucketAuthGen, QueryImpl.add_apply_inr] at hstep
        rw [StateT.run_bind, StateT.run_get, pure_bind] at hstep
        cases hg : es0.abort || es0.g.win || !(es0.g.corrAllowed P)
        · simp [hg, hooksLocalBucketAuthMain, hooksLocalBucketAuth] at hstep
          rcases hstep with ⟨_, rfl, _⟩; exact List.mem_cons_of_mem _ hmem0
        · simp [hg] at hstep; rcases hstep with ⟨_, rfl, _⟩; exact hmem0
    exact ih out es1 we1 hmem1 hu

/-! ### 2. Per-Session Active Invariant `ActiveSessInv` & Step Preservation -/

local notation "RSnd" => RatchetSenderState (BitVec 256)
local notation "RRcv" => RatchetReceiverState (BitVec 256) (BitVec 256)
local notation "Ct" => ℕ × LibsignalCiphertextWithSalt32
local notation "Bk" => fun Pt => FSMultiBook Pt Ct
local notation "aeH" => fun C ℓ encT idOf => lAeadR C protoSignalCodec ℓ encT idOf
local notation "idH" => fun C ℓ encT => lIdeal C protoSignalCodec ℓ encT
local notation "fsH" => fun C ℓ encT idOf => lFS C protoSignalCodec ℓ encT idOf maxForwardJumps
local notation "noSpec" => (none : Option (SpecialOps _ _ _ ProbComp))

abbrev SessHSt (Pt : Type) (ℓ : ℕ) :=
  HSt (BitVec 256) (BitVec 256) (Header Pt × LibsignalMsgPublicPart)
    (Plain ℓ) LibsignalCiphertextWithSalt32

abbrev SessRState (Pt : Type) (ℓ : ℕ) :=
  _root_.CryptoGames.FSAEAD.State RSnd RRcv (Header Pt × LibsignalMsgPublicPart) (Plain ℓ) Ct

structure ActiveSessInvAt {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (phase1 : Bool) (k : BitVec 256) (ssLoc : RSnd) (rsLoc : RRcv) (bk : Bk Pt)
    (sM sL : SessHSt Pt ℓ) (stR : SessRState Pt ℓ) : Prop where
  syncRM : SyncRM (aeH C ℓ encT idOf) (lChainPRG C.F) k stR sM
  syncRML : phase1 = true → SyncRML (aeH C ℓ encT idOf) (lChainPRG C.F) k stR sM sL
  ss_eq : ssLoc = stR.senderState
  rs_eq : rsLoc = stR.receiverState
  not_ended : sM.1.ended = false
  chal_nil : sM.1.challengesInTransit = []
  ok_inTransit : InTransitOk (fun hp : Header Pt × LibsignalMsgPublicPart => hp.2.shortB) sM.1
  pub_inTransit : ∀ r ∈ sM.1.inTransit, lPubOf protoSignalCodec r.ct.2 = some r.ad.2
  bk_count : bk.fsCount = sM.1.lastSentIdx
  bk_corr : bk.sCorr = sM.1.senderCorruptedAt.isSome
  bk_trans : bk.fsTrans = sM.1.inTransit.map (fun r => (r.idx, r.ad.1, r.ct))

@[expose] def ActiveSessInv {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (phase1 : Bool) (k : BitVec 256) (ssLoc : RSnd) (rsLoc : RRcv) (bk : Bk Pt)
    (sM sL : SessHSt Pt ℓ) : Prop :=
  ∃ stR, ActiveSessInvAt C ℓ encT idOf phase1 k ssLoc rsLoc bk sM sL stR

private theorem mk_activeSessInv_of_stR_eq {Pt : Type} [DecidableEq Pt]
    {C : Crypto} {ℓ : ℕ} {encT : Pt → PublicKey} {idOf : Party → IdentityKey}
    {phase1 : Bool} {k : BitVec 256} {ssLoc' : RSnd} {rsLoc' : RRcv} {bk' : Bk Pt}
    {sM' sL' : SessHSt Pt ℓ} {stR' stU : SessRState Pt ℓ}
    (hsync' : SyncRM (aeH C ℓ encT idOf) (lChainPRG C.F) k stR' sM')
    (hsyncL' : phase1 = true → SyncRML (aeH C ℓ encT idOf) (lChainPRG C.F) k stR' sM' sL')
    (hstR' : stR' = stU) (hss' : ssLoc' = stU.senderState) (hrs' : rsLoc' = stU.receiverState)
    (hend' : sM'.1.ended = false) (hchal' : stU.challengesInTransit = [])
    (hok' : InTransitOk (fun hp : Header Pt × LibsignalMsgPublicPart => hp.2.shortB) sM'.1)
    (hpub' : ∀ r ∈ stU.inTransit, lPubOf protoSignalCodec r.ct.2 = some r.ad.2)
    (hcnt' : bk'.fsCount = stU.lastSentIdx) (hcorr' : bk'.sCorr = sM'.1.senderCorruptedAt.isSome)
    (htr' : bk'.fsTrans = stU.inTransit.map (fun r => (r.idx, r.ad.1, r.ct))) :
    ActiveSessInv C ℓ encT idOf phase1 k ssLoc' rsLoc' bk' sM' sL' := by
  have hmk := hsync'.stR_eq
  have hInT : sM'.1.inTransit = stU.inTransit := by rw [← hstR', hmk]; rfl
  have hChal : sM'.1.challengesInTransit = stU.challengesInTransit := by rw [← hstR', hmk]; rfl
  have hSent : sM'.1.lastSentIdx = stU.lastSentIdx := by rw [← hstR', hmk]; rfl
  exact ⟨stR', hsync', hsyncL', hstR' ▸ hss', hstR' ▸ hrs', hend', hChal.trans hchal', hok',
    hInT ▸ hpub', hSent ▸ hcnt', hcorr', hInT ▸ htr'⟩

theorem activeSessInv_init {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (phase1 : Bool) (k : BitVec 256) (b : Bool) :
    ActiveSessInv C ℓ encT idOf phase1 k ((fsH C ℓ encT idOf).initSender k)
      ((fsH C ℓ encT idOf).initReceiver k) {} (hInit b (.seed k)) (hInit b (.seed k)) := by
  have hsync := syncRML_init (AD := Header Pt × LibsignalMsgPublicPart) (M := Plain ℓ)
    (C := LibsignalCiphertextWithSalt32) (aeH C ℓ encT idOf) (lChainPRG C.F) maxForwardJumps k b
  exact ⟨_, hsync.syncRM, fun _ => hsync, by rw [lFS_initSender_eq]; rfl,
    by rw [lFS_initReceiver_eq]; rfl, rfl, rfl, inTransitOk_hInit _ b (.seed k),
    fun _ hr => by simp [hInit] at hr, rfl, rfl, rfl⟩

theorem activeSessInv_to_phase2 {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    {k : BitVec 256} {ssLoc : RSnd} {rsLoc : RRcv} {bk : Bk Pt} {sM sL sL' : SessHSt Pt ℓ}
    (hinv : ActiveSessInv C ℓ encT idOf true k ssLoc rsLoc bk sM sL) :
    ActiveSessInv C ℓ encT idOf false k ssLoc rsLoc bk sM sL' :=
  let ⟨stR, h⟩ := hinv; ⟨stR, { h with syncRML := fun hp1 => Bool.noConfusion hp1 }⟩

private theorem ct_beq_iff : ∀ (c1 c2 : Ct), (c1 == c2) = true ↔ c1 = c2
  | ⟨n1, s1, b1⟩, ⟨n2, s2, b2⟩ => by
    change (n1 == n2 && (s1 == s2 && b1 == b2)) = true ↔ _; simp [Bool.and_eq_true, beq_iff_eq]

private theorem hdr_beq_iff {Pt : Type} [DecidableEq Pt] :
    ∀ (h1 h2 : Header Pt), (h1 == h2) = true ↔ h1 = h2
  | ⟨t1, o1⟩, ⟨t2, o2⟩ => by
    cases o1 <;> cases o2 <;>
      (change (t1 == t2 && _) = true ↔ _; dsimp only [BEq.beq, instBEqOption, instBEqOption.beq]
       simp [Bool.and_eq_true])

private theorem ct_instBEq_eq (c1 c2 : Ct) :
    @BEq.beq _ (@instBEqProd ℕ LibsignalCiphertextWithSalt32
      instBEqOfDecidableEq instBEqOfDecidableEq) c1 c2 =
    @BEq.beq _ instBEqOfDecidableEq c1 c2 := by
  rcases c1 with ⟨_, _⟩; rcases c2 with ⟨_, _⟩; simp [BEq.beq, Prod.mk.injEq]

theorem activeSessInv_matched_iff {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    {phase1 : Bool} {k : BitVec 256} {ssLoc : RSnd} {rsLoc : RRcv} {bk : Bk Pt} {sM sL : SessHSt Pt ℓ}
    (hinv : ActiveSessInv C ℓ encT idOf phase1 k ssLoc rsLoc bk sM sL)
    (h : Header Pt) (e : Ct) :
    bk.fsTrans.find? (fun x => x.2 == (h, e)) =
      match lPubOf protoSignalCodec e.2 with
      | none => none
      | some p =>
        (sM.1.inTransit.find? (fun r =>
          @BEq.beq _ instBEqOfDecidableEq r.ad (h, p) &&
          @BEq.beq _ instBEqOfDecidableEq r.ct e)).map (fun r => (r.idx, r.ad.1, r.ct)) := by
  rcases hinv with ⟨_, hinv⟩; rw [hinv.bk_trans]; have hmem := hinv.pub_inTransit
  cases hpub : lPubOf protoSignalCodec e.2 with
  | none =>
    revert hmem; induction sM.1.inTransit with
    | nil => intro _; rfl
    | cons r _ ih =>
      intro hmem
      have hct : (r.ct == e) = false := Bool.eq_false_iff.mpr fun hb => by
        have := hmem r List.mem_cons_self; rw [(ct_beq_iff r.ct e).mp hb, hpub] at this; cases this
      have hf : ((r.ad.1, r.ct) == (h, e)) = false := by
        change (r.ad.1 == h && r.ct == e) = false; rw [hct, Bool.and_false]
      simp only [List.map_cons, List.find?_cons, hf]
      exact ih fun r' hr' => hmem r' (List.mem_cons_of_mem _ hr')
  | some p =>
    revert hmem; induction sM.1.inTransit with
    | nil => intro _; rfl
    | cons r _ ih =>
      intro hmem; have hr := hmem r List.mem_cons_self
      have hpred : ((r.ad.1, r.ct) == (h, e)) =
          (@BEq.beq _ instBEqOfDecidableEq r.ad (h, p) && @BEq.beq _ instBEqOfDecidableEq r.ct e) := by
        change (r.ad.1 == h && r.ct == e) = (decide (r.ad = (h, p)) && decide (r.ct = e))
        by_cases hce : r.ct = e
        · rcases hr_ad : r.ad with ⟨rh, rp⟩
          have hp : rp = p := by rw [hce, hpub, hr_ad] at hr; exact (Option.some.inj hr).symm
          subst hp
          by_cases hhe : rh = h
          · subst hhe; simp [hce]
          · simp [hhe, Bool.eq_false_iff.mpr (mt (hdr_beq_iff rh h).mp hhe), hce]
        · simp [hce, Bool.eq_false_iff.mpr (mt (ct_beq_iff r.ct e).mp hce)]
      simp only [List.map_cons, List.find?_cons, hpred]
      cases (@BEq.beq _ instBEqOfDecidableEq r.ad (h, p) && @BEq.beq _ instBEqOfDecidableEq r.ct e)
      · exact ih fun r' hr' => hmem r' (List.mem_cons_of_mem _ hr')
      · rfl

theorem activeSessInv_corruptSender {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    {k : BitVec 256} {ssLoc : RSnd} {rsLoc : RRcv} {bk : Bk Pt} {sM sL : SessHSt Pt ℓ}
    (hinv : ActiveSessInv C ℓ encT idOf false k ssLoc rsLoc bk sM sL) :
    ∃ sM',
      ((corruptSenderH (lChainPRG C.F) (hp 0 0 false) () : StateT (SessHSt Pt ℓ) ProbComp _)).run sM =
        pure (some ssLoc, sM') ∧
      ActiveSessInv C ℓ encT idOf false k ssLoc rsLoc { bk with sCorr := true } sM' sL := by
  rcases hinv with ⟨stR, hinv⟩
  rcases corruptSender_syncRM (aeH C ℓ encT idOf) (lChainPRG C.F) hinv.syncRM () with
    ⟨u, stR', sM', hR, hM, hsync', hce'⟩
  have hok' := inTransitOk_of_corruptSenderH (aeH C ℓ encT idOf) (lChainPRG C.F) hinv.syncRM hinv.ok_inTransit hM
  have hstR_eq := hinv.syncRM.stR_eq
  let stU : SessRState Pt ℓ :=
    { stR with senderCorruptedAt := some (stR.senderCorruptedAt.getD stR.lastSentIdx) }
  have hR_eval : (corruptSenderImpl () : StateT (SessRState Pt ℓ) ProbComp _).run stR =
      pure (some ssLoc, stU) := by
    have hend : stR.ended = false := by rw [hstR_eq]; exact hinv.not_ended
    dsimp only [stU]; simp [corruptSenderImpl, CryptoGames.FSAEAD.corruptSender, hend, hinv.ss_eq]
  rw [hR_eval] at hR; rcases Prod.mk.inj (pure_eq_iff.mp hR) with ⟨rfl, hstR'⟩; symm at hstR'
  have hend' : sM'.1.ended = false := by
    have : stR'.ended = sM'.1.ended := by rw [hsync'.stR_eq]; rfl
    rw [← this, hstR']; dsimp only [stU]; rw [hstR_eq]; exact hinv.not_ended
  refine ⟨sM', hM, mk_activeSessInv_of_stR_eq hsync' (fun h => Bool.noConfusion h) hstR'
    hinv.ss_eq hinv.rs_eq hend' (by dsimp only [stU]; rw [hstR_eq]; exact hinv.chal_nil) hok'
    (by dsimp only [stU]; rw [hstR_eq]; exact hinv.pub_inTransit)
    (by dsimp only [stU]; rw [hstR_eq]; exact hinv.bk_count)
    (hce'.resolve_right (by simp [hend'])).symm
    (by dsimp only [stU]; rw [hstR_eq]; exact hinv.bk_trans)⟩

theorem activeSessInv_transmit {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (hrt : SignalRoundTripShort protoSignalCodec)
    (ℓ : ℕ) (hℓ : ℓ + 16 < rustLenBound) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    {phase1 : Bool} {k : BitVec 256} {ssLoc : RSnd} {rsLoc : RRcv} {bk : Bk Pt} {sM sL : SessHSt Pt ℓ}
    (hinv : ActiveSessInv C ℓ encT idOf phase1 k ssLoc rsLoc bk sM sL)
    (h : Header Pt) (pm : LibsignalMsgPublicPart × Plain ℓ) (hshort : pm.1.shortB = true) :
    let o := (fsH C ℓ encT idOf).send ssLoc h pm
    let cnt' := bk.fsCount + 1
    let bk' : Bk Pt := { bk with fsCount := cnt', fsTrans := (cnt', h, o.2) :: bk.fsTrans }
    ∃ sM' sL',
      (transmitHWith (idH C ℓ encT) (aeH C ℓ encT idOf) (lChainPRG C.F) (hp 0 0 false)
        (DG (lChainPRG C.F)) noSpec ((h, pm.1), pm.2)).run sM = pure (some o.2, sM') ∧
      (phase1 = true →
        (transmitHWith (idH C ℓ encT) (aeH C ℓ encT idOf) (lChainPRG C.F) (hp 0 0 true)
          (DG (lChainPRG C.F)) noSpec ((h, pm.1), pm.2)).run sL = pure (some o.2, sL')) ∧
      ActiveSessInv C ℓ encT idOf phase1 k o.1 rsLoc bk' sM' sL' := by
  rcases hinv with ⟨stR, hinv⟩
  let ideal := idH C ℓ encT; let ae := aeH C ℓ encT idOf; let G := lChainPRG C.F
  intro o cnt' bk'
  have ho_eq : o = (fromAEADPRG ae G maxForwardJumps).send stR.senderState (h, pm.1) pm.2 := by
    rw [← hinv.ss_eq]; exact lFS_send_eq C protoSignalCodec ℓ encT idOf maxForwardJumps ssLoc h pm
  let stU : SessRState Pt ℓ :=
    { stR with senderState := o.1, lastSentIdx := stR.lastSentIdx + 1
               inTransit := ⟨stR.lastSentIdx + 1, (h, pm.1), pm.2, o.2⟩ :: stR.inTransit }
  have hR_eval : (transmitImpl (fromAEADPRG ae G maxForwardJumps) ((h, pm.1), pm.2)).run stR =
      pure (some o.2, stU) := by
    have hend : stR.ended = false := by rw [hinv.syncRM.stR_eq]; exact hinv.not_ended
    dsimp only [stU]; simp [transmitImpl, CryptoGames.FSAEAD.transmit, hend, ← ho_eq]
  have hstep : ∃ u stR' sM' sL',
      (transmitImpl (fromAEADPRG ae G maxForwardJumps) ((h, pm.1), pm.2)).run stR = pure (u, stR') ∧
      (transmitHWith ideal ae G (hp 0 0 false) (DG G) noSpec ((h, pm.1), pm.2)).run sM = pure (u, sM') ∧
      (phase1 = true →
        (transmitHWith ideal ae G (hp 0 0 true) (DG G) noSpec ((h, pm.1), pm.2)).run sL = pure (u, sL')) ∧
      SyncRM ae G k stR' sM' ∧ (phase1 = true → SyncRML ae G k stR' sM' sL') ∧
      sM'.1.ended = false ∧ bk'.sCorr = sM'.1.senderCorruptedAt.isSome := by
    cases phase1 with
    | false =>
      rcases transmit_syncRM ideal ae G maxForwardJumps hinv.syncRM ((h, pm.1), pm.2) with
        ⟨u, stR', sM', hR, hM, hsync', hca, hend⟩
      exact ⟨u, stR', sM', sL, hR, hM, fun h => Bool.noConfusion h, hsync',
        fun h => Bool.noConfusion h, hend.trans hinv.not_ended, by dsimp only [bk']; rw [hinv.bk_corr, hca]⟩
    | true =>
      rcases transmit_syncRML ideal ae G maxForwardJumps (hinv.syncRML rfl) ((h, pm.1), pm.2) with
        ⟨u, stR', sM', sL', hR, hM, hL, hsyncL'⟩
      exact ⟨u, stR', sM', sL', hR, hM, fun _ => hL, hsyncL'.syncRM, fun _ => hsyncL',
        hsyncL'.not_ended, by dsimp only [bk']; rw [hinv.bk_corr, (hinv.syncRML rfl).uncorr, hsyncL'.uncorr]⟩
  rcases hstep with ⟨u, stR', sM', sL', hR, hM, hL, hsync', hsyncL', hend', hcorr'⟩
  rw [hR_eval] at hR; rcases Prod.mk.inj (pure_eq_iff.mp hR) with ⟨rfl, hstR'⟩; symm at hstR'
  have hok' := inTransitOk_of_transmitH ideal ae G hinv.syncRM.wf_seed hinv.ok_inTransit hshort hM
  have hstR_mk := hinv.syncRM.stR_eq
  have hpub_o : lPubOf protoSignalCodec o.2.2 = some pm.1 := by
    have hmem : ⟨sM.1.lastSentIdx + 1, (h, pm.1), pm.2, o.2⟩ ∈ sM'.1.inTransit := by
      have h1 : stR'.inTransit = sM'.1.inTransit := by rw [hsync'.stR_eq]; rfl
      rw [← h1, hstR']; dsimp only [stU]; rw [hstR_mk]; simp [mkRState]
    rcases hsync'.wf_state.inTransit_valid _ hmem with ⟨_, _, hct⟩
    rw [show o.2.2 = (lAead C protoSignalCodec ℓ encT idOf).enc
      (keyAt G k (sM.1.lastSentIdx + 1 - 1)) ((sM.1.lastSentIdx + 1, h), pm.1) pm.2 from
      congrArg Prod.snd hct]
    exact lPubOf_enc_short_proof C protoSignalCodec hrt ℓ hℓ encT idOf _ _ pm.1 pm.2 hshort
  refine ⟨sM', sL', hM, hL, mk_activeSessInv_of_stR_eq hsync' hsyncL' hstR' rfl hinv.rs_eq hend'
    (by dsimp only [stU]; rw [hstR_mk]; exact hinv.chal_nil) hok'
    (fun r hr => by
      dsimp only [stU] at hr; rcases List.mem_cons.mp hr with rfl | hr
      · exact hpub_o
      · rw [hstR_mk] at hr; exact hinv.pub_inTransit r hr)
    (by dsimp only [bk', cnt', stU]; rw [hstR_mk]; exact congrArg (· + 1) hinv.bk_count)
    hcorr' (by dsimp only [bk', cnt', stU]; rw [hstR_mk]; simp [mkRState, hinv.bk_trans, hinv.bk_count])⟩

theorem activeSessInv_deliver {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (hD : ∀ k x, C.D k (C.E k x) = x) (hrt : SignalRoundTripShort protoSignalCodec)
    (ℓ : ℕ) (hℓ : ℓ + 16 < rustLenBound) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    {phase1 : Bool} {k : BitVec 256} {ssLoc : RSnd} {rsLoc : RRcv} {bk : Bk Pt} {sM sL : SessHSt Pt ℓ}
    (hinv : ActiveSessInv C ℓ encT idOf phase1 k ssLoc rsLoc bk sM sL)
    (h : Header Pt) (e : Ct) {mEntry : ℕ × Header Pt × Ct}
    (hmatch : bk.fsTrans.find? (fun x => x.2 == (h, e)) = some mEntry) :
    ∃ p : LibsignalMsgPublicPart,
      lPubOf protoSignalCodec e.2 = some p ∧
      match (fsH C ℓ encT idOf).receive rsLoc h e with
      | none =>
        ∃ sM' sL',
          (deliverH (aeH C ℓ encT idOf) (lChainPRG C.F) maxForwardJumps (hp 0 0 false)
            (DG (lChainPRG C.F)) noSpec ((h, p), e)).run sM = pure (some .rejected, sM') ∧
          (phase1 = true →
            (deliverH (aeH C ℓ encT idOf) (lChainPRG C.F) maxForwardJumps (hp 0 0 true)
              (DG (lChainPRG C.F)) noSpec ((h, p), e)).run sL = pure (some .rejected, sL')) ∧
          ActiveSessInv C ℓ encT idOf phase1 k ssLoc rsLoc bk sM' sL'
      | some (rsLoc', idxOut, pmOut) =>
        mEntry.1 = idxOut ∧
        ∃ sM' sL',
          (deliverH (aeH C ℓ encT idOf) (lChainPRG C.F) maxForwardJumps (hp 0 0 false)
            (DG (lChainPRG C.F)) noSpec ((h, p), e)).run sM = pure (some (.accepted idxOut (some pmOut.2)), sM') ∧
          (phase1 = true →
            (deliverH (aeH C ℓ encT idOf) (lChainPRG C.F) maxForwardJumps (hp 0 0 true)
              (DG (lChainPRG C.F)) noSpec ((h, p), e)).run sL = pure (some (.accepted idxOut (some pmOut.2)), sL')) ∧
          pmOut.1 = p ∧
          ActiveSessInv C ℓ encT idOf phase1 k ssLoc rsLoc'
            { bk with fsTrans := bk.fsTrans.filter (·.1 != mEntry.1) } sM' sL' := by
  let ae := aeH C ℓ encT idOf; let G := lChainPRG C.F
  have hae := lAeadR_correctOn_short_proof C hD protoSignalCodec hrt ℓ hℓ encT idOf
  have hiff := activeSessInv_matched_iff C ℓ encT idOf hinv h e
  rcases hinv with ⟨stR, hinv⟩; rw [hmatch] at hiff
  cases hpub : lPubOf protoSignalCodec e.2 with
  | none => rw [hpub] at hiff; cases hiff
  | some p =>
    refine ⟨p, rfl, ?_⟩; rw [hpub] at hiff; dsimp only at hiff
    cases hfind : sM.1.inTransit.find? (fun r =>
        @BEq.beq _ instBEqOfDecidableEq r.ad (h, p) &&
        @BEq.beq _ instBEqOfDecidableEq r.ct e) with
    | none => rw [hfind] at hiff; cases hiff
    | some r =>
      rw [hfind] at hiff; dsimp only [Option.map] at hiff; injection hiff with hmEntry
      have hr_pred := List.find?_some hfind; simp only [Bool.and_eq_true] at hr_pred
      rcases hinv.syncRM.wf_state.inTransit_valid r (List.mem_of_find?_eq_some hfind) with ⟨_, _, hct⟩
      have hr_idx : r.idx = e.1 :=
        (congrArg Prod.fst ((of_decide_eq_true hr_pred.2).symm.trans hct)).symm
      have hfind_eq : (sM.1.inTransit.find? fun x =>
          @BEq.beq _ instBEqOfDecidableEq x.ad (h, p) &&
          @BEq.beq _ (@instBEqProd ℕ LibsignalCiphertextWithSalt32
            instBEqOfDecidableEq instBEqOfDecidableEq) x.ct (e.1, e.2)) = some r := by
        simp only [ct_instBEq_eq]; exact hfind
      have hstR_mk := hinv.syncRM.stR_eq
      have hrecv_lFS : (fsH C ℓ encT idOf).receive rsLoc h e =
          ((fromAEADPRG ae G maxForwardJumps).receive stR.receiverState (h, p) e).map
            (fun o => (o.1, o.2.1, (p, o.2.2))) := by rw [hinv.rs_eq, lFS_receive_eq, hpub]
      have hstep : ∃ u stR' sM' sL',
          (deliverImpl (fromAEADPRG ae G maxForwardJumps) ((h, p), e)).run stR = pure (u, stR') ∧
          (deliverH ae G maxForwardJumps (hp 0 0 false) (DG G) noSpec ((h, p), e)).run sM = pure (u, sM') ∧
          (phase1 = true →
            (deliverH ae G maxForwardJumps (hp 0 0 true) (DG G) noSpec ((h, p), e)).run sL = pure (u, sL')) ∧
          SyncRM ae G k stR' sM' ∧ (phase1 = true → SyncRML ae G k stR' sM' sL') ∧
          InTransitOk (fun hp : Header Pt × LibsignalMsgPublicPart => hp.2.shortB) sM'.1 ∧
          sM'.1.ended = false ∧ bk.sCorr = sM'.1.senderCorruptedAt.isSome := by
        cases phase1 with
        | false =>
          rcases deliver_syncRM_on ae G maxForwardJumps hae hinv.syncRM hinv.ok_inTransit
            ((h, p), e) with ⟨u, stR', sM', hR, hM, hsync', hok', hca, hend⟩
          exact ⟨u, stR', sM', sL, hR, hM, fun h => Bool.noConfusion h, hsync',
            fun h => Bool.noConfusion h, hok', hend.trans hinv.not_ended, by rw [hinv.bk_corr, hca]⟩
        | true =>
          rcases deliver_syncRML_on ae G maxForwardJumps hae (hinv.syncRML rfl) hinv.ok_inTransit
            ((h, p), e) with ⟨u, stR', sM', sL', hR, hM, hL, hsyncL', hok'⟩
          exact ⟨u, stR', sM', sL', hR, hM, fun _ => hL, hsyncL'.syncRM, fun _ => hsyncL', hok',
            hsyncL'.not_ended, by rw [hinv.bk_corr, (hinv.syncRML rfl).uncorr, hsyncL'.uncorr]⟩
      rcases hstep with ⟨u, stR', sM', sL', hR, hM, hL, hsync', hsyncL', hok', hend', hcorr'⟩
      have hR_unf := hR; rw [hstR_mk] at hR_unf
      simp only [deliverImpl, CryptoGames.FSAEAD.Thm5.Ends.modifyGet_run,
        CryptoGames.FSAEAD.deliver, mkRState, hinv.not_ended, Bool.false_eq_true, ↓reduceIte,
        hfind, hinv.chal_nil, List.contains_nil] at hR_unf
      cases hrec : (fromAEADPRG ae G maxForwardJumps).receive
          (mkRState G k sM.1).receiverState (h, p) e with
      | none =>
        rw [hrecv_lFS, show (fromAEADPRG ae G maxForwardJumps).receive stR.receiverState (h, p) e =
          none by rw [hstR_mk]; exact hrec, Option.map_none]
        dsimp only [ae, G, mkRState] at hrec hR_unf; rw [hrec] at hR_unf; dsimp only at hR_unf
        rcases Prod.mk.inj (pure_eq_iff.mp hR_unf) with ⟨rfl, hstR'⟩; symm at hstR'
        exact ⟨sM', sL', hM, hL, mk_activeSessInv_of_stR_eq hsync' hsyncL' hstR'
          (by rw [hinv.ss_eq, hstR_mk]; rfl) (by rw [hinv.rs_eq, hstR_mk]; rfl) hend'
          rfl hok' hinv.pub_inTransit hinv.bk_count hcorr' hinv.bk_trans⟩
      | some rim =>
        rcases rim with ⟨rs', idxOut, msgOut⟩
        rw [hrecv_lFS, show (fromAEADPRG ae G maxForwardJumps).receive stR.receiverState (h, p) e =
          some (rs', idxOut, msgOut) by rw [hstR_mk]; exact hrec, Option.map_some]
        dsimp only [ae, G, mkRState] at hrec hR_unf; rw [hrec] at hR_unf; dsimp only at hR_unf
        rcases Prod.mk.inj (pure_eq_iff.mp hR_unf) with ⟨rfl, hstR'⟩; symm at hstR'
        dsimp only [CryptoGames.FSAEAD.State.removeFromTransit] at hstR'
        have hM_check := hM
        rw [deliverH_run_of_wfSeed ae G maxForwardJumps (hp 0 0 false) (DG G)
          hinv.syncRM.wf_seed hinv.syncRM.wf_state.inTransit_valid
          hinv.syncRM.wf_state.sent_le_keys (h, p) e.1 e.2] at hM_check
        simp only [hinv.not_ended, Bool.false_eq_true, ↓reduceIte, hfind_eq, hinv.chal_nil,
          List.contains_nil] at hM_check
        have hidx : e.1 = idxOut := by
          split_ifs at hM_check <;>
            (obtain ⟨hacc, _⟩ := Prod.ext_iff.mp (pure_eq_iff.mp hM_check); cases hacc; try rfl)
        have hmEntry1 : mEntry.1 = idxOut := by rw [hmEntry]; dsimp only; rw [hr_idx, hidx]
        exact ⟨hmEntry1, sM', sL', hM, hL, rfl, mk_activeSessInv_of_stR_eq hsync' hsyncL' hstR'
          (by rw [hinv.ss_eq, hstR_mk]; rfl) rfl hend' rfl hok'
          (fun r' hr' => hinv.pub_inTransit r' (List.mem_filter.mp hr').1) hinv.bk_count hcorr'
          (by dsimp only; rw [hmEntry1, ← hidx, ← hr_idx, hinv.bk_trans, List.filter_map]; rfl)⟩

private theorem activeSessInv_inject_post {Pt : Type} [DecidableEq Pt]
    {C : Crypto} {ℓ : ℕ} {encT : Pt → PublicKey} {idOf : Party → IdentityKey}
    {phase1 : Bool} {k : BitVec 256} {ssLoc : RSnd} {rsLoc : RRcv} {bk : Bk Pt}
    {sM sL sM' sL' : SessHSt Pt ℓ} {stR stR' : SessRState Pt ℓ}
    (hinv : ActiveSessInvAt C ℓ encT idOf phase1 k ssLoc rsLoc bk sM sL stR)
    (h : Header Pt) (e : Ct) (p : LibsignalMsgPublicPart) (hpub : lPubOf protoSignalCodec e.2 = some p)
    (hany_impl : (sM.1.inTransit.any fun r =>
      @BEq.beq _ instBEqOfDecidableEq r.ad (h, p) &&
      @BEq.beq _ instBEqOfDecidableEq r.ct e) = false)
    {u : Option (ReceiveResult (Plain ℓ))}
    (hR : (injectImpl (fromAEADPRG (aeH C ℓ encT idOf) (lChainPRG C.F) maxForwardJumps)
      ((h, p), e)).run stR = pure (u, stR'))
    (hsync' : SyncRM (aeH C ℓ encT idOf) (lChainPRG C.F) k stR' sM')
    (hsyncL' : phase1 = true → SyncRML (aeH C ℓ encT idOf) (lChainPRG C.F) k stR' sM' sL')
    (hok' : InTransitOk (fun hp : Header Pt × LibsignalMsgPublicPart => hp.2.shortB) sM'.1)
    (hend' : sM'.1.ended = false) (hcorr' : bk.sCorr = sM'.1.senderCorruptedAt.isSome) :
    match (fsH C ℓ encT idOf).receive rsLoc h e with
    | none => u = some .rejected ∧ ActiveSessInv C ℓ encT idOf phase1 k ssLoc rsLoc bk sM' sL'
    | some (rsLoc', idxOut, pmOut) =>
      u = some (.accepted idxOut (some pmOut.2)) ∧ pmOut.1 = p ∧
      ActiveSessInv C ℓ encT idOf phase1 k ssLoc rsLoc'
        { bk with fsTrans := bk.fsTrans.filter (·.1 != idxOut) } sM' sL' := by
  let ae := aeH C ℓ encT idOf; let G := lChainPRG C.F
  have hstR_mk := hinv.syncRM.stR_eq
  have hrecv_lFS : (fsH C ℓ encT idOf).receive rsLoc h e =
      ((fromAEADPRG ae G maxForwardJumps).receive stR.receiverState (h, p) e).map
        (fun o => (o.1, o.2.1, (p, o.2.2))) := by rw [hinv.rs_eq, lFS_receive_eq, hpub]
  have hR_unf := hR; rw [hstR_mk] at hR_unf
  simp only [injectImpl, CryptoGames.FSAEAD.Thm5.Ends.modifyGet_run, CryptoGames.FSAEAD.inject,
    mkRState, hinv.not_ended, hany_impl, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hR_unf
  cases hrec : (fromAEADPRG ae G maxForwardJumps).receive
      (mkRState G k sM.1).receiverState (h, p) e with
  | none =>
    rw [hrecv_lFS, show (fromAEADPRG ae G maxForwardJumps).receive stR.receiverState (h, p) e =
      none by rw [hstR_mk]; exact hrec, Option.map_none]
    dsimp only [ae, G, mkRState] at hrec hR_unf; rw [hrec] at hR_unf; dsimp only at hR_unf
    rcases Prod.mk.inj (pure_eq_iff.mp hR_unf) with ⟨hu, hstR'⟩; symm at hstR'
    exact ⟨hu.symm, mk_activeSessInv_of_stR_eq hsync' hsyncL' hstR'
      (by rw [hinv.ss_eq, hstR_mk]; rfl) (by rw [hinv.rs_eq, hstR_mk]; rfl) hend'
      hinv.chal_nil hok' hinv.pub_inTransit hinv.bk_count hcorr' hinv.bk_trans⟩
  | some rim =>
    rcases rim with ⟨rs', idxOut, msgOut⟩
    rw [hrecv_lFS, show (fromAEADPRG ae G maxForwardJumps).receive stR.receiverState (h, p) e =
      some (rs', idxOut, msgOut) by rw [hstR_mk]; exact hrec, Option.map_some]
    dsimp only [ae, G, mkRState] at hrec hR_unf; rw [hrec] at hR_unf; dsimp only at hR_unf
    rcases Prod.mk.inj (pure_eq_iff.mp hR_unf) with ⟨hu, hstR'⟩; symm at hstR'
    dsimp only [CryptoGames.FSAEAD.State.removeFromTransit] at hstR'
    exact ⟨hu.symm, rfl, mk_activeSessInv_of_stR_eq hsync' hsyncL' hstR'
      (by rw [hinv.ss_eq, hstR_mk]; rfl) rfl hend' (by simp [hinv.chal_nil]) hok'
      (fun r' hr' => hinv.pub_inTransit r' (List.mem_filter.mp hr').1)
      hinv.bk_count hcorr' (by dsimp only; rw [hinv.bk_trans, List.filter_map]; rfl)⟩

private theorem activeSessInv_inTransit_any_false {Pt : Type} [DecidableEq Pt]
    {C : Crypto} {ℓ : ℕ} {encT : Pt → PublicKey} {idOf : Party → IdentityKey}
    {phase1 : Bool} {k : BitVec 256} {ssLoc : RSnd} {rsLoc : RRcv} {bk : Bk Pt} {sM sL : SessHSt Pt ℓ}
    (hinv : ActiveSessInv C ℓ encT idOf phase1 k ssLoc rsLoc bk sM sL)
    (h : Header Pt) (e : Ct) (hmatch_none : bk.fsTrans.find? (fun x => x.2 == (h, e)) = none)
    (p : LibsignalMsgPublicPart) (hpub : lPubOf protoSignalCodec e.2 = some p) :
    (sM.1.inTransit.any fun r =>
      @BEq.beq _ instBEqOfDecidableEq r.ad (h, p) &&
      @BEq.beq _ instBEqOfDecidableEq r.ct e) = false := by
  have hiff := activeSessInv_matched_iff C ℓ encT idOf hinv h e
  rw [hmatch_none, hpub] at hiff; dsimp only at hiff
  refine List.any_eq_false.mpr (List.find?_eq_none.mp ?_)
  cases hf : sM.1.inTransit.find? _ with | none => rfl | some _ => rw [hf] at hiff; cases hiff

theorem activeSessInv_inject_phase2 {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    {k : BitVec 256} {ssLoc : RSnd} {rsLoc : RRcv} {bk : Bk Pt} {sM sL : SessHSt Pt ℓ}
    (hinv : ActiveSessInv C ℓ encT idOf false k ssLoc rsLoc bk sM sL)
    (hscorr : bk.sCorr = true) (h : Header Pt) (e : Ct)
    (hmatch_none : bk.fsTrans.find? (fun x => x.2 == (h, e)) = none)
    (p : LibsignalMsgPublicPart) (hpub : lPubOf protoSignalCodec e.2 = some p) :
    match (fsH C ℓ encT idOf).receive rsLoc h e with
    | none =>
      ∃ sM',
        (injectH (aeH C ℓ encT idOf) (lChainPRG C.F) maxForwardJumps (hp 0 0 false)
          (DG (lChainPRG C.F)) noSpec ((h, p), e)).run sM = pure (some .rejected, sM') ∧
        ActiveSessInv C ℓ encT idOf false k ssLoc rsLoc bk sM' sL
    | some (rsLoc', idxOut, pmOut) =>
      ∃ sM',
        (injectH (aeH C ℓ encT idOf) (lChainPRG C.F) maxForwardJumps (hp 0 0 false)
          (DG (lChainPRG C.F)) noSpec ((h, p), e)).run sM = pure (some (.accepted idxOut (some pmOut.2)), sM') ∧
        pmOut.1 = p ∧
        ActiveSessInv C ℓ encT idOf false k ssLoc rsLoc'
          { bk with fsTrans := bk.fsTrans.filter (·.1 != idxOut) } sM' sL := by
  let ae := aeH C ℓ encT idOf; let G := lChainPRG C.F
  have hany := activeSessInv_inTransit_any_false hinv h e hmatch_none p hpub
  rcases hinv with ⟨stR, hinv⟩
  rcases inject_syncRM_of_not_lookahead ae G maxForwardJumps hinv.syncRM ((h, p), e)
      (fun _ _ _ _ hun => by have := hinv.bk_corr; rw [hscorr, hun] at this; cases this) with
    ⟨u, stR', sM', hR, hM, hsync', hca, hend, _, _⟩
  have hok' := inTransitOk_of_injectH_not_lookahead ae G maxForwardJumps hinv.syncRM hinv.ok_inTransit
    (fun _ _ _ _ hun => by have := hinv.bk_corr; rw [hscorr, hun] at this; cases this) hM
  have hpost := activeSessInv_inject_post (sL' := sL) hinv h e p hpub hany hR hsync'
    (fun h => Bool.noConfusion h) hok' (hend.trans hinv.not_ended) (by rw [hinv.bk_corr, hca])
  cases hrec : (fsH C ℓ encT idOf).receive rsLoc h e with
  | none => rw [hrec] at hpost; exact ⟨sM', hpost.1 ▸ hM, hpost.2⟩
  | some rim => rcases rim with ⟨_, _, _⟩; rw [hrec] at hpost; exact ⟨sM', hpost.1 ▸ hM, hpost.2.1, hpost.2.2⟩

theorem activeSessInv_inject_phase1 {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    {k : BitVec 256} {ssLoc : RSnd} {rsLoc : RRcv} {bk : Bk Pt} {sM sL : SessHSt Pt ℓ}
    (hinv : ActiveSessInv C ℓ encT idOf true k ssLoc rsLoc bk sM sL)
    (h : Header Pt) (e : Ct) (hmatch_none : bk.fsTrans.find? (fun x => x.2 == (h, e)) = none)
    (p : LibsignalMsgPublicPart) (hpub : lPubOf protoSignalCodec e.2 = some p) :
    (∃ msg sL', bk.sCorr = false ∧ bk.fsCount < e.1 ∧
      (injectH (aeH C ℓ encT idOf) (lChainPRG C.F) maxForwardJumps (hp 0 0 true)
        (DG (lChainPRG C.F)) noSpec ((h, p), e)).run sL = pure (some (.accepted e.1 (some msg)), sL')) ∨
    match (fsH C ℓ encT idOf).receive rsLoc h e with
    | none =>
      ∃ sM' sL',
        (injectH (aeH C ℓ encT idOf) (lChainPRG C.F) maxForwardJumps (hp 0 0 false)
          (DG (lChainPRG C.F)) noSpec ((h, p), e)).run sM = pure (some .rejected, sM') ∧
        (injectH (aeH C ℓ encT idOf) (lChainPRG C.F) maxForwardJumps (hp 0 0 true)
          (DG (lChainPRG C.F)) noSpec ((h, p), e)).run sL = pure (some .rejected, sL') ∧
        ActiveSessInv C ℓ encT idOf true k ssLoc rsLoc bk sM' sL'
    | some (rsLoc', idxOut, pmOut) =>
      ∃ sM' sL',
        (injectH (aeH C ℓ encT idOf) (lChainPRG C.F) maxForwardJumps (hp 0 0 false)
          (DG (lChainPRG C.F)) noSpec ((h, p), e)).run sM = pure (some (.accepted idxOut (some pmOut.2)), sM') ∧
        (injectH (aeH C ℓ encT idOf) (lChainPRG C.F) maxForwardJumps (hp 0 0 true)
          (DG (lChainPRG C.F)) noSpec ((h, p), e)).run sL = pure (some (.accepted idxOut (some pmOut.2)), sL') ∧
        (bk.sCorr = false → idxOut ≤ bk.fsCount) ∧ pmOut.1 = p ∧
        ActiveSessInv C ℓ encT idOf true k ssLoc rsLoc'
          { bk with fsTrans := bk.fsTrans.filter (·.1 != idxOut) } sM' sL' := by
  let ae := aeH C ℓ encT idOf; let G := lChainPRG C.F
  have hany_impl := activeSessInv_inTransit_any_false hinv h e hmatch_none p hpub
  rcases hinv with ⟨stR, hinv⟩; have hsyncL := hinv.syncRML rfl
  have hany_false : (sM.1.inTransit.any fun r =>
      @BEq.beq _ instBEqOfDecidableEq r.ad (h, p) &&
      @BEq.beq _ (@instBEqProd ℕ LibsignalCiphertextWithSalt32
        instBEqOfDecidableEq instBEqOfDecidableEq) r.ct (e.1, e.2)) = false := by
    simp only [ct_instBEq_eq]; exact hany_impl
  have hbk_uncorr : bk.sCorr = false := by rw [hinv.bk_corr, hsyncL.uncorr]; rfl
  by_cases hlook : e.1 ∉ sM.1.skipped ∧
      ¬ (e.1 ≤ sM.1.receiverIdx ∨ maxForwardJumps < e.1 - sM.1.receiverIdx - 1) ∧
      sM.1.lastSentIdx < e.1
  · rcases hlook with ⟨hcont, hout, hlt⟩
    cases hdec : ae.dec (keyAt G k (e.1 - 1)) (e.1, (h, p)) e.2 with
    | some msg =>
      left
      rcases injectL_lookahead_some_accepted ae G maxForwardJumps hsyncL (h, p) e.1 e.2 msg
        hinv.not_ended hany_false hcont hout hlt hdec with ⟨sL', hL⟩
      exact ⟨msg, sL', hbk_uncorr, by rw [hinv.bk_count]; exact hlt, hL⟩
    | none =>
      right
      rcases CryptoGames.FSAEAD.Thm5.Ends.inject_syncRML_of_lookahead_none ae G maxForwardJumps
        hsyncL (h, p) e.1 e.2 hinv.not_ended hany_false hcont hout hlt hdec with
        ⟨u, stR', sM', sL', hR, hM, hL, hsyncL'⟩
      have hok' := inTransitOk_of_injectH_lookahead_none ae G maxForwardJumps (h, p) e.1 e.2
        hinv.ok_inTransit hinv.not_ended hany_false hcont hout hlt hsyncL.uncorr hM
      have hpost := activeSessInv_inject_post hinv h e p hpub hany_impl hR hsyncL'.syncRM
        (fun _ => hsyncL') hok' hsyncL'.not_ended (by rw [hbk_uncorr, hsyncL'.uncorr]; rfl)
      have hrec_none : (fsH C ℓ encT idOf).receive rsLoc h e = none := by
        rw [hinv.rs_eq, lFS_receive_eq, hpub, hinv.syncRM.stR_eq]; dsimp only
        erw [CryptoGames.FSAEAD.Thm5.Ends.receive_real_of_in_window ae G maxForwardJumps k
          sM.1.receiverIdx sM.1.skipped (h, p) e.1 e.2 hcont hout]; simp [hdec]
      rw [hrec_none] at hpost ⊢; exact ⟨sM', sL', hpost.1 ▸ hM, hpost.1 ▸ hL, hpost.2⟩
  · right
    rcases inject_syncRML_of_not_lookahead ae G maxForwardJumps hsyncL ((h, p), e)
        (fun _ _ hc ho _ => by by_contra hgt; exact hlook ⟨hc, ho, Nat.lt_of_not_ge hgt⟩) with
      ⟨u, stR', sM', sL', hR, hM, hL, hsyncL'⟩
    have hok' := inTransitOk_of_injectH_not_lookahead ae G maxForwardJumps hinv.syncRM hinv.ok_inTransit
      (fun _ _ hc ho _ => by by_contra hgt; exact hlook ⟨hc, ho, Nat.lt_of_not_ge hgt⟩) hM
    have hpost := activeSessInv_inject_post hinv h e p hpub hany_impl hR hsyncL'.syncRM
      (fun _ => hsyncL') hok' hsyncL'.not_ended (by rw [hbk_uncorr, hsyncL'.uncorr]; rfl)
    cases hrec : (fsH C ℓ encT idOf).receive rsLoc h e with
    | none => rw [hrec] at hpost; exact ⟨sM', sL', hpost.1 ▸ hM, hpost.1 ▸ hL, hpost.2⟩
    | some rim =>
      rcases rim with ⟨rsLoc', idxOut, pmOut⟩; rw [hrec] at hpost
      have hM' := hpost.1 ▸ hM
      have hidx_le : idxOut ≤ bk.fsCount := by
        rw [hinv.bk_count]; have hM_check := hM'
        rw [injectH_run_of_wfSeed_not_lookahead ae G maxForwardJumps false hinv.syncRM.wf_seed
          hinv.syncRM.wf_state.skipped_bounds hinv.syncRM.wf_state.rcv_le_keys
          (fun j hj hlt => isCompromised_of_wfState_lt ae G hinv.syncRM.wf_state
            (le_of_lt (hinv.syncRM.wf_state.skipped_bounds j hj).2) hlt)
          (h, p) e.1 e.2 (fun _ _ hc ho hlt => False.elim (hlook ⟨hc, ho, hlt⟩))] at hM_check
        simp only [hinv.not_ended, hany_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hM_check
        split_ifs at hM_check with hcont hout
        · cases hdec : ae.dec (keyAt G k (e.1 - 1)) (e.1, (h, p)) e.2 <;>
            (simp only [hdec] at hM_check
             obtain ⟨hacc, _⟩ := Prod.ext_iff.mp (pure_eq_iff.mp hM_check); cases hacc)
          have hb := (hinv.syncRM.wf_state.skipped_bounds e.1 hcont).2
          have hr := hinv.syncRM.wf_state.rcv_le_sent_of_uncorr hsyncL.uncorr; omega
        · obtain ⟨hacc, _⟩ := Prod.ext_iff.mp (pure_eq_iff.mp hM_check); cases hacc
        · cases hdec : ae.dec (keyAt G k (e.1 - 1)) (e.1, (h, p)) e.2 <;>
            (simp only [hdec] at hM_check
             obtain ⟨hacc, _⟩ := Prod.ext_iff.mp (pure_eq_iff.mp hM_check); cases hacc)
          by_contra hgt; exact hlook ⟨hcont, hout, Nat.lt_of_not_ge hgt⟩
      exact ⟨sM', sL', hM', hpost.1 ▸ hL, fun _ => hidx_le, hpost.2.1, hpost.2.2⟩

end

end Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopHalt
