/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.HaltedSessionCore -- proof-setup: allow-public-import
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Refinement.Epoch0Events
public import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.HiddenSaltBound -- proof-setup: allow-public-import
public import Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge -- proof-setup: allow-public-import
import Computational.Proofs.HeadlineV1.SendShortC
import Computational.Proofs.SignalWireRoundTrip

/-!
# Tracker-halted epoch-0 bound and `KemFailSessionTrack` specializations

Proves the parametric tracker-halted epoch-0 bound and instantiates `HaltedTracker` to
`KemFailSessionTrack` and `Refinement.KemFailTrackState` via `kemBridgeToSim`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.E2E.HaltedSessionChain

open scoped ENNReal
open MeasureTheory (Measure)
open OracleComp OracleSpec

open Computational.Proofs.E2E.HaltedSessionCore
  (paramsV1 GenHaltedM liftStateT_run_state stateT_lift_get_run stateT_lift_set_run
   HaltedTracker sendStepGenHalted transmitRGenHalted challRGenHalted deliverRGenHalted
   oracleImplRGenHalted runRGenHalted gameRGenHalted uniformStartDistinguisherGenHalted
   eps0EventGenHalted epoch0DistinguisherGenHalted mkStepDeliverTracker
   evalDist_runRGenHalted_eq_bind_fromEpoch0 boolBias_mixUGenHaltedWithSpqr_le)
export Computational.Proofs.E2E.HaltedSessionCore (paramsV1)
open Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge
  (kemBraidParty KemFailTrackState KemFailSessionTrack initKemFailTrack
   stepKemFailSend stepKemFailDeliver transmitRTrackHalted challRTrackHalted
   deliverRTrackHalted oracleImplRTrackHalted runRTrackHalted gameRTrackHalted
   sampledSessionPqrOf libsignalSessionPqrOf gameRTrackHalted_eq_bind_runRTrackHalted)
open _root_.CryptoGames (Party SMSchemeR)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.CKA (DHFun)
open _root_.CryptoGames.Ratchet (RootKey rootKdf)
open _root_.CryptoGames.Ratchet.LibsignalInst
  (X25519RealizesDh dummyKey configR1OnCurve ratchetKeyAdmissible
   libsignalSessionScheme libsignalSessionSchemeFromEpoch0Keys)
open _root_.CryptoGames.Ratchet.LibsignalSim (rootKdfAsPrg configEpoch0Distinguisher)
open _root_.CryptoGames.LibsignalSession
  (Crypto ShaCompress GhostState PublicKey IdentityKey Params KeyPair Spqr SignalMessage)
open _root_.CryptoGames.LibsignalSM (LibAdv)
open _root_.CryptoGames.LibsignalSM.Proofs.RoundTrip (RtHyp)
open _root_.CryptoGames.LibsignalSM.Proofs.Refinement
  (GameSt GameInv TransShort winPred eps0IdealUnit prgReal_true_le sample_prod_bind
   patchParty patchGameState patchGameState_epMgmt patchGameState_accept initState_patchGameState
   send_record_patchGameState epMgmt_corrs record_corrs transShort_epMgmt transShort_record
   transShort_accept ct_length_lt_of_inTransit send_ct_length_lt
   ratchetKeyAdmissible_length_lt_of_tryFrom evalDist_bind_le_const evalDist_sample_split
   isAliceSpkQuery testSpk testSpk_le_unit receive_patchGameState_of_not_spk
   receive_patchGameState_of_spk_test_false d0Oracle_inject_le d0Oracle_corr_le)
open _root_.CryptoGames.SM
  (ConfigR GameState Adversary AdversaryComp RecvResult spec initState samIfNec
   noBobSendInEpoch0 deliverR MakesAtMostQueries)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSession (signalRoundTripShort_proto signalEncodeFits32_proto)
open CryptoVerification.LibsignalSession.HeadlineV1 (lengthsOk_paramsIdsWithSpqr_v1)
open CryptoVerification.LibsignalSpqrV1 (MlKem coinBytes spqrV1SessionUniformCoins)
open CryptoVerification.SpqrV1Sync.Braid (noneMsg)
open CryptoVerification.E2E
  (Bytes KeyU paramsIdsWithSpqr sessionSchemeU configRefuseEarlyBobCorr)
open CryptoVerification.E2E.Signed (prgAvg prgReal_avg prgIdeal_avg)

/-! ## Parametric halted epoch-0 bound -/

section Epoch0GenHalted

variable {Tr PQ PQC : Type} [Inhabited PQ] [SampleableType PQC]
  (ht : HaltedTracker Tr PQC (List (BitVec 8))) (P : Params PQ PQC) (ℓ : ℕ)
  (onImage : List (BitVec 8) → Bool) (qep : ℕ)

private def d0ImplGenHalted :
    QueryImpl (unifSpec + spec (GhostState PQ) (Plain ℓ) PQC (List (BitVec 8)))
      (GenHaltedM Tr (GhostState PQ) (Plain ℓ) (List (BitVec 8))) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (GenHaltedM Tr (GhostState PQ) (Plain ℓ) (List (BitVec 8))) +
    oracleImplRGenHalted ht
      (libsignalSessionSchemeFromEpoch0Keys P ℓ 0 0) 3 qep (configEpoch0Distinguisher onImage)

private theorem d0GenHalted_sendStep_preserves_corrs (Q : Party) (r : Option PQC)
    (checkCh : GameSt PQ ℓ → Bool) (mkMsg : GameSt PQ ℓ → GameSt PQ ℓ → Plain ℓ) (isCh : Bool)
    (s : GameSt PQ ℓ) (tr : Tr) (h : s.corrs.contains (.B, 0) = true)
    (F : (Option (List (BitVec 8)) × GameSt PQ ℓ) × Tr → ProbComp Bool)
    (hF : ∀ u s' tr', s'.corrs.contains (.B, 0) = true → 𝒟[F ((u, s'), tr')] {true} ≤ 0) :
    𝒟[(((sendStepGenHalted ht (libsignalSessionSchemeFromEpoch0Keys P ℓ 0 0) 3 qep
        (configEpoch0Distinguisher onImage) Q r checkCh mkMsg isCh).run s).run tr) >>= F] {true} ≤ 0 := by
  unfold sendStepGenHalted; simp only [StateT.run_bind, StateT.run_get, pure_bind]
  split
  · exact hF none s tr h
  · split
    · exact hF none s tr h
    · simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind]
      refine evalDist_bind_le_const _ _ 0 fun cb => ?_
      cases hep : s.epMgmt 3 qep Q cb.2 with
      | none => exact hF none s tr h
      | some s₁ =>
        dsimp only []
        split
        · exact hF none s tr h
        · simp only [StateT.run_bind, stateT_lift_get_run, pure_bind]
          cases ht.checkHalt tr Q cb.1 with
          | some tr_h => simp only [StateT.run_bind, stateT_lift_set_run, StateT.run_pure, pure_bind]; exact hF none s tr_h h
          | none =>
            simp only [StateT.run_bind, StateT.run_set, stateT_lift_set_run, StateT.run_pure, pure_bind]
            exact hF _ _ _ (by rw [record_corrs, epMgmt_corrs s s₁ 3 qep Q cb.2 hep]; exact h)

private theorem d0GenHalted_preserves_corrs
    (t : (unifSpec + spec (GhostState PQ) (Plain ℓ) PQC (List (BitVec 8))).Domain)
    (s : GameSt PQ ℓ) (tr : Tr) (h : s.corrs.contains (.B, 0) = true)
    (F : ((unifSpec + spec (GhostState PQ) (Plain ℓ) PQC (List (BitVec 8))).Range t ×
        GameSt PQ ℓ) × Tr → ProbComp Bool)
    (hF : ∀ u s' tr', s'.corrs.contains (.B, 0) = true → 𝒟[F ((u, s'), tr')] {true} ≤ 0) :
    𝒟[(((d0ImplGenHalted ht P ℓ onImage qep t).run s).run tr) >>= F] {true} ≤ 0 := by
  rcases t with q_u | ((((⟨Q, m, r⟩ | ⟨Q, m₀, m₁, r⟩) | ⟨Q, c⟩) | ⟨Q, c⟩) | Q)
  · exact evalDist_bind_le_const (query (spec := unifSpec) q_u) _ 0 fun u => hF u s tr h
  · exact d0GenHalted_sendStep_preserves_corrs ht P ℓ onImage qep Q r _ _ false s tr h F hF
  · exact d0GenHalted_sendStep_preserves_corrs ht P ℓ onImage qep Q r _ _ true s tr h F hF
  · have hd := CryptoGames.LibsignalSM.Proofs.Refinement.d0Oracle_preserves_corrs P ℓ onImage qep
      (.inr (.inl (.inl (.inr (Q, c))))) s h
      (fun us => F (us, match us.1 with | some (.accepted _ _ _) => ht.onAccept tr Q c | _ => tr))
      (fun u s' hs' => hF u s' _ hs')
    refine (le_of_eq ?_).trans hd
    congr 1; congr 1
    change (((deliverRGenHalted ht (libsignalSessionSchemeFromEpoch0Keys P ℓ 0 0)
      (configEpoch0Distinguisher onImage) (Q, c)).run s).run tr) >>= F = _
    unfold deliverRGenHalted CryptoGames.LibsignalSM.Proofs.Refinement.d0Impl CryptoGames.SM.oracleImplR
    simp only [QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
      StateT.run_bind, liftStateT_run_state, pure_bind, bind_assoc]
    refine bind_congr fun ⟨res, s'⟩ => ?_
    cases res with | none => simp | some rr => cases rr <;> simp [StateT.run_lift, StateT.run_modify]
  · simpa only [d0ImplGenHalted, QueryImpl.add_apply, oracleImplRGenHalted, liftStateT_run_state,
      CryptoGames.LibsignalSM.Proofs.Refinement.d0Impl, CryptoGames.SM.oracleImplR,
      bind_assoc, pure_bind] using
      CryptoGames.LibsignalSM.Proofs.Refinement.d0Oracle_preserves_corrs P ℓ onImage qep
        (.inr (.inl (.inr (Q, c)))) s h (fun us => F (us, tr)) (fun u s' hs' => hF u s' tr hs')
  · simpa only [d0ImplGenHalted, QueryImpl.add_apply, oracleImplRGenHalted, liftStateT_run_state,
      CryptoGames.LibsignalSM.Proofs.Refinement.d0Impl, CryptoGames.SM.oracleImplR,
      bind_assoc, pure_bind] using
      CryptoGames.LibsignalSM.Proofs.Refinement.d0Oracle_preserves_corrs P ℓ onImage qep
        (.inr (.inr Q)) s h (fun us => F (us, tr)) (fun u s' hs' => hF u s' tr hs')

private theorem evalDist_winPred_genHalted_of_corrs {α : Type}
    (oa : AdversaryComp (GhostState PQ) (Plain ℓ) PQC (List (BitVec 8)) α)
    (s : GameSt PQ ℓ) (tr : Tr) (h : (s.corrs.contains (.B, 0)) = true) :
    𝒟[(((simulateQ (d0ImplGenHalted ht P ℓ onImage qep) oa).run s).run tr) >>=
        fun z => pure (winPred z.1.2)] {true} ≤ 0 := by
  induction oa using OracleComp.inductionOn generalizing s tr with
  | pure a => simp [winPred]; exact fun _ => List.contains_iff_mem.mp h
  | query_bind t r ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_eq, map_eq_bind_pure_comp, Function.comp_apply, pure_bind, StateT.run_bind, bind_assoc]
    exact d0GenHalted_preserves_corrs ht P ℓ onImage qep t s tr h _ ih

private theorem d0GenHalted_sendStep_le (spk : PublicKey)
    (sRef : GameSt PQ ℓ) (tr : Tr) (hinv : GameInv P spk sRef) (hts : TransShort sRef)
    (hrt : RtHyp P ℓ) (Q : Party) (r : Option PQC)
    (checkCh : GameSt PQ ℓ → Bool) (hcheck : ∀ ck0 s₁, checkCh (patchGameState ck0 s₁) = checkCh s₁)
    (mkMsg : GameSt PQ ℓ → GameSt PQ ℓ → Plain ℓ)
    (hmsg : ∀ ck0 s₁, mkMsg (patchGameState ck0 sRef) (patchGameState ck0 s₁) = mkMsg sRef s₁)
    (isCh : Bool) (B : ℝ≥0∞)
    (G : Option (List (BitVec 8)) → GameSt PQ ℓ → Tr → ProbComp Bool)
    (hG : ∀ u sRef' tr', GameInv P spk sRef' → TransShort sRef' →
      𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun ck0 =>
          G u (patchGameState ck0 sRef') tr'] {true} ≤ B) :
    𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun ck0 =>
        (((sendStepGenHalted ht (libsignalSessionSchemeFromEpoch0Keys P ℓ 0 0) 3 qep
            (configEpoch0Distinguisher onImage) Q r checkCh mkMsg isCh).run
            (patchGameState ck0 sRef)).run tr) >>= fun z => G z.1.1 z.1.2 z.2] {true} ≤ B := by
  have hok : ∀ ck0, (configEpoch0Distinguisher onImage).sendOK (patchGameState ck0 sRef) Q =
      noBobSendInEpoch0 sRef Q := fun _ => rfl
  have hwin : ∀ ck0, (patchGameState ck0 sRef).win = sRef.win := fun _ => rfl
  unfold sendStepGenHalted
  simp only [StateT.run_bind, StateT.run_get, pure_bind, hok, hwin]
  by_cases hs : (!noBobSendInEpoch0 sRef Q) = true
  · simp only [hs, ↓reduceIte, StateT.run_pure, pure_bind]; exact hG none sRef tr hinv hts
  · have hsend : noBobSendInEpoch0 sRef Q = true := by simpa using hs
    by_cases hw : sRef.win = true
    · simp only [hs, hw, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind]; exact hG none sRef tr hinv hts
    · simp only [hs, hw, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
        monadLift_self, bind_assoc, pure_bind, patchGameState_epMgmt]
      rw [OracleComp.evalDist_bind_bind_swap ($ᵗ BitVec 256) (samIfNec r)]
      refine evalDist_bind_le_const (samIfNec r) _ B fun cb => ?_
      cases hep : sRef.epMgmt 3 qep Q cb.2 with
      | none => simp only [Option.map_none, StateT.run_pure, pure_bind]; exact hG none sRef tr hinv hts
      | some s₁ =>
        dsimp only [Option.map]; simp only [hcheck _ s₁, hmsg _ s₁]
        by_cases hch : checkCh s₁ = true
        · simp only [hch, ↓reduceIte, StateT.run_pure, pure_bind]; exact hG none sRef tr hinv hts
        · simp only [hch, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, stateT_lift_get_run, pure_bind]
          cases ht.checkHalt tr Q cb.1 with
          | some tr_h =>
            simp only [StateT.run_bind, stateT_lift_set_run, StateT.run_pure, pure_bind]
            exact hG none sRef tr_h hinv hts
          | none =>
            simp only [StateT.run_bind, StateT.run_set, stateT_lift_set_run, StateT.run_pure, pure_bind]
            obtain ⟨_, _, h3⟩ := send_record_patchGameState P ℓ 0 spk sRef s₁ qep Q (mkMsg sRef s₁) cb.1 cb.2 isCh hinv hsend hep
            refine le_trans (le_of_eq ?_)
              (hG (some ((libsignalSessionSchemeFromEpoch0Keys P ℓ 0 0).send (s₁.st Q) (mkMsg sRef s₁) cb.1).2) _
                (ht.onSend tr Q cb.1 ((libsignalSessionSchemeFromEpoch0Keys P ℓ 0 0).send (s₁.st Q) (mkMsg sRef s₁) cb.1).2) h3
                (transShort_record (transShort_epMgmt hep hts) 3 Q _ _ _ (send_ct_length_lt P ℓ hrt _ _ _)))
            refine congrArg (fun x : ProbComp Bool => 𝒟[x] {true}) (bind_congr fun ck0 => ?_)
            obtain ⟨hc1, hc2, _⟩ := send_record_patchGameState P ℓ ck0 spk sRef s₁ qep Q (mkMsg sRef s₁) cb.1 cb.2 isCh hinv hsend hep
            rw [hc2, hc1]

private theorem d0GenHalted_deliver_le (spk : PublicKey)
    (sRef : GameSt PQ ℓ) (tr : Tr) (hinv : GameInv P spk sRef) (hts : TransShort sRef)
    (Q : Party) (c : List (BitVec 8)) (B : ℝ≥0∞)
    (G : Option (RecvResult (Plain ℓ)) → GameSt PQ ℓ → Tr → ProbComp Bool)
    (hG : ∀ u sRef' tr', GameInv P spk sRef' → TransShort sRef' →
      𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun ck0 =>
          G u (patchGameState ck0 sRef') tr'] {true} ≤ B) :
    𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun ck0 =>
        (((deliverRGenHalted ht (libsignalSessionSchemeFromEpoch0Keys P ℓ 0 0)
            (configEpoch0Distinguisher onImage) (Q, c)).run
            (patchGameState ck0 sRef)).run tr) >>= fun z => G z.1.1 z.1.2 z.2] {true} ≤
      eps0IdealUnit P.C.F + B := by
  have hrun : ∀ ck0,
      (((deliverRGenHalted ht (libsignalSessionSchemeFromEpoch0Keys P ℓ 0 0)
          (configEpoch0Distinguisher onImage) (Q, c)).run (patchGameState ck0 sRef)).run tr) =
      (((deliverR (libsignalSessionSchemeFromEpoch0Keys P ℓ 0 0)
          (configEpoch0Distinguisher onImage) (Q, c)).run (patchGameState ck0 sRef)) >>=
        fun (res, s') => pure ((res, s'),
          match res with | some (.accepted _ _ _) => ht.onAccept tr Q c | _ => tr)) := fun ck0 => by
    unfold deliverRGenHalted
    simp only [StateT.run_bind, liftStateT_run_state, pure_bind, bind_assoc]
    refine bind_congr fun ⟨res, s'⟩ => ?_
    cases res with | none => rfl | some rr => cases rr <;> simp [StateT.run_lift, StateT.run_modify]
  simp only [hrun, bind_assoc, pure_bind]
  unfold deliverR
  have hwin : ∀ ck0, (patchGameState ck0 sRef).win = sRef.win := fun _ => rfl
  have htr : ∀ ck0, (patchGameState ck0 sRef).inTransit Q.other c = sRef.inTransit Q.other c := fun _ => rfl
  have hch : ∀ ck0, (patchGameState ck0 sRef).chall = sRef.chall := fun _ => rfl
  have hmust : ∀ ck0 r, ((configEpoch0Distinguisher (PQ := PQ) (ℓ := ℓ) onImage).base.deliverWin &&
      (configEpoch0Distinguisher (PQ := PQ) (ℓ := ℓ) onImage).must (patchGameState ck0 sRef) Q r) = false := fun _ _ => rfl
  simp only [StateT.run_bind, StateT.run_get, pure_bind, hwin, htr, hch, hmust, Bool.false_and]
  by_cases hw : sRef.win = true
  · simp only [hw, ↓reduceIte, StateT.run_pure, pure_bind]
    exact (hG none sRef tr hinv hts).trans le_add_self
  · simp only [hw, Bool.false_eq_true, ↓reduceIte]
    cases h_in : sRef.inTransit Q.other c with
    | none => simp only [StateT.run_pure, pure_bind]; exact (hG none sRef tr hinv hts).trans le_add_self
    | some r =>
      have hr_pos : 0 < r.pos.epoch := hinv.2.2.2.2 r (List.mem_of_find?_eq_some h_in)
      simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind]
      by_cases hspk : isAliceSpkQuery P spk Q (sRef.st .A) c = true
      · refine (evalDist_sample_split (testSpk P (sRef.st .A).session.pqRatchetState c)
          _ (fun ck0 => G (some .rejected) (patchGameState ck0 sRef) tr) ?_).trans ?_
        · intro ck0 htest
          have hnone : ∀ rc, (libsignalSessionSchemeFromEpoch0Keys P ℓ 0 0).receive
              ((patchGameState ck0 sRef).st Q) c rc = none :=
            fun rc => (receive_patchGameState_of_spk_test_false P ℓ ck0 spk sRef Q c rc hinv hspk htest).2
          simp only [hnone, StateT.run_pure, pure_bind, OracleComp.evalDist_bind_const ($ᵗ BitVec 256)]
          exact le_rfl
        · exact add_le_add (testSpk_le_unit P _ c (ct_length_lt_of_inTransit hts Q.other c r h_in))
            (hG (some .rejected) sRef tr hinv hts)
      · have hnspk : isAliceSpkQuery P spk Q (sRef.st .A) c = false := Bool.eq_false_iff.mpr hspk
        rw [OracleComp.evalDist_bind_bind_swap ($ᵗ BitVec 256) ($ᵗ BitVec 256)]
        refine evalDist_bind_le_const ($ᵗ BitVec 256) _ (eps0IdealUnit P.C.F + B) fun rc => ?_
        cases hrecv : (libsignalSessionSchemeFromEpoch0Keys P ℓ 0 0).receive (sRef.st Q) c rc with
        | none =>
          have hnone : ∀ ck0, (libsignalSessionSchemeFromEpoch0Keys P ℓ 0 0).receive
              ((patchGameState ck0 sRef).st Q) c rc = none := fun ck0 => by
            rw [(receive_patchGameState_of_not_spk P ℓ ck0 spk sRef Q c rc hinv hnspk).1, hrecv]; rfl
          simp only [hnone, StateT.run_pure, pure_bind]
          exact (hG (some .rejected) sRef tr hinv hts).trans le_add_self
        | some val =>
          rcases val with ⟨st', t', i', m'⟩
          have hsome : ∀ ck0, (libsignalSessionSchemeFromEpoch0Keys P ℓ 0 0).receive
              ((patchGameState ck0 sRef).st Q) c rc = some (patchParty ck0 Q st', t', i', m') := fun ck0 => by
            rw [(receive_patchGameState_of_not_spk P ℓ ck0 spk sRef Q c rc hinv hnspk).1, hrecv]; rfl
          have hinv' : GameInv P spk (sRef.accept Q st' r.pos) :=
            ((receive_patchGameState_of_not_spk P ℓ 0 spk sRef Q c rc hinv hnspk).2
              st' t' i' m' hrecv).2 r.pos (fun _ => hr_pos)
          simp only [hsome, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, patchGameState_accept]
          exact (hG _ (sRef.accept Q st' r.pos) (ht.onAccept tr Q c)
            hinv' (transShort_accept hts Q st' r.pos)).trans le_add_self

private theorem evalDist_d0Exp_genHalted_le {α : Type}
    (spk : PublicKey) (hrt : RtHyp P ℓ)
    (honImg : ∀ c msg, onImage c = true → SignalMessage.tryFrom P.codec c = .ok msg → c.length < 2 ^ 32)
    {p : (unifSpec + spec (GhostState PQ) (Plain ℓ) PQC (List (BitVec 8))).Domain → Prop}
    [DecidablePred p] (hp_inl : ∀ t, ¬ p (.inl t)) (hp_inr : ∀ t, p (.inr t))
    (oa : AdversaryComp (GhostState PQ) (Plain ℓ) PQC (List (BitVec 8)) α)
    {rem : ℕ} (hq : oa.IsQueryBoundP p rem)
    (sRef : GameSt PQ ℓ) (tr : Tr) (hinv : GameInv P spk sRef) (hts : TransShort sRef) :
    𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun ck0 =>
        (((simulateQ (d0ImplGenHalted ht P ℓ onImage qep) oa).run
            (patchGameState ck0 sRef)).run tr) >>= fun z => pure (winPred z.1.2)] {true} ≤
      (rem : ℕ) * eps0IdealUnit P.C.F := by
  induction oa using OracleComp.inductionOn generalizing rem sRef tr with
  | pure a =>
    have hw : ∀ ck0, winPred (patchGameState ck0 sRef) = false := fun ck0 => by
      unfold winPred patchGameState; dsimp only []; rw [hinv.2.2.1, hinv.2.2.2.1]; rfl
    simp [hw]
  | query_bind t r ih =>
    rw [OracleComp.isQueryBoundP_query_bind_iff] at hq
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_eq, map_eq_bind_pure_comp, Function.comp_apply, pure_bind, StateT.run_bind, bind_assoc]
    rcases t with q_u | q_sm
    · have hq' : ∀ u, (r u).IsQueryBoundP p rem := fun u => by simpa [hp_inl q_u] using hq.2 u
      have hinl : ∀ ck0, (((d0ImplGenHalted ht P ℓ onImage qep (.inl q_u)).run (patchGameState ck0 sRef)).run tr) =
          ((query (spec := unifSpec) q_u : ProbComp _) >>= fun u => pure ((u, patchGameState ck0 sRef), tr)) := fun _ => rfl
      simp only [hinl, bind_assoc, pure_bind]
      rw [OracleComp.evalDist_bind_bind_swap ($ᵗ BitVec 256) (query q_u)]
      exact evalDist_bind_le_const (query q_u) _ _ fun u => ih u (hq' u) sRef tr hinv hts
    · have hpos : 0 < rem := hq.1.resolve_left (not_not.mpr (hp_inr q_sm))
      have hq' : ∀ u, (r u).IsQueryBoundP p (rem - 1) := fun u => by simpa [hp_inr q_sm] using hq.2 u
      have hrem_eq : eps0IdealUnit P.C.F + (rem - 1 : ℕ) * eps0IdealUnit P.C.F = (rem : ℕ) * eps0IdealUnit P.C.F := by
        have h1 : (rem : ℝ≥0∞) = (1 : ℕ) + (rem - 1 : ℕ) := by norm_cast; omega
        rw [h1, add_mul, Nat.cast_one, one_mul]
      let G := fun u (s' : GameSt PQ ℓ) (tr' : Tr) =>
        (((simulateQ (d0ImplGenHalted ht P ℓ onImage qep) (r u)).run s').run tr') >>= fun z => pure (winPred z.1.2)
      have hG : ∀ u sRef' tr', GameInv P spk sRef' → TransShort sRef' →
          𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun ck0 =>
            G u (patchGameState ck0 sRef') tr'] {true} ≤ (rem - 1 : ℕ) * eps0IdealUnit P.C.F :=
        fun u sRef' tr' hinv' hts' => ih u (hq' u) sRef' tr' hinv' hts'
      rcases q_sm with (((⟨Q, msg, rc⟩ | ⟨Q, m₀, m₁, rc⟩) | ⟨Q, c⟩) | ⟨Q, c⟩) | Q
      · exact (d0GenHalted_sendStep_le ht P ℓ onImage qep spk sRef tr hinv hts hrt Q rc
          (fun _ => false) (fun _ _ => rfl) (fun _ _ => msg) (fun _ _ => rfl) false _ G hG).trans
          (le_add_self.trans_eq hrem_eq)
      · exact (d0GenHalted_sendStep_le ht P ℓ onImage qep spk sRef tr hinv hts hrt Q rc
          _ (fun _ _ => rfl) _ (fun _ _ => rfl) true _ G hG).trans
          (le_add_self.trans_eq hrem_eq)
      · exact (d0GenHalted_deliver_le ht P ℓ onImage spk sRef tr hinv hts Q c _ G hG).trans_eq hrem_eq
      · have hi := d0Oracle_inject_le P ℓ onImage honImg qep spk sRef hinv hts Q c
          ((rem - 1 : ℕ) * eps0IdealUnit P.C.F) (fun u s' => G u s' tr)
          (fun u sRef' hinv' hts' => hG u sRef' tr hinv' hts')
        refine (le_of_eq ?_).trans (hi.trans_eq hrem_eq)
        exact congrArg (fun x : ProbComp Bool => 𝒟[x] {true}) (bind_congr fun ck0 => by
          simp [G, d0ImplGenHalted, oracleImplRGenHalted, QueryImpl.add_apply_inr,
            QueryImpl.add_apply_inl, liftStateT_run_state])
      · have hc := d0Oracle_corr_le P ℓ onImage spk sRef hinv hts Q
          ((rem - 1 : ℕ) * eps0IdealUnit P.C.F) (fun u s' => G u s' tr)
          (fun u sRef' hinv' hts' => hG u sRef' tr hinv' hts')
          (fun u s' hs' => evalDist_winPred_genHalted_of_corrs ht P ℓ onImage qep (r u) s' tr hs')
        refine (le_of_eq ?_).trans (hc.trans (le_add_self.trans_eq hrem_eq))
        exact congrArg (fun x : ProbComp Bool => 𝒟[x] {true}) (bind_congr fun ck0 => by
          simp [G, d0ImplGenHalted, oracleImplRGenHalted, QueryImpl.add_apply_inr, liftStateT_run_state])

private theorem eps0_ideal_genHalted_le {Pt : Type}
    (initTrRest : (BitVec 256 × BitVec 256 × BitVec 256) → Tr)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (hrt : RtHyp P ℓ) (q : ℕ) (A : LibAdv PQ PQC ℓ) (hq : MakesAtMostQueries A q) :
    𝒟[PRGScheme.prgIdealExperiment
        (epoch0DistinguisherGenHalted initTrRest ht P ℓ
          (ratchetKeyAdmissible P.codec decT encT) qep A)] {true} ≤
      q * eps0IdealUnit P.C.F := by
  let onImage := ratchetKeyAdmissible P.codec decT encT
  unfold PRGScheme.prgIdealExperiment epoch0DistinguisherGenHalted runRGenHalted
  rw [sample_prod_bind]
  refine evalDist_bind_le_const ($ᵗ RootKey) _ _ fun rk0 => ?_
  rw [OracleComp.evalDist_bind_bind_swap ($ᵗ BitVec 256) ($ᵗ Bool)]
  refine evalDist_bind_le_const ($ᵗ Bool) _ _ fun b => ?_
  simp only [bind_assoc]
  rw [OracleComp.evalDist_bind_bind_swap ($ᵗ BitVec 256) ($ᵗ (RootKey × BitVec 256 × BitVec 256 × BitVec 256))]
  refine evalDist_bind_le_const _ _ _ fun k => ?_
  refine le_trans (le_of_eq ?_)
    (evalDist_d0Exp_genHalted_le ht P ℓ onImage qep (KeyPair.generate P.C k.2.1).publicKey hrt
      (fun c msg h1 h2 => ratchetKeyAdmissible_length_lt_of_tryFrom P.codec decT encT c msg h1 h2)
      (fun _ => by rintro ⟨⟩) (fun _ => rfl) A hq
      (initState (libsignalSessionSchemeFromEpoch0Keys P ℓ rk0 0).sendPart k b)
      (initTrRest k.2) (initState_patchGameState P ℓ rk0 0 k b).2 (fun r hr => by simp [initState] at hr))
  exact congrArg (fun m : ProbComp Bool => 𝒟[m] {true}) (bind_congr fun ck0 => by
    rw [(initState_patchGameState P ℓ rk0 ck0 k b).1]
    unfold d0ImplGenHalted oracleImplRGenHalted transmitRGenHalted challRGenHalted sendStepGenHalted
      deliverRGenHalted deliverR CryptoGames.SM.injectR CryptoGames.SM.corrR libsignalSessionSchemeFromEpoch0Keys
    rfl)

end Epoch0GenHalted

/-! ## `KemFailSessionTrack` specializations and tracker isomorphism -/

section KemFailTrackSpecializations

private def kemBridgeTracker (F : ShaCompress) (K : MlKem) {C : Type} [DecidableEq C] :
    HaltedTracker (KemFailSessionTrack F C) (BitVec 512) C :=
  mkStepDeliverTracker (stepKemFailSend F K) (fun tr' => tr'.cand.isSome)
    (fun tr tr' => { tr with cand := tr'.cand }) (stepKemFailDeliver F K)

private theorem runRTrackHalted_eq_genHalted {Key St Msg RCoins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType Key] [SampleableType RCoins]
    (pqrOf : Key → BitVec 256) (F : ShaCompress) (K : MlKem)
    (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C) (b : Bool) (A : Adversary St Msg (BitVec 512) C) :
    runRTrackHalted pqrOf F K sm Δ qep cfg b A =
      runRGenHalted (fun k => (initKemFailTrack F (pqrOf k), []))
        (kemBridgeTracker F K) sm Δ qep cfg b A := by
  have hstep : ∀ (P : Party) (r : Option (BitVec 512)) (checkCh : GameState St Msg C → Bool)
      (mkMsg : GameState St Msg C → GameState St Msg C → Msg) (isCh : Bool)
      (s : GameState St Msg C) (tr : KemFailTrackState F) (hw : List (C × Party)),
      (((do
          let s ← get
          if !cfg.sendOK s P then return none
          if s.win then return none
          let (coins, bad) ← StateT.lift (liftM (samIfNec r : ProbComp (BitVec 512 × Bool)))
          match s.epMgmt Δ qep P bad with
          | none => return none
          | some s₁ =>
            if checkCh s₁ then return none
            let (tr, hw) ← StateT.lift get
            let tr' := stepKemFailSend F K tr P coins
            if tr'.cand.isSome then StateT.lift (set ({ tr with cand := tr'.cand }, hw)); return none
            else
              let m := mkMsg s s₁
              let out := sm.send (s₁.st P) m coins
              set (s₁.record Δ P out.1 ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, out.2⟩ isCh)
              StateT.lift (set (tr', (out.2, P) :: hw))
              return some out.2 : GenHaltedM (KemFailSessionTrack F C) St Msg C (Option C)).run s).run (tr, hw)) =
      (((sendStepGenHalted (kemBridgeTracker F K) sm Δ qep cfg P r checkCh mkMsg isCh).run s).run (tr, hw)) := by
    intro P r checkCh mkMsg isCh s tr hw
    unfold sendStepGenHalted kemBridgeTracker mkStepDeliverTracker
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    by_cases h1 : (!cfg.sendOK s P) = true
    · simp [h1]
    · by_cases h2 : s.win = true
      · simp [h1, h2]
      · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift,
          StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind]
        refine bind_congr fun ⟨coins, bad⟩ => ?_
        cases s.epMgmt Δ qep P bad with
        | none => rfl
        | some s₁ =>
          dsimp only []
          by_cases hc : checkCh s₁ = true
          · simp [hc]
          · simp only [hc, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, stateT_lift_get_run, pure_bind]
            cases (stepKemFailSend F K tr P coins).cand.isSome <;> simp
  have htr : transmitRTrackHalted F K sm Δ qep cfg =
      transmitRGenHalted (kemBridgeTracker F K) sm Δ qep cfg := by
    funext ⟨P, m, r⟩; apply StateT.ext; intro s; apply StateT.ext; intro ⟨tr, hw⟩
    have h0 := hstep P r (fun _ => false) (fun _ _ => m) false s tr hw
    simp only [Bool.false_eq_true, ↓reduceIte] at h0; exact h0
  have hch : challRTrackHalted F K sm Δ qep cfg =
      challRGenHalted (kemBridgeTracker F K) sm Δ qep cfg := by
    funext ⟨P, m₀, m₁, r⟩; apply StateT.ext; intro s; apply StateT.ext; intro ⟨tr, hw⟩
    exact hstep P r (fun s₁ => !(s₁.safeCh Δ P) || !(cfg.base.challAllowedIn (s₁.epoch P)))
      (fun s s₁ => (cfg.base.challMsg (s₁.epoch P)).getD (if s.b then m₁ else m₀)) true s tr hw
  have hdel : deliverRTrackHalted F K sm cfg =
      deliverRGenHalted (kemBridgeTracker F K) sm cfg := by
    funext ⟨Q, w⟩; apply StateT.ext; intro s; apply StateT.ext; intro ⟨tr, hw⟩
    unfold deliverRTrackHalted deliverRGenHalted kemBridgeTracker mkStepDeliverTracker
    simp only [StateT.run_bind, stateT_lift_get_run, liftStateT_run_state, pure_bind, bind_assoc]
    refine bind_congr fun ⟨res, s'⟩ => ?_
    cases res with
    | none => simp
    | some rr =>
      cases rr <;> simp only [StateT.run_pure]
      cases hidx : hw.reverse.findIdx? (fun wp => wp.1 == w && wp.2 == Q.other) <;>
        simp [hidx, StateT.run_lift, StateT.run_modify]
  unfold runRTrackHalted runRGenHalted oracleImplRTrackHalted oracleImplRGenHalted
  rw [htr, hch, hdel]

private theorem gameRTrackHalted_eq_genHalted {Key St Msg RCoins C : Type}
    [DecidableEq Msg] [DecidableEq C] [SampleableType Key] [SampleableType RCoins]
    (pqrOf : Key → BitVec 256) (F : ShaCompress) (K : MlKem)
    (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C) (A : Adversary St Msg (BitVec 512) C) :
    gameRTrackHalted pqrOf F K sm Δ qep cfg A =
      gameRGenHalted (fun k => (initKemFailTrack F (pqrOf k), []))
        (kemBridgeTracker F K) sm Δ qep cfg A := by
  rw [gameRTrackHalted_eq_bind_runRTrackHalted]; unfold gameRGenHalted
  simp only [runRTrackHalted_eq_genHalted]

abbrev pqrOfFixedSpk := sampledSessionPqrOf

abbrev pqrOfSessionU (k : KeyU) : BitVec 256 := k.2.2.2

abbrev pqrOfEpoch0Keys := libsignalSessionPqrOf

/-- Online `KemFailSessionTrack`-halted uniform-start PRG distinguisher on `(rk0, ck0)`. -/
@[expose] def uniformStartDistinguisherTrackHalted (P : Params Bytes (BitVec 512)) (K : MlKem) (ℓ : ℕ)
    (cfg : ConfigR (GhostState Bytes) (Plain ℓ) Bytes) (qep : ℕ)
    (A : Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes) :
    PRGScheme.PRGAdversary (RootKey × BitVec 256) := fun rc => do
  let b ← ($ᵗ Bool : ProbComp Bool)
  let ((b', s), _) ←
    runRTrackHalted pqrOfEpoch0Keys P.C.F K
      (libsignalSessionSchemeFromEpoch0Keys P ℓ rc.1 rc.2) 3 qep cfg b A
  return (b == b' || s.win)

/-- Online `KemFailSessionTrack`-halted `eps0Event` in `libsignalSessionScheme`. -/
@[expose] def eps0EventTrackHalted {Pt : Type} (P : Params Bytes (BitVec 512)) (K : MlKem) (ℓ : ℕ)
    (encPt : Pt → Bytes) (lam : Pt) (onImage : Bytes → Bool) (qep : ℕ)
    (A : LibAdv Bytes (BitVec 512) ℓ) : ProbComp Bool := do
  let b ← ($ᵗ Bool : ProbComp Bool)
  let ((_, s), _) ←
    runRTrackHalted libsignalSessionPqrOf P.C.F K (libsignalSessionScheme P ℓ encPt lam) 3 qep
      (configEpoch0Distinguisher onImage) b A
  return (decide (0 < s.maxAcc .A 0) || s.win) && !(s.corrs.contains (.B, 0))

/-- Online `KemFailSessionTrack`-halted `epoch0Distinguisher` on `(rk0, ck0)`. -/
@[expose] def epoch0DistinguisherTrackHalted (P : Params Bytes (BitVec 512)) (K : MlKem) (ℓ : ℕ)
    (onImage : Bytes → Bool) (qep : ℕ)
    (A : Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes) :
    PRGScheme.PRGAdversary (RootKey × BitVec 256) := fun rc => do
  let b ← ($ᵗ Bool : ProbComp Bool)
  let ((_, s), _) ←
    runRTrackHalted pqrOfEpoch0Keys P.C.F K
      (libsignalSessionSchemeFromEpoch0Keys P ℓ rc.1 rc.2) 3 qep
      (configEpoch0Distinguisher onImage) b A
  return (decide (0 < s.maxAcc .A 0) || s.win) && !(s.corrs.contains (.B, 0))

/-- Tracker-halted U-mixture hop (`paramsIdsWithSpqr`). -/
theorem boolBias_mixUTrackHaltedWithSpqr_le {Pt α : Type}
    (Z : Crypto) (K : MlKem) (spqr : Spqr Bytes (BitVec 512)) {ℓ : ℕ}
    (encPt : Pt → Bytes) (lam : Pt) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (qep : ℕ) (oa : ProbComp α) (ida idb : α → IdentityKey)
    (A : α → Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes) :
    (𝒟[oa >>= fun o =>
        Prod.fst <$> gameRTrackHalted pqrOfSessionU Z.F K
          (sessionSchemeU (paramsIdsWithSpqr Z spqr (ida o) (idb o)) ℓ) 3 qep
          (configRefuseEarlyBobCorr decT encT) (A o)]).boolBias ≤
      (𝒟[oa >>= fun o =>
          Prod.fst <$> gameRTrackHalted libsignalSessionPqrOf Z.F K
            (libsignalSessionScheme (paramsIdsWithSpqr Z spqr (ida o) (idb o)) ℓ encPt lam) 3 qep
            (configR1OnCurve (ratchetKeyAdmissible protoSignalCodec decT encT))
            (A o).refuseCorrB0]).boolBias
        + 2 * (rootKdfAsPrg Z.F (encPt lam)).prgAdvantage
          (prgAvg oa fun o => uniformStartDistinguisherTrackHalted
            (paramsIdsWithSpqr Z spqr (ida o) (idb o)) K ℓ
            (configR1OnCurve (ratchetKeyAdmissible protoSignalCodec decT encT)) qep
            (A o).refuseCorrB0) := by
  have hDist : ∀ o, uniformStartDistinguisherTrackHalted (paramsIdsWithSpqr Z spqr (ida o) (idb o)) K ℓ
      (configR1OnCurve (ratchetKeyAdmissible protoSignalCodec decT encT)) qep (A o).refuseCorrB0 =
      uniformStartDistinguisherGenHalted (fun rest => (initKemFailTrack Z.F rest.2.2, []))
        (kemBridgeTracker Z.F K) (paramsIdsWithSpqr Z spqr (ida o) (idb o)) ℓ
        (configR1OnCurve (ratchetKeyAdmissible protoSignalCodec decT encT)) qep (A o).refuseCorrB0 := fun o => by
    funext rc; unfold uniformStartDistinguisherTrackHalted uniformStartDistinguisherGenHalted
      pqrOfEpoch0Keys libsignalSessionPqrOf
    simp only [runRTrackHalted_eq_genHalted]; rfl
  simp only [gameRTrackHalted_eq_genHalted, hDist]
  exact boolBias_mixUGenHaltedWithSpqr_le (fun rest => (initKemFailTrack Z.F rest.2.2, []))
    (kemBridgeTracker Z.F K) Z spqr encPt lam encT decT qep oa ida idb A

/-- Tracker-halted mixture epoch-0 bound (`paramsV1`, under `ℓ < 10 ^ 6`). -/
theorem evalDist_mixEps0TrackHalted_le_v1 {Pt α : Type} [Zero Pt]
    (Z : Crypto) (K : MlKem) {ℓ : ℕ} (hℓ : ℓ < 10 ^ 6)
    (_Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (_hX : X25519RealizesDh Z _Dh encPt encT)
    (_hdec : ∀ T, decT (encT T) = some T) (_hinj : Function.Injective encT)
    (_hdum : ∀ T, encT T ≠ dummyKey) (lam : Pt) (qep q : ℕ)
    (oa : ProbComp α) (ida idb : α → IdentityKey)
    (A : α → Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hq : ∀ o, MakesAtMostQueries (A o) q) :
    𝒟[oa >>= fun o => eps0EventTrackHalted
        (paramsV1 Z K (ida o) (idb o)) K ℓ encPt lam
        (ratchetKeyAdmissible protoSignalCodec decT encT) qep (A o)] {true} ≤
      (rootKdfAsPrg Z.F (encPt lam)).prgAdvantage
          (prgAvg oa fun o => epoch0DistinguisherTrackHalted
            (paramsV1 Z K (ida o) (idb o)) K ℓ
            (ratchetKeyAdmissible protoSignalCodec decT encT) qep (A o))
        + q * eps0IdealUnit Z.F := by
  let P := fun o => paramsV1 Z K (ida o) (idb o)
  let onImg := ratchetKeyAdmissible protoSignalCodec decT encT
  let initR := fun (rest : BitVec 256 × BitVec 256 × BitVec 256) => (initKemFailTrack Z.F rest.2.2, ([] : List (Bytes × Party)))
  have hE : ∀ o, eps0EventTrackHalted (P o) K ℓ encPt lam onImg qep (A o) =
      eps0EventGenHalted (fun k => initR k.2) (kemBridgeTracker Z.F K) (P o) ℓ encPt lam onImg qep (A o) := fun o => by
    unfold eps0EventTrackHalted eps0EventGenHalted libsignalSessionPqrOf; simp only [runRTrackHalted_eq_genHalted]; rfl
  have hD : ∀ o, epoch0DistinguisherTrackHalted (P o) K ℓ onImg qep (A o) =
      epoch0DistinguisherGenHalted initR (kemBridgeTracker Z.F K) (P o) ℓ onImg qep (A o) := fun o => by
    funext rc; unfold epoch0DistinguisherTrackHalted epoch0DistinguisherGenHalted pqrOfEpoch0Keys libsignalSessionPqrOf
    simp only [runRTrackHalted_eq_genHalted]; rfl
  change 𝒟[oa >>= fun o => eps0EventTrackHalted (P o) K ℓ encPt lam onImg qep (A o)] {true} ≤
    (rootKdfAsPrg Z.F (encPt lam)).prgAdvantage (prgAvg oa fun o => epoch0DistinguisherTrackHalted (P o) K ℓ onImg qep (A o)) + _
  simp only [hE, hD]
  have hR_gen : ∀ (P0 : Params Bytes (BitVec 512)) (B : Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes),
      𝒟[eps0EventGenHalted (fun k => initR k.2) (kemBridgeTracker Z.F K) P0 ℓ encPt lam onImg qep B] =
        𝒟[(rootKdfAsPrg P0.C.F (encPt lam)).prgRealExperiment
            (epoch0DistinguisherGenHalted initR (kemBridgeTracker Z.F K) P0 ℓ onImg qep B)] := fun P0 B =>
    evalDist_runRGenHalted_eq_bind_fromEpoch0 initR (kemBridgeTracker Z.F K) P0 ℓ
      (configEpoch0Distinguisher onImg) qep (libsignalSessionScheme P0 ℓ encPt lam)
      (fun rk => rootKdf P0.C.F rk (encPt lam))
      (by intro _ _; unfold oracleImplRGenHalted transmitRGenHalted challRGenHalted sendStepGenHalted
            deliverRGenHalted deliverR CryptoGames.SM.injectR CryptoGames.SM.corrR libsignalSessionSchemeFromEpoch0Keys libsignalSessionScheme; rfl)
      (by intro _ _ _ _; unfold initState SMSchemeR.sendPart libsignalSessionSchemeFromEpoch0Keys libsignalSessionScheme; rfl)
      (fun _ z => (decide (0 < z.1.2.maxAcc .A 0) || z.1.2.win) && !(z.1.2.corrs.contains (.B, 0))) B
  have hR : 𝒟[oa >>= fun o => eps0EventGenHalted (fun k => initR k.2) (kemBridgeTracker Z.F K) (P o) ℓ encPt lam onImg qep (A o)] =
      𝒟[(rootKdfAsPrg Z.F (encPt lam)).prgRealExperiment
          (prgAvg oa fun o => epoch0DistinguisherGenHalted initR (kemBridgeTracker Z.F K) (P o) ℓ onImg qep (A o))] := by
    rw [prgReal_avg]
    exact evalDist_bind_congr _ _ _ fun o => hR_gen (P o) (A o)
  rw [hR]
  refine (prgReal_true_le _ _).trans (add_le_add le_rfl ?_)
  rw [prgIdeal_avg]
  exact evalDist_bind_le_const oa _ _ fun o =>
    eps0_ideal_genHalted_le (kemBridgeTracker Z.F K) (P o) ℓ qep initR encT decT
      ⟨signalRoundTripShort_proto, lengthsOk_paramsIdsWithSpqr_v1 Z K (ida o) (idb o) ℓ hℓ,
        signalEncodeFits32_proto⟩ q (A o) (hq o)

/-! ### `Refinement.KemFailTrackState` tracker isomorphism -/

abbrev SimKemSessionTrack (F : ShaCompress) (C : Type) : Type :=
  CryptoGames.LibsignalSM.Proofs.Refinement.KemFailTrackState F × List (C × Party)

@[expose] def kemBridgeToSim {F : ShaCompress} (tr : KemFailTrackState F) :
    CryptoGames.LibsignalSM.Proofs.Refinement.KemFailTrackState F :=
  ⟨tr.e, tr.auth, tr.c, tr.st, tr.sentB, tr.sendCtr, tr.cand⟩

theorem kemBridgeToSim_stepSend (F : ShaCompress) (K : MlKem)
    (tr : KemFailTrackState F) (Q : Party) (r : BitVec 512) :
    kemBridgeToSim (stepKemFailSend F K tr Q r) =
      CryptoGames.LibsignalSM.Proofs.Refinement.stepKemFailSend F K (kemBridgeToSim tr) Q r := by
  rcases tr with ⟨e, auth, c, st, sentB, sendCtr, cand⟩
  unfold stepKemFailSend CryptoGames.LibsignalSM.Proofs.Refinement.stepKemFailSend kemBridgeToSim
  rw [show kemBraidParty Q = CryptoGames.LibsignalSM.Proofs.Refinement.kemBraidParty Q by cases Q <;> rfl]
  dsimp only []
  cases (st Q).send K (coinBytes r) with | error _ => rfl | ok val => rcases val with ⟨out, _⟩; rfl

theorem kemBridgeToSim_stepDeliver (F : ShaCompress) (K : MlKem)
    (tr : KemFailTrackState F) (Q : Party) (j : ℕ) :
    kemBridgeToSim (stepKemFailDeliver F K tr Q j) =
      CryptoGames.LibsignalSM.Proofs.Refinement.stepKemFailDeliver F K (kemBridgeToSim tr) Q j := by
  rcases tr with ⟨e, auth, c, st, sentB, sendCtr, cand⟩
  unfold stepKemFailDeliver CryptoGames.LibsignalSM.Proofs.Refinement.stepKemFailDeliver kemBridgeToSim
  dsimp only []
  cases sentB[j]? with
  | none => rfl
  | some m_n =>
    rcases m_n with ⟨m, _⟩; dsimp only []
    cases (st Q).recv K m with
    | error _ => rfl
    | ok out =>
      dsimp only []
      by_cases hm : m = noneMsg (e + 1#64)
      · simp only [hm, ↓reduceIte]; cases c <;> rfl
      · simp only [hm, ↓reduceIte]

end KemFailTrackSpecializations

end Computational.Proofs.E2E.HaltedSessionChain
