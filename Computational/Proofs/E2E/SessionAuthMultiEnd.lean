/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperBucketFS -- proof-setup: allow-public-import
public import Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2 -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.SessionAuthBridge -- proof-setup: allow-public-import
public import Computational.Proofs.SessionCostedFig8.TopAssembly -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.SessionAuthMultiEndBase -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.SessionAuthMultiEndBucket -- proof-setup: allow-public-import
import Computational.Proofs.E2E.SessionAuthMultiPot
import Computational.Proofs.E2E.SessionAuthWireEnd
import Computational.Proofs.E2E.SessionAuthPubToAD
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.IndexRestrictions

/-!
# Multi-Session Ideal-Cutoff (`multiSessEndWinProb = 0`) Proofs for `DeliverForgePaper`

Proves that at the ideal FS-AEAD hopping endpoint (`Thm5.hp cut cut la`, with
`cut = authHopCutoff maxForwardJumps qR la` and `min (2 * q) (q + 2) ≤ qR`), all
multi-session Stage-2 `DeliverForgePaper` FS-AEAD reductions output `true` with probability `0`:
1. `multiSessEndWinProb_redFSAuthDFShiftedPaperMultiGen_eq_zero{,_min}` (`B1` and `B2`)
2. `multiSessEndWinProb_redFSAuthDFPaperMulti_eq_zero` (single-epoch Stage-2)
3. `multiSessEndWinProb_redFSAuthDFPaperMultiBucket_eq_zero{,_min}` (re-exported from `Bucket`)-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Computational.Proofs.E2E.SessionAuthMultiEnd

public section

open scoped ENNReal MeasureTheory
open OracleSpec OracleComp
open _root_.CryptoGames (Party)
open _root_.CryptoGames.FSAEAD (RatchetSenderState RatchetReceiverState ReceiveResult withPub)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.CKA (DHFun dhScheme)
open _root_.CryptoGames.SM (Config GameState Pos Record healedBy maxOpt ltOpt lastLeakGuessAdmissible)
open _root_.CryptoGames.SM.Construction (
  Header Mode FSMultiState FSMultiBook PartyState mkParties
  liftFSMulti lookupMultiF regSessMulti regSessOptMulti
  rootFSMulti hooksFSMulti initFSMultiRaw runFSMultiDFPaper
  redFSAuthDFPaperMulti)
open _root_.CryptoGames.SM.Engine (
  VP Ctx EState Hooks Policy liftH abortE vSend vRecv commitE
  transmitE challE deliverE injectE injectEGen deliverForgeEGen coinsE authOut)
open _root_.CryptoGames.SM.Construction.DeliverForge (
  AdversaryDF MakesAtMostQueriesDF deliverForgeE deliverForgeEB1 injectEB1
  corrEPaper corrEShiftedPaper afterCorrShifted trivB1
  implEDFPaper implEDFShiftedPaperGen)
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open _root_.CryptoGames.Ratchet.LibsignalInst (
  LibsignalMsgPublicPart LibsignalCiphertextWithSalt32 lFS lIdeal lAeadR lChainPRG)
open _root_.CryptoGames.Ratchet.LibsignalSim (Fig8St Fig8C)
open _root_.CryptoGames.FSAEAD.Thm5 (
  HState DG transmitHWith corruptSenderH deliverH injectH hInit)
open _root_.CryptoGames.LibsignalSM.Proofs.IndexRestrictions (stateT_lift_run)
open _root_.CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open _root_.CryptoVerification.E2E.Signed.SessionWire (sessQueryAt)
open Computational.Proofs.E2E.SessionAuthBridge (authHopCutoff multiSessPubToAD)
open Computational.Proofs.SessionCostedFig8.TopAssembly (multiSessEndWinProb)
open Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2 (
  redFSAuthDFShiftedPaperMultiGen runFSMultiDFShiftedPaper)
open Computational.Proofs.E2E.SessionAuthMultiPot (
  redFSAuthDFShiftedPaperMultiGen_sess_isQueryBoundP_min
  redFSAuthDFPaperMulti_sess_isQueryBoundP)

section UnifiedPaperEnd

set_option linter.unusedSimpArgs false
variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]

private abbrev mkPaperHk (C : Crypto) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (Δcka : ℕ) (mo : Mode) (la : Bool) :=
  hooksFSMulti (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
    (EndFS Pt C ℓ encT idOf) Δcka mo false la

private abbrev mkPaperImpl (C : Crypto) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (Δcka qep : ℕ) (lOpt : Option ℕ) (b1 : Bool) (mo mo' : Mode) (la : Bool) :
    QueryImpl (EndDFSpec Pt ℓ) (StateT (PaperEState Pt ℓ) (OracleComp (PubMultiSpec Pt ℓ))) :=
  match lOpt with
  | none =>
    implEDFPaper (mkPaperHk C ℓ Dh encPt encT idOf Δcka mo la)
      (2 + Δcka) qep maxForwardJumps mo'.cfg mo'.policy
  | some l =>
    implEDFShiftedPaperGen b1 l (mkPaperHk C ℓ Dh encPt encT idOf Δcka mo la)
      (2 + Δcka) qep maxForwardJumps mo'.tStar mo'.cfg mo'.policy

/-! ## 1. Unified `la = true` Lookahead Safety (`lfWin = false`) -/

section EndLaTrue

attribute [local irreducible] PubLaSafe

private theorem implEDF_step_lfWin_la
    (C : Crypto) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (N Δcka qep : ℕ) (lOpt : Option ℕ) (b1 : Bool) (mo mo' : Mode)
    (q_in : (EndDFSpec Pt ℓ).Domain) (es : PaperEState Pt ℓ) (hlf : es.h.lfWin = false) :
    PubLaSafe C ℓ encT idOf N (fun p => p.2.h.lfWin = false)
      ((mkPaperImpl C ℓ Dh encPt encT idOf Δcka qep lOpt b1 mo mo' true q_in).run es) := by
  let cka := dhScheme Dh; let prng := CryptoGames.Ratchet.rootPRNG C.F encPt
  have hSendStep : ∀ s₁ P m pair r
      (k : Option (EndVP Pt × Fig8C Pt) →
        _root_.CryptoGames.SM.Engine.EM
          (_root_.CryptoGames.SM.Construction.FSMultiSpec SS256 RS256 Pt (MsgPub ℓ) CT32)
          (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt (BitVec 256)
          (SS256 ⊕ ℕ) (RS256 ⊕ ℕ) (MsgPub ℓ) CT32 (PaperHState Pt) (Option (Fig8C Pt))),
      (∀ res (es₁ : PaperEState Pt ℓ), es₁.h.lfWin = false →
        PubLaSafe C ℓ encT idOf N (fun p => p.2.h.lfWin = false) ((k res).run es₁)) →
      PubLaSafe C ℓ encT idOf N (fun p => p.2.h.lfWin = false)
        ((liftH (vSend (mkPaperHk C ℓ Dh encPt encT idOf Δcka mo true) s₁ P (s₁.st P) m pair r) >>= k).run es) := by
    intro s₁ P m pair r k hk
    rw [StateT.run_bind]
    exact (liftH_la_safe C ℓ encT idOf N _ es (vSend_hooksFSMulti_la_safe C ℓ encT idOf N cka prng
      Δcka mo false s₁ P (s₁.st P) m pair r es.h hlf)).bind fun ⟨res, es₁⟩ hlf₁ => hk res es₁ hlf₁
  have hRecvStep : ∀ (P : Party) (c : Fig8C Pt) (rec : Option (Record (MsgPub ℓ) (Fig8C Pt)))
      (k : Option (Option (EndVP Pt × ℕ × ℕ × MsgPub ℓ)) →
        _root_.CryptoGames.SM.Engine.EM
          (_root_.CryptoGames.SM.Construction.FSMultiSpec SS256 RS256 Pt (MsgPub ℓ) CT32)
          (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt (BitVec 256)
          (SS256 ⊕ ℕ) (RS256 ⊕ ℕ) (MsgPub ℓ) CT32 (PaperHState Pt)
          (Option (CryptoGames.SM.RecvResult (MsgPub ℓ)))),
      (∀ res (es₁ : PaperEState Pt ℓ), es₁.h.lfWin = false →
        PubLaSafe C ℓ encT idOf N (fun p => p.2.h.lfWin = false) ((k res).run es₁)) →
      PubLaSafe C ℓ encT idOf N (fun p => p.2.h.lfWin = false)
        ((liftH (vRecv (mkPaperHk C ℓ Dh encPt encT idOf Δcka mo true) es.g P (es.g.st P) c rec) >>= k).run es) := by
    intro P c rec k hk
    rw [StateT.run_bind]
    exact (liftH_la_safe C ℓ encT idOf N _ es (vRecv_hooksFSMulti_la_safe C ℓ encT idOf N cka prng
      Δcka mo false es.g P (es.g.st P) c rec es.h hlf)).bind fun ⟨res, es₁⟩ hlf₁ => hk res es₁ hlf₁
  rcases q_in with _ | (((((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩)
  · cases lOpt <;> (
      simp only [mkPaperImpl, implEDFPaper, implEDFShiftedPaperGen, QueryImpl.add_apply, coinsE]
      exact (stateT_lift_la_safe C ℓ encT idOf N _ es).mono fun _ hp => hp ▸ hlf)
  · cases lOpt <;> (
      simp only [mkPaperImpl, implEDFPaper, implEDFShiftedPaperGen, QueryImpl.add_apply,
        transmitE, StateT.run_bind, StateT.run_get, pure_bind]
      split_ifs
      · simp only [StateT.run_pure]; exact PubLaSafe.pure hlf
      · cases es.g.epMgmt (2 + Δcka) qep P r.isSome with
        | none => simp only [StateT.run_pure]; exact PubLaSafe.pure hlf
        | some s₁ =>
          dsimp only; split_ifs
          · simp only [abortE, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure]
            exact PubLaSafe.pure hlf
          · refine hSendStep s₁ P m none r _ fun res _ hlf₁ => ?_
            cases res <;>
              simp only [abortE, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure] <;>
              exact PubLaSafe.pure hlf₁)
  · cases lOpt <;> (
      simp only [mkPaperImpl, implEDFPaper, implEDFShiftedPaperGen, QueryImpl.add_apply,
        challE, StateT.run_bind, StateT.run_get, pure_bind]
      split
      · simp only [StateT.run_pure]; exact PubLaSafe.pure hlf
      · cases es.g.epMgmt (2 + Δcka) qep P r.isSome with
        | none => simp only [StateT.run_pure]; exact PubLaSafe.pure hlf
        | some s₁ =>
          dsimp only; split
          · simp only [StateT.run_pure]; exact PubLaSafe.pure hlf
          · split
            · simp only [abortE, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure]
              exact PubLaSafe.pure hlf
            · refine hSendStep s₁ P _ (some (m₀, m₁)) r _ fun res _ hlf₁ => ?_
              cases res <;>
                simp only [abortE, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure] <;>
                exact PubLaSafe.pure hlf₁)
  · cases lOpt <;> (
      simp only [mkPaperImpl, implEDFPaper, implEDFShiftedPaperGen, QueryImpl.add_apply,
        deliverE, StateT.run_bind, StateT.run_get, pure_bind]
      split_ifs
      · simp only [StateT.run_pure]; exact PubLaSafe.pure hlf
      · cases es.g.inTransit P.other c with
        | none => simp only [StateT.run_pure]; exact PubLaSafe.pure hlf
        | some r =>
          refine hRecvStep P c (some r) _ fun res es₁ hlf₁ => ?_
          rcases res with _ | (_ | _)
          · simp only [abortE, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure]
            exact PubLaSafe.pure hlf₁
          · dsimp only; split_ifs <;>
              simp only [StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure] <;>
              exact PubLaSafe.pure hlf₁
          · simp only [commitE, liftH_run_eq, mkPaperHk, hooksFSMulti, StateT.run_bind,
              StateT.run_pure, pure_bind, StateT.run_modify]
            exact PubLaSafe.pure hlf₁)
  · rcases lOpt with _ | l <;> [skip; cases b1] <;> (
      simp only [mkPaperImpl, implEDFPaper, implEDFShiftedPaperGen, QueryImpl.add_apply,
        injectEGen, Bool.false_eq_true, ↓reduceIte, injectE, injectEB1,
        StateT.run_bind, StateT.run_get, pure_bind]
      split_ifs
      · simp only [StateT.run_pure]; exact PubLaSafe.pure hlf
      · refine hRecvStep P c none _ fun res es₁ hlf₁ => ?_
        rcases res with _ | (_ | ⟨_, _, _, _⟩)
        · simp only [abortE, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure]
          exact PubLaSafe.pure hlf₁
        · simp only [StateT.run_pure]; exact PubLaSafe.pure hlf₁
        · dsimp only; split_ifs <;>
            simp only [commitE, liftH_run_eq, mkPaperHk, hooksFSMulti, StateT.run_bind,
              StateT.run_pure, pure_bind, StateT.run_modify] <;>
            exact PubLaSafe.pure hlf₁)
  · cases lOpt <;> (
      simp only [mkPaperImpl, implEDFPaper, implEDFShiftedPaperGen, QueryImpl.add_apply,
        corrEPaper, corrEShiftedPaper, StateT.run_bind, StateT.run_get, pure_bind]
      split_ifs
      · simp only [StateT.run_pure]; exact PubLaSafe.pure hlf
      · simp only [abortE, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure]
        exact PubLaSafe.pure hlf
      · rw [StateT.run_bind]
        refine (liftH_la_safe C ℓ encT idOf N _ es (hooksFSMulti_reveal_la_safe C ℓ encT idOf N cka prng
          Δcka mo false es.g P (es.g.st P) es.h hlf)).bind fun ⟨res, _⟩ hlf₁ => ?_
        cases res <;>
          simp only [pure_bind, abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure] <;>
          exact PubLaSafe.pure hlf₁)
  · rcases lOpt with _ | l <;> [skip; cases b1] <;> (
      simp only [mkPaperImpl, implEDFPaper, implEDFShiftedPaperGen, QueryImpl.add_apply,
        deliverForgeEGen, Bool.false_eq_true, ↓reduceIte, deliverForgeE, deliverForgeEB1,
        StateT.run_bind, StateT.run_get, pure_bind]
      split_ifs
      · simp only [StateT.run_pure]; exact PubLaSafe.pure hlf
      · cases es.g.inTransit P.other c with
        | none => simp only [StateT.run_pure]; exact PubLaSafe.pure hlf
        | some r =>
          dsimp only; split_ifs
          · simp only [StateT.run_pure]; exact PubLaSafe.pure hlf
          · refine hRecvStep P c' none _ fun res es₁ hlf₁ => ?_
            rcases res with _ | (_ | ⟨_, _, _, _⟩)
            · simp only [abortE, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure]
              exact PubLaSafe.pure hlf₁
            · simp only [StateT.run_pure]; exact PubLaSafe.pure hlf₁
            · dsimp only; split_ifs <;>
                simp only [commitE, liftH_run_eq, mkPaperHk, hooksFSMulti, StateT.run_bind,
                  StateT.run_pure, pure_bind, StateT.run_modify] <;>
                exact PubLaSafe.pure hlf₁)

private theorem redFSAuthDFPaperAny_la_true_zero
    (C : Crypto) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (lam : Pt) (N Δcka qep : ℕ) (lOpt : Option ℕ) (b1 : Bool) (mo mo' : Mode)
    (A : EndAdv Pt ℓ) :
    ∀ w ∈ support (runPubIdeal C ℓ encT idOf N true
      (initFSMultiRaw (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
        (EndFS Pt C ℓ encT idOf) lam mo false >>= fun es₀ =>
        (simulateQ (mkPaperImpl C ℓ Dh encPt encT idOf Δcka qep lOpt b1 mo mo' true) A).run es₀ >>=
        fun p => pure p.2.h.lfWin) (fun _ => false) (fun _ => none)), w.1.1 = false := by
  have hsim : ∀ (oa : EndAdv Pt ℓ) (es₀ : PaperEState Pt ℓ), es₀.h.lfWin = false →
      PubLaSafe C ℓ encT idOf N (fun p => p.2.h.lfWin = false)
        ((simulateQ (mkPaperImpl C ℓ Dh encPt encT idOf Δcka qep lOpt b1 mo mo' true) oa).run es₀) := by
    intro oa; induction oa using OracleComp.inductionOn with
    | pure _ => intro _ hlf₀; simp only [simulateQ_pure, StateT.run_pure]; exact PubLaSafe.pure hlf₀
    | query_bind q_in _ ih =>
      intro es₀ hlf₀
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
        OracleQuery.cont_query, id_map, StateT.run_bind]
      exact (implEDF_step_lfWin_la C ℓ Dh encPt encT idOf N Δcka qep lOpt b1 mo mo' q_in es₀ hlf₀).bind
        fun ⟨ans, es₁⟩ hlf₁ => ih ans es₁ hlf₁
  have hred : PubLaSafe C ℓ encT idOf N (fun b => b = false)
      (initFSMultiRaw (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
        (EndFS Pt C ℓ encT idOf) lam mo false >>= fun es₀ =>
        (simulateQ (mkPaperImpl C ℓ Dh encPt encT idOf Δcka qep lOpt b1 mo mo' true) A).run es₀ >>=
        fun p => pure p.2.h.lfWin) :=
    (initFSMultiRaw_la_safe C ℓ encT idOf N (dhScheme Dh)
      (CryptoGames.Ratchet.rootPRNG C.F encPt) lam mo false).bind fun es₀ hlf₀ =>
      (hsim A es₀ hlf₀).bind fun _ hlf => PubLaSafe.pure hlf
  intro w hw; unfold PubLaSafe at hred
  exact (hred (fun _ => false) (fun _ => none) (fun _ _ h => nomatch h) w hw).1

end EndLaTrue

/-! ## 2. Unified `la = false` Joint Invariant `MainActiveInv` & Engine Induction -/

private theorem leaks_ok_of_leakDoom_false {St Msg C : Type} {l t : ℕ} {g s₁ : GameState St Msg C}
    (hdoom : Policy.leakDoom ⟨true, some (l - 1), t⟩ g s₁ = false) :
    ∀ lk ∈ s₁.leaks, lk ≤ l - 1 ∨ t ≤ lk := by
  intro lk hlk; unfold Policy.leakDoom at hdoom
  simp only [Bool.or_eq_false_iff, List.any_eq_false] at hdoom
  have h := hdoom.1 lk hlk
  simp only [ltOpt, Bool.and_eq_true, decide_eq_true_eq] at h; omega

private theorem tL_ge_of_not_healedBy {l t Δcka : ℕ} {tL : Option ℕ} {leaks : List ℕ}
    (hAdm : (l - 1) + (2 + Δcka) ≤ t) (htL_mem : ∀ lk, tL = some lk → lk ∈ leaks)
    (hleaks_ok : ∀ lk ∈ leaks, lk ≤ l - 1 ∨ t ≤ lk) (hnheal : healedBy tL (2 + Δcka) t = false) :
    ∃ lk, tL = some lk ∧ t ≤ lk := by
  cases htL : tL with
  | none => simp [htL, healedBy] at hnheal
  | some lk =>
    simp only [htL, healedBy, decide_eq_false_iff_not] at hnheal
    rcases hleaks_ok lk (htL_mem lk htL) with hle | hge
    · omega
    · exact ⟨lk, rfl, hge⟩

private theorem healedBy_of_safeInj_two {St Msg C : Type} {l t Δcka : ℕ} {P : Party}
    {g : GameState St Msg C} (hAdm : (l - 1) + (2 + Δcka) ≤ t)
    (htL_mem : ∀ lk, g.tL = some lk → lk ∈ g.leaks)
    (hleaks_ok : ∀ lk ∈ g.leaks, lk ≤ l - 1 ∨ t ≤ lk)
    (hep : g.epoch P + 1 = t) (hsafe : g.safeInj 2 = true) :
    healedBy g.tL (2 + Δcka) t = true := by
  unfold GameState.safeInj at hsafe
  cases htL : g.tL with
  | none => simp [healedBy]
  | some lk =>
    rw [htL] at hsafe; simp only [healedBy, decide_eq_true_eq] at hsafe ⊢
    have hmin : min (g.epoch .A) (g.epoch .B) ≤ g.epoch P := by cases P <;> simp
    rcases hleaks_ok lk (htL_mem lk htL) with hle | hge <;> omega

private theorem afterCorrShifted_not_healedBy {St Msg C : Type} {Δcka l t : ℕ}
    {g : GameState St Msg C} {P : Party} (hAdm : (l - 1) + (2 + Δcka) ≤ t) (hep : t ≤ g.epoch P) :
    healedBy (afterCorrShifted l g P).tL (2 + Δcka) t = false := by
  dsimp only [afterCorrShifted, GameState.leak]
  have hnot_shift : ¬ (max (g.epoch .A) (g.epoch .B) = l ∧ g.epoch P + 1 ≤ l) :=
    fun ⟨_, hle⟩ => by omega
  simp only [hnot_shift, ↓reduceIte]
  have hle : t ≤ max (g.epoch .A) (g.epoch .B) :=
    le_trans hep (by cases P <;> [exact Nat.le_max_left _ _; exact Nat.le_max_right _ _])
  cases htL : g.tL with
  | none => simp only [maxOpt, healedBy]; exact decide_eq_false (by omega)
  | some lk =>
    simp only [maxOpt, healedBy]
    have := Nat.le_max_right lk (max (g.epoch .A) (g.epoch .B))
    exact decide_eq_false (by omega)

private def SessPinOpt {ℓ : ℕ} (t : ℕ) (es : PaperEState Pt ℓ) : Option ℕ → Prop
  | none => ∀ P, (es.g.st P).vR t = none
  | some s₀ =>
    (∀ P v, (es.g.st P).vR t = some v → v = .inr s₀) ∧
    (0 < t → ∃ Tc σc k, es.h.cache t = some (Tc, σc, k, some s₀) ∧
      (es.g.epoch (Party.senderOf t) = t → (es.g.st (Party.senderOf t)).curCkaMsg = some Tc) ∧
      (∀ r ∈ es.g.trans, r.pos.epoch = t → r.ct.1.2 = some Tc))

private theorem SessPinOpt.congr_cache {ℓ : ℕ} {t : ℕ} {es : PaperEState Pt ℓ} {hs' : PaperHState Pt}
    {sSend : Option ℕ} (h : SessPinOpt t es sSend) (hc : hs'.cache = es.h.cache) :
    SessPinOpt t { es with h := hs' } sSend := by
  cases sSend with | none => exact h | some _ => simpa only [SessPinOpt, hc] using h

private abbrev SafeOrPin {ℓ : ℕ} (Δcka t sIdx : ℕ) (es : PaperEState Pt ℓ) : Prop :=
  healedBy es.g.tL (2 + Δcka) t = true ∨ (∃ P, (es.g.st P).vR t = some (.inr sIdx)) ∨
  (0 < t ∧ (∃ r_hdr ∈ es.g.trans, r_hdr.pos.epoch = t) ∧
    ∃ Tc σc k, es.h.cache t = some (Tc, σc, k, some sIdx))

private structure MainActiveInv {ℓ : ℕ} (Δcka : ℕ) (lOpt : Option ℕ) (t : ℕ)
    (es : PaperEState Pt ℓ) (σ : ℕ → Option (IdealHSt Pt ℓ)) : Prop where
  habort : es.abort = false
  hwin : es.g.win = false
  hid : ∀ P, (es.g.st P).id = P
  htcur : ∀ P, (es.g.st P).tcur = es.g.epoch P
  hshift : ∀ l, lOpt = some l →
    (∀ lk, es.g.tL = some lk → lk ∈ es.g.leaks) ∧ (∀ lk ∈ es.g.leaks, lk ≤ l - 1 ∨ t ≤ lk)
  hcache_t : ∀ Tc σc k optIdx, es.h.cache t = some (Tc, σc, k, optIdx) → ∃ sIdx, optIdx = some sIdx
  hcache_ne : ∀ t' Tc σc k optIdx, t' ≠ t → es.h.cache t' = some (Tc, σc, k, optIdx) → optIdx = none
  hvR_t : ∀ P v, (es.g.st P).vR t = some v → ∃ sIdx, v = .inr sIdx
  hvR_ne : ∀ P t' v, t' ≠ t → (es.g.st P).vR t' = some v → ∃ rs, v = .inl rs
  htrans_wf : ∀ r ∈ es.g.trans,
    r.pos.epoch = r.ct.1.1 ∧ r.pos.sender = Party.senderOf r.pos.epoch ∧
    r.pos.epoch ≤ es.g.epoch r.pos.sender ∧
    (r.pos.epoch = es.g.epoch r.pos.sender → r.pos.idx ≤ es.g.idx r.pos.sender) ∧
    (r.pos.epoch = t → r.ct.2.1 = r.pos.idx)
  hsess : ∃ sSend : Option ℕ,
    (match sSend with
    | none => es.g.epoch (Party.senderOf t) < t ∧ (∀ P sIdx, (es.g.st P).vS ≠ some (.inr sIdx)) ∧
        (∀ sIdx st, σ sIdx = some st → IdleSessInv st)
    | some s₀ => t ≤ es.g.epoch (Party.senderOf t) ∧
        (es.g.epoch (Party.senderOf t) = t → (es.g.st (Party.senderOf t)).vS = some (.inr s₀)) ∧
        (∀ P sIdx, (es.g.st P).vS = some (.inr sIdx) → P = Party.senderOf t ∧ sIdx = s₀ ∧
          ((Party.senderOf t).sendsIn (es.g.epoch (Party.senderOf t)) = true →
            es.g.epoch (Party.senderOf t) = t ∧
            ((σ s₀ = none ∧ es.g.idx (Party.senderOf t) = 0) ∨
              ∃ st, σ s₀ = some st ∧ st.1.lastSentIdx = es.g.idx (Party.senderOf t)))) ∧
        (∀ sIdx st, sIdx ≠ s₀ → σ sIdx = some st → IdleSessInv st) ∧
        (σ s₀ = none → ∀ r ∈ es.g.trans, r.pos.epoch ≠ t) ∧
        (∀ st, σ s₀ = some st → SessStInv Δcka t es.g st)) ∧
    SessPinOpt t es sSend

private theorem MainActiveInv.with_cache {ℓ : ℕ} {Δcka : ℕ} {lOpt : Option ℕ} {t : ℕ}
    {es : PaperEState Pt ℓ} {σ : ℕ → Option (IdealHSt Pt ℓ)}
    (hact : MainActiveInv Δcka lOpt t es σ) {hs' : PaperHState Pt} (hc : hs'.cache = es.h.cache) :
    MainActiveInv Δcka lOpt t { es with h := hs' } σ :=
  { hact with
    hcache_t := fun _ _ _ _ h => hact.hcache_t _ _ _ _ (hc ▸ h)
    hcache_ne := fun t' _ _ _ _ hne h => hact.hcache_ne t' _ _ _ _ hne (hc ▸ h)
    hsess := let ⟨sSend, hs, hpin⟩ := hact.hsess; ⟨sSend, hs, hpin.congr_cache hc⟩ }

private def MainInv {ℓ : ℕ} (Δcka : ℕ) (lOpt : Option ℕ) (t : ℕ)
    (es : PaperEState Pt ℓ) (σ : ℕ → Option (IdealHSt Pt ℓ)) : Prop :=
  es.abort = true ∨ MainActiveInv Δcka lOpt t es σ

private theorem authOut_eq_false_of_mainInv {ℓ : ℕ} {Δcka : ℕ} {lOpt tL : Option ℕ} {t : ℕ}
    {es : PaperEState Pt ℓ} {σ : ℕ → Option (IdealHSt Pt ℓ)} (hinv : MainInv Δcka lOpt t es σ) :
    authOut (2 + Δcka) (⟨true, tL, t⟩ : Mode).policy es = false := by
  rcases hinv with hab | hact
  · simp [authOut, hab]
  · simp [authOut, Mode.policy, hact.habort, hact.hwin]

private theorem authOut_eq_false_of_not_adm {ℓ : ℕ} (Δcka l t : ℕ)
    (hnot : ¬ ((l - 1) + (2 + Δcka) ≤ t)) (es : PaperEState Pt ℓ) :
    authOut (2 + Δcka) (⟨true, some (l - 1), t⟩ : Mode).policy es = false := by
  have hf : lastLeakGuessAdmissible (2 + Δcka) (some (l - 1)) t = false := by
    simp [lastLeakGuessAdmissible, healedBy, hnot]
  simp [authOut, Mode.policy, _root_.CryptoGames.SM.authLosingConditionsAvoided, hf]

private abbrev FsRecvPost {ℓ : ℕ} (Δcka : ℕ) (lOpt : Option ℕ) (t sIdx : ℕ)
    (es : PaperEState Pt ℓ) (σ : ℕ → Option (IdealHSt Pt ℓ)) (hdr : Header Pt)
    (e : CT32) (hs₁ : PaperHState Pt)
    (w : ((Option (Option ((RS256 ⊕ ℕ) × ℕ × MsgPub ℓ)) × PaperHState Pt) × (ℕ → Bool)) ×
      (ℕ → Option (IdealHSt Pt ℓ))) : Prop :=
  w.1.1.1 = none ∨
  (w.1.1.1 = some none ∧ w.1.1.2.cache = hs₁.cache ∧
    ∀ hs', hs'.cache = es.h.cache → MainActiveInv Δcka lOpt t { es with h := hs' } w.2) ∨
  (∃ i' m' s₀, ∃ (st₀ st' : IdealHSt Pt ℓ),
    w.1.1.1 = some (some (.inr s₀, i', m')) ∧ w.1.1.2.cache = hs₁.cache ∧ sIdx = s₀ ∧
    SessPinOpt t es (some s₀) ∧ t ≤ es.g.epoch (Party.senderOf t) ∧
    (es.g.epoch (Party.senderOf t) = t → (es.g.st (Party.senderOf t)).vS = some (.inr s₀)) ∧
    (∀ Q idx, (es.g.st Q).vS = some (.inr idx) → Q = Party.senderOf t ∧ idx = s₀ ∧
      ((Party.senderOf t).sendsIn (es.g.epoch (Party.senderOf t)) = true →
        es.g.epoch (Party.senderOf t) = t ∧ st₀.1.lastSentIdx = es.g.idx (Party.senderOf t))) ∧
    (∀ idx st, idx ≠ s₀ → σ idx = some st → IdleSessInv st) ∧ SessStInv Δcka t es.g st₀ ∧
    w.2 = Function.update σ s₀ (some st') ∧ st'.1.ended = false ∧
    st'.1.lastSentIdx = st₀.1.lastSentIdx ∧ st'.1.senderCorruptedAt = st₀.1.senderCorruptedAt ∧
    (∀ r_fs ∈ st'.1.inTransit, r_fs ∈ st₀.1.inTransit) ∧
    ((∃ r_fs ∈ st₀.1.inTransit, r_fs.idx = i' ∧ r_fs.ad.1 = hdr ∧ r_fs.ct = e ∧
        st'.1.inTransit = st₀.1.inTransit.filter (·.idx != r_fs.idx)) ∨
      (healedBy es.g.tL (2 + Δcka) t = false ∧
        ∀ r ∈ es.g.trans, r.pos.epoch = t → r.pos.idx = i' → r.pos ∈ es.g.comp)))

private abbrev FsSendPost {ℓ : ℕ} (Δcka t s₀ : ℕ) (s₁ : EndCtx Pt ℓ) (hdr : Header Pt)
    (pm : MsgPub ℓ) (hs₁ : PaperHState Pt) (σ : ℕ → Option (IdealHSt Pt ℓ))
    (w : ((Option ((SS256 ⊕ ℕ) × CT32) × PaperHState Pt) × (ℕ → Bool)) ×
      (ℕ → Option (IdealHSt Pt ℓ))) : Prop :=
  w.1.1.1 = none ∨
  ∃ rawCt st₂, let e := (s₁.idx (Party.senderOf t) + 1, rawCt)
    w.1.1.1 = some (.inr s₀, e) ∧ w.1.1.2.cache = hs₁.cache ∧ w.2 = Function.update σ s₀ (some st₂) ∧
    st₂.1.ended = false ∧ st₂.1.lastSentIdx = s₁.idx (Party.senderOf t) + 1 ∧
    ∀ st', SessStInv Δcka t
      (s₁.record (2 + Δcka) (Party.senderOf t) st'
        ⟨⟨Party.senderOf t, t, s₁.idx (Party.senderOf t) + 1⟩, pm, (hdr, e)⟩ false) st₂

private abbrev VRecvPost {ℓ : ℕ} (Δcka : ℕ) (lOpt : Option ℕ) (t : ℕ) (P : Party)
    (es : PaperEState Pt ℓ) (c : Fig8C Pt) (rec : Option (Record (MsgPub ℓ) (Fig8C Pt)))
    (w : ((Option (Option (EndVP Pt × ℕ × ℕ × MsgPub ℓ)) × PaperHState Pt) × (ℕ → Bool)) ×
      (ℕ → Option (IdealHSt Pt ℓ))) : Prop :=
  w.1.1.1 = none ∨
  (w.1.1.1 = some none ∧ MainActiveInv Δcka lOpt t { es with h := w.1.1.2 } w.2) ∨
  ∃ st' i' m', w.1.1.1 = some (some (st', c.1.1, i', m')) ∧
    (rec = none → c.1.1 = t → (es.g.inTransit P.other c).isSome = false →
      es.g.trivial (2 + Δcka) ⟨P.other, t, i'⟩ = true ∧
      (∀ l, lOpt = some l → (l - 1) + (2 + Δcka) ≤ t → es.g.trivial 2 ⟨P.other, t, i'⟩ = true)) ∧
    (rec = none → (es.g.inTransit P.other c).isSome = false →
      MainActiveInv Δcka lOpt t { es with h := w.1.1.2 } w.2) ∧
    (∀ pos : Pos, pos.epoch = c.1.1 →
      (c.1.1 = t → (rec = none ∧ (es.g.inTransit P.other c).isSome = false) ∨
        (∃ r ∈ es.g.trans, rec = some r ∧ r.pos = pos ∧ r.ct = c)) →
      MainActiveInv Δcka lOpt t { es with g := es.g.accept P st' pos, h := w.1.1.2 } w.2)

variable (C : Crypto) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (N : ℕ)

private theorem liftMulti_tr {Sig K I β : Type} (sIdx : ℕ) (hdr : Header Pt) (pm : MsgPub ℓ)
    (hs : FSMultiState Pt Sig K I CT32) (k : Option CT32 × FSMultiState Pt Sig K I CT32 → OracleComp (PubMultiSpec Pt ℓ) β)
    rc σ w (hw : w ∈ support (runPubIdeal C ℓ encT idOf N false
      ((liftFSMulti sIdx (CryptoGames.FSAEAD.transmitQuery hdr pm)).run hs >>= k) rc σ)) :
    ∃ v ∈ support ((idealLazyImpl C ℓ encT idOf N false (.inl (.inl (.inl (.inl (.inl ((hdr, pm.1), pm.2))))))).run (σ sIdx)),
      w ∈ support (runPubIdeal C ℓ encT idOf N false (k (v.1, hs)) rc (Function.update σ sIdx v.2)) :=
  runPubIdeal_query_bind_tr C ℓ encT idOf N sIdx hdr pm hs k rc σ
    (by erw [← liftFSMulti_run_query_eq]; exact hw)

private theorem liftMulti_cs {Sig K I β : Type} (sIdx : ℕ)
    (hs : FSMultiState Pt Sig K I CT32) (k : Option SS256 × FSMultiState Pt Sig K I CT32 → OracleComp (PubMultiSpec Pt ℓ) β)
    rc σ w (hw : w ∈ support (runPubIdeal C ℓ encT idOf N false
      ((liftFSMulti sIdx CryptoGames.FSAEAD.corruptSenderQuery).run hs >>= k) rc σ)) :
    ∃ v ∈ support ((idealLazyImpl C ℓ encT idOf N false (.inl (.inl (.inl (.inr ()))))).run (σ sIdx)),
      w ∈ support (runPubIdeal C ℓ encT idOf N false (k (v.1, hs)) rc (Function.update σ sIdx v.2)) :=
  runPubIdeal_query_bind_cs C ℓ encT idOf N sIdx hs k rc σ
    (by erw [← liftFSMulti_run_query_eq]; exact hw)

private theorem liftMulti_dl {Sig K I β : Type} (sIdx : ℕ) (hdr : Header Pt) (e : CT32)
    (hs : FSMultiState Pt Sig K I CT32)
    (k : Option (ReceiveResult (MsgPub ℓ)) × FSMultiState Pt Sig K I CT32 → OracleComp (PubMultiSpec Pt ℓ) β)
    rc σ w (hw : w ∈ support (runPubIdeal C ℓ encT idOf N false
      ((liftFSMulti sIdx (CryptoGames.FSAEAD.deliverQuery hdr e)).run hs >>= k) rc σ)) :
    (_root_.CryptoGames.Ratchet.LibsignalInst.lPubOf protoSignalCodec e.2 = none ∧
      w ∈ support (runPubIdeal C ℓ encT idOf N false (k (none, hs)) rc σ)) ∨
    ∃ p, _root_.CryptoGames.Ratchet.LibsignalInst.lPubOf protoSignalCodec e.2 = some p ∧
      ∃ v ∈ support ((idealLazyImpl C ℓ encT idOf N false (.inl (.inr ((hdr, p), e)))).run (σ sIdx)),
        w ∈ support (runPubIdeal C ℓ encT idOf N false (k (v.1.map (withPub p), hs)) rc (Function.update σ sIdx v.2)) :=
  runPubIdeal_query_bind_dl C ℓ encT idOf N sIdx hdr e hs k rc σ
    (by erw [← liftFSMulti_run_query_eq]; exact hw)

private theorem liftMulti_ij {Sig K I β : Type} (sIdx : ℕ) (hdr : Header Pt) (e : CT32)
    (hs : FSMultiState Pt Sig K I CT32)
    (k : Option (ReceiveResult (MsgPub ℓ)) × FSMultiState Pt Sig K I CT32 → OracleComp (PubMultiSpec Pt ℓ) β)
    rc σ w (hw : w ∈ support (runPubIdeal C ℓ encT idOf N false
      ((liftFSMulti sIdx (CryptoGames.FSAEAD.injectQuery hdr e)).run hs >>= k) rc σ)) :
    (_root_.CryptoGames.Ratchet.LibsignalInst.lPubOf protoSignalCodec e.2 = none ∧
      w ∈ support (runPubIdeal C ℓ encT idOf N false (k (if rc sIdx then none else some .rejected, hs)) rc σ)) ∨
    ∃ p, _root_.CryptoGames.Ratchet.LibsignalInst.lPubOf protoSignalCodec e.2 = some p ∧
      ∃ v ∈ support ((idealLazyImpl C ℓ encT idOf N false (.inr ((hdr, p), e))).run (σ sIdx)),
        w ∈ support (runPubIdeal C ℓ encT idOf N false (k (v.1.map (withPub p), hs)) rc (Function.update σ sIdx v.2)) :=
  runPubIdeal_query_bind_ij C ℓ encT idOf N sIdx hdr e hs k rc σ
    (by erw [← liftFSMulti_run_query_eq]; exact hw)

private theorem initFSMultiRaw_mainInv (lam : Pt) (Δcka : ℕ) (lOpt tL : Option ℕ) (t : ℕ)
    (authH : Bool) :
    CoinOnly (fun es => MainInv Δcka lOpt t es (fun _ => none)) C ℓ encT idOf N
      (initFSMultiRaw (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
        (EndFS Pt C ℓ encT idOf) lam ⟨authH, tL, t⟩ false) := by
  unfold initFSMultiRaw
  refine CoinOnly.bind (CoinOnly.sampleT C ℓ encT idOf N) fun kr _ =>
    CoinOnly.bind (CoinOnly.sampleT C ℓ encT idOf N) fun _ _ => ?_
  have hrt : CoinOnly (fun p : (BitVec 256 × BitVec 256 × Option Pt) × PaperHState Pt =>
      p.2.cache = (fun _ => none) ∧ p.2.sessions = [] ∧
      ((t = 0 ∧ p.1.2.2.isSome = true) ∨ (0 < t ∧ p.1.2.2 = none)))
      C ℓ encT idOf N ((rootFSMulti (CryptoGames.Ratchet.rootPRNG C.F encPt) ⟨authH, tL, t⟩ 0 lam
        ((CryptoGames.Ratchet.rootPRNG C.F encPt).init kr)).run {}) := by
    unfold rootFSMulti
    by_cases ht0 : t = 0
    · subst ht0; simp only [Mode.tStar, lt_self_iff_false, ↓reduceIte]; split_ifs
      · simp only [StateT.run_bind, stateT_lift_run, bind_assoc, pure_bind]
        exact CoinOnly.bind (CoinOnly.sampleT C ℓ encT idOf N) fun _ _ =>
          CoinOnly.bind (CoinOnly.sampleT C ℓ encT idOf N) fun _ _ =>
            by simp only [StateT.run_pure]; exact CoinOnly.pure ⟨rfl, rfl, Or.inl ⟨trivial, rfl⟩⟩
      · simp only [StateT.run_bind, lookupMultiF, StateT.run_get, pure_bind, List.lookup_nil,
          stateT_lift_run, bind_assoc]
        exact CoinOnly.bind (CoinOnly.sampleT C ℓ encT idOf N) fun _ _ => by
          simp only [StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure]
          exact CoinOnly.pure ⟨rfl, rfl, Or.inl ⟨trivial, rfl⟩⟩
    · have hpos : 0 < t := Nat.pos_of_ne_zero ht0
      simp only [Mode.tStar, Nat.not_lt_zero, show ¬ (0 = t) by omega, Bool.false_eq_true, ↓reduceIte]
      split_ifs
      · simp only [StateT.run_bind, stateT_lift_run, bind_assoc, pure_bind]
        exact CoinOnly.bind (CoinOnly.sampleT C ℓ encT idOf N) fun _ _ =>
          by simp only [StateT.run_pure]; exact CoinOnly.pure ⟨rfl, rfl, Or.inr ⟨hpos, rfl⟩⟩
      · simp only [StateT.run_pure]; exact CoinOnly.pure ⟨rfl, rfl, Or.inr ⟨hpos, rfl⟩⟩
  refine CoinOnly.bind hrt fun ⟨⟨_, _, sid⟩, h₁⟩ ⟨hc₁, hs₁, hsid⟩ => ?_
  dsimp only at hc₁ hs₁ hsid
  rcases hsid with ⟨rfl, hsome⟩ | ⟨hpos, rfl⟩
  · rcases Option.isSome_iff_exists.mp hsome with ⟨ik, rfl⟩
    dsimp only [regSessOptMulti, regSessMulti]
    simp only [StateT.run_map, map_eq_bind_pure_comp, StateT.run_bind, StateT.run_get, hs₁,
      List.not_mem_nil, ↓reduceIte, StateT.run_set, StateT.run_pure, List.length_nil,
      bind_assoc, pure_bind, Function.comp_apply, Prod.map]
    refine CoinOnly.pure (P := fun es => MainInv Δcka lOpt 0 es (fun _ => none)) (Or.inr ?_)
    exact
      { habort := rfl, hwin := rfl, hid := fun P => by cases P <;> rfl,
        htcur := fun P => by cases P <;> rfl,
        hshift := fun _ _ => ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩,
        hcache_t := fun _ _ _ _ h => by simp [hc₁] at h,
        hcache_ne := fun _ _ _ _ _ _ h => by simp [hc₁] at h,
        hvR_t := fun P _ hv => by cases P <;> simp [mkParties] at hv; exact ⟨0, hv.symm⟩,
        hvR_ne := fun P _ _ hne hv => by cases P <;> simp [mkParties, hne] at hv,
        htrans_wf := fun _ hr => by simp at hr,
        hsess := ⟨some 0, ⟨le_rfl, fun _ => rfl,
          fun P _ hvS => by
            cases P <;> simp [mkParties] at hvS; subst hvS
            exact ⟨rfl, rfl, fun _ => ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩,
          fun _ _ _ h => by simp at h, fun _ _ hr => by simp at hr, fun _ h => by simp at h⟩,
          ⟨fun P _ hv => by cases P <;> simp [mkParties] at hv; exact hv.symm, fun h => by omega⟩⟩ }
  · dsimp only [regSessOptMulti]; simp only [StateT.run_pure, pure_bind]
    refine CoinOnly.pure (P := fun es => MainInv Δcka lOpt t es (fun _ => none)) (Or.inr ?_)
    exact
      { habort := rfl, hwin := rfl, hid := fun P => by cases P <;> rfl,
        htcur := fun P => by cases P <;> rfl,
        hshift := fun _ _ => ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩,
        hcache_t := fun _ _ _ _ h => by simp [hc₁] at h,
        hcache_ne := fun _ _ _ _ _ _ h => by simp [hc₁] at h,
        hvR_t := fun P _ hv => by cases P <;> simp [mkParties, Nat.ne_of_gt hpos] at hv,
        hvR_ne := fun P _ _ _ hv => by cases P <;> simp [mkParties] at hv; exact ⟨_, hv.2.symm⟩,
        htrans_wf := fun _ hr => by simp at hr,
        hsess := ⟨none, ⟨hpos, fun P _ => by cases P <;> simp [mkParties], fun _ _ h => by simp at h⟩,
          fun P => by cases P <;> simp [mkParties, Nat.ne_of_gt hpos]⟩ }

private theorem corruptSender_fsRecv_step_mainActiveInv (Δcka : ℕ) (lOpt : Option ℕ) (t sIdx : ℕ)
    (es : PaperEState Pt ℓ) (rc : ℕ → Bool) (σ : ℕ → Option (IdealHSt Pt ℓ))
    (hact : MainActiveInv Δcka lOpt t es σ) (hnot_heal : healedBy es.g.tL (2 + Δcka) t = false)
    (hsafe_or_pin : SafeOrPin Δcka t sIdx es) {β : Type} (hs : PaperHState Pt)
    (k_cont : Option SS256 × PaperHState Pt → OracleComp (PubMultiSpec Pt ℓ) β)
    (w : (β × (ℕ → Bool)) × (ℕ → Option (IdealHSt Pt ℓ)))
    (hw : w ∈ support (runPubIdeal C ℓ encT idOf N false
      ((liftFSMulti sIdx CryptoGames.FSAEAD.corruptSenderQuery).run hs >>= k_cont) rc σ)) :
    ∃ ss_out st₁, MainActiveInv Δcka lOpt t es (Function.update σ sIdx (some st₁)) ∧
      w ∈ support (runPubIdeal C ℓ encT idOf N false
        (k_cont (some ss_out, hs)) rc (Function.update σ sIdx (some st₁))) := by
  rcases hact.hsess with ⟨none | s₀, hs_inv, hpin⟩
  · rcases hsafe_or_pin with hheal | ⟨P, hvR⟩ | ⟨_, ⟨r_hdr, hr_mem, hr_ep⟩, _⟩
    · rw [hnot_heal] at hheal; cases hheal
    · rw [hpin P] at hvR; cases hvR
    · have hwf := hact.htrans_wf r_hdr hr_mem; have hle := hwf.2.2.1
      rw [hwf.2.1, hr_ep] at hle; have := hs_inv.1; omega
  · have hsIdx_eq : sIdx = s₀ := by
      rcases hsafe_or_pin with hheal | ⟨P, hvR⟩ | ⟨hpos, _, _, _, _, hcache⟩
      · rw [hnot_heal] at hheal; cases hheal
      · exact Sum.inr.inj (hpin.1 P (.inr sIdx) hvR)
      · rcases hpin.2 hpos with ⟨_, _, _, hcache', _⟩; rw [hcache] at hcache'
        simp only [Option.some.injEq, Prod.mk.injEq] at hcache'; exact hcache'.2.2.2
    subst hsIdx_eq
    rcases liftMulti_cs C ℓ encT idOf N sIdx hs k_cont rc σ w hw with ⟨u, hu, hwu⟩
    rcases idealLazyImpl_support_cases C ℓ encT idOf N false _ (σ sIdx) hu with ⟨st₀, st₁, hu2, hst₀, hu_cs⟩
    rw [hu2] at hwu
    have hst0_inv : SessStInv Δcka t es.g st₀ ∧
        (σ sIdx = none → st₀.1.lastSentIdx = 0) ∧ (∀ st_ex, σ sIdx = some st_ex → st₀ = st_ex) := by
      rcases hst₀ with ⟨hn, b, rfl⟩ | hsm
      · exact ⟨SessStInv.of_idle (IdleSessInv.of_hInit b) (hs_inv.2.2.2.2.1 hn),
          fun _ => rfl, fun _ h => by rw [hn] at h; cases h⟩
      · exact ⟨hs_inv.2.2.2.2.2 st₀ hsm, (fun h => by rw [hsm] at h; cases h),
          fun _ h => Option.some.inj (hsm.symm.trans h)⟩
    rcases corruptSenderH_hpIdeal_false_step_spec (lChainPRG C.F) N st₀ st₁ u.1 hst0_inv.1.1 hu_cs with
      ⟨hsome_res, hend₁, hsc₁, hls₁, hit₁⟩
    rcases Option.isSome_iff_exists.mp hsome_res with ⟨ss_out, hu1⟩
    refine ⟨ss_out, st₁, { hact with hsess := ⟨some sIdx,
      ⟨hs_inv.1, hs_inv.2.1, ?_, ?_, by intro h; simp at h, ?_⟩, hpin⟩ }, hu1 ▸ hwu⟩
    · intro Q idx hvSQ; rcases hs_inv.2.2.1 Q idx hvSQ with ⟨rfl, rfl, hsendQ⟩
      refine ⟨rfl, rfl, fun hsIn => ?_⟩
      rcases hsendQ hsIn with ⟨hep_t, ⟨hnone, hidx0⟩ | ⟨st_ex, hsome, hls_ex⟩⟩
      · exact ⟨hep_t, Or.inr ⟨st₁, by simp, hls₁.trans ((hst0_inv.2.1 hnone).trans hidx0.symm)⟩⟩
      · cases hst0_inv.2.2 st_ex hsome
        exact ⟨hep_t, Or.inr ⟨st₁, by simp, hls₁.trans hls_ex⟩⟩
    · intro idx st hne hst; rw [Function.update_of_ne hne] at hst; exact hs_inv.2.2.2.1 idx st hne hst
    · intro st hst; simp only [Function.update_self, Option.some.injEq] at hst; subst hst
      exact hst0_inv.1.of_corruptSender rfl (fun _ h => h) hnot_heal hend₁ hsc₁ hls₁ hit₁

private theorem fsRecv_inr_step_post (Δcka : ℕ) (lOpt tL : Option ℕ) (t sIdx : ℕ) (authH : Bool)
    (P : Party) (es : PaperEState Pt ℓ) (rc : ℕ → Bool) (σ : ℕ → Option (IdealHSt Pt ℓ))
    (hact : MainActiveInv Δcka lOpt t es σ) (hsafe_or_pin : SafeOrPin Δcka t sIdx es)
    (hdr : Header Pt) (e : CT32) (rec : Option (Record (MsgPub ℓ) (Fig8C Pt))) (hs₁ : PaperHState Pt)
    (w : ((Option (Option ((RS256 ⊕ ℕ) × ℕ × MsgPub ℓ)) × PaperHState Pt) × (ℕ → Bool)) ×
      (ℕ → Option (IdealHSt Pt ℓ)))
    (hw : w ∈ support (runPubIdeal C ℓ encT idOf N false
      (((mkPaperHk C ℓ Dh encPt encT idOf Δcka ⟨authH, tL, t⟩ false).fsRecv
        es.g P t (.inr sIdx) hdr e rec).run hs₁) rc σ)) :
    FsRecvPost Δcka lOpt t sIdx es σ hdr e hs₁ w := by
  have hrej_pres : ∀ (σ_cur : ℕ → Option (IdealHSt Pt ℓ)), MainActiveInv Δcka lOpt t es σ_cur →
      ∀ st₀ st', ((σ_cur sIdx = none ∧ ∃ b, st₀ = hInit b .unknown) ∨ σ_cur sIdx = some st₀) →
      st'.1.senderCorruptedAt = st₀.1.senderCorruptedAt → st'.1.lastSentIdx = st₀.1.lastSentIdx →
      st'.1.ended = st₀.1.ended → st'.1.inTransit = st₀.1.inTransit →
      ∀ hs', hs'.cache = es.h.cache →
        MainActiveInv Δcka lOpt t { es with h := hs' } (Function.update σ_cur sIdx (some st')) := by
    intro σ_cur hact_cur st₀ st' hst₀ hsc hls hend hit hs' hcache
    refine { hact_cur.with_cache hcache with hsess := ?_ }
    rcases hact_cur.hsess with ⟨none | s₀, hs, hpin⟩
    · refine ⟨none, ⟨hs.1, hs.2.1, fun j st hj => ?_⟩, hpin.congr_cache hcache⟩
      by_cases heq : j = sIdx
      · subst heq; simp only [Function.update_self, Option.some.injEq] at hj; subst hj
        rcases hst₀ with ⟨_, b, rfl⟩ | hsome
        · exact ⟨hend, hsc, hit, hls⟩
        · rcases hs.2.2 j st₀ hsome with ⟨he, hc, hi, hl⟩
          exact ⟨hend.trans he, hsc.trans hc, hit.trans hi, hls.trans hl⟩
      · rw [Function.update_of_ne heq] at hj; exact hs.2.2 j st hj
    · refine ⟨some s₀, ⟨hs.1, hs.2.1, ?_, ?_, ?_, ?_⟩, hpin.congr_cache hcache⟩
      · intro Q idx hvS; rcases hs.2.2.1 Q idx hvS with ⟨hQ, hidx, hsend⟩
        refine ⟨hQ, hidx, fun hsIn => ?_⟩
        rcases hsend hsIn with ⟨hep, ⟨hnone, hidx0⟩ | ⟨st, hsome, hl⟩⟩
        · refine ⟨hep, ?_⟩; by_cases heq : s₀ = sIdx
          · subst heq; rcases hst₀ with ⟨_, _, rfl⟩ | hsome
            · exact Or.inr ⟨st', by simp, hls.trans hidx0.symm⟩
            · rw [hnone] at hsome; cases hsome
          · exact Or.inl ⟨by simp [Function.update_of_ne heq, hnone], hidx0⟩
        · refine ⟨hep, ?_⟩; by_cases heq : s₀ = sIdx
          · subst heq; rcases hst₀ with ⟨hnone, _⟩ | hsome'
            · rw [hsome] at hnone; cases hnone
            · cases Option.some.inj (hsome.symm.trans hsome'); exact Or.inr ⟨st', by simp, hls.trans hl⟩
          · exact Or.inr ⟨st, by simp [Function.update_of_ne heq, hsome], hl⟩
      · intro j st hj_ne hj; by_cases heq : j = sIdx
        · subst heq; simp only [Function.update_self, Option.some.injEq] at hj; subst hj
          rcases hst₀ with ⟨_, _, rfl⟩ | hsome
          · exact ⟨hend, hsc, hit, hls⟩
          · rcases hs.2.2.2.1 j st₀ hj_ne hsome with ⟨he, hc, hi, hl⟩
            exact ⟨hend.trans he, hsc.trans hc, hit.trans hi, hls.trans hl⟩
        · rw [Function.update_of_ne heq] at hj; exact hs.2.2.2.1 j st hj_ne hj
      · intro hnone; by_cases heq : s₀ = sIdx
        · subst heq; simp at hnone
        · rw [Function.update_of_ne heq] at hnone; exact hs.2.2.2.2.1 hnone
      · intro st hst; by_cases heq : s₀ = sIdx
        · subst heq; simp only [Function.update_self, Option.some.injEq] at hst; subst hst
          rcases hst₀ with ⟨hnone, b, rfl⟩ | hsome
          · exact (SessStInv.of_idle (IdleSessInv.of_hInit b) (hs.2.2.2.2.1 hnone)).of_meta_eq hsc hls hend hit
          · exact (hs.2.2.2.2.2 st₀ hsome).of_meta_eq hsc hls hend hit
        · rw [Function.update_of_ne heq] at hst; exact hs.2.2.2.2.2 st hst
  have hmust_s₀ : ∀ (σ_cur : ℕ → Option (IdealHSt Pt ℓ)), MainActiveInv Δcka lOpt t es σ_cur →
      (∀ idx, idx ≠ sIdx → σ_cur idx = σ idx) → ∀ st₀,
      ((σ_cur sIdx = none ∧ ∃ b, st₀ = hInit b .unknown) ∨ σ_cur sIdx = some st₀) →
      ((∃ r_fs, r_fs ∈ st₀.1.inTransit) ∨ (∃ i', st₀.1.isCompromised i' = true)) →
      ∃ s₀, sIdx = s₀ ∧ SessPinOpt t es (some s₀) ∧ t ≤ es.g.epoch (Party.senderOf t) ∧
        (es.g.epoch (Party.senderOf t) = t → (es.g.st (Party.senderOf t)).vS = some (.inr s₀)) ∧
        (∀ Q idx, (es.g.st Q).vS = some (.inr idx) → Q = Party.senderOf t ∧ idx = s₀ ∧
          ((Party.senderOf t).sendsIn (es.g.epoch (Party.senderOf t)) = true →
            es.g.epoch (Party.senderOf t) = t ∧ st₀.1.lastSentIdx = es.g.idx (Party.senderOf t))) ∧
        (∀ idx st, idx ≠ s₀ → σ idx = some st → IdleSessInv st) ∧ SessStInv Δcka t es.g st₀ := by
    intro σ_cur hact_cur hσ_ne st₀ hst₀ hact_ev
    rcases hst₀ with ⟨_, b, rfl⟩ | hsome
    · rcases hact_ev with ⟨_, hr⟩ | ⟨_, hc⟩
      · simp [hInit] at hr
      · simp [hInit, HState.isCompromised] at hc
    · rcases hact_cur.hsess with ⟨none | s₀, hs, hpin⟩
      · rcases hs.2.2 sIdx st₀ hsome with ⟨_, hsc, hit, _⟩
        rcases hact_ev with ⟨_, hr⟩ | ⟨i', hc⟩
        · simp [hit] at hr
        · rw [isCompromised_of_senderCorruptedAt_none st₀.1 hsc i'] at hc; cases hc
      · by_cases heq : sIdx = s₀
        · subst heq
          refine ⟨sIdx, rfl, hpin, hs.1, hs.2.1, fun Q idx hvS => ?_,
            fun idx st hne hst => hs.2.2.2.1 idx st hne ((hσ_ne idx hne).trans hst), hs.2.2.2.2.2 st₀ hsome⟩
          rcases hs.2.2.1 Q idx hvS with ⟨hQ, hidx, hsend⟩
          refine ⟨hQ, hidx, fun hsIn => ?_⟩
          rcases hsend hsIn with ⟨hep, ⟨hnone, _⟩ | ⟨st_s, hst_s, hls_s⟩⟩
          · rw [hsome] at hnone; cases hnone
          · cases Option.some.inj (hsome.symm.trans hst_s); exact ⟨hep, hls_s⟩
        · rcases hs.2.2.2.1 sIdx st₀ heq hsome with ⟨_, hsc, hit, _⟩
          rcases hact_ev with ⟨_, hr⟩ | ⟨i', hc⟩
          · simp [hit] at hr
          · rw [isCompromised_of_senderCorruptedAt_none st₀.1 hsc i'] at hc; cases hc
  have hct_idx_at : ∀ st₀, ((σ sIdx = none ∧ ∃ b, st₀ = hInit b .unknown) ∨ σ sIdx = some st₀) →
      ∀ r_fs ∈ st₀.1.inTransit, r_fs.ct.1 = r_fs.idx := fun st₀ hst₀ => by
    rcases hst₀ with ⟨_, _, rfl⟩ | hsome
    · simp [hInit]
    · rcases hact.hsess with ⟨none | s₀, hs, _⟩
      · rcases hs.2.2 sIdx st₀ hsome with ⟨_, _, hit, _⟩; simp [hit]
      · by_cases heq : sIdx = s₀
        · subst heq; exact fun r hr => ((hs.2.2.2.2.2 st₀ hsome).2.1 r hr).1
        · rcases hs.2.2.2.1 sIdx st₀ heq hsome with ⟨_, _, hit, _⟩; simp [hit]
  dsimp only [mkPaperHk, hooksFSMulti] at hw; rw [StateT.run_bind, StateT.run_get, pure_bind] at hw; dsimp only at hw
  generalize List.find? _ ((hs₁.book sIdx).getD {}).fsTrans = matched at hw
  cases matched with
  | some _ =>
    simp only [Option.isNone_some, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      StateT.run_bind, StateT.run_pure, pure_bind, Bool.not_true, Option.isSome_some] at hw
    rcases liftMulti_dl C ℓ encT idOf N sIdx hdr e hs₁ _ rc σ w hw with ⟨_, hw_none⟩ | ⟨p, _, u, hu, hwu⟩
    · simp only [StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_none
      subst hw_none; exact Or.inl rfl
    · rcases idealLazyImpl_support_cases C ℓ encT idOf N false _ (σ sIdx) hu with ⟨st₀, st', hu2, hst₀, hu_dl⟩
      rw [hu2] at hwu
      rcases deliverH_hpIdeal_false_step_spec _ _ maxForwardJumps N ((hdr, p), e) st₀ st' u.1
          (hct_idx_at st₀ hst₀) hu_dl with
        ⟨hu1, _⟩ | ⟨r_fs, hr_fs, had, hct, hsc, hls, hend, ⟨hu1, hit⟩ | ⟨mo', hu1, hit_f⟩⟩
      · simp only [hu1, Option.map_none, StateT.run_pure, runPubIdeal, simulateQ_pure,
          support_pure, Set.mem_singleton_iff] at hwu; subst hwu; exact Or.inl rfl
      · simp only [hu1, Option.map_some, withPub, StateT.run_pure, runPubIdeal, simulateQ_pure,
          support_pure, Set.mem_singleton_iff] at hwu; subst hwu
        exact Or.inr (Or.inl ⟨rfl, rfl, hrej_pres σ hact st₀ st' hst₀ hsc hls hend hit⟩)
      · rcases hmust_s₀ σ hact (fun _ _ => rfl) st₀ hst₀ (Or.inl ⟨r_fs, hr_fs⟩) with
          ⟨s₀, rfl, hpin₀, hle, heqvS, hvS, hne, h5₀⟩
        simp only [hu1, Option.map_some, withPub, StateT.run_bind, StateT.run_get, pure_bind,
          Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_modify] at hwu
        have hsub : ∀ r' ∈ st'.1.inTransit, r' ∈ st₀.1.inTransit := fun r' hr' => by
          rw [hit_f, List.mem_filter] at hr'; exact hr'.1
        cases mo' <;> cases rec
        all_goals simp only [Option.map_none, Option.map_some, StateT.run_pure, runPubIdeal,
          simulateQ_pure, support_pure, Set.mem_singleton_iff] at hwu; subst hwu
        · exact Or.inl rfl
        all_goals exact Or.inr (Or.inr ⟨r_fs.idx, _, sIdx, st₀, st', rfl, rfl, rfl, hpin₀, hle,
          heqvS, hvS, hne, h5₀, rfl, hend.trans h5₀.1, hls, hsc, hsub,
          Or.inl ⟨r_fs, hr_fs, rfl, congrArg Prod.fst had, hct, hit_f⟩⟩)
  | none =>
    have hij_tail : ∀ (hs_cur : PaperHState Pt) (σ_cur : ℕ → Option (IdealHSt Pt ℓ)), hs_cur.cache = hs₁.cache →
        MainActiveInv Δcka lOpt t es σ_cur → (∀ idx, idx ≠ sIdx → σ_cur idx = σ idx) →
        (∀ v_up, Function.update σ_cur sIdx v_up = Function.update σ sIdx v_up) →
        ∀ (k_ij : Option (ReceiveResult (MsgPub ℓ)) × PaperHState Pt →
          OracleComp (PubMultiSpec Pt ℓ) (Option (Option ((RS256 ⊕ ℕ) × ℕ × MsgPub ℓ)) × PaperHState Pt)),
        (∀ idx0 mo0 hs_k, ∃ hs_k', k_ij (some (.accepted idx0 mo0), hs_k) =
          pure ((match mo0, rec with
            | some m, _ => some (some (.inr sIdx, idx0, m))
            | none, some r => some (some (.inr sIdx, idx0, r.msg))
            | none, none => none), hs_k') ∧
          hs_k'.cache = hs_k.cache) →
        (∀ hs_k, k_ij (none, hs_k) = pure (none, hs_k)) →
        (∀ hs_k, k_ij (some .rejected, hs_k) = pure (some none, hs_k)) →
        w ∈ support (runPubIdeal C ℓ encT idOf N false
          ((liftFSMulti sIdx (CryptoGames.FSAEAD.injectQuery hdr e)).run hs_cur >>= k_ij) rc σ_cur) →
        FsRecvPost Δcka lOpt t sIdx es σ hdr e hs₁ w := by
      intro hs_cur σ_cur hc_cur hact_cur hσ_ne hσ_up k_ij hk_acc hk_none hk_rej hw_ij
      rcases liftMulti_ij C ℓ encT idOf N sIdx hdr e hs_cur k_ij rc σ_cur w hw_ij with
        ⟨_, hw_none⟩ | ⟨p, _, u, hu, hwu⟩
      · cases hrc : rc sIdx <;>
          simp only [hrc, Bool.false_eq_true, ↓reduceIte, hk_none, hk_rej, runPubIdeal,
            simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hw_none <;> subst hw_none
        · exact Or.inr (Or.inl ⟨rfl, hc_cur, fun hs' hc => hact_cur.with_cache hc⟩)
        · exact Or.inl rfl
      · rcases idealLazyImpl_support_cases C ℓ encT idOf N false _ (σ_cur sIdx) hu with ⟨st₀, st', hu2, hst₀, hu_ij⟩
        rw [hu2] at hwu
        have hspec := injectH_hpIdeal_false_step_spec _ _ maxForwardJumps N ((hdr, p), e) st₀ st' u.1 hu_ij
        rcases hu1 : u.1 with _ | (_ | ⟨idx0, mo0⟩)
        · simp only [hu1, Option.map_none, hk_none, runPubIdeal, simulateQ_pure, StateT.run_pure,
            support_pure, Set.mem_singleton_iff] at hwu; subst hwu; exact Or.inl rfl
        · have hit := hspec.2.2.2.2.2 (by intro _ _ h; rw [hu1] at h; simp at h)
          simp only [hu1, Option.map_some, withPub, hk_rej, runPubIdeal, simulateQ_pure, StateT.run_pure,
            support_pure, Set.mem_singleton_iff] at hwu; subst hwu
          exact Or.inr (Or.inl ⟨rfl, hc_cur, hrej_pres σ_cur hact_cur st₀ st' hst₀ hspec.1 hspec.2.1 hspec.2.2.1 hit⟩)
        · have hcomp := (hspec.2.2.2.2.1 idx0 mo0 hu1).2
          rcases hmust_s₀ σ_cur hact_cur hσ_ne st₀ hst₀ (Or.inr ⟨idx0, hcomp⟩) with
            ⟨s₀, rfl, hpin₀, hle, heqvS, hvS, hne, h5₀⟩
          have hnot_heal : healedBy es.g.tL (2 + Δcka) t = true → False := fun hh => by
            rw [isCompromised_of_senderCorruptedAt_none st₀.1 (h5₀.2.2.2.1 hh).1 idx0] at hcomp; cases hcomp
          simp only [hu1, Option.map_some, withPub] at hwu
          rcases mo0 with _ | m_raw
          · rcases hk_acc idx0 none hs_cur with ⟨hs_k', hk_eq, hc_k'⟩
            rcases rec with _ | r_rec <;>
              simp only [Option.map_none, hk_eq, runPubIdeal, simulateQ_pure, StateT.run_pure,
                support_pure, Set.mem_singleton_iff] at hwu <;> subst hwu
            · exact Or.inl rfl
            · exact Or.inr (Or.inr ⟨idx0, r_rec.msg, sIdx, st₀, st', rfl, hc_k'.trans hc_cur, rfl, hpin₀,
                hle, heqvS, hvS, hne, h5₀, hσ_up _, hspec.2.2.1.trans h5₀.1, hspec.2.1, hspec.1, hspec.2.2.2.1,
                Or.inr ⟨Bool.eq_false_iff.mpr hnot_heal, fun r hr hep hidx =>
                  Classical.byContradiction fun hnc =>
                    Bool.noConfusion ((h5₀.2.2.2.2 r hr hep hnc).1.symm.trans (hidx ▸ hcomp))⟩⟩)
          · rcases hk_acc idx0 (some (p, m_raw)) hs_cur with ⟨hs_k', hk_eq, hc_k'⟩
            simp only [Option.map_some, hk_eq, runPubIdeal, simulateQ_pure, StateT.run_pure,
              support_pure, Set.mem_singleton_iff] at hwu; subst hwu
            exact Or.inr (Or.inr ⟨idx0, (p, m_raw), sIdx, st₀, st', rfl, hc_k'.trans hc_cur, rfl, hpin₀,
              hle, heqvS, hvS, hne, h5₀, hσ_up _, hspec.2.2.1.trans h5₀.1, hspec.2.1, hspec.1, hspec.2.2.2.1,
              Or.inr ⟨Bool.eq_false_iff.mpr hnot_heal, fun r hr hep hidx =>
                Classical.byContradiction fun hnc =>
                  Bool.noConfusion ((h5₀.2.2.2.2 r hr hep hnc).1.symm.trans (hidx ▸ hcomp))⟩⟩)
    by_cases hguard_cs : (!(healedBy es.g.tL (2 + Δcka) t) && !((hs₁.book sIdx).getD {}).sCorr) = true
    · have hnot_heal : healedBy es.g.tL (2 + Δcka) t = false :=
        Bool.not_eq_true' _ |>.mp (Bool.and_eq_true_iff.mp hguard_cs).1
      simp only [Option.isNone_none, Bool.true_and, hguard_cs, ↓reduceIte, StateT.run_bind] at hw
      rcases corruptSender_fsRecv_step_mainActiveInv C ℓ encT idOf N Δcka lOpt t sIdx es rc σ hact
          hnot_heal hsafe_or_pin hs₁ _ w hw with ⟨_, st₁, hact₁, hw_cs⟩
      simp only [StateT.run_bind, StateT.run_modify, pure_bind,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.isSome_none] at hw_cs
      refine hij_tail _ (Function.update σ sIdx (some st₁)) ?_ hact₁
        (fun _ hne => Function.update_of_ne hne _ _) (fun _ => Function.update_idem _ _ _)
        _ (fun idx0 mo0 hs_k => by
          cases mo0 <;> cases rec <;>
            simp only [StateT.run_bind, StateT.run_get, pure_bind, Bool.false_and,
              Bool.false_eq_true, ↓reduceIte, StateT.run_modify, StateT.run_pure] <;> exact ⟨_, rfl, rfl⟩)
        (fun _ => rfl) (fun _ => rfl) hw_cs
      rfl
    · simp only [Bool.not_eq_true] at hguard_cs
      simp only [Option.isNone_none, Bool.true_and, hguard_cs, Bool.false_eq_true, ↓reduceIte,
        StateT.run_bind, Bool.not_true, Option.isSome_none] at hw
      refine hij_tail hs₁ σ rfl hact (fun _ _ => rfl) (fun _ => rfl)
        _ (fun idx0 mo0 hs_k => by
          cases mo0 <;> cases rec <;>
            simp only [StateT.run_bind, StateT.run_get, pure_bind, Bool.false_and,
              Bool.false_eq_true, ↓reduceIte, StateT.run_modify, StateT.run_pure] <;> exact ⟨_, rfl, rfl⟩)
        (fun _ => rfl) (fun _ => rfl) hw

private theorem lookupMultiF_coinOnly (Ik : Pt) (hs : PaperHState Pt) :
    CoinOnly (fun p => p.2.cache = hs.cache) C ℓ encT idOf N
      ((lookupMultiF (T := Pt) (Sig := BitVec 256) (K := BitVec 256) (SS := SS256)
        (RS := RS256) (M := MsgPub ℓ) (E := CT32) Ik).run hs) := by
  unfold lookupMultiF; simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases hs.table.lookup Ik with
  | some _ => simp only [StateT.run_pure]; refine CoinOnly.pure ?_; rfl
  | none =>
    simp only [StateT.run_bind, stateT_lift_run, bind_assoc, pure_bind]
    exact (CoinOnly.sampleT C ℓ encT idOf N).bind fun _ _ => by
      simp only [StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure]
      refine CoinOnly.pure ?_; rfl

private theorem regSessMulti_coinOnly (Ik : Pt) (hs : PaperHState Pt) :
    CoinOnly (fun p => p.2.cache = hs.cache) C ℓ encT idOf N
      ((regSessMulti (T := Pt) (Sig := BitVec 256) (K := BitVec 256) (SS := SS256)
        (RS := RS256) (M := MsgPub ℓ) (E := CT32) Ik).run hs) := by
  unfold regSessMulti; simp only [StateT.run_bind, StateT.run_get, pure_bind]
  split_ifs <;> simp only [StateT.run_bind, StateT.run_set, pure_bind, StateT.run_pure] <;>
    (refine CoinOnly.pure ?_; rfl)

private theorem startSend_coinOnly_spec (Δcka : ℕ) (tL : Option ℕ) (t t_next : ℕ) (authH : Bool)
    (P : Party) (ctx : EndCtx Pt ℓ) (γ : CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (σr : BitVec 256) (r : Option (BitVec 256)) (hs : PaperHState Pt) :
    CoinOnly (fun p => ∃ γ' T' σr' ssv, p.1 = some (γ', T', σr', ssv) ∧
      (t_next = t → ∃ s₀ σc k, ssv = .inr s₀ ∧ p.2.cache t = some (T', σc, k, some s₀) ∧
        (∀ Tc σc' k' optIdx, p.2.cache t = some (Tc, σc', k', optIdx) → optIdx = some s₀) ∧
        (∀ t', t' ≠ t → p.2.cache t' = hs.cache t')) ∧
      (t_next ≠ t → (∃ ss, ssv = .inl ss) ∧ p.2.cache t = hs.cache t ∧
        ∀ t' Tc σc k optIdx, t' ≠ t →
          (∀ Tc' σc' k' optIdx', hs.cache t' = some (Tc', σc', k', optIdx') → optIdx' = none) →
          p.2.cache t' = some (Tc, σc, k, optIdx) → optIdx = none)) C ℓ encT idOf N
      (((mkPaperHk C ℓ Dh encPt encT idOf Δcka ⟨authH, tL, t⟩ false).startSend
        ctx P t_next γ σr r).run hs) := by
  dsimp only [mkPaperHk, hooksFSMulti]
  suffices hbody : ∀ (coins : BitVec 256),
      CoinOnly (fun p : Option (CryptoGames.CKA.DDH.State (BitVec 256) Pt × Pt × BitVec 256 × (SS256 ⊕ ℕ)) × PaperHState Pt =>
        ∃ γ' T' σr' ssv, p.1 = some (γ', T', σr', ssv) ∧
        (t_next = t → ∃ s₀ σc k, ssv = .inr s₀ ∧ p.2.cache t = some (T', σc, k, some s₀) ∧
          (∀ Tc σc' k' optIdx, p.2.cache t = some (Tc, σc', k', optIdx) → optIdx = some s₀) ∧
          (∀ t', t' ≠ t → p.2.cache t' = hs.cache t')) ∧
        (t_next ≠ t → (∃ ss, ssv = .inl ss) ∧ p.2.cache t = hs.cache t ∧
          ∀ t' Tc σc k optIdx, t' ≠ t →
            (∀ Tc' σc' k' optIdx', hs.cache t' = some (Tc', σc', k', optIdx') → optIdx' = none) →
            p.2.cache t' = some (Tc, σc, k, optIdx) → optIdx = none)) C ℓ encT idOf N
        ((do
          let c := (dhScheme Dh).send γ coins
          let (σ', k, sid) ← rootFSMulti (CryptoGames.Ratchet.rootPRNG C.F encPt) ⟨authH, tL, t⟩ t_next c.2.2 σr
          let optIdx ← regSessOptMulti sid
          modify fun (s : PaperHState Pt) => { s with cache := Function.update s.cache t_next (some (c.2.1, σ', k, optIdx)) }
          let ssv : SS256 ⊕ ℕ := match optIdx with
            | none => .inl ((EndFS Pt C ℓ encT idOf).initSender k) | some sIdx => .inr sIdx
          return some (c.1, c.2.1, σ', ssv)).run hs) by
    cases r with
    | some c => rw [StateT.run_bind, StateT.run_pure, pure_bind]; exact hbody c
    | none =>
      simp only [StateT.run_bind, stateT_lift_run, bind_assoc, pure_bind]
      exact (CoinOnly.sampleT C ℓ encT idOf N).bind fun coins _ => hbody coins
  intro coins; set c := (dhScheme Dh).send γ coins
  have hrt : CoinOnly (fun p : (BitVec 256 × BitVec 256 × Option Pt) × PaperHState Pt =>
      p.2.cache = hs.cache ∧ ((t_next = t ∧ p.1.2.2.isSome = true) ∨ (t_next ≠ t ∧ p.1.2.2 = none))) C ℓ encT idOf N
      ((rootFSMulti (CryptoGames.Ratchet.rootPRNG C.F encPt) ⟨authH, tL, t⟩ t_next c.2.2 σr).run hs) := by
    unfold rootFSMulti
    by_cases heq : t_next = t
    · subst heq; simp only [Mode.tStar, lt_self_iff_false, ↓reduceIte]; split_ifs
      · simp only [StateT.run_bind, stateT_lift_run, bind_assoc, pure_bind]
        exact (CoinOnly.sampleT C ℓ encT idOf N).bind fun _ _ =>
          (CoinOnly.sampleT C ℓ encT idOf N).bind fun _ _ =>
            by simp only [StateT.run_pure]; exact CoinOnly.pure ⟨rfl, Or.inl ⟨trivial, rfl⟩⟩
      · simp only [StateT.run_bind]
        exact (lookupMultiF_coinOnly C ℓ encT idOf N c.2.2 hs).bind fun _ hc₁ =>
          by simp only [StateT.run_pure]; exact CoinOnly.pure ⟨hc₁, Or.inl ⟨trivial, rfl⟩⟩
    · by_cases hgt : t < t_next
      · simp only [Mode.tStar, hgt, ↓reduceIte, StateT.run_pure]; exact CoinOnly.pure ⟨rfl, Or.inr ⟨heq, rfl⟩⟩
      · simp only [Mode.tStar, hgt, heq, Bool.false_eq_true, ↓reduceIte]; split_ifs
        · simp only [StateT.run_bind, stateT_lift_run, bind_assoc, pure_bind]
          exact (CoinOnly.sampleT C ℓ encT idOf N).bind fun _ _ =>
            by simp only [StateT.run_pure]; exact CoinOnly.pure ⟨rfl, Or.inr ⟨heq, rfl⟩⟩
        · simp only [StateT.run_pure]; exact CoinOnly.pure ⟨rfl, Or.inr ⟨heq, rfl⟩⟩
  rw [StateT.run_bind]; refine hrt.bind fun ⟨⟨σ', k, sid⟩, hs₁⟩ ⟨hc₁, hsid⟩ => ?_
  rcases hsid with ⟨rfl, hsome⟩ | ⟨hne, rfl⟩
  · rcases Option.isSome_iff_exists.mp hsome with ⟨Ik, rfl⟩
    simp only [regSessOptMulti, StateT.run_map, map_eq_bind_pure_comp, StateT.run_bind, bind_assoc]
    refine (regSessMulti_coinOnly C ℓ encT idOf N Ik hs₁).bind fun ⟨s₀, _⟩ hc₂ => ?_
    dsimp only at hc₁ hc₂
    simp only [Prod.map, Function.comp_apply, StateT.run_bind, pure_bind, StateT.run_modify, StateT.run_pure]
    refine CoinOnly.pure ⟨c.1, c.2.1, σ', .inr s₀, rfl, fun _ => ⟨s₀, σ', k, rfl, by simp,
      fun _ _ _ _ hup => by simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hup; exact hup.2.2.2.symm,
      fun t' ht' => by dsimp only; rw [Function.update_of_ne ht', hc₂, hc₁]⟩, fun h => (h rfl).elim⟩
  · dsimp only at hc₁; simp only [regSessOptMulti, StateT.run_bind, StateT.run_pure, pure_bind, StateT.run_modify]
    refine CoinOnly.pure ⟨c.1, c.2.1, σ', .inl _, rfl, fun h => (hne h).elim,
      fun _ => ⟨⟨_, rfl⟩, by dsimp only; rw [Function.update_of_ne hne.symm, hc₁],
        fun t' Tc σc k' optIdx _ hprev hup => ?_⟩⟩
    by_cases ht' : t' = t_next
    · subst ht'; simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hup; exact hup.2.2.2.symm
    · dsimp only at hup; rw [Function.update_of_ne ht', hc₁] at hup; exact hprev Tc σc k' optIdx hup

private theorem startRecv_coinOnly_spec (Δcka : ℕ) (tL : Option ℕ) (t t_recv : ℕ) (authH : Bool)
    (P : Party) (ctx : EndCtx Pt ℓ) (γ : CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (σr : BitVec 256) (Tn : Pt) (hs : PaperHState Pt)
    (hcache_t : ∀ Tc σc k optIdx, hs.cache t = some (Tc, σc, k, optIdx) → ∃ sIdx, optIdx = some sIdx)
    (hcache_ne : ∀ t' Tc σc k optIdx, t' ≠ t → hs.cache t' = some (Tc, σc, k, optIdx) → optIdx = none) :
    CoinOnly (fun p => p.2.cache = hs.cache ∧ (p.1 = none ∨ p.1 = some none ∨
      ∃ γ' σr' rsv, p.1 = some (some (γ', σr', rsv)) ∧
        (t_recv = t → ∃ sIdx, rsv = .inr sIdx ∧ ∀ σc k s₀, hs.cache t = some (Tn, σc, k, some s₀) → sIdx = s₀) ∧
        (t_recv ≠ t → ∃ rs, rsv = .inl rs))) C ℓ encT idOf N
      (((mkPaperHk C ℓ Dh encPt encT idOf Δcka ⟨authH, tL, t⟩ false).startRecv
        ctx P t_recv γ σr Tn).run hs) := by
  have hmiss : (t_recv = t → ∀ σc k s₀, hs.cache t ≠ some (Tn, σc, k, some s₀)) →
      CoinOnly (fun p : Option (Option (CryptoGames.CKA.DDH.State (BitVec 256) Pt × BitVec 256 × (RS256 ⊕ ℕ))) × PaperHState Pt =>
        p.2.cache = hs.cache ∧ (p.1 = none ∨ p.1 = some none ∨
          ∃ γ' σr' rsv, p.1 = some (some (γ', σr', rsv)) ∧
            (t_recv = t → ∃ sIdx, rsv = .inr sIdx ∧ ∀ σc k s₀, hs.cache t = some (Tn, σc, k, some s₀) → sIdx = s₀) ∧
            (t_recv ≠ t → ∃ rs, rsv = .inl rs))) C ℓ encT idOf N
        ((if false = true then pure (some none)
          else if (authH && decide (t_recv = t)) = true then
            if (tL.isSome && decide (t = ({ auth := authH, tL := tL, tStar := t } : Mode).tH)) = true then pure none
            else do
              let _ ← lookupMultiF ((dhScheme Dh).receive γ Tn).2
              let sIdx ← regSessMulti ((dhScheme Dh).receive γ Tn).2
              pure (some (some (((dhScheme Dh).receive γ Tn).1,
                ((CryptoGames.Ratchet.rootPRNG C.F encPt).up σr ((dhScheme Dh).receive γ Tn).2).1, Sum.inr sIdx)))
          else pure (some none) : _root_.CryptoGames.SM.Engine.HM _ (PaperHState Pt) _).run hs) := by
    intro hne_cache
    cases authH with
    | false =>
      simp only [Bool.false_eq_true, Bool.false_and, ↓reduceIte, StateT.run_pure]
      exact CoinOnly.pure ⟨rfl, Or.inr (Or.inl rfl)⟩
    | true =>
      by_cases heq : t_recv = t
      · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true heq, Bool.and_true]
        split_ifs
        · simp only [StateT.run_pure]; exact CoinOnly.pure ⟨rfl, Or.inl rfl⟩
        · simp only [StateT.run_bind]; set kk := (dhScheme Dh).receive γ Tn
          refine (lookupMultiF_coinOnly C ℓ encT idOf N kk.2 hs).bind fun ⟨_, hs₁⟩ hc₁ =>
            (regSessMulti_coinOnly C ℓ encT idOf N kk.2 hs₁).bind fun ⟨sIdx, _⟩ hc₂ =>
              CoinOnly.pure ⟨hc₂.trans hc₁, Or.inr (Or.inr ⟨kk.1, _, .inr sIdx, rfl,
                fun _ => ⟨sIdx, rfl, fun σc k s₀ hct' => absurd hct' (hne_cache heq σc k s₀)⟩,
                fun h => (h heq).elim⟩)⟩
      · simp only [Bool.false_eq_true, decide_eq_false heq, Bool.and_false, ↓reduceIte, StateT.run_pure]
        exact CoinOnly.pure ⟨rfl, Or.inr (Or.inl rfl)⟩
  dsimp only [mkPaperHk, hooksFSMulti]; rw [StateT.run_bind, StateT.run_get, pure_bind]; dsimp only
  cases hct : hs.cache t_recv with
  | none => exact hmiss fun heq _ _ _ h => by rw [← heq, hct] at h; cases h
  | some quad =>
    rcases quad with ⟨Tc, σc, k, optIdx⟩
    by_cases hT : Tc = Tn
    · simp only [hT, ↓reduceIte, StateT.run_pure]
      refine CoinOnly.pure ⟨rfl, Or.inr (Or.inr ⟨_, σc, _, rfl, fun heq => ?_, fun hne => ?_⟩)⟩
      · subst heq hT; rcases hcache_t Tc σc k optIdx hct with ⟨sIdx, rfl⟩
        exact ⟨sIdx, rfl, fun _ _ _ hct' => by
          rw [hct] at hct'; simp only [Option.some.injEq, Prod.mk.injEq] at hct'; exact hct'.2.2.2⟩
      · rw [hcache_ne t_recv Tc σc k optIdx hne hct]; exact ⟨_, rfl⟩
    · simp only [hT, ↓reduceIte]
      exact hmiss fun heq _ _ _ hct' => by
        rw [← heq, hct] at hct'; simp only [Option.some.injEq, Prod.mk.injEq] at hct'; exact hT hct'.1

private theorem fsSend_inr_step_post (Δcka : ℕ) (tL : Option ℕ) (t s₀ : ℕ) (authH : Bool)
    (s₁ : EndCtx Pt ℓ) (hdr : Header Pt) (pm : MsgPub ℓ)
    (hs₁ : PaperHState Pt) (rc : ℕ → Bool) (σ : ℕ → Option (IdealHSt Pt ℓ))
    (hep_s₁ : s₁.epoch (Party.senderOf t) = t)
    (hs₀_pre : (σ s₀ = none ∧ s₁.idx (Party.senderOf t) = 0 ∧ (∀ r ∈ s₁.trans, r.pos.epoch ≠ t)) ∨
      ∃ st₀, σ s₀ = some st₀ ∧ st₀.1.lastSentIdx = s₁.idx (Party.senderOf t) ∧ SessStInv Δcka t s₁ st₀)
    (w : ((Option ((SS256 ⊕ ℕ) × CT32) × PaperHState Pt) × (ℕ → Bool)) × (ℕ → Option (IdealHSt Pt ℓ)))
    (hw : w ∈ support (runPubIdeal C ℓ encT idOf N false
      (((mkPaperHk C ℓ Dh encPt encT idOf Δcka ⟨authH, tL, t⟩ false).fsSend
        s₁ (Party.senderOf t) t (.inr s₀) hdr pm none).run hs₁) rc σ)) :
    FsSendPost Δcka t s₀ s₁ hdr pm hs₁ σ w := by
  dsimp only [mkPaperHk, hooksFSMulti] at hw; rw [StateT.run_bind, StateT.run_get, pure_bind] at hw; dsimp only at hw
  have htr_tail : ∀ hs_mid rc_mid (σ_mid : ℕ → Option (IdealHSt Pt ℓ)),
      hs_mid.cache = hs₁.cache → (∀ j, j ≠ s₀ → σ_mid j = σ j) →
      ((σ_mid s₀ = none ∧ s₁.idx (Party.senderOf t) = 0 ∧ (∀ r ∈ s₁.trans, r.pos.epoch ≠ t)) ∨
        ∃ st₁, σ_mid s₀ = some st₁ ∧ st₁.1.lastSentIdx = s₁.idx (Party.senderOf t) ∧ SessStInv Δcka t s₁ st₁) →
      ∀ (k_tr : Option CT32 × PaperHState Pt → OracleComp (PubMultiSpec Pt ℓ) (Option ((SS256 ⊕ ℕ) × CT32) × PaperHState Pt)),
      (∀ hs_k, k_tr (none, hs_k) = pure (none, hs_k)) →
      (∀ e hs_k, ∃ hs_k', k_tr (some e, hs_k) = pure (some (.inr s₀, e), hs_k') ∧ hs_k'.cache = hs_k.cache) →
      w ∈ support (runPubIdeal C ℓ encT idOf N false
        ((liftFSMulti s₀ (CryptoGames.FSAEAD.transmitQuery hdr pm)).run hs_mid >>= k_tr) rc_mid σ_mid) →
      FsSendPost Δcka t s₀ s₁ hdr pm hs₁ σ w := by
    intro hs_mid rc_mid σ_mid hcache_mid hσ_ne hst₁_pre k_tr hk_none hk_some hw_tr
    rcases liftMulti_tr C ℓ encT idOf N s₀ hdr pm hs_mid k_tr rc_mid σ_mid w hw_tr with ⟨u, hu, hwu⟩
    rcases idealLazyImpl_support_cases C ℓ encT idOf N false _ (σ_mid s₀) hu with ⟨st₁, st₂, hu2, hst₁, hu_spec⟩
    rw [hu2] at hwu
    have ⟨hls₁, hst1⟩ : st₁.1.lastSentIdx = s₁.idx (Party.senderOf t) ∧ SessStInv Δcka t s₁ st₁ := by
      rcases hst₁ with ⟨hn, b, rfl⟩ | hsm
      · rcases hst₁_pre with ⟨_, hi0, hno⟩ | ⟨_, hsm', _⟩
        · exact ⟨hi0.symm, SessStInv.of_idle (IdleSessInv.of_hInit b) hno⟩
        · rw [hn] at hsm'; cases hsm'
      · rcases hst₁_pre with ⟨hn', _⟩ | ⟨st1', hsm', hls, hst⟩
        · rw [hsm] at hn'; cases hn'
        · cases Option.some.inj (hsm.symm.trans hsm'); exact ⟨hls, hst⟩
    rcases transmitHWith_hpIdeal_false_step_spec _ _ _ N ((hdr, pm.1), pm.2) st₁ st₂ u.1 hst1.1 hu_spec with
      ⟨rawCt, hu1, hend₂, hsc₂, hls₂, hit₂⟩
    rcases hk_some (st₁.1.lastSentIdx + 1, rawCt) hs_mid with ⟨hs_k', hk_eq, hc_k'⟩
    simp only [hu1, hk_eq, runPubIdeal, simulateQ_pure, StateT.run_pure,
      support_pure, Set.mem_singleton_iff] at hwu; subst hwu; rw [hls₁]
    have hupd_eq : Function.update σ_mid s₀ (some st₂) = Function.update σ s₀ (some st₂) := by
      ext j; by_cases hj : j = s₀ <;> [subst hj; skip] <;> simp [hσ_ne, *]
    exact Or.inr ⟨rawCt, st₂, rfl, hc_k'.trans hcache_mid, hupd_eq, hend₂,
      hls₂.trans (congrArg (· + 1) hls₁),
      fun st' => hst1.of_transmit_record hep_s₁ hls₁ hend₂ hsc₂ hls₂ hit₂ st'⟩
  by_cases hcond : (!(s₁.safeCh (2 + Δcka) (Party.senderOf t)) && !((hs₁.book s₀).getD {}).sCorr) = true
  · have hnot_heal : healedBy s₁.tL (2 + Δcka) t = false := by
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond; simpa [GameState.safeCh, hep_s₁] using hcond.1
    simp only [hcond, ↓reduceIte, Bool.false_eq_true, StateT.run_bind] at hw
    rcases liftMulti_cs C ℓ encT idOf N s₀ hs₁ _ rc σ w hw with ⟨u, hu, hwu⟩
    rcases idealLazyImpl_support_cases C ℓ encT idOf N false _ (σ s₀) hu with ⟨st₀, st₁, hu2, hst₀, hu_cs⟩
    rw [hu2] at hwu
    have ⟨hls₀, hst0⟩ : st₀.1.lastSentIdx = s₁.idx (Party.senderOf t) ∧ SessStInv Δcka t s₁ st₀ := by
      rcases hst₀ with ⟨hn, b, rfl⟩ | hsm
      · rcases hs₀_pre with ⟨_, hi0, hno⟩ | ⟨_, hsm', _⟩
        · exact ⟨hi0.symm, SessStInv.of_idle (IdleSessInv.of_hInit b) hno⟩
        · rw [hn] at hsm'; cases hsm'
      · rcases hs₀_pre with ⟨hn', _⟩ | ⟨st0', hsm', hls, hst⟩
        · rw [hsm] at hn'; cases hn'
        · cases Option.some.inj (hsm.symm.trans hsm'); exact ⟨hls, hst⟩
    rcases corruptSenderH_hpIdeal_false_step_spec (lChainPRG C.F) N st₀ st₁ u.1 hst0.1 hu_cs with
      ⟨hsome_res, hend₁, hsc₁, hls₁, hit₁⟩
    rcases Option.isSome_iff_exists.mp hsome_res with ⟨_, hu1⟩
    simp only [hu1, StateT.run_bind, StateT.run_modify, pure_bind,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hwu
    refine htr_tail _ rc (Function.update σ s₀ (some st₁)) ?_
      (fun j hj => Function.update_of_ne hj _ σ)
      (Or.inr ⟨st₁, by simp, hls₁.trans hls₀,
        hst0.of_corruptSender rfl (fun _ h => h) hnot_heal hend₁ hsc₁ hls₁ hit₁⟩)
      _ (fun _ => rfl) (fun e hs_k => by
        simp only [StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure]; exact ⟨_, rfl, rfl⟩) hwu
    rfl
  · simp only [Bool.not_eq_true] at hcond
    simp only [hcond, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
      Bool.not_true] at hw
    exact htr_tail hs₁ rc σ rfl (fun _ _ => rfl) hs₀_pre _ (fun _ => rfl)
      (fun e hs_k => by simp only [StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure]; exact ⟨_, rfl, rfl⟩) hw

private theorem vRecv_step_spec (Δcka : ℕ) (lOpt tL : Option ℕ) (t : ℕ) (authH : Bool) (P : Party)
    (es : PaperEState Pt ℓ) (rc : ℕ → Bool) (σ : ℕ → Option (IdealHSt Pt ℓ))
    (hact : MainActiveInv Δcka lOpt t es σ) (c : Fig8C Pt)
    (rec : Option (Record (MsgPub ℓ) (Fig8C Pt)))
    (hcall : (es.g.epoch P + 1 = t → healedBy es.g.tL (2 + Δcka) t = true) ∨
      ∃ r_hdr ∈ es.g.trans, r_hdr.ct.1 = c.1)
    (w : ((Option (Option (EndVP Pt × ℕ × ℕ × MsgPub ℓ)) × PaperHState Pt) × (ℕ → Bool)) ×
      (ℕ → Option (IdealHSt Pt ℓ)))
    (hw : w ∈ support (runPubIdeal C ℓ encT idOf N false
      ((vRecv (mkPaperHk C ℓ Dh encPt encT idOf Δcka ⟨authH, tL, t⟩ false)
        es.g P (es.g.st P) c rec).run es.h) rc σ)) :
    VRecvPost Δcka lOpt t P es c rec w := by
  unfold vRecv at hw; simp only [StateT.run_bind] at hw
  have hidP := hact.hid P; have htcurP := hact.htcur P
  by_cases hguard : (P.sendsIn c.1.1 || decide (es.g.epoch P + 1 < c.1.1)) = true
  · simp only [hidP, htcurP, hguard, ↓reduceIte, StateT.run_pure, runPubIdeal, simulateQ_pure,
      support_pure, Set.mem_singleton_iff] at hw
    subst hw; exact Or.inr (Or.inl ⟨rfl, hact⟩)
  · simp only [hidP, htcurP] at hw
    rcases Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hguard) with ⟨hnot_sends, hnot_gt⟩
    have hle_ep1 : c.1.1 ≤ es.g.epoch P + 1 := Nat.le_of_not_lt (of_decide_eq_false hnot_gt)
    have hP_recv : P = Party.receiverOf c.1.1 ∧ P.other = Party.senderOf c.1.1 := by
      rcases Nat.mod_two_eq_zero_or_one c.1.1 with hmod | hmod <;> cases P <;>
        simp [Party.sendsIn, Party.receiverOf, Party.senderOf, Party.other, hmod] at hnot_sends ⊢
    simp only [hnot_sends, Bool.false_or, hnot_gt, Bool.false_eq_true, ↓reduceIte] at hw
    have htrans_wf_accept : ∀ (st' : EndVP Pt) (pos : Pos), pos.epoch = c.1.1 →
        ∀ r ∈ (es.g.accept P st' pos).trans,
          r.pos.epoch = r.ct.1.1 ∧ r.pos.sender = Party.senderOf r.pos.epoch ∧
          r.pos.epoch ≤ (es.g.accept P st' pos).epoch r.pos.sender ∧
          (r.pos.epoch = (es.g.accept P st' pos).epoch r.pos.sender →
            r.pos.idx ≤ (es.g.accept P st' pos).idx r.pos.sender) ∧
          (r.pos.epoch = t → r.ct.2.1 = r.pos.idx) := by
      intro st' pos hpos_ep r hr
      simp only [GameState.accept, GameState.delete, List.mem_filter] at hr
      rcases hact.htrans_wf r hr.1 with ⟨h1, h2, h3, h4, h5⟩
      refine ⟨h1, h2, ?_, ?_, h5⟩
      · by_cases hS : r.pos.sender = P
        · simp only [GameState.accept, GameState.delete, hS, Function.update_self]; rw [hS] at h3; omega
        · simpa [GameState.accept, GameState.delete, Function.update_of_ne hS] using h3
      · by_cases hS : r.pos.sender = P
        · intro hmax; simp only [GameState.accept, GameState.delete, hS, Function.update_self] at hmax ⊢
          have hr_sends : P.sendsIn r.pos.epoch = true := by
            rw [← hS, h2]; rcases Nat.mod_two_eq_zero_or_one r.pos.epoch with hm | hm <;>
              simp [Party.senderOf, Party.sendsIn, hm]
          have : r.pos.epoch ≠ c.1.1 := fun he => by rw [he, hnot_sends] at hr_sends; cases hr_sends
          rw [hS] at h3 h4; exact h4 (by omega)
        · simpa [GameState.accept, GameState.delete, Function.update_of_ne hS] using h4
    have hcont : ∀ (s₁ : EndVP Pt) (hs₁ : PaperHState Pt), hs₁.cache = es.h.cache → s₁.id = P →
        s₁.tcur = max (es.g.epoch P) c.1.1 → s₁.vS = (es.g.st P).vS →
        (c.1.1 ≤ es.g.epoch P → s₁.curCkaMsg = (es.g.st P).curCkaMsg) →
        (∀ v, s₁.vR t = some v → ∃ sIdx, v = .inr sIdx ∧ SafeOrPin Δcka t sIdx es) →
        (∀ t' v, t' ≠ t → s₁.vR t' = some v → ∃ rs, v = .inl rs) →
        (c.1.1 ≠ t → s₁.vR t = (es.g.st P).vR t) →
        w ∈ support (runPubIdeal C ℓ encT idOf N false ((match s₁.vR c.1.1 with
          | none => pure (some none)
          | some v => do
            match ← (mkPaperHk C ℓ Dh encPt encT idOf Δcka ⟨authH, tL, t⟩ false).fsRecv
                es.g P c.1.1 v c.1 c.2 rec with
            | none => pure none | some none => pure (some none)
            | some (some (v', i, m)) =>
              pure (some (some ({ s₁ with vR := Function.update s₁.vR c.1.1 (some v') }, c.1.1, i, m)))).run hs₁) rc σ) →
        VRecvPost Δcka lOpt t P es c rec w := by
      intro s₁ hs₁ hcache₁ hid₁ htcur₁ hvS₁ hcur₁ hvR₁_t hvR₁_ne hvR₁_unch hw_fs
      have hunch_hs₁ := hact.with_cache hcache₁
      cases hvRc : s₁.vR c.1.1 with
      | none =>
        simp only [hvRc, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fs
        subst hw_fs; exact Or.inr (Or.inl ⟨rfl, hunch_hs₁⟩)
      | some v =>
        by_cases hct_eq : c.1.1 = t
        · rcases hvR₁_t v (hct_eq ▸ hvRc) with ⟨sIdx, rfl, hsafe_or_pin⟩
          simp only [hvRc, StateT.run_bind, runPubIdeal, simulateQ_bind, MonadAttach.mem_support_bind] at hw_fs
          rcases hw_fs with ⟨w_r, hw_r, hfin⟩
          rcases fsRecv_inr_step_post C ℓ Dh encPt encT idOf N Δcka lOpt tL t sIdx authH P es rc σ hact
              hsafe_or_pin c.1 c.2 rec hs₁ w_r (hct_eq ▸ hw_r) with hr_none | ⟨hr_rej, hc_r, hr_inv⟩ |
              ⟨i', m', s₀, st₀, st'_fs, hr_acc, hc_r, rfl, hpin₀, hle_s₀, heqvS_s₀, hvS_s₀, hne_s₀, h5₀,
               hσ_upd, hend', hls', hsc', hsub', hacc_wit⟩
          · simp only [hr_none, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hfin
            subst hfin; exact Or.inl rfl
          · simp only [hr_rej, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hfin
            subst hfin; exact Or.inr (Or.inl ⟨rfl, hr_inv w_r.1.1.2 (hc_r.trans hcache₁)⟩)
          · simp only [hr_acc, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hfin
            subst hfin
            have hP_t : P = Party.receiverOf t ∧ P.other = Party.senderOf t := hct_eq ▸ hP_recv
            have hP_ne_send : P ≠ Party.senderOf t := fun hEq => by
              have : P.sendsIn t = true := by
                rw [hEq]; rcases Nat.mod_two_eq_zero_or_one t with hm | hm <;> simp [Party.senderOf, Party.sendsIn, hm]
              rw [hct_eq, this] at hnot_sends; cases hnot_sends
            have hc_final : w_r.1.1.2.cache = es.h.cache := hc_r.trans hcache₁
            refine Or.inr (Or.inr ⟨_, i', m', rfl, ?_, ?_, ?_⟩)
            · intro _ _ hnot_tr; rw [hP_t.2]
              have htriv_core : (⟨Party.senderOf t, t, i'⟩ : Pos) ∈ es.g.comp ∨
                  (es.g.trans.any (fun r => r.pos == ⟨Party.senderOf t, t, i'⟩) = false ∧
                    healedBy es.g.tL (2 + Δcka) t = false) := by
                by_cases hcomp_pos : (⟨Party.senderOf t, t, i'⟩ : Pos) ∈ es.g.comp
                · exact Or.inl hcomp_pos
                · right
                  rcases hacc_wit with ⟨r_fs₀, hr_fs₀, hidx₀, had₀, hct₀, _⟩ | ⟨hnheal, hall_comp⟩
                  · have hnheal : healedBy es.g.tL (2 + Δcka) t = false := by
                      cases hh : healedBy es.g.tL (2 + Δcka) t
                      · rfl
                      · rcases (h5₀.2.2.2.1 hh).2 r_fs₀ hr_fs₀ with ⟨m_c, hm_c⟩; rw [had₀, hct₀] at hm_c
                        have := inTransit_isSome_of_mem hm_c hP_t.2.symm rfl; rw [hnot_tr] at this; cases this
                    refine ⟨Bool.eq_false_iff.mpr fun hany_t => ?_, hnheal⟩
                    rcases List.any_eq_true.mp hany_t with ⟨r, hr, hpos_beq⟩
                    have hpos_eq : r.pos = ⟨Party.senderOf t, t, i'⟩ := beq_iff_eq.mp hpos_beq
                    have hct_eq_r := (h5₀.2.2.2.2 r hr (by rw [hpos_eq]) (by rw [hpos_eq]; exact hcomp_pos)).2
                      r_fs₀ hr_fs₀ (by rw [hpos_eq]; exact hidx₀)
                    have hrc : r.ct = c := hct_eq_r.symm.trans (Prod.ext had₀ hct₀)
                    have := inTransit_isSome_of_mem hr (by rw [hpos_eq, ← hP_t.2]) hrc
                    rw [hnot_tr] at this; cases this
                  · refine ⟨Bool.eq_false_iff.mpr fun hany_t => ?_, hnheal⟩
                    rcases List.any_eq_true.mp hany_t with ⟨r, hr, hpos_beq⟩
                    have hpos_eq : r.pos = ⟨Party.senderOf t, t, i'⟩ := beq_iff_eq.mp hpos_beq
                    exact hcomp_pos (hpos_eq ▸ hall_comp r hr (by rw [hpos_eq]) (by rw [hpos_eq]))
              rcases htriv_core with hcomp_pos | ⟨hany, hnheal⟩
              · exact ⟨by simp [GameState.trivial, hcomp_pos], fun _ _ _ => by simp [GameState.trivial, hcomp_pos]⟩
              · refine ⟨by simp [GameState.trivial, hany, hnheal], fun l hl hAdm => ?_⟩
                rcases hact.hshift l hl with ⟨htL_m, hleaks_ok⟩
                rcases tL_ge_of_not_healedBy hAdm htL_m hleaks_ok hnheal with ⟨lk, hlk, htle⟩
                have hnheal2 : healedBy es.g.tL 2 t = false := by
                  rw [hlk]; simp only [healedBy, decide_eq_false_iff_not]; omega
                simp [GameState.trivial, hany, hnheal2]
            · intro _ hnot_tr
              refine { hact.with_cache hc_final with hsess := ?_ }
              rw [hσ_upd]
              refine ⟨some sIdx, ⟨hle_s₀, heqvS_s₀, fun Q idx hvS => ?_,
                fun idx st hne hst => by rw [Function.update_of_ne hne] at hst; exact hne_s₀ idx st hne hst,
                by intro h; simp at h, fun st hst => ?_⟩, hpin₀.congr_cache hc_final⟩
              · rcases hvS_s₀ Q idx hvS with ⟨rfl, rfl, hsend⟩
                exact ⟨rfl, rfl, fun hsIn => let ⟨hep_t, hls_s⟩ := hsend hsIn; ⟨hep_t, Or.inr ⟨st'_fs, by simp, hls'.trans hls_s⟩⟩⟩
              · simp only [Function.update_self, Option.some.injEq] at hst; subst hst
                refine ⟨hend', fun r_fs hr_fs => let ⟨h1, h2⟩ := h5₀.2.1 r_fs (hsub' r_fs hr_fs); ⟨h1, hls' ▸ h2⟩,
                  fun r hr hep => hls' ▸ h5₀.2.2.1 r hr hep, fun hheal => ?_,
                  fun r hr hep hnc => let ⟨hc_f, hct_m⟩ := h5₀.2.2.2.2 r hr hep hnc
                    ⟨by simpa [HState.isCompromised, hsc'] using hc_f, fun r_fs hr_fs => hct_m r_fs (hsub' r_fs hr_fs)⟩⟩
                rcases hacc_wit with ⟨r_fs₀, hr_fs₀, _, had₀, hct₀, _⟩ | ⟨hnheal, _⟩
                · rcases (h5₀.2.2.2.1 hheal).2 r_fs₀ hr_fs₀ with ⟨_, hm_c⟩; rw [had₀, hct₀] at hm_c
                  have := inTransit_isSome_of_mem hm_c hP_t.2.symm rfl; rw [hnot_tr] at this; cases this
                · rw [hheal] at hnheal; cases hnheal
            · intro pos hpos_ep hcase_t
              refine
                { habort := hact.habort, hwin := hact.hwin,
                  hid := fun Q => by
                    by_cases hQ : Q = P <;> [ (subst Q; simp [GameState.accept, GameState.delete, hid₁]);
                      simp [GameState.accept, GameState.delete, Function.update_of_ne hQ, hact.hid Q] ],
                  htcur := fun Q => by
                    by_cases hQ : Q = P <;> [ (subst Q; simp [GameState.accept, GameState.delete, htcur₁, hpos_ep]);
                      simp [GameState.accept, GameState.delete, Function.update_of_ne hQ, hact.htcur Q] ],
                  hshift := hact.hshift,
                  hcache_t := fun _ _ _ _ hc => hact.hcache_t _ _ _ _ (hc_final ▸ hc),
                  hcache_ne := fun t' _ _ _ _ hne hc => hact.hcache_ne t' _ _ _ _ hne (hc_final ▸ hc),
                  hvR_t := fun Q v0 hv0 => by
                    by_cases hQ : Q = P
                    · subst Q; simp only [GameState.accept, GameState.delete, Function.update_self, hct_eq, Option.some.injEq] at hv0
                      exact ⟨sIdx, hv0.symm⟩
                    · simp only [GameState.accept, GameState.delete, Function.update_of_ne hQ] at hv0; exact hact.hvR_t Q v0 hv0,
                  hvR_ne := fun Q t' v0 hne hv0 => by
                    by_cases hQ : Q = P
                    · subst Q; simp only [GameState.accept, GameState.delete, Function.update_self, hct_eq, Function.update_of_ne hne] at hv0
                      exact hvR₁_ne t' v0 hne hv0
                    · simp only [GameState.accept, GameState.delete, Function.update_of_ne hQ] at hv0; exact hact.hvR_ne Q t' v0 hne hv0,
                  htrans_wf := htrans_wf_accept _ pos hpos_ep, hsess := ?_ }
              rw [hσ_upd]
              refine ⟨some sIdx, ⟨by simpa [GameState.accept, GameState.delete, Function.update_of_ne hP_ne_send.symm] using hle_s₀,
                fun hep_acc => by simp only [GameState.accept, GameState.delete, Function.update_of_ne hP_ne_send.symm] at hep_acc ⊢; exact heqvS_s₀ hep_acc,
                fun Q idx hvS => ?_, fun idx st hne hst => by rw [Function.update_of_ne hne] at hst; exact hne_s₀ idx st hne hst,
                by intro h; simp at h, fun st hst => ?_⟩, ?_⟩
              · have hvS_old : (es.g.st Q).vS = some (.inr idx) := by
                  by_cases hQ : Q = P <;> [ (subst Q; simpa [GameState.accept, GameState.delete, hvS₁] using hvS);
                    simpa [GameState.accept, GameState.delete, Function.update_of_ne hQ] using hvS ]
                rcases hvS_s₀ Q idx hvS_old with ⟨rfl, rfl, hsend⟩
                refine ⟨rfl, rfl, fun hsIn => ?_⟩
                simp only [GameState.accept, GameState.delete, Function.update_of_ne hP_ne_send.symm] at hsIn ⊢
                rcases hsend hsIn with ⟨hep_t, hls_s⟩; exact ⟨hep_t, Or.inr ⟨st'_fs, by simp, hls'.trans hls_s⟩⟩
              · simp only [Function.update_self, Option.some.injEq] at hst; subst hst
                refine ⟨hend', fun r_fs hr_fs => let ⟨h1, h2⟩ := h5₀.2.1 r_fs (hsub' r_fs hr_fs); ⟨h1, hls' ▸ h2⟩,
                  fun r hr hep => by simp only [GameState.accept, GameState.delete, List.mem_filter] at hr; exact hls' ▸ h5₀.2.2.1 r hr.1 hep,
                  fun hheal => ?_, fun r hr hep hnc => ?_⟩
                · have hheal0 : healedBy es.g.tL (2 + Δcka) t = true := hheal
                  rcases h5₀.2.2.2.1 hheal0 with ⟨hsc0, htr0⟩
                  rcases hacc_wit with ⟨r_fs₀, hr_fs₀, _, had₀, hct₀, hit_filt⟩ | ⟨hnheal, _⟩
                  · refine ⟨hsc'.trans hsc0, fun r_fs hr_fs => ?_⟩
                    rw [hit_filt, List.mem_filter, bne_iff_ne] at hr_fs; rcases htr0 r_fs hr_fs.1 with ⟨m0, hm0⟩
                    rcases hcase_t hct_eq with ⟨_, hnot_tr⟩ | ⟨r_rec, hr_rec_mem, _, rfl, hct_rec⟩
                    · rcases htr0 r_fs₀ hr_fs₀ with ⟨_, hm_c⟩; rw [had₀, hct₀] at hm_c
                      have := inTransit_isSome_of_mem hm_c hP_t.2.symm rfl; rw [hnot_tr] at this; cases this
                    · have hidx_rec : r_fs₀.idx = r_rec.pos.idx :=
                        (h5₀.2.1 r_fs₀ hr_fs₀).1.symm.trans ((congrArg Prod.fst hct₀).trans
                          ((congrArg (fun x => x.2.1) hct_rec).symm.trans
                            ((hact.htrans_wf r_rec hr_rec_mem).2.2.2.2 (hpos_ep.trans hct_eq))))
                      have hpos_ne : (⟨Party.senderOf t, t, r_fs.idx⟩ : Pos) ≠ r_rec.pos :=
                        fun hp => hr_fs.2 ((congrArg Pos.idx hp).trans hidx_rec.symm)
                      exact ⟨m0, by simp [GameState.accept, GameState.delete, hm0, hpos_ne]⟩
                  · rw [hheal0] at hnheal; cases hnheal
                · simp only [GameState.accept, GameState.delete, List.mem_filter, bne_iff_ne] at hr
                  have hnc0 : r.pos ∉ es.g.comp := fun hc0 => hnc (by simp [GameState.accept, GameState.delete, hc0, hr.2])
                  rcases h5₀.2.2.2.2 r hr.1 hep hnc0 with ⟨hc_f, hct_m⟩
                  exact ⟨by simpa [HState.isCompromised, hsc'] using hc_f, fun r_fs hr_fs => hct_m r_fs (hsub' r_fs hr_fs)⟩
              · refine ⟨fun Q v0 hv0 => ?_, fun ht_pos => ?_⟩
                · by_cases hQ : Q = P
                  · subst Q; simp only [GameState.accept, GameState.delete, Function.update_self, hct_eq, Option.some.injEq] at hv0
                    exact hv0.symm
                  · simp only [GameState.accept, GameState.delete, Function.update_of_ne hQ] at hv0; exact hpin₀.1 Q v0 hv0
                · rcases hpin₀.2 ht_pos with ⟨Tc, σc, k, hc_Tc, hcur_Tc, htr_Tc⟩
                  exact ⟨Tc, σc, k, hc_final ▸ hc_Tc,
                    fun hep_acc => by simp only [GameState.accept, GameState.delete, Function.update_of_ne hP_ne_send.symm] at hep_acc ⊢; exact hcur_Tc hep_acc,
                    fun r hr hep_r => by simp only [GameState.accept, GameState.delete, List.mem_filter] at hr; exact htr_Tc r hr.1 hep_r⟩
        · rcases hvR₁_ne c.1.1 v hct_eq hvRc with ⟨rs, rfl⟩
          simp only [hvRc] at hw_fs; dsimp only [mkPaperHk, hooksFSMulti] at hw_fs
          cases hdec : (EndFS Pt C ℓ encT idOf).receive rs c.1 c.2 with
          | none =>
            simp only [hdec, Option.map_none, StateT.run_pure, pure_bind, runPubIdeal, simulateQ_pure,
              support_pure, Set.mem_singleton_iff] at hw_fs
            subst hw_fs; exact Or.inr (Or.inl ⟨rfl, hunch_hs₁⟩)
          | some out =>
            rcases out with ⟨rs', i', m'⟩
            simp only [hdec, Option.map_some, StateT.run_pure, pure_bind, runPubIdeal, simulateQ_pure,
              support_pure, Set.mem_singleton_iff] at hw_fs
            subst hw_fs
            refine Or.inr (Or.inr ⟨_, i', m', rfl, fun _ h => (hct_eq h).elim, fun _ _ => hunch_hs₁, fun pos hpos_ep _ => ?_⟩)
            refine
              { habort := hact.habort, hwin := hact.hwin,
                hid := fun Q => by
                  by_cases hQ : Q = P <;> [ (subst Q; simp [GameState.accept, GameState.delete, hid₁]);
                    simp [GameState.accept, GameState.delete, Function.update_of_ne hQ, hact.hid Q] ],
                htcur := fun Q => by
                  by_cases hQ : Q = P <;> [ (subst Q; simp [GameState.accept, GameState.delete, htcur₁, hpos_ep]);
                    simp [GameState.accept, GameState.delete, Function.update_of_ne hQ, hact.htcur Q] ],
                hshift := hact.hshift,
                hcache_t := fun _ _ _ _ hc => hact.hcache_t _ _ _ _ (hcache₁ ▸ hc),
                hcache_ne := fun t' _ _ _ _ hne hc => hact.hcache_ne t' _ _ _ _ hne (hcache₁ ▸ hc),
                hvR_t := fun Q v0 hv0 => by
                  by_cases hQ : Q = P
                  · subst Q; simp only [GameState.accept, GameState.delete, Function.update_self,
                      Function.update_of_ne (Ne.symm hct_eq), hvR₁_unch hct_eq] at hv0; exact hact.hvR_t P v0 hv0
                  · simp only [GameState.accept, GameState.delete, Function.update_of_ne hQ] at hv0; exact hact.hvR_t Q v0 hv0,
                hvR_ne := fun Q t' v0 hne hv0 => by
                  by_cases hQ : Q = P
                  · subst Q; simp only [GameState.accept, GameState.delete, Function.update_self] at hv0
                    by_cases ht' : t' = c.1.1
                    · subst ht'; rw [Function.update_self, Option.some.injEq] at hv0; exact ⟨rs', hv0.symm⟩
                    · rw [Function.update_of_ne ht'] at hv0; exact hvR₁_ne t' v0 hne hv0
                  · simp only [GameState.accept, GameState.delete, Function.update_of_ne hQ] at hv0; exact hact.hvR_ne Q t' v0 hne hv0,
                htrans_wf := htrans_wf_accept _ pos hpos_ep, hsess := ?_ }
            rcases hact.hsess with ⟨none | s₀, hs, hpin⟩
            · refine ⟨none, ⟨?_, fun Q idx hvS => ?_, hs.2.2⟩, fun Q => ?_⟩
              · by_cases hS : Party.senderOf t = P
                · simp only [GameState.accept, GameState.delete, hS, Function.update_self]; have := hs.1; rw [hS] at this; omega
                · simpa [GameState.accept, GameState.delete, Function.update_of_ne hS] using hs.1
              · by_cases hQ : Q = P
                · subst Q; simp only [GameState.accept, GameState.delete, Function.update_self, hvS₁] at hvS; exact hs.2.1 P idx hvS
                · simp only [GameState.accept, GameState.delete, Function.update_of_ne hQ] at hvS; exact hs.2.1 Q idx hvS
              · by_cases hQ : Q = P
                · subst Q; simp [GameState.accept, GameState.delete, Function.update_of_ne (Ne.symm hct_eq), hvR₁_unch hct_eq, hpin P]
                · simp [GameState.accept, GameState.delete, Function.update_of_ne hQ, hpin Q]
            · refine ⟨some s₀, ⟨?_, ?_, ?_, hs.2.2.2.1,
                fun hnone r hr hep => by simp only [GameState.accept, GameState.delete, List.mem_filter] at hr; exact hs.2.2.2.2.1 hnone r hr.1 hep,
                fun st hst => (hs.2.2.2.2.2 st hst).of_accept_ne (fun he => hct_eq (hpos_ep.symm.trans he))⟩, ?_⟩
              · by_cases hS : Party.senderOf t = P
                · simp only [GameState.accept, GameState.delete, hS, Function.update_self]; have := hs.1; rw [hS] at this; omega
                · simpa [GameState.accept, GameState.delete, Function.update_of_ne hS] using hs.1
              · intro hep_acc; by_cases hS : Party.senderOf t = P
                · simp only [GameState.accept, GameState.delete, hS, Function.update_self, hvS₁] at hep_acc ⊢
                  have := hs.1; rw [hS] at this; exact hS ▸ hs.2.1 (hS.symm ▸ by omega)
                · simp only [GameState.accept, GameState.delete, Function.update_of_ne hS] at hep_acc ⊢; exact hs.2.1 hep_acc
              · intro Q idx hvS
                have hvS_old : (es.g.st Q).vS = some (.inr idx) := by
                  by_cases hQ : Q = P <;> [ (subst Q; simpa [GameState.accept, GameState.delete, hvS₁] using hvS);
                    simpa [GameState.accept, GameState.delete, Function.update_of_ne hQ] using hvS ]
                rcases hs.2.2.1 Q idx hvS_old with ⟨rfl, rfl, hsend⟩
                refine ⟨rfl, rfl, fun hsIn => ?_⟩
                by_cases hS : Party.senderOf t = P
                · simp only [GameState.accept, GameState.delete, hS, hpos_ep, Function.update_self] at hsIn ⊢
                  have hle_ep : c.1.1 ≤ es.g.epoch P := by
                    by_contra hgt; have hmax : max (es.g.epoch P) c.1.1 = c.1.1 := by omega
                    rw [hmax, hnot_sends] at hsIn; cases hsIn
                  rw [Nat.max_eq_left hle_ep] at hsIn ⊢; simpa [hS] using hsend (by simpa [hS] using hsIn)
                · simpa [GameState.accept, GameState.delete, Function.update_of_ne hS] using
                    hsend (by simpa [GameState.accept, GameState.delete, Function.update_of_ne hS] using hsIn)
              · refine ⟨fun Q v0 hv0 => ?_, fun ht_pos => ?_⟩
                · by_cases hQ : Q = P
                  · subst Q; simp only [GameState.accept, GameState.delete, Function.update_self,
                      Function.update_of_ne (Ne.symm hct_eq), hvR₁_unch hct_eq] at hv0; exact hpin.1 P v0 hv0
                  · simp only [GameState.accept, GameState.delete, Function.update_of_ne hQ] at hv0; exact hpin.1 Q v0 hv0
                · rcases hpin.2 ht_pos with ⟨Tc, σc, k, hc_Tc, hcur_Tc, htr_Tc⟩
                  refine ⟨Tc, σc, k, hcache₁ ▸ hc_Tc, fun hep_acc => ?_,
                    fun r hr hep_r => by simp only [GameState.accept, GameState.delete, List.mem_filter] at hr; exact htr_Tc r hr.1 hep_r⟩
                  by_cases hS : Party.senderOf t = P
                  · simp only [GameState.accept, GameState.delete, hS, Function.update_self, hpos_ep] at hep_acc ⊢
                    rw [hcur₁ (by omega)]; exact hS ▸ hcur_Tc (hS.symm ▸ by omega)
                  · simp only [GameState.accept, GameState.delete, Function.update_of_ne hS] at hep_acc ⊢; exact hcur_Tc hep_acc
    by_cases hnext : c.1.1 = es.g.epoch P + 1
    · simp only [hnext, ↓reduceIte] at hw
      cases hc2 : c.1.2 with
      | none =>
        simp only [hc2, pure_bind, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw
        subst hw; exact Or.inr (Or.inl ⟨rfl, hact⟩)
      | some Tn =>
        simp only [hc2, StateT.run_bind, runPubIdeal, simulateQ_bind, MonadAttach.mem_support_bind] at hw
        rcases hw with ⟨w_sr, hw_sr, hw_tail⟩
        rcases startRecv_coinOnly_spec C ℓ Dh encPt encT idOf N Δcka tL t (es.g.epoch P + 1) authH P
            es.g (es.g.st P).γ (es.g.st P).root Tn es.h hact.hcache_t hact.hcache_ne rc σ w_sr hw_sr with
          ⟨⟨hc_sr, hres_sr⟩, rfl, rfl⟩
        rcases hres_sr with hr_none | hr_snone | ⟨γ', σr', rsv, hr_ok, hr_t, hr_ne⟩
        · simp only [hr_none, StateT.run_pure, pure_bind, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_tail
          subst hw_tail; exact Or.inl rfl
        · simp only [hr_snone, StateT.run_pure, pure_bind, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_tail
          subst hw_tail; exact Or.inr (Or.inl ⟨rfl, hact.with_cache hc_sr⟩)
        · simp only [hr_ok, pure_bind] at hw_tail
          refine hcont
            { id := P, root := σr', vS := (es.g.st P).vS, vR := Function.update (es.g.st P).vR (es.g.epoch P + 1) (some rsv),
              γ := γ', curCkaMsg := (es.g.st P).curCkaMsg, tcur := es.g.epoch P + 1 }
            w_sr.1.1.2 hc_sr rfl (by dsimp only; rw [hnext]; omega) rfl (fun hle => absurd hle (by omega)) ?_ ?_
            (fun hne_ct => by simp [Function.update_of_ne (fun h : t = es.g.epoch P + 1 => hne_ct (hnext.trans h.symm))])
            (by dsimp only [runPubIdeal] at hw_tail ⊢; rw [hnext]; simp only [Function.update_self, Function.update_idem] at hw_tail ⊢
                convert hw_tail using 7; congr 1; funext x; rcases x with _ | (_ | ⟨_, _, _⟩) <;> rfl)
          · intro v0 hv0; dsimp only at hv0
            by_cases heq_t : t = es.g.epoch P + 1
            · subst t; simp only [Function.update_self, Option.some.injEq] at hv0; subst v0
              rcases hr_t rfl with ⟨sIdx, rfl, hpin_cache⟩; refine ⟨sIdx, rfl, ?_⟩
              rcases hcall with hheal_next | ⟨r_hdr, hr_mem, hr_ct1⟩
              · exact Or.inl (hheal_next rfl)
              · have hr_ep : r_hdr.pos.epoch = es.g.epoch P + 1 :=
                  (hact.htrans_wf r_hdr hr_mem).1.trans ((congrArg Prod.fst hr_ct1).trans hnext)
                rcases hact.hsess with ⟨none | s₀, hs, hpin⟩
                · have hwf := hact.htrans_wf r_hdr hr_mem; have hle := hwf.2.2.1; rw [hwf.2.1, hr_ep] at hle; have := hs.1; omega
                · rcases hpin.2 (by omega) with ⟨Tc, σc, k, hc_Tc, _, htr_Tc⟩
                  have hTc_eq : Tn = Tc := Option.some.inj (((congrArg Prod.snd hr_ct1).trans hc2).symm.trans (htr_Tc r_hdr hr_mem hr_ep))
                  subst Tn; have hsIdx_eq := hpin_cache σc k s₀ hc_Tc; subst hsIdx_eq
                  exact Or.inr (Or.inr ⟨by omega, ⟨r_hdr, hr_mem, hr_ep⟩, Tc, σc, k, hc_Tc⟩)
            · rw [Function.update_of_ne heq_t] at hv0; rcases hact.hvR_t P v0 hv0 with ⟨sIdx, rfl⟩
              exact ⟨sIdx, rfl, Or.inr (Or.inl ⟨P, hv0⟩)⟩
          · intro t' v0 hne_t hv0; dsimp only at hv0
            by_cases heq_t' : t' = es.g.epoch P + 1
            · subst t'; simp only [Function.update_self, Option.some.injEq] at hv0; subst v0; exact hr_ne hne_t
            · rw [Function.update_of_ne heq_t'] at hv0; exact hact.hvR_ne P t' v0 hne_t hv0
    · have hle_cur : c.1.1 ≤ es.g.epoch P := by omega
      simp only [hnext, ↓reduceIte, pure_bind] at hw
      exact hcont (es.g.st P) es.h rfl hidP (htcurP.trans (Nat.max_eq_left hle_cur).symm) rfl (fun _ => rfl)
        (fun v0 hv0 => let ⟨sIdx, heq⟩ := hact.hvR_t P v0 hv0; ⟨sIdx, heq, Or.inr (Or.inl ⟨P, heq ▸ hv0⟩)⟩)
        (hact.hvR_ne P) (fun _ => rfl)
        (by
          suffices hM_eq : (match (es.g.st P).vR c.1.1 with
            | none => pure (some none)
            | some v => do
              match ← (mkPaperHk C ℓ Dh encPt encT idOf Δcka ⟨authH, tL, t⟩ false).fsRecv es.g P c.1.1 v c.1 c.2 rec with
              | none => pure none | some none => pure (some none)
              | some (some (v', i, m)) =>
                pure (some (some ({ (es.g.st P) with vR := Function.update (es.g.st P).vR c.1.1 (some v') }, c.1.1, i, m)))) = _ by
            exact hM_eq ▸ hw
          cases (es.g.st P).vR c.1.1 with
          | none => rfl
          | some _ => exact congrArg (Bind.bind _) (funext fun x => by rcases x with _ | (_ | ⟨_, _, _⟩) <;> rfl))

private theorem implEDF_step_mainInv (Δcka qep : ℕ) (lOpt tL : Option ℕ) (t : ℕ) (authH b1 : Bool)
    (htL_shift : ∀ l, lOpt = some l → tL = some (l - 1))
    (hAdm : ∀ l, lOpt = some l → (l - 1) + (2 + Δcka) ≤ t)
    (hb1 : b1 = true → lOpt.isSome = true)
    (q : (EndDFSpec Pt ℓ).Domain) (es : PaperEState Pt ℓ) (rc : ℕ → Bool) (σ : ℕ → Option (IdealHSt Pt ℓ))
    (hinv : MainInv Δcka lOpt t es σ) (w : _)
    (hw : w ∈ support (runPubIdeal C ℓ encT idOf N false
      ((mkPaperImpl C ℓ Dh encPt encT idOf Δcka qep lOpt b1 ⟨authH, tL, t⟩ ⟨true, tL, t⟩ false q).run es) rc σ)) :
    MainInv Δcka lOpt t w.1.1.2 w.2 := by
  rcases hinv with habort | hact
  · rcases q with n | (((((⟨P, pm, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩)
    · cases lOpt <;> (
        simp only [mkPaperImpl, implEDFPaper, implEDFShiftedPaperGen, QueryImpl.add_apply] at hw
        rcases runPubIdeal_coinsE_support C ℓ encT idOf N n es rc σ hw with ⟨he, _, _⟩
        exact Or.inl (he ▸ habort))
    all_goals
      rcases lOpt with _ | l <;> [skip; cases b1] <;> (
        simp only [mkPaperImpl, implEDFPaper, implEDFShiftedPaperGen, QueryImpl.add_apply,
          transmitE, challE, deliverE, injectEGen, injectE, injectEB1, corrEPaper, corrEShiftedPaper,
          deliverForgeEGen, deliverForgeE, deliverForgeEB1, Bool.false_eq_true, ↓reduceIte,
          StateT.run_bind, StateT.run_get, pure_bind, habort, Bool.true_or, StateT.run_pure,
          runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw
        subst hw; exact Or.inl habort)
  · have hForgeTail : ∀ (P : Party) (c_f : Fig8C Pt) (trivFn : Pos → Bool)
        (w_f : ((Option (CryptoGames.SM.RecvResult (MsgPub ℓ)) × PaperEState Pt ℓ) × (ℕ → Bool)) ×
          (ℕ → Option (IdealHSt Pt ℓ)))
        (w_vr : ((Option (Option (EndVP Pt × ℕ × ℕ × MsgPub ℓ)) × PaperHState Pt) × (ℕ → Bool)) ×
          (ℕ → Option (IdealHSt Pt ℓ))),
        (∀ i', trivFn ⟨P.other, t, i'⟩ = es.g.trivial (2 + Δcka) ⟨P.other, t, i'⟩ ∨
          (∃ l, lOpt = some l ∧ trivFn ⟨P.other, t, i'⟩ = es.g.trivial 2 ⟨P.other, t, i'⟩)) →
        ((es.g.epoch P + 1 = t → healedBy es.g.tL (2 + Δcka) t = true) ∨
          ∃ r_hdr ∈ es.g.trans, r_hdr.ct.1 = c_f.1) →
        (es.g.inTransit P.other c_f).isSome = false →
        w_vr ∈ support (runPubIdeal C ℓ encT idOf N false
          ((vRecv (mkPaperHk C ℓ Dh encPt encT idOf Δcka ⟨authH, tL, t⟩ false)
            es.g P (es.g.st P) c_f none).run es.h) rc σ) →
        (w_vr.1.1.1 = none → w_f.1.1.2.abort = true) →
        (w_vr.1.1.1 = some none → w_f.1.1.2 = { es with h := w_vr.1.1.2 } ∧ w_f.2 = w_vr.2) →
        (∀ st' i' m', w_vr.1.1.1 = some (some (st', c_f.1.1, i', m')) →
          (w_f.1.1.2 = { es with h := w_vr.1.1.2 } ∧ w_f.2 = w_vr.2) ∨
          (w_f.1.1.2 = { es with g := es.g.accept P st' ⟨P.other, c_f.1.1, i'⟩, h := w_vr.1.1.2 } ∧
            w_f.2 = w_vr.2) ∨
          (trivFn ⟨P.other, c_f.1.1, i'⟩ = false ∧ c_f.1.1 = t)) →
        MainInv Δcka lOpt t w_f.1.1.2 w_f.2 := by
      intro P c_f trivFn w_f w_vr htriv_eq hcall hnot_tr hw_vr h_none h_rej h_acc
      rcases vRecv_step_spec C ℓ Dh encPt encT idOf N Δcka lOpt tL t authH P es rc σ hact c_f none hcall w_vr hw_vr with
        hvr_none | ⟨hvr_rej, hinv_rej⟩ | ⟨st', i', m', hvr_acc, htriv_t, hnoacc_inv, hacc_inv⟩
      · exact Or.inl (h_none hvr_none)
      · rcases h_rej hvr_rej with ⟨h1, h2⟩; rw [h1, h2]; exact Or.inr hinv_rej
      · rcases h_acc st' i' m' hvr_acc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨htriv_f, ht_eq⟩
        · rw [h1, h2]; exact Or.inr (hnoacc_inv rfl hnot_tr)
        · rw [h1, h2]; exact Or.inr (hacc_inv ⟨P.other, c_f.1.1, i'⟩ rfl fun _ => Or.inl ⟨rfl, hnot_tr⟩)
        · exfalso; rcases htriv_t rfl ht_eq hnot_tr with ⟨ht1, ht2⟩
          rcases htriv_eq i' with heq | ⟨l, hl, heq⟩
          · exact Bool.false_ne_true (htriv_f.symm.trans (ht_eq ▸ heq.trans ht1))
          · exact Bool.false_ne_true (htriv_f.symm.trans (ht_eq ▸ heq.trans (ht2 l hl (hAdm l hl))))
    rcases q with n | (((((⟨P, pm, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩)
    · cases lOpt <;> (
        simp only [mkPaperImpl, implEDFPaper, implEDFShiftedPaperGen, QueryImpl.add_apply] at hw
        rcases runPubIdeal_coinsE_support C ℓ encT idOf N n es rc σ hw with ⟨he, _, hσ⟩
        rw [he, hσ]; exact Or.inr hact)
    · -- `transmitE`
      have hw_tr : w ∈ support (runPubIdeal C ℓ encT idOf N false
          ((transmitE (mkPaperHk C ℓ Dh encPt encT idOf Δcka ⟨authH, tL, t⟩ false)
            (2 + Δcka) qep (⟨true, tL, t⟩ : Mode).policy ⟨P, pm, r⟩).run es) rc σ) := by
        cases lOpt <;> exact hw
      simp only [transmitE, StateT.run_bind, StateT.run_get, pure_bind,
        hact.habort, hact.hwin, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hw_tr
      cases hep : es.g.epMgmt (2 + Δcka) qep P r.isSome with
      | none =>
        simp only [hep, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_tr
        subst hw_tr; exact Or.inr hact
      | some s₁ =>
        simp only [hep] at hw_tr
        split_ifs at hw_tr with hdoom
        · simp only [abortE, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure,
            runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_tr
          subst hw_tr; exact Or.inl rfl
        · simp only [Bool.not_eq_true] at hdoom
          unfold GameState.epMgmt at hep
          by_cases hsIn1 : P.sendsIn (es.g.epoch P + 1) = true
          · simp only [hsIn1, ↓reduceIte] at hep
            by_cases hqep : qep < es.g.epoch P + 1
            · simp [hqep] at hep
            simp only [hqep, ↓reduceIte] at hep; injection hep with hs₁_def; symm at hs₁_def
            have hs₁_st : s₁.st = es.g.st := by subst hs₁_def; split_ifs <;> rfl
            have hs₁_tr : s₁.trans = es.g.trans := by subst hs₁_def; split_ifs <;> rfl
            have hs₁_cp : s₁.comp = es.g.comp := by subst hs₁_def; split_ifs <;> rfl
            have hs₁_win : s₁.win = false := by subst hs₁_def; split_ifs <;> exact hact.hwin
            have hs₁_epP : s₁.epoch P = es.g.epoch P + 1 := by subst hs₁_def; split_ifs <;> simp [GameState.leak]
            have hs₁_epQ : ∀ Q, Q ≠ P → s₁.epoch Q = es.g.epoch Q := fun Q hQ => by
              subst hs₁_def; split_ifs <;> simp [GameState.leak, Function.update_of_ne hQ]
            have hs₁_idxP : s₁.idx P = 0 := by subst hs₁_def; split_ifs <;> simp [GameState.leak]
            have hs₁_idxQ : ∀ Q, Q ≠ P → s₁.idx Q = es.g.idx Q := fun Q hQ => by
              subst hs₁_def; split_ifs <;> simp [GameState.leak, Function.update_of_ne hQ]
            have hs₁_heal : healedBy s₁.tL (2 + Δcka) t = true → healedBy es.g.tL (2 + Δcka) t = true := by
              subst hs₁_def; split_ifs
              · exact healedBy_of_leak es.g (es.g.epoch P + 1) (2 + Δcka) t
              · exact id
            have hs₁_shift : ∀ l, lOpt = some l →
                (∀ lk, s₁.tL = some lk → lk ∈ s₁.leaks) ∧ (∀ lk ∈ s₁.leaks, lk ≤ l - 1 ∨ t ≤ lk) := by
              intro l hl; have htL_eq := htL_shift l hl
              refine ⟨?_, leaks_ok_of_leakDoom_false (htL_eq ▸ hdoom)⟩
              subst hs₁_def; split_ifs
              · exact tL_mem_of_leak (es.g.epoch P + 1)
              · exact (hact.hshift l hl).1
            rcases runPubIdeal_liftH_bind_support _ _ es rc σ hw_tr with ⟨w_v, hw_v, hw_fin⟩
            dsimp only [vSend] at hw_v; simp only [hs₁_st, hact.hid P, hact.htcur P, hsIn1, ↓reduceIte, StateT.run_bind] at hw_v
            rcases runPubIdeal_bind_support_false _ _ rc σ hw_v with ⟨w_ss, hw_ss, hw_fs⟩
            rcases startSend_coinOnly_spec C ℓ Dh encPt encT idOf N Δcka tL t (es.g.epoch P + 1) authH P s₁
                (es.g.st P).γ (es.g.st P).root r es.h rc σ w_ss hw_ss with
              ⟨⟨γ', T', σr', ssv, hss_ok, hss_t, hss_ne⟩, hss_rc, hss_σ⟩
            rw [hss_rc, hss_σ] at hw_fs; simp only [hss_ok, pure_bind] at hw_fs; dsimp only [runPubIdeal] at hw_fs hw_fin
            by_cases heq_t : es.g.epoch P + 1 = t
            · have hP_send : P = Party.senderOf t := by
                cases P <;> simp [Party.senderOf, Party.sendsIn] at hsIn1 heq_t ⊢ <;> (rw [← heq_t]; exact hsIn1)
              rcases hss_t heq_t with ⟨s₀, σc_t, k_t, rfl, hc_t_eq, hc_t, hc_ne⟩
              have ⟨hnone_old, hvR_none_old⟩ : (∀ idx st, σ idx = some st → IdleSessInv st) ∧ (∀ Q, (es.g.st Q).vR t = none) := by
                rcases hact.hsess with ⟨none | _, hs, hpin⟩
                · exact ⟨hs.2.2, hpin⟩
                · have := hs.1; rw [← hP_send] at this; omega
              have hno_t_tr : ∀ r0 ∈ s₁.trans, r0.pos.epoch ≠ t := fun r0 hr0 hep0 => by
                rw [hs₁_tr] at hr0; have hwf := hact.htrans_wf r0 hr0; have hle := hwf.2.2.1; rw [hwf.2.1, hep0, ← hP_send] at hle; omega
              have hs₀_pre : (σ s₀ = none ∧ s₁.idx (Party.senderOf t) = 0 ∧ (∀ r0 ∈ s₁.trans, r0.pos.epoch ≠ t)) ∨
                  ∃ st₀, σ s₀ = some st₀ ∧ st₀.1.lastSentIdx = s₁.idx (Party.senderOf t) ∧ SessStInv Δcka t s₁ st₀ := by
                cases hσ0 : σ s₀ with
                | none => exact Or.inl ⟨rfl, hP_send ▸ hs₁_idxP, hno_t_tr⟩
                | some st₀ =>
                  have hidle := hnone_old s₀ st₀ hσ0
                  exact Or.inr ⟨st₀, rfl, hidle.2.2.2.trans (hP_send ▸ hs₁_idxP).symm, SessStInv.of_idle hidle hno_t_tr⟩
              simp only [StateT.run_bind, simulateQ_bind, MonadAttach.mem_support_bind] at hw_fs
              rcases hw_fs with ⟨w_sd, hw_sd, hw_ret⟩
              rcases fsSend_inr_step_post C ℓ Dh encPt encT idOf N Δcka tL t s₀ authH s₁ (es.g.epoch P + 1, some T') pm w_ss.1.1.2 rc σ
                  (hP_send ▸ hs₁_epP.trans heq_t) hs₀_pre w_sd (by rw [← hP_send, ← heq_t]; exact hw_sd) with
                hsd_none | ⟨rawCt, st₂, hsd_ok, hc_sd, hσ_upd, _, hls₂, hrec₂⟩
              · simp only [hsd_none, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_ret; subst hw_ret
                simp only [pure_bind, abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin
                subst hw_fin; exact Or.inl rfl
              · simp only [hsd_ok, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_ret; subst hw_ret
                simp only [pure_bind, StateT.run_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin
                subst hw_fin; subst hP_send
                refine Or.inr
                  { habort := hact.habort, hwin := hs₁_win,
                    hid := fun Q => by by_cases hQ : Q = Party.senderOf t <;> simp [GameState.record, Function.update_apply, hs₁_st, hact.hid, hQ],
                    htcur := fun Q => by
                      by_cases hQ : Q = Party.senderOf t
                      · simp [GameState.record, Function.update_apply, hQ, hs₁_epP]
                      · simp [GameState.record, Function.update_apply, hQ, hs₁_st, hs₁_epQ Q hQ, hact.htcur],
                    hshift := hs₁_shift,
                    hcache_t := fun _ _ _ _ hc => ⟨s₀, hc_t _ _ _ _ (hc_sd ▸ hc)⟩,
                    hcache_ne := fun t' _ _ _ _ hne hc => hact.hcache_ne t' _ _ _ _ hne ((hc_ne t' hne).symm ▸ hc_sd ▸ hc),
                    hvR_t := fun Q v0 hv0 => by by_cases hQ : Q = Party.senderOf t <;> exact hact.hvR_t Q v0 (by simpa [GameState.record, Function.update_apply, hs₁_st, hQ] using hv0),
                    hvR_ne := fun Q t' v0 hne hv0 => by by_cases hQ : Q = Party.senderOf t <;> exact hact.hvR_ne Q t' v0 hne (by simpa [GameState.record, Function.update_apply, hs₁_st, hQ] using hv0),
                    htrans_wf := fun r0 hr0 => by
                      simp only [GameState.record, List.mem_cons] at hr0
                      rcases hr0 with rfl | hr_old
                      · exact ⟨hs₁_epP, by rw [hs₁_epP, heq_t], le_rfl, fun _ => by simp [GameState.record], fun _ => rfl⟩
                      · rw [hs₁_tr] at hr_old; rcases hact.htrans_wf r0 hr_old with ⟨h1, h2, h3, h4, h5⟩
                        refine ⟨h1, h2, ?_, ?_, h5⟩
                        · by_cases hS : r0.pos.sender = Party.senderOf t
                          · simp only [GameState.record, hS, hs₁_epP]; rw [hS] at h3; omega
                          · simpa [GameState.record, hs₁_epQ _ hS] using h3
                        · by_cases hS : r0.pos.sender = Party.senderOf t
                          · intro hEq; simp only [GameState.record, hS, hs₁_epP] at hEq; rw [hS] at h3; omega
                          · simpa [GameState.record, Function.update_of_ne hS, hs₁_epQ _ hS, hs₁_idxQ _ hS] using h4,
                    hsess := ?_ }
                rw [hσ_upd]
                refine ⟨some s₀, ⟨by simp [GameState.record, hs₁_epP, heq_t], fun _ => by simp [GameState.record],
                  fun Q idx hvS => ?_, fun idx st hne hst => by rw [Function.update_of_ne hne] at hst; exact hnone_old idx st hst,
                  by intro h; simp at h, fun st hst => by
                    simp only [Function.update_self, Option.some.injEq] at hst; subst hst
                    simpa only [hs₁_epP, heq_t] using hrec₂ _⟩,
                  ⟨(fun Q v0 hv0 => by
                    exfalso; by_cases hQ : Q = Party.senderOf t
                    · subst Q; simp only [GameState.record, Function.update_self, hs₁_st] at hv0; rw [hvR_none_old] at hv0; cases hv0
                    · simp only [GameState.record, Function.update_of_ne hQ, hs₁_st] at hv0; rw [hvR_none_old Q] at hv0; cases hv0),
                   fun _ => ⟨T', σc_t, k_t, hc_sd ▸ hc_t_eq, fun _ => by simp [GameState.record], fun r0 hr0 hep0 => by
                    simp only [GameState.record, List.mem_cons] at hr0
                    rcases hr0 with rfl | hr_old
                    · rfl
                    · exact (hno_t_tr r0 hr_old hep0).elim⟩⟩⟩
                by_cases hQ : Q = Party.senderOf t
                · subst Q; simp only [GameState.record, Function.update_self, Option.some.injEq, Sum.inr.injEq] at hvS; subst hvS
                  exact ⟨rfl, rfl, fun _ => ⟨by simp [GameState.record, hs₁_epP, heq_t], Or.inr ⟨st₂, by simp, by simp [GameState.record, hls₂]⟩⟩⟩
                · simp only [GameState.record, Function.update_of_ne hQ, hs₁_st] at hvS
                  rcases hact.hsess with ⟨none | _, hs, _⟩
                  · exact (hs.2.1 Q idx hvS).elim
                  · exact (hQ (hs.2.2.1 Q idx hvS).1).elim
            · rcases hss_ne heq_t with ⟨⟨ss, rfl⟩, hc_t_unch, hc_ne_inv⟩
              dsimp only [mkPaperHk, hooksFSMulti] at hw_fs
              simp only [StateT.run_pure, pure_bind, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fs; subst hw_fs
              simp only [pure_bind, StateT.run_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin; subst hw_fin
              refine Or.inr
                { habort := hact.habort, hwin := hs₁_win,
                  hid := fun Q => by by_cases hQ : Q = P <;> simp [GameState.record, Function.update_apply, hs₁_st, hact.hid, hQ],
                  htcur := fun Q => by
                    by_cases hQ : Q = P
                    · simp [GameState.record, Function.update_apply, hQ, hs₁_epP]
                    · simp [GameState.record, Function.update_apply, hQ, hs₁_st, hs₁_epQ Q hQ, hact.htcur],
                  hshift := hs₁_shift,
                  hcache_t := fun _ _ _ _ hc => hact.hcache_t _ _ _ _ (hc_t_unch ▸ hc),
                  hcache_ne := fun t' Tc σc k optIdx hne hc => hc_ne_inv t' Tc σc k optIdx hne (fun _ _ _ _ h => hact.hcache_ne t' _ _ _ _ hne h) hc,
                  hvR_t := fun Q v0 hv0 => by by_cases hQ : Q = P <;> exact hact.hvR_t Q v0 (by simpa [GameState.record, Function.update_apply, hs₁_st, hQ] using hv0),
                  hvR_ne := fun Q t' v0 hne hv0 => by by_cases hQ : Q = P <;> exact hact.hvR_ne Q t' v0 hne (by simpa [GameState.record, Function.update_apply, hs₁_st, hQ] using hv0),
                  htrans_wf := fun r0 hr0 => by
                    simp only [GameState.record, List.mem_cons] at hr0
                    rcases hr0 with rfl | hr_old
                    · exact ⟨hs₁_epP, by cases P <;> simp [Party.senderOf, Party.sendsIn, hs₁_epP] at hsIn1 ⊢ <;> exact hsIn1,
                        le_rfl, fun _ => by simp [GameState.record], fun h => (heq_t (hs₁_epP.symm.trans h)).elim⟩
                    · rw [hs₁_tr] at hr_old; rcases hact.htrans_wf r0 hr_old with ⟨h1, h2, h3, h4, h5⟩
                      refine ⟨h1, h2, ?_, ?_, h5⟩
                      · by_cases hS : r0.pos.sender = P
                        · simp only [GameState.record, hS, hs₁_epP]; rw [hS] at h3; omega
                        · simpa [GameState.record, hs₁_epQ _ hS] using h3
                      · by_cases hS : r0.pos.sender = P
                        · intro hEq; simp only [GameState.record, hS, hs₁_epP] at hEq; rw [hS] at h3; omega
                        · simpa [GameState.record, Function.update_of_ne hS, hs₁_epQ _ hS, hs₁_idxQ _ hS] using h4,
                  hsess := ?_ }
              rcases hact.hsess with ⟨none | s₀, hs, hpin⟩
              · refine ⟨none, ⟨?_, fun Q idx hvS => ?_, hs.2.2⟩,
                  fun Q => by by_cases hQ : Q = P <;> simp [GameState.record, Function.update_apply, hs₁_st, hQ] <;> exact hpin _⟩
                · by_cases hS : Party.senderOf t = P
                  · simp only [GameState.record, hS, hs₁_epP]; have := hs.1; rw [hS] at this; omega
                  · simpa [GameState.record, hs₁_epQ _ hS] using hs.1
                · by_cases hQ : Q = P
                  · subst Q; simp [GameState.record] at hvS
                  · simp only [GameState.record, Function.update_of_ne hQ, hs₁_st] at hvS; exact hs.2.1 Q idx hvS
              · refine ⟨some s₀, ⟨?_, ?_, fun Q idx hvS => ?_, hs.2.2.2.1,
                  fun hnone r0 hr0 hep0 => by
                    simp only [GameState.record, List.mem_cons] at hr0
                    rcases hr0 with rfl | hr_old
                    · exact heq_t (hs₁_epP.symm.trans hep0)
                    · exact hs.2.2.2.2.1 hnone r0 (hs₁_tr ▸ hr_old) hep0,
                  fun st hst => (hs.2.2.2.2.2 st hst).of_record_ne (by rw [hs₁_epP]; exact heq_t) hs₁_tr hs₁_cp hs₁_heal⟩, ?_⟩
                · by_cases hS : Party.senderOf t = P
                  · simp only [GameState.record, hS, hs₁_epP]; have := hs.1; rw [hS] at this; omega
                  · simpa [GameState.record, hs₁_epQ _ hS] using hs.1
                · intro hep_rec; by_cases hS : Party.senderOf t = P
                  · simp only [GameState.record, hS, hs₁_epP] at hep_rec; exact (heq_t hep_rec).elim
                  · simp only [GameState.record, hs₁_epQ _ hS] at hep_rec; simpa [GameState.record, Function.update_of_ne hS, hs₁_st] using hs.2.1 hep_rec
                · by_cases hQ : Q = P
                  · subst Q; simp [GameState.record] at hvS
                  · simp only [GameState.record, Function.update_of_ne hQ, hs₁_st] at hvS
                    rcases hs.2.2.1 Q idx hvS with ⟨rfl, rfl, hsend⟩
                    exact ⟨rfl, rfl, fun hsIn => by simpa [GameState.record, Function.update_of_ne hQ, hs₁_epQ _ hQ, hs₁_idxQ _ hQ] using hsend (by simpa [GameState.record, hs₁_epQ _ hQ] using hsIn)⟩
                · refine ⟨fun Q v0 hv0 => by by_cases hQ : Q = P <;> exact hpin.1 Q v0 (by simpa [GameState.record, Function.update_apply, hs₁_st, hQ] using hv0),
                    fun ht_pos => ?_⟩
                  rcases hpin.2 ht_pos with ⟨Tc, σc, k, hc_Tc, hcur_Tc, htr_Tc⟩
                  refine ⟨Tc, σc, k, hc_t_unch ▸ hc_Tc, fun hep_rec => ?_, fun r0 hr0 hep0 => ?_⟩
                  · by_cases hS : Party.senderOf t = P
                    · simp only [GameState.record, hS, hs₁_epP] at hep_rec; exact (heq_t hep_rec).elim
                    · simp only [GameState.record, hs₁_epQ _ hS] at hep_rec; simpa [GameState.record, Function.update_of_ne hS, hs₁_st] using hcur_Tc hep_rec
                  · simp only [GameState.record, List.mem_cons] at hr0
                    rcases hr0 with rfl | hr_old
                    · exact (heq_t (hs₁_epP.symm.trans hep0)).elim
                    · exact htr_Tc r0 (hs₁_tr ▸ hr_old) hep0
          · have hsIn0 : P.sendsIn (es.g.epoch P) = true := by cases P <;> simp [Party.sendsIn] at hsIn1 ⊢ <;> omega
            simp only [hsIn1, Bool.false_eq_true, ↓reduceIte] at hep
            by_cases hqep : qep < es.g.epoch P
            · simp [hqep] at hep
            simp only [hqep, ↓reduceIte] at hep; injection hep with hs₁_eq; subst hs₁_eq
            rcases runPubIdeal_liftH_bind_support _ _ es rc σ hw_tr with ⟨w_sd, hw_sd, hw_fin⟩
            dsimp only [vSend] at hw_sd
            simp only [hact.hid P, hact.htcur P, hsIn1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_pure, pure_bind] at hw_sd
            dsimp only [runPubIdeal] at hw_sd hw_fin
            by_cases heq_t : es.g.epoch P = t
            · have hP_send : P = Party.senderOf t := by
                cases P <;> simp [Party.senderOf, Party.sendsIn] at hsIn0 heq_t ⊢ <;> (rw [← heq_t]; exact hsIn0)
              subst hP_send
              rcases hact.hsess with ⟨none | s₀, hs, hpin⟩
              · have := hs.1; omega
              · have hvS_eq := hs.2.1 heq_t; rcases (hs.2.2.1 _ s₀ hvS_eq).2.2 hsIn0 with ⟨_, hpre_idx⟩
                simp only [hvS_eq, hact.htcur (Party.senderOf t), StateT.run_bind, simulateQ_bind, MonadAttach.mem_support_bind] at hw_sd
                rcases hw_sd with ⟨w_fs, hw_fs, hw_ret⟩
                rcases fsSend_inr_step_post C ℓ Dh encPt encT idOf N Δcka tL t s₀ authH es.g
                    (es.g.epoch (Party.senderOf t), (es.g.st (Party.senderOf t)).curCkaMsg) pm es.h rc σ heq_t
                    (hpre_idx.elim (fun ⟨hn, hi⟩ => Or.inl ⟨hn, hi, hs.2.2.2.2.1 hn⟩)
                      (fun ⟨st₀, hsm, hls0⟩ => Or.inr ⟨st₀, hsm, hls0, hs.2.2.2.2.2 st₀ hsm⟩))
                    w_fs (heq_t ▸ hw_fs) with hsd_none | ⟨rawCt, st₂, hsd_ok, hc_sd, hσ_upd, _, hls₂, hrec₂⟩
                · simp only [hsd_none, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_ret; subst hw_ret
                  simp only [pure_bind, abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin
                  subst hw_fin; exact Or.inl rfl
                · simp only [hsd_ok, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_ret; subst hw_ret
                  simp only [pure_bind, StateT.run_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin
                  subst hw_fin
                  refine Or.inr
                    { habort := hact.habort, hwin := hact.hwin,
                      hid := fun Q => by by_cases hQ : Q = Party.senderOf t <;> [subst Q; skip] <;> simp [GameState.record, hact.hid, *],
                      htcur := fun Q => by by_cases hQ : Q = Party.senderOf t <;> [subst Q; skip] <;> simp [GameState.record, hact.htcur, *],
                      hshift := hact.hshift,
                      hcache_t := fun _ _ _ _ hc => hact.hcache_t _ _ _ _ (hc_sd ▸ hc),
                      hcache_ne := fun t' _ _ _ _ hne hc => hact.hcache_ne t' _ _ _ _ hne (hc_sd ▸ hc),
                      hvR_t := fun Q v0 hv0 => by by_cases hQ : Q = Party.senderOf t <;> exact hact.hvR_t Q v0 (by simpa [GameState.record, Function.update_apply, hQ] using hv0),
                      hvR_ne := fun Q t' v0 hne hv0 => by by_cases hQ : Q = Party.senderOf t <;> exact hact.hvR_ne Q t' v0 hne (by simpa [GameState.record, Function.update_apply, hQ] using hv0),
                      htrans_wf := fun r0 hr0 => by
                        simp only [GameState.record, List.mem_cons] at hr0; rcases hr0 with rfl | hr_old
                        · exact ⟨rfl, by rw [heq_t], le_rfl, fun _ => by simp [GameState.record], fun _ => rfl⟩
                        · rcases hact.htrans_wf r0 hr_old with ⟨h1, h2, h3, h4, h5⟩; refine ⟨h1, h2, h3, ?_, h5⟩
                          by_cases hS : r0.pos.sender = Party.senderOf t
                          · intro hEq; have := h4 hEq; rw [hS] at this; simp [GameState.record, hS]; omega
                          · simpa [GameState.record, Function.update_of_ne hS] using h4,
                      hsess := ?_ }
                  rw [hσ_upd]
                  refine ⟨some s₀, ⟨hs.1, fun _ => by simp [GameState.record], fun Q idx hvS => ?_,
                    fun idx st hne hst => by rw [Function.update_of_ne hne] at hst; exact hs.2.2.2.1 idx st hne hst,
                    by intro h; simp at h, fun st hst => by
                      simp only [Function.update_self, Option.some.injEq] at hst; subst hst
                      simpa only [heq_t] using hrec₂ _⟩,
                    ⟨fun Q v0 hv0 => by by_cases hQ : Q = Party.senderOf t <;> exact hpin.1 Q v0 (by simpa [GameState.record, Function.update_apply, hQ] using hv0),
                     fun ht_pos => ?_⟩⟩
                  · by_cases hQ : Q = Party.senderOf t
                    · subst Q; simp only [GameState.record, Function.update_self, Option.some.injEq, Sum.inr.injEq] at hvS; subst hvS
                      exact ⟨rfl, rfl, fun _ => ⟨heq_t, Or.inr ⟨st₂, by simp, by simp [GameState.record, hls₂]⟩⟩⟩
                    · simp only [GameState.record, Function.update_of_ne hQ] at hvS; exact ((hs.2.2.1 Q idx hvS).1 |> hQ).elim
                  · rcases hpin.2 ht_pos with ⟨Tc, σc, k, hc_Tc, hcur_Tc, htr_Tc⟩
                    exact ⟨Tc, σc, k, hc_sd ▸ hc_Tc, fun _ => by simpa [GameState.record] using hcur_Tc heq_t,
                      fun r0 hr0 hep0 => by
                        simp only [GameState.record, List.mem_cons] at hr0; rcases hr0 with rfl | hr_old
                        · exact hcur_Tc heq_t
                        · exact htr_Tc r0 hr_old hep0⟩
            · have hvS_not_inr : ∀ idx, (es.g.st P).vS ≠ some (.inr idx) := fun idx hvS => by
                rcases hact.hsess with ⟨none | _, hs, _⟩
                · exact hs.2.1 P idx hvS
                · rcases hs.2.2.1 P idx hvS with ⟨rfl, rfl, hsend⟩; exact heq_t (hsend hsIn0).1
              have ⟨st', e_out, hsd_ok, hwsd_h, hwsd_σ, hid', htcur', hvR', hvS'⟩ : ∃ st' e_out,
                  w_sd.1.1.1 = some (st', (es.g.epoch P, (es.g.st P).curCkaMsg), e_out) ∧ w_sd.1.1.2 = es.h ∧ w_sd.2 = σ ∧
                  st'.id = P ∧ st'.tcur = es.g.epoch P ∧ st'.vR = (es.g.st P).vR ∧ ∀ idx, st'.vS ≠ some (.inr idx) := by
                cases hvS0 : (es.g.st P).vS with
                | none =>
                  simp only [hvS0, hact.htcur P, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_sd; subst hw_sd
                  exact ⟨es.g.st P, default, rfl, rfl, rfl, hact.hid P, hact.htcur P, rfl, hvS_not_inr⟩
                | some v0 =>
                  cases v0 with
                  | inr idx => exact (hvS_not_inr idx hvS0).elim
                  | inl _ =>
                    dsimp only [mkPaperHk, hooksFSMulti] at hw_sd
                    simp only [hvS0, hact.htcur P, StateT.run_bind, StateT.run_pure, pure_bind, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_sd
                    subst hw_sd; exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => by simp at h⟩
              rw [hwsd_h, hwsd_σ] at hw_fin
              simp only [hsd_ok, pure_bind, StateT.run_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin; subst hw_fin
              refine Or.inr
                { habort := hact.habort, hwin := hact.hwin,
                  hid := fun Q => by by_cases hQ : Q = P <;> [subst Q; skip] <;> simp [GameState.record, hid', hact.hid, *],
                  htcur := fun Q => by by_cases hQ : Q = P <;> [subst Q; skip] <;> simp [GameState.record, htcur', hact.htcur, *],
                  hshift := hact.hshift, hcache_t := hact.hcache_t, hcache_ne := hact.hcache_ne,
                  hvR_t := fun Q v0 hv0 => by by_cases hQ : Q = P <;> exact hact.hvR_t Q v0 (by simpa [GameState.record, Function.update_apply, hvR', hQ] using hv0),
                  hvR_ne := fun Q t' v0 hne hv0 => by by_cases hQ : Q = P <;> exact hact.hvR_ne Q t' v0 hne (by simpa [GameState.record, Function.update_apply, hvR', hQ] using hv0),
                  htrans_wf := fun r0 hr0 => by
                    simp only [GameState.record, List.mem_cons] at hr0; rcases hr0 with rfl | hr_old
                    · exact ⟨rfl, by cases P <;> simp [Party.senderOf, Party.sendsIn] at hsIn0 ⊢ <;> exact hsIn0,
                        by simp [GameState.record], fun _ => by simp [GameState.record], fun h => (heq_t h).elim⟩
                    · rcases hact.htrans_wf r0 hr_old with ⟨h1, h2, h3, h4, h5⟩; refine ⟨h1, h2, h3, ?_, h5⟩
                      by_cases hS : r0.pos.sender = P
                      · intro hEq; simp only [GameState.record, hS, Function.update_self] at hEq ⊢; have := h4 (by simpa [hS] using hEq); rw [hS] at this; omega
                      · simpa [GameState.record, Function.update_of_ne hS] using h4,
                  hsess := ?_ }
              rcases hact.hsess with ⟨none | s₀, hs, hpin⟩
              · refine ⟨none, ⟨hs.1, fun Q idx hvS => ?_, hs.2.2⟩,
                  fun Q => by by_cases hQ : Q = P <;> simp [GameState.record, Function.update_apply, hvR', hQ] <;> exact hpin _⟩
                by_cases hQ : Q = P
                · subst Q; simp only [GameState.record, Function.update_self] at hvS; exact hvS' idx hvS
                · simp only [GameState.record, Function.update_of_ne hQ] at hvS; exact hs.2.1 Q idx hvS
              · refine ⟨some s₀, ⟨hs.1,
                  fun hep_rec => by
                    by_cases hS : Party.senderOf t = P
                    · exact (heq_t (hS ▸ hep_rec)).elim
                    · simp only [GameState.record, Function.update_of_ne hS] at hep_rec ⊢; exact hs.2.1 hep_rec,
                  fun Q idx hvS => ?_, hs.2.2.2.1,
                  fun hnone r0 hr0 hep0 => by
                    simp only [GameState.record, List.mem_cons] at hr0
                    rcases hr0 with rfl | hr_old <;> [exact heq_t hep0; exact hs.2.2.2.2.1 hnone r0 hr_old hep0],
                  fun st hst => (hs.2.2.2.2.2 st hst).of_record_ne heq_t rfl rfl id⟩, ?_⟩
                · by_cases hQ : Q = P
                  · subst Q; simp only [GameState.record, Function.update_self] at hvS; exact (hvS' idx hvS).elim
                  · simp only [GameState.record, Function.update_of_ne hQ] at hvS
                    rcases hs.2.2.1 Q idx hvS with ⟨rfl, rfl, hsend⟩
                    exact ⟨rfl, rfl, fun hsIn => by simpa [GameState.record, Function.update_of_ne hQ] using hsend hsIn⟩
                · refine ⟨fun Q v0 hv0 => by by_cases hQ : Q = P <;> exact hpin.1 Q v0 (by simpa [GameState.record, Function.update_apply, hvR', hQ] using hv0),
                    fun ht_pos => ?_⟩
                  rcases hpin.2 ht_pos with ⟨Tc, σc, k, hc_Tc, hcur_Tc, htr_Tc⟩
                  exact ⟨Tc, σc, k, hc_Tc, fun hep_rec => by
                    by_cases hS : Party.senderOf t = P
                    · exact (heq_t (hS ▸ hep_rec)).elim
                    · simp only [GameState.record, Function.update_of_ne hS] at hep_rec ⊢; exact hcur_Tc hep_rec,
                    fun r0 hr0 hep0 => by
                      simp only [GameState.record, List.mem_cons] at hr0
                      rcases hr0 with rfl | hr_old <;> [exact (heq_t hep0).elim; exact htr_Tc r0 hr_old hep0]⟩
    · -- `challE`
      have hw_ch : w ∈ support (runPubIdeal C ℓ encT idOf N false
          ((challE (mkPaperHk C ℓ Dh encPt encT idOf Δcka ⟨authH, tL, t⟩ false)
            (2 + Δcka) qep (⟨true, tL, t⟩ : Mode).cfg (⟨true, tL, t⟩ : Mode).policy ⟨P, m₀, m₁, r⟩).run es) rc σ) := by
        cases lOpt <;> exact hw
      simp only [challE, StateT.run_bind, StateT.run_get, pure_bind,
        hact.habort, hact.hwin, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hw_ch
      cases h_ep : es.g.epMgmt (2 + Δcka) qep P r.isSome <;>
        simp only [h_ep, Mode.cfg, Config.auth, Bool.not_false, Bool.or_true, ↓reduceIte,
          StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_ch <;>
        subst hw_ch <;> exact Or.inr hact
    · -- `deliverE`
      have hw_dl : w ∈ support (runPubIdeal C ℓ encT idOf N false
          ((deliverE (mkPaperHk C ℓ Dh encPt encT idOf Δcka ⟨authH, tL, t⟩ false)
            maxForwardJumps (⟨true, tL, t⟩ : Mode).cfg ⟨P, c⟩).run es) rc σ) := by
        cases lOpt <;> exact hw
      simp only [deliverE, StateT.run_bind, StateT.run_get, pure_bind,
        hact.habort, hact.hwin, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hw_dl
      cases hit_find : es.g.inTransit P.other c with
      | none =>
        simp only [hit_find, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_dl
        subst hw_dl; exact Or.inr hact
      | some r_del =>
        have hr_mem := List.mem_of_find?_eq_some hit_find
        have hr_pred := List.find?_some hit_find; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hr_pred
        have hr_ep : r_del.pos.epoch = c.1.1 := (hact.htrans_wf r_del hr_mem).1.trans (congrArg (fun x => x.1.1) hr_pred.2)
        simp only [hit_find, Mode.cfg, Config.auth, Bool.false_and] at hw_dl
        rcases runPubIdeal_liftH_bind_support _ _ es rc σ hw_dl with ⟨w_vr, hw_vr, hw_fin⟩
        rcases vRecv_step_spec C ℓ Dh encPt encT idOf N Δcka lOpt tL t authH P es rc σ hact c (some r_del)
            (Or.inr ⟨r_del, hr_mem, congrArg Prod.fst hr_pred.2⟩) w_vr hw_vr with
          hvr_none | ⟨hvr_rej, hinv_rej⟩ | ⟨st', _, _, hvr_acc, _, _, hacc_inv⟩
        · simp only [hvr_none, abortE, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure,
            runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin; subst hw_fin; exact Or.inl rfl
        · simp only [hvr_rej, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, runPubIdeal,
            simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin; subst hw_fin; exact Or.inr hinv_rej
        · rw [hvr_acc] at hw_fin; unfold commitE at hw_fin; dsimp only [mkPaperHk, hooksFSMulti, liftH] at hw_fin
          simp only [StateT.run_bind, Bool.false_and, Bool.false_eq_true, ↓reduceIte, runPubIdeal] at hw_fin; subst hw_fin
          have hidem : { es.g.accept P st' r_del.pos with st := Function.update (es.g.accept P st' r_del.pos).st P st' } =
              es.g.accept P st' r_del.pos := by cases es.g; simp [GameState.accept, Function.update_idem]
          rw [hidem]; exact Or.inr (hacc_inv r_del.pos hr_ep fun _ => Or.inr ⟨r_del, hr_mem, rfl, rfl, hr_pred.2⟩)
    · -- `injectE` / `injectEGen b1`
      have hInjStd : w ∈ support (runPubIdeal C ℓ encT idOf N false
            ((injectE (mkPaperHk C ℓ Dh encPt encT idOf Δcka ⟨authH, tL, t⟩ false)
              (2 + Δcka) qep (⟨true, tL, t⟩ : Mode).cfg ⟨P, c⟩).run es) rc σ) →
          MainInv Δcka lOpt t w.1.1.2 w.2 := by
        intro hw_ij
        simp only [injectE, StateT.run_bind, StateT.run_get, pure_bind] at hw_ij
        split_ifs at hw_ij with hguard
        · simp only [StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_ij; subst hw_ij; exact Or.inr hact
        · have hsafe : es.g.safeInj (2 + Δcka) = true := by cases hsi : es.g.safeInj (2 + Δcka) <;> [exact (hguard (by simp [hsi])).elim; rfl]
          have hnot_tr : (es.g.inTransit P.other c).isSome = false := by simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hguard; exact hguard.1.2
          rcases runPubIdeal_liftH_bind_support _ _ es rc σ hw_ij with ⟨w_vr, hw_vr, hw_fin⟩
          refine hForgeTail P c (es.g.trivial (2 + Δcka)) w w_vr (fun _ => Or.inl rfl)
            (Or.inl fun hep => hep ▸ healedBy_of_safeInj_next (Δcka := Δcka) (P := P) hsafe) hnot_tr hw_vr
            (fun h => by simp only [h, abortE, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin; subst hw_fin; rfl)
            (fun h => by simp only [h, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin; subst hw_fin; exact ⟨rfl, rfl⟩)
            (fun st' i' m' h => by
              simp only [h] at hw_fin; split at hw_fin
              case isTrue _ => simp only [StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin; subst hw_fin; exact Or.inl ⟨rfl, rfl⟩
              case isFalse _ =>
                split at hw_fin
                case isTrue _ =>
                  unfold commitE at hw_fin; dsimp only [mkPaperHk, hooksFSMulti, liftH] at hw_fin
                  simp only [StateT.run_bind, runPubIdeal] at hw_fin; subst hw_fin
                  exact Or.inr (Or.inl ⟨by cases es.g; simp [GameState.accept, Function.update_idem], rfl⟩)
                case isFalse htriv =>
                  by_cases ht_eq : c.1.1 = t
                  · exact Or.inr (Or.inr ⟨Bool.eq_false_iff.mpr htriv, ht_eq⟩)
                  · simp only [Mode.cfg, Config.auth, beq_iff_eq, ht_eq, ↓reduceIte, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin
                    subst hw_fin; exact Or.inl ⟨rfl, rfl⟩)
      rcases lOpt with _ | l
      · exact hInjStd hw
      · cases b1
        · exact hInjStd hw
        · simp only [mkPaperImpl, implEDFShiftedPaperGen, QueryImpl.add_apply, injectEGen, ↓reduceIte,
            injectEB1, StateT.run_bind, StateT.run_get, pure_bind] at hw
          split_ifs at hw with hguard
          · simp only [StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw; subst hw; exact Or.inr hact
          · have hsafe2 : es.g.safeInj 2 = true := by cases hsi : es.g.safeInj 2 <;> [exact (hguard (by simp [hsi])).elim; rfl]
            have hnot_tr : (es.g.inTransit P.other c).isSome = false := by simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hguard; exact hguard.1.2
            rcases hact.hshift l rfl with ⟨htL_m, hleaks_ok⟩
            rcases runPubIdeal_liftH_bind_support _ _ es rc σ hw with ⟨w_vr, hw_vr, hw_fin⟩
            refine hForgeTail P c (trivB1 t es.g) w w_vr (fun _ => Or.inr ⟨l, rfl, by simp⟩)
              (Or.inl fun hep => healedBy_of_safeInj_two (hAdm l rfl) htL_m hleaks_ok hep hsafe2) hnot_tr hw_vr
              (fun h => by simp only [h, abortE, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin; subst hw_fin; rfl)
              (fun h => by simp only [h, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin; subst hw_fin; exact ⟨rfl, rfl⟩)
              (fun st' i' m' h => by
                simp only [h] at hw_fin; split at hw_fin
                case isTrue _ => simp only [StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin; subst hw_fin; exact Or.inl ⟨rfl, rfl⟩
                case isFalse _ =>
                  split at hw_fin
                  case isTrue _ =>
                    unfold commitE at hw_fin; dsimp only [mkPaperHk, hooksFSMulti, liftH] at hw_fin
                    simp only [StateT.run_bind, runPubIdeal] at hw_fin; subst hw_fin
                    exact Or.inr (Or.inl ⟨by cases es.g; simp [GameState.accept, Function.update_idem], rfl⟩)
                  case isFalse htriv =>
                    by_cases ht_eq : c.1.1 = t
                    · exact Or.inr (Or.inr ⟨Bool.eq_false_iff.mpr htriv, ht_eq⟩)
                    · simp only [Mode.cfg, Config.auth, beq_iff_eq, ht_eq, ↓reduceIte, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin
                      subst hw_fin; exact Or.inl ⟨rfl, rfl⟩)
    · -- `corrEPaper` / `corrEShiftedPaper l`
      have hCorrBody : ∀ (s₁ : EndCtx Pt ℓ) (w_h : ((Option (Fig8St Pt) × PaperHState Pt) × (ℕ → Bool)) × (ℕ → Option (IdealHSt Pt ℓ))),
          s₁.win = es.g.win → s₁.st = es.g.st → s₁.trans = es.g.trans → s₁.epoch = es.g.epoch → s₁.idx = es.g.idx →
          (∀ pos ∈ es.g.comp, pos ∈ s₁.comp) →
          (healedBy s₁.tL (2 + Δcka) t = true → healedBy es.g.tL (2 + Δcka) t = true) →
          (∀ l, lOpt = some l → (∀ lk, s₁.tL = some lk → lk ∈ s₁.leaks) ∧ (∀ lk ∈ s₁.leaks, lk ≤ l - 1 ∨ t ≤ lk)) →
          (t ≤ es.g.epoch P → healedBy s₁.tL (2 + Δcka) t = false) →
          w_h ∈ support (runPubIdeal C ℓ encT idOf N false
            (((mkPaperHk C ℓ Dh encPt encT idOf Δcka ⟨authH, tL, t⟩ false).reveal es.g P (es.g.st P)).run es.h) rc σ) →
          (w_h.1.1.1 = none → w.1.1.2.abort = true) →
          (∀ st, w_h.1.1.1 = some st → w.1.1.2 = { es with g := s₁, h := w_h.1.1.2 } ∧ w.2 = w_h.2) →
          MainInv Δcka lOpt t w.1.1.2 w.2 := by
        intro s₁ w_h hs1_win hs1_st hs1_tr hs1_ep hs1_idx hs1_cp hs1_heal hs1_sh hs1_nheal hw_h h_none h_some
        dsimp only [mkPaperHk, hooksFSMulti] at hw_h
        have hNoQueryCorr : MainActiveInv Δcka lOpt t { es with g := s₁ } σ :=
          { habort := hact.habort, hwin := hs1_win.trans hact.hwin,
            hid := fun Q => hs1_st ▸ hact.hid Q, htcur := fun Q => hs1_st ▸ hs1_ep ▸ hact.htcur Q,
            hshift := hs1_sh, hcache_t := hact.hcache_t, hcache_ne := hact.hcache_ne,
            hvR_t := fun Q v hv => hact.hvR_t Q v (hs1_st ▸ hv),
            hvR_ne := fun Q t' v hne hv => hact.hvR_ne Q t' v hne (hs1_st ▸ hv),
            htrans_wf := fun r hr => hs1_ep ▸ hs1_idx ▸ hact.htrans_wf r (hs1_tr ▸ hr),
            hsess := by
              rcases hact.hsess with ⟨none | s₀, hs, hpin⟩
              · refine ⟨none, ⟨hs1_ep ▸ hs.1, fun Q idx hv => hs.2.1 Q idx (hs1_st ▸ hv), hs.2.2⟩,
                  fun Q => hs1_st ▸ hpin Q⟩
              · refine ⟨some s₀, ⟨hs1_ep ▸ hs.1, fun hep => hs1_st ▸ hs.2.1 (hs1_ep ▸ hep),
                  fun Q idx hv => hs1_ep ▸ hs1_idx ▸ hs.2.2.1 Q idx (hs1_st ▸ hv), hs.2.2.2.1,
                  fun hn r hr => hs.2.2.2.2.1 hn r (hs1_tr ▸ hr),
                  fun st hst => (hs.2.2.2.2.2 st hst).of_leak_comp hs1_tr hs1_cp hs1_heal⟩,
                  ⟨fun Q v hv => hpin.1 Q v (hs1_st ▸ hv), fun hpos => by
                    rcases hpin.2 hpos with ⟨Tc, σc, k, hc, hcur, htr⟩
                    exact ⟨Tc, σc, k, hc, fun hep => hs1_st ▸ hcur (hs1_ep ▸ hep),
                      fun r hr => htr r (hs1_tr ▸ hr)⟩⟩⟩ }
        cases hvSP : (es.g.st P).vS with
        | none =>
          simp only [hvSP, pure_bind] at hw_h
          split at hw_h <;> simp only [StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_h <;> subst hw_h
          · exact Or.inl (h_none rfl)
          · rcases h_some _ rfl with ⟨h1, h2⟩; rw [h1, h2]; exact Or.inr hNoQueryCorr
        | some vS0 =>
          cases vS0 with
          | inl _ =>
            simp only [hvSP, pure_bind] at hw_h
            split at hw_h <;> simp only [StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_h <;> subst hw_h
            · exact Or.inl (h_none rfl)
            · rcases h_some _ rfl with ⟨h1, h2⟩; rw [h1, h2]; exact Or.inr hNoQueryCorr
          | inr sIdx =>
            rcases hact.hsess with ⟨none | s₀, hs, hpin⟩
            · exact (hs.2.1 P sIdx hvSP).elim
            · rcases hs.2.2.1 P sIdx hvSP with ⟨hPS, rfl, _⟩
              have hnot_heal_after : healedBy s₁.tL (2 + Δcka) t = false := hs1_nheal (hPS ▸ hs.1)
              simp only [hvSP, Bool.false_eq_true, ↓reduceIte, StateT.run_bind] at hw_h
              rcases liftMulti_cs C ℓ encT idOf N sIdx es.h _ rc σ w_h hw_h with ⟨u, hu, hwu⟩
              rcases idealLazyImpl_support_cases C ℓ encT idOf N false _ (σ sIdx) hu with ⟨st₀, st_new, hu2, hst₀, hu_cs⟩
              rw [hu2] at hwu
              have hst0_inv : SessStInv Δcka t es.g st₀ ∧
                  (σ sIdx = none → st₀.1.lastSentIdx = 0) ∧ (∀ st_ex, σ sIdx = some st_ex → st₀ = st_ex) := by
                rcases hst₀ with ⟨hn, b, rfl⟩ | hsm
                · exact ⟨SessStInv.of_idle (IdleSessInv.of_hInit b) (hs.2.2.2.2.1 hn),
                    fun _ => rfl, fun _ h => by rw [hn] at h; cases h⟩
                · exact ⟨hs.2.2.2.2.2 st₀ hsm, (fun h => by rw [hsm] at h; cases h),
                    fun _ h => Option.some.inj (hsm.symm.trans h)⟩
              rcases corruptSenderH_hpIdeal_false_step_spec (lChainPRG C.F) N st₀ st_new u.1 hst0_inv.1.1 hu_cs with
                ⟨hsome_res, hend₁, hsc₁, hls₁, hit₁⟩
              rcases Option.isSome_iff_exists.mp hsome_res with ⟨_, hu1⟩
              simp only [hu1, StateT.run_bind, StateT.run_modify, pure_bind] at hwu
              split at hwu <;> simp only [StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hwu <;> subst hwu
              · exact Or.inl (h_none rfl)
              · rcases h_some _ rfl with ⟨h1, h2⟩; rw [h1, h2]
                refine Or.inr { hNoQueryCorr with hsess := ⟨some sIdx, ⟨hs1_ep ▸ hs.1,
                  fun hep => hs1_st ▸ hs.2.1 (hs1_ep ▸ hep), fun Q idx hvSQ => ?_,
                  fun idx st hne hst => by simp only at hst; rw [Function.update_of_ne hne] at hst; exact hs.2.2.2.1 idx st hne hst,
                  by intro h; simp at h, fun st hst => ?_⟩,
                  ⟨fun Q v hv => hpin.1 Q v (hs1_st ▸ hv), fun hpos => by
                    rcases hpin.2 hpos with ⟨Tc, σc, k, hc, hcur, htr⟩
                    exact ⟨Tc, σc, k, hc, fun hep => hs1_st ▸ hcur (hs1_ep ▸ hep), fun r hr => htr r (hs1_tr ▸ hr)⟩⟩⟩ }
                · rcases hs.2.2.1 Q idx (hs1_st ▸ hvSQ) with ⟨rfl, rfl, hsendQ⟩
                  refine ⟨rfl, rfl, fun hsIn => ?_⟩
                  rcases hsendQ (hs1_ep ▸ hsIn) with ⟨hep_t, ⟨hnone, hidx0⟩ | ⟨st_ex, hsome, hls_ex⟩⟩
                  · exact ⟨hs1_ep ▸ hep_t, Or.inr ⟨st_new, by simp, hls₁.trans ((hst0_inv.2.1 hnone).trans (hs1_idx ▸ hidx0).symm)⟩⟩
                  · cases hst0_inv.2.2 st_ex hsome
                    exact ⟨hs1_ep ▸ hep_t, Or.inr ⟨st_new, by simp, hls₁.trans (hs1_idx ▸ hls_ex)⟩⟩
                · simp only [Function.update_self, Option.some.injEq] at hst; subst hst
                  exact hst0_inv.1.of_corruptSender hs1_tr hs1_cp hnot_heal_after hend₁ hsc₁ hls₁ hit₁
      rcases lOpt with _ | l
      · simp only [mkPaperImpl, implEDFPaper, QueryImpl.add_apply, corrEPaper, StateT.run_bind, StateT.run_get, pure_bind] at hw
        split_ifs at hw with hguard hdoom
        · simp only [StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw; subst hw; exact Or.inr hact
        · simp only [abortE, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw
          subst hw; exact Or.inl rfl
        · rcases runPubIdeal_liftH_bind_support _ _ es rc σ hw with ⟨w_h, hw_h, hw_fin⟩
          exact hCorrBody (es.g.afterCorr P) w_h rfl rfl rfl rfl rfl (fun _ hc => by simp [GameState.afterCorr, GameState.leak, hc])
            (fun hh => healedBy_of_leak _ (max (es.g.epoch .A) (es.g.epoch .B)) (2 + Δcka) t hh)
            (fun _ h => nomatch h)
            (fun hep => by
              have hle : t ≤ max (es.g.epoch .A) (es.g.epoch .B) :=
                le_trans hep (by cases P <;> [exact Nat.le_max_left _ _; exact Nat.le_max_right _ _])
              cases htL_e : es.g.tL <;> simp [GameState.afterCorr, GameState.leak, maxOpt, htL_e, healedBy] <;> omega) hw_h
            (fun h => by simp only [h, abortE, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin; subst hw_fin; rfl)
            (fun st h => by simp only [h, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin; subst hw_fin; exact ⟨rfl, rfl⟩)
      · simp only [mkPaperImpl, implEDFShiftedPaperGen, QueryImpl.add_apply, corrEShiftedPaper, StateT.run_bind, StateT.run_get, pure_bind] at hw
        split_ifs at hw with hguard hdoom
        · simp only [StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw; subst hw; exact Or.inr hact
        · simp only [abortE, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw
          subst hw; exact Or.inl rfl
        · simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hdoom
          have htL_eq := htL_shift l rfl
          rcases runPubIdeal_liftH_bind_support _ _ es rc σ hw with ⟨w_h, hw_h, hw_fin⟩
          exact hCorrBody (afterCorrShifted l es.g P) w_h rfl rfl rfl rfl rfl
            (fun _ hc => by simp [afterCorrShifted, GameState.leak, hc])
            (fun hh => healedBy_of_leak _ _ (2 + Δcka) t hh)
            (fun l' hl' => by
              cases Option.some.inj hl'
              exact ⟨tL_mem_of_leak _, leaks_ok_of_leakDoom_false (htL_eq ▸ hdoom.1)⟩)
            (fun hep => afterCorrShifted_not_healedBy (hAdm l rfl) hep) hw_h
            (fun h => by simp only [h, abortE, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin; subst hw_fin; rfl)
            (fun st h => by simp only [h, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin; subst hw_fin; exact ⟨rfl, rfl⟩)
    · -- `deliverForgeE` / `deliverForgeEGen b1`
      have hDFStd : w ∈ support (runPubIdeal C ℓ encT idOf N false
            ((deliverForgeE (mkPaperHk C ℓ Dh encPt encT idOf Δcka ⟨authH, tL, t⟩ false)
              (2 + Δcka) qep (⟨true, tL, t⟩ : Mode).cfg ⟨P, c, c'⟩).run es) rc σ) →
          MainInv Δcka lOpt t w.1.1.2 w.2 := by
        intro hw_df
        simp only [deliverForgeE, StateT.run_bind, StateT.run_get, pure_bind, hact.habort, hact.hwin, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hw_df
        cases hit_c : es.g.inTransit P.other c with
        | none => simp only [hit_c, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_df; subst hw_df; exact Or.inr hact
        | some r_ref =>
          simp only [hit_c] at hw_df; split_ifs at hw_df with hguard
          · simp only [StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_df; subst hw_df; exact Or.inr hact
          · have hr_ref_mem := List.mem_of_find?_eq_some hit_c
            have hr_ref_pred := List.find?_some hit_c; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hr_ref_pred
            have hc_hdr_eq : c.1 = c'.1 := by by_contra hne; exact hguard (by simp [hne])
            have hnot_tr' : (es.g.inTransit P.other c').isSome = false := by simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hguard; exact hguard.1.1
            rcases runPubIdeal_liftH_bind_support _ _ es rc σ hw_df with ⟨w_vr, hw_vr, hw_fin⟩
            refine hForgeTail P c' (es.g.trivial (2 + Δcka)) w w_vr (fun _ => Or.inl rfl)
              (Or.inr ⟨r_ref, hr_ref_mem, (congrArg Prod.fst hr_ref_pred.2).trans hc_hdr_eq⟩) hnot_tr' hw_vr
              (fun h => by simp only [h, abortE, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin; subst hw_fin; rfl)
              (fun h => by simp only [h, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin; subst hw_fin; exact ⟨rfl, rfl⟩)
              (fun st' i' m' h => by
                simp only [h] at hw_fin; split at hw_fin
                case isTrue _ => simp only [StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin; subst hw_fin; exact Or.inl ⟨rfl, rfl⟩
                case isFalse _ =>
                  split at hw_fin
                  case isTrue _ =>
                    unfold commitE at hw_fin; dsimp only [mkPaperHk, hooksFSMulti, liftH] at hw_fin
                    simp only [StateT.run_bind, runPubIdeal] at hw_fin; subst hw_fin
                    exact Or.inr (Or.inl ⟨by cases es.g; simp [GameState.accept, Function.update_idem], rfl⟩)
                  case isFalse htriv =>
                    by_cases ht_eq : c'.1.1 = t
                    · exact Or.inr (Or.inr ⟨Bool.eq_false_iff.mpr htriv, ht_eq⟩)
                    · simp only [Mode.cfg, Config.auth, beq_iff_eq, ht_eq, ↓reduceIte, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin
                      subst hw_fin; exact Or.inl ⟨rfl, rfl⟩)
      rcases lOpt with _ | l
      · exact hDFStd hw
      · cases b1
        · exact hDFStd hw
        · simp only [mkPaperImpl, implEDFShiftedPaperGen, QueryImpl.add_apply, deliverForgeEGen, ↓reduceIte,
            deliverForgeEB1, StateT.run_bind, StateT.run_get, pure_bind, hact.habort, hact.hwin, Bool.false_or, Bool.false_eq_true] at hw
          cases hit_c : es.g.inTransit P.other c with
          | none => simp only [hit_c, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw; subst hw; exact Or.inr hact
          | some r_ref =>
            simp only [hit_c] at hw; split_ifs at hw with hguard
            · simp only [StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw; subst hw; exact Or.inr hact
            · have hr_ref_mem := List.mem_of_find?_eq_some hit_c
              have hr_ref_pred := List.find?_some hit_c; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hr_ref_pred
              have hc_hdr_eq : c.1 = c'.1 := by by_contra hne; exact hguard (by simp [hne])
              have hnot_tr' : (es.g.inTransit P.other c').isSome = false := by simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hguard; exact hguard.1.1
              rcases runPubIdeal_liftH_bind_support _ _ es rc σ hw with ⟨w_vr, hw_vr, hw_fin⟩
              refine hForgeTail P c' (trivB1 t es.g) w w_vr (fun _ => Or.inr ⟨l, rfl, by simp⟩)
                (Or.inr ⟨r_ref, hr_ref_mem, (congrArg Prod.fst hr_ref_pred.2).trans hc_hdr_eq⟩) hnot_tr' hw_vr
                (fun h => by simp only [h, abortE, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin; subst hw_fin; rfl)
                (fun h => by simp only [h, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin; subst hw_fin; exact ⟨rfl, rfl⟩)
                (fun st' i' m' h => by
                  simp only [h] at hw_fin; split at hw_fin
                  case isTrue _ => simp only [StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin; subst hw_fin; exact Or.inl ⟨rfl, rfl⟩
                  case isFalse _ =>
                    split at hw_fin
                    case isTrue _ =>
                      unfold commitE at hw_fin; dsimp only [mkPaperHk, hooksFSMulti, liftH] at hw_fin
                      simp only [StateT.run_bind, runPubIdeal] at hw_fin; subst hw_fin
                      exact Or.inr (Or.inl ⟨by cases es.g; simp [GameState.accept, Function.update_idem], rfl⟩)
                    case isFalse htriv =>
                      by_cases ht_eq : c'.1.1 = t
                      · exact Or.inr (Or.inr ⟨Bool.eq_false_iff.mpr htriv, ht_eq⟩)
                      · simp only [Mode.cfg, Config.auth, beq_iff_eq, ht_eq, ↓reduceIte, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin
                        subst hw_fin; exact Or.inl ⟨rfl, rfl⟩)

private theorem redFSAuthDFPaperAny_la_false_zero (lam : Pt) (Δcka qep : ℕ)
    (lOpt tL : Option ℕ) (t : ℕ) (authH b1 : Bool)
    (htL_shift : ∀ l, lOpt = some l → tL = some (l - 1))
    (hAdm : ∀ l, lOpt = some l → (l - 1) + (2 + Δcka) ≤ t)
    (hb1 : b1 = true → lOpt.isSome = true) (A : EndAdv Pt ℓ) :
    ∀ w ∈ support (runPubIdeal C ℓ encT idOf N false
      (initFSMultiRaw (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
        (EndFS Pt C ℓ encT idOf) lam ⟨authH, tL, t⟩ false >>= fun es₀ =>
        (simulateQ (mkPaperImpl C ℓ Dh encPt encT idOf Δcka qep lOpt b1 ⟨authH, tL, t⟩ ⟨true, tL, t⟩ false) A).run es₀ >>=
        fun p => pure (authOut (2 + Δcka) (⟨true, tL, t⟩ : Mode).policy p.2))
      (fun _ => false) (fun _ => none)), w.1.1 = false := by
  have hsim : ∀ (m : EndAdv Pt ℓ) (es : PaperEState Pt ℓ) rc σ, MainInv Δcka lOpt t es σ →
      ∀ u ∈ support (runPubIdeal C ℓ encT idOf N false
        ((simulateQ (mkPaperImpl C ℓ Dh encPt encT idOf Δcka qep lOpt b1 ⟨authH, tL, t⟩ ⟨true, tL, t⟩ false) m).run es) rc σ),
        MainInv Δcka lOpt t u.1.1.2 u.2 := by
    intro m; induction m using OracleComp.inductionOn with
    | pure _ =>
      intro _ _ _ hinv u hu
      simp only [simulateQ_pure, StateT.run_pure, runPubIdeal, support_pure, Set.mem_singleton_iff] at hu
      subst hu; exact hinv
    | query_bind q _ ih =>
      intro es rc σ hinv u hu
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map, StateT.run_bind] at hu
      rcases runPubIdeal_bind_support_false _ _ rc σ hu with ⟨z, hz, hu'⟩
      exact ih z.1.1.1 z.1.1.2 z.1.2 z.2
        (implEDF_step_mainInv C ℓ Dh encPt encT idOf N Δcka qep lOpt tL t authH b1 htL_shift hAdm hb1 q es rc σ hinv z hz) u hu'
  intro w hw
  rcases runPubIdeal_bind_support_false _ _ (fun _ => false) (fun _ => none) hw with ⟨z₀, hz₀, hw₁⟩
  have ⟨hinv₀, hrc₀, hσ₀⟩ := initFSMultiRaw_mainInv C ℓ Dh encPt encT idOf N lam Δcka lOpt tL t authH (fun _ => false) (fun _ => none) z₀ hz₀
  rw [hrc₀, hσ₀] at hw₁
  rcases runPubIdeal_bind_support_false _ _ (fun _ => false) (fun _ => none) hw₁ with ⟨z₁, hz₁, hw₂⟩
  have hinv₁ := hsim A z₀.1.1 (fun _ => false) (fun _ => none) hinv₀ z₁ hz₁
  simp only [runPubIdeal, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hw₂
  subst hw₂; exact authOut_eq_false_of_mainInv hinv₁

end UnifiedPaperEnd

section MultiSessEndZero

variable (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (Dh : DHFun (BitVec 256) Pt)

/-- Ideal-cutoff (`hp cut cut la`) zero-output theorem for `redFSAuthDFPaperMulti`. -/
theorem multiSessEndWinProb_redFSAuthDFPaperMulti_eq_zero
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt)
    (q qR Δcka qep : ℕ) (tL : Option ℕ) (t : ℕ) (la : Bool)
    (A : AdversaryDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
    (hq : MakesAtMostQueriesDF A q) (hqR : 2 * q ≤ qR) :
    multiSessEndWinProb C ℓ encT idOf qR
      (fun la' =>
        multiSessPubToAD protoSignalCodec
          (redFSAuthDFPaperMulti (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
            (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam Δcka qep la' tL t A))
      la = 0 := by
  refine multiSessEndWinProb_eq_zero_of_hpIdeal C ℓ encT idOf q qR
    (fun la' => redFSAuthDFPaperMulti (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
      (EndFS Pt C ℓ encT idOf) lam Δcka qep la' tL t A) la (fun la' s => ?_) hqR ?_
  · convert redFSAuthDFPaperMulti_sess_isQueryBoundP (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
      (EndFS Pt C ℓ encT idOf) lam q Δcka qep tL t la' A hq s using 2
    rename_i x; rcases x with _ | ⟨_, _⟩ <;> rfl
  · refine multiSessPubToAD_support_of_runPubIdeal C ℓ encT idOf (authHopCutoff maxForwardJumps qR la) la _ ?_
    have hms : (EndFS Pt C ℓ encT idOf).maxSkip = maxForwardJumps := rfl
    intro w hw; dsimp only [redFSAuthDFPaperMulti, runFSMultiDFPaper] at hw; rw [hms, bind_assoc] at hw
    cases la with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hw
      exact redFSAuthDFPaperAny_la_false_zero C ℓ Dh encPt encT idOf (authHopCutoff maxForwardJumps qR false)
        lam Δcka qep none tL t true false (fun _ h => nomatch h) (fun _ h => nomatch h) (fun h => nomatch h) A w hw
    | true =>
      simp only [↓reduceIte] at hw
      exact redFSAuthDFPaperAny_la_true_zero C ℓ Dh encPt encT idOf lam (authHopCutoff maxForwardJumps qR true)
        Δcka qep none false ⟨true, tL, t⟩ ⟨true, tL, t⟩ A w hw

/-- Ideal-cutoff (`hp cut cut la`, `min (2 * q) (q + 2) ≤ qR`) zero-output theorem for
`redFSAuthDFShiftedPaperMultiGen` (`B1` and `B2`). -/
theorem multiSessEndWinProb_redFSAuthDFShiftedPaperMultiGen_eq_zero_min
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt)
    (q qR Δcka qep l t : ℕ) (authH la : Bool)
    (A : AdversaryDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
    (hq : MakesAtMostQueriesDF A q) (hqR : min (2 * q) (q + 2) ≤ qR) :
    multiSessEndWinProb C ℓ encT idOf qR
      (fun la' =>
        multiSessPubToAD protoSignalCodec
          (redFSAuthDFShiftedPaperMultiGen (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
            (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam Δcka qep l t authH la' A))
      la = 0 := by
  refine multiSessEndWinProb_eq_zero_of_hpIdeal_gen C ℓ encT idOf (min (2 * q) (q + 2)) qR
    (fun la' => redFSAuthDFShiftedPaperMultiGen (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
      (EndFS Pt C ℓ encT idOf) lam Δcka qep l t authH la' A) la (fun la' s => ?_) hqR ?_
  · convert redFSAuthDFShiftedPaperMultiGen_sess_isQueryBoundP_min (dhScheme Dh)
      (CryptoGames.Ratchet.rootPRNG C.F encPt) (EndFS Pt C ℓ encT idOf) lam q Δcka qep l t authH la' A hq s using 1
    funext x; rcases x with _ | ⟨_, _⟩ <;> rfl
  · refine multiSessPubToAD_support_of_runPubIdeal C ℓ encT idOf (authHopCutoff maxForwardJumps qR la) la _ ?_
    have hms : (EndFS Pt C ℓ encT idOf).maxSkip = maxForwardJumps := rfl
    intro w hw; dsimp only [redFSAuthDFShiftedPaperMultiGen, runFSMultiDFShiftedPaper] at hw; rw [hms, bind_assoc] at hw
    cases la with
    | true =>
      exact redFSAuthDFPaperAny_la_true_zero C ℓ Dh encPt encT idOf lam (authHopCutoff maxForwardJumps qR true)
        Δcka qep (some l) (!authH) ⟨authH, some (l - 1), t⟩ ⟨true, some (l - 1), t⟩ A w hw
    | false =>
      by_cases hAdm : (l - 1) + (2 + Δcka) ≤ t
      · exact redFSAuthDFPaperAny_la_false_zero C ℓ Dh encPt encT idOf (authHopCutoff maxForwardJumps qR false)
          lam Δcka qep (some l) (some (l - 1)) t authH (!authH)
          (fun _ h => by cases Option.some.inj h; rfl)
          (fun _ h => by cases Option.some.inj h; exact hAdm)
          (fun _ => rfl) A w hw
      · simp only [runPubIdeal, simulateQ_bind, StateT.run_bind, MonadAttach.mem_support_bind] at hw
        rcases hw with ⟨_, _, p, _, hwp⟩
        simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hwp
        subst hwp; exact authOut_eq_false_of_not_adm Δcka l t hAdm p.1.1.2

/-- Ideal-cutoff (`hp cut cut la`) zero-output theorem for `redFSAuthDFShiftedPaperMultiGen`
(`B1` and `B2`). -/
theorem multiSessEndWinProb_redFSAuthDFShiftedPaperMultiGen_eq_zero
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt)
    (q qR Δcka qep l t : ℕ) (authH la : Bool)
    (A : AdversaryDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
    (hq : MakesAtMostQueriesDF A q) (hqR : 2 * q ≤ qR) :
    multiSessEndWinProb C ℓ encT idOf qR
      (fun la' =>
        multiSessPubToAD protoSignalCodec
          (redFSAuthDFShiftedPaperMultiGen (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
            (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam Δcka qep l t authH la' A))
      la = 0 :=
  multiSessEndWinProb_redFSAuthDFShiftedPaperMultiGen_eq_zero_min ℓ Pt C Dh encPt encT idOf lam
    q qR Δcka qep l t authH la A hq ((Nat.min_le_left _ _).trans hqR)

end MultiSessEndZero

end

end Computational.Proofs.E2E.SessionAuthMultiEnd
