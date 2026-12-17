/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.SessionAuthMultiRealCore -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperFS -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperDefs -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperShiftedFS -- proof-setup: allow-public-import
public import Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2 -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSMInstance
public import LibsignalBinary.Specifications.CryptoGames.AEAD.CBCDefs
public import LibsignalBinary.Specifications.CryptoGames.FSAEAD.Construction
public import Computational.Proofs.ReductionDsl.SM.RedFS -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.SessionAuthRouter -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.SessionAuthFS -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.FSAEAD.Theorem5Start -- proof-setup: allow-public-import
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.ProstCodec.MsgAeadCorrect
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.ProstCodec.PubToAD
import Computational.Proofs.CryptoGames.FSAEAD.Theorem5On
import Computational.Proofs.CryptoGames.FSAEAD.Theorem5Out
import Computational.Proofs.CryptoGames.SM.Theorem8.Lemma11Aux
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.IndexRestrictions

/-!
# Shared Auxiliary Helpers for `SessionAuthMultiRealPaper` and `SessionAuthMultiRealShifted*`

Provides:
1. `HooksInRange` extensions for `implEDFPaper`, `implEDFShiftedPaper`, and `hooksFSMulti`,
   yielding `redFSAuthDFPaperMulti_offRange_gen` and `redFSAuthDFShiftedPaperMulti_offRange_gen`.
2. `implEDFOpt_eqDist` for lazy-to-eager `keySlot` alignment under `implEDFPaper`.
3. Shared `Coupled2`/`Coupled3`, `liftFSMulti_*_eval`, halt/commit/activeSessInv, and
   `localAuthDFPaper_eq_zero_of_not_validGuess` / `injectL_lookahead_some_accepted` helpers.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Computational.Proofs.E2E.SessionAuthMultiRealPaperAux

public section

open scoped ENNReal MeasureTheory
open OracleSpec OracleComp
open _root_.CryptoGames (Party CKAScheme PRFPRNG FSAEADScheme AEADScheme)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.CKA (DHFun dhScheme)
open _root_.CryptoGames.Ratchet (rootPRNG)
open _root_.CryptoGames.FSAEAD (RatchetSenderState RatchetReceiverState ReceiveResult
  withPub transmitQuery corruptSenderQuery deliverQuery injectQuery)
open _root_.CryptoGames.FSAEAD.Thm5 (HSt hp hInit DG transmitHWith corruptSenderH deliverH
  injectH SpecialOps)
open _root_.CryptoGames.SM (Config GameState Pos Record RecvResult authLosingConditionsAvoided
  healedBy lastLeakGuessAdmissible)
open _root_.CryptoGames.SM.Engine (Ctx EState VP Policy Hooks HM TComp vSend vRecv transmitE
  challE deliverE injectE commitE abortE coinsE authOut liftH)
open _root_.CryptoGames.SM.Construction (FSMultiBook FSMultiSpec FSMultiState Header Mode
  PartyState hooksFSMulti initFSMultiRaw liftFSMulti lookupMultiF mkParties realParty
  redFSAuthDFPaperMulti regSessMulti regSessOptMulti rootFSMulti runFSMultiDFPaper sampleT)
open _root_.CryptoGames.SM.Construction.AuthL11 (EStateL LState eraseSt evalDist_bind_eq_zero
  hooksLocal initLocal lImpl localAuthDFPaper lookupFL regSess regSessOf rootL runLocDFPaper)
open _root_.CryptoGames.SM.Construction.DeliverForge (AdversaryDF SchemeAdversaryDF
  MakesAtMostQueriesDF specDF afterCorrShifted corrEPaper corrEShiftedPaper deliverForgeE
  implEDFPaper implEDFShiftedPaper implEDFShiftedPaperGen)
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open _root_.CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32
  LibsignalMsgPublicPart dummyKey lAead lAeadR lChainPRG lFS lIdeal lPubOf)
open _root_.CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open _root_.CryptoVerification.E2E.Signed.SessionRouter (lazyInit multiSessSpec sessLift
  sessLift_inl sessOffRange)
open _root_.CryptoVerification.E2E.Signed.SessionFS (fsImpl fsSpec)
open Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2 (
  redFSAuthDFShiftedPaperMulti redFSAuthDFShiftedPaperMultiGen runFSMultiDFShiftedPaper)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopShallow (
  LeAdd LeOne leAdd_bind leAdd_bind_dummy_loc leOne_bind leOne_bind_dummy_loc
  keySlotSpec pubFsMultiImpl
  pubFsMultiImpl_inl_run pubFsMultiImpl_transmit_run pubFsMultiImpl_corruptSender_run
  pubFsMultiImpl_deliver_some_run pubFsMultiImpl_inject_none_run pubFsMultiImpl_inject_some_run)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopHalt (
  SessHSt ActiveSessInv activeSessInv_to_phase2)
open Computational.Proofs.E2E.SessionAuthMultiRealCore

/-! ### 1. `HooksInRange` for `implEDFPaper`, `implEDFShiftedPaper`, and `hooksFSMulti` -/

section OffRangeEngines

@[expose] def afterCorrOpt {St Msg C : Type} (shift? : Option ℕ)
    (g : GameState St Msg C) (P : Party) : GameState St Msg C :=
  match shift? with
  | none => g.afterCorr P
  | some l => afterCorrShifted l g P

@[expose] def corrEOpt {ι : Type} {tspec : OracleSpec.{0, 0} ι}
    {HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv : Type}
    (shift? : Option ℕ)
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv) (π : Policy) :
    QueryImpl (Party →ₒ Option (PartyState Γ T Sig SS RS))
      (_root_.CryptoGames.SM.Engine.EM tspec Γv T Sv SSv RSv M E HS) :=
  match shift? with
  | none => corrEPaper hk π
  | some l => corrEShiftedPaper l hk π

@[expose] def implEDFOpt {ι : Type} {tspec : OracleSpec.{0, 0} ι}
    {HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv : Type}
    [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    (shift? : Option ℕ)
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (Δ qep maxSkip : ℕ) (cfg : Config M) (π : Policy) :
    QueryImpl (unifSpec + specDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E))
      (_root_.CryptoGames.SM.Engine.EM tspec Γv T Sv SSv RSv M E HS) :=
  match shift? with
  | none => implEDFPaper hk Δ qep maxSkip cfg π
  | some l => implEDFShiftedPaper l hk Δ qep maxSkip cfg π

theorem afterCorrOpt_props {St Msg C : Type} (shift? : Option ℕ)
    (g : GameState St Msg C) (P : Party) :
    (afterCorrOpt shift? g P).st = g.st ∧
    (afterCorrOpt shift? g P).win = g.win ∧
    (afterCorrOpt shift? g P).b = g.b ∧
    (afterCorrOpt shift? g P).epoch = g.epoch ∧
    (afterCorrOpt shift? g P).trans = g.trans := by
  cases shift? <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem hooksInRange_implEDFOpt_ok {ι : Type} {tspec : OracleSpec.{0, 0} ι}
    {HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv : Type}
    [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    {P : (unifSpec + tspec).Domain → Bool}
    {InvH : ℕ → HS → Prop} {InvSS : SSv → Prop} {InvRS : RSv → Prop}
    {hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv}
    (H : HooksInRange P InvH InvSS InvRS hk) (shift? : Option ℕ)
    (Δ qep maxSkip : ℕ) (cfg : Config M) (pol : Policy) {α : Type} (rem : ℕ)
    (oa : OracleComp (unifSpec + specDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E)) α)
    (hq : oa.IsQueryBoundP (fun x => x.isRight = true) rem)
    (es : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS)
    (hes : ESInv InvH InvSS InvRS rem es) :
    OffZeroBound P (fun _ => True)
      ((simulateQ (implEDFOpt shift? hk Δ qep maxSkip cfg pol) oa).run es) := by
  refine off_simulateQ_run_fuel P (ESInv InvH InvSS InvRS)
    (implEDFOpt shift? hk Δ qep maxSkip cfg pol) ?_ ?_ rem oa hq es hes
  · intro u es0 r hst
    cases shift? <;> (
      simp only [implEDFOpt, implEDFPaper, implEDFShiftedPaper, QueryImpl.add_apply_inl,
        coinsE, StateT.run_lift]
      exact (OffZeroBound.query_false (H.hInl u)).bind fun _ _ => OffZeroBound.pure hst)
  · intro qr es0 r hst
    have hTx : ∀ r x es0, ESInv InvH InvSS InvRS (r + 1) es0 →
        OffZeroBound P (fun z => ESInv InvH InvSS InvRS r z.2) ((transmitE hk Δ qep pol x).run es0) := by
      rintro r ⟨Q, m, rc⟩ es0 hst
      have hmono : ESInv InvH InvSS InvRS r es0 := ⟨hst.1, H.mono (Nat.le_succ r) hst.2⟩
      simp only [transmitE, StateT.run_bind, StateT.run_get, pure_bind]
      split_ifs
      · simp only [StateT.run_pure]; exact OffZeroBound.pure hmono
      · rcases hep : es0.g.epMgmt Δ qep Q rc.isSome with _ | s₁
        · simp only [StateT.run_pure]; exact OffZeroBound.pure hmono
        · dsimp only; split_ifs
          · simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]
            exact OffZeroBound.pure hmono
          · exact H.vSend_step_ok Δ r s₁ Q m none rc false es0 (epMgmt_st_eq hep) hst
    have hCh : ∀ r x es0, ESInv InvH InvSS InvRS (r + 1) es0 →
        OffZeroBound P (fun z => ESInv InvH InvSS InvRS r z.2) ((challE hk Δ qep cfg pol x).run es0) := by
      rintro r ⟨Q, m₀, m₁, rc⟩ es0 hst
      have hmono : ESInv InvH InvSS InvRS r es0 := ⟨hst.1, H.mono (Nat.le_succ r) hst.2⟩
      simp only [challE, StateT.run_bind, StateT.run_get, pure_bind]
      by_cases hhalt : (es0.abort || es0.g.win) = true
      · simp only [hhalt, ↓reduceIte, StateT.run_pure]; exact OffZeroBound.pure hmono
      · simp only [hhalt, Bool.false_eq_true, ↓reduceIte]
        rcases hep : es0.g.epMgmt Δ qep Q rc.isSome with _ | s₁
        · simp only [StateT.run_pure]; exact OffZeroBound.pure hmono
        · dsimp only
          by_cases hch : (!s₁.safeCh Δ Q || !cfg.challAllowedIn (s₁.epoch Q)) = true
          · simp only [hch, ↓reduceIte, StateT.run_pure]; exact OffZeroBound.pure hmono
          · simp only [hch, Bool.false_eq_true, ↓reduceIte]
            by_cases hld : pol.leakDoom es0.g s₁ = true
            · simp only [hld, ↓reduceIte, abortE, StateT.run_bind, StateT.run_modify,
                StateT.run_pure, pure_bind]; exact OffZeroBound.pure hmono
            · simp only [hld, Bool.false_eq_true, ↓reduceIte]
              exact H.vSend_step_ok Δ r s₁ Q
                ((cfg.challMsg (s₁.epoch Q)).getD (if es0.g.b then m₁ else m₀))
                (some (m₀, m₁)) rc true es0 (epMgmt_st_eq hep) hst
    cases shift? <;>
      exact H.implDF_step_ok Δ qep maxSkip cfg (transmitE hk Δ qep pol) (challE hk Δ qep cfg pol) _
        hTx hCh (fun r Q es0 hst => by
          have hmono : ESInv InvH InvSS InvRS r es0 := ⟨hst.1, H.mono (Nat.le_succ r) hst.2⟩
          simp only [corrEPaper, corrEShiftedPaper, StateT.run_bind, StateT.run_get, pure_bind]
          split_ifs
          · simp only [StateT.run_pure]; exact OffZeroBound.pure hmono
          · simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]
            exact OffZeroBound.pure hmono
          · simp only [liftH_run_eq, abortE, StateT.run_bind, bind_assoc, pure_bind]
            refine (H.reveal r es0.g Q (es0.g.st Q) es0.h (hst.1 Q).1 (hst.1 Q).2 hst.2).bind ?_
            rintro ⟨out, h1⟩ hH1
            rcases out with _ | _
            · exact OffZeroBound.pure ⟨hst.1, hH1⟩
            · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]
              have hst_ac : ∀ l, (afterCorrShifted l es0.g Q).st = es0.g.st := fun l => by
                unfold afterCorrShifted; split_ifs <;> rfl
              exact OffZeroBound.pure
                ⟨by simpa [GameState.afterCorr, GameState.leak, hst_ac] using hst.1, hH1⟩) r qr es0 hst

theorem eraseSt_afterCorrOpt {St₁ St₂ Msg C : Type} (shift? : Option ℕ)
    {g₁ : GameState St₁ Msg C} {g₂ : GameState St₂ Msg C}
    (h : _root_.CryptoGames.SM.Construction.AuthL11.eraseSt g₁ =
      _root_.CryptoGames.SM.Construction.AuthL11.eraseSt g₂) (P : Party) :
    _root_.CryptoGames.SM.Construction.AuthL11.eraseSt (afterCorrOpt shift? g₁ P) =
      _root_.CryptoGames.SM.Construction.AuthL11.eraseSt (afterCorrOpt shift? g₂ P) := by
  cases g₁; cases g₂
  dsimp only [_root_.CryptoGames.SM.Construction.AuthL11.eraseSt] at h
  injection h with _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  cases shift? <;> rfl

theorem healedBy_afterCorrOpt_false_of_false {St Msg C : Type} (shift? : Option ℕ)
    {g : GameState St Msg C} {Δ t : ℕ} (P : Party)
    (hf : healedBy g.tL Δ t = false) :
    healedBy (afterCorrOpt shift? g P).tL Δ t = false := by
  have hmono : ∀ e, healedBy (g.leak e).tL Δ t = false := fun e => by
    cases htL : g.tL with
    | none => rw [htL] at hf; simp [healedBy] at hf
    | some x =>
      rw [htL] at hf; simp only [healedBy, decide_eq_false_iff_not] at hf
      simp only [GameState.leak, htL, _root_.CryptoGames.SM.maxOpt, healedBy,
        decide_eq_false_iff_not]; omega
  cases shift? with
  | none => exact hmono _
  | some l => exact hmono _

theorem healedBy_afterCorrOpt_false {St Msg C : Type} (shift? : Option ℕ)
    (g : GameState St Msg C) (P : Party) (Δcka t : ℕ)
    (hshift : ∀ l, shift? = some l → l < t) (ht : t ≤ g.epoch P) :
    healedBy (afterCorrOpt shift? g P).tL (2 + Δcka) t = false := by
  have hmax : t ≤ max (g.epoch .A) (g.epoch .B) := by cases P <;> omega
  have hleak : ∀ e, t ≤ e → healedBy (g.leak e).tL (2 + Δcka) t = false := fun e he => by
    cases htL : g.tL <;>
      simp only [GameState.leak, htL, _root_.CryptoGames.SM.maxOpt, healedBy,
        decide_eq_false_iff_not] <;> omega
  cases shift? with
  | none => exact hleak _ hmax
  | some l =>
    have hlt := hshift l rfl
    have hne : max (g.epoch .A) (g.epoch .B) ≠ l := by omega
    unfold afterCorrOpt afterCorrShifted
    simp only [hne, false_and, ↓reduceIte]
    exact hleak _ hmax

@[expose] def InRangeSum {α : Type} (M_sess : ℕ) : α ⊕ ℕ → Prop
  | .inl _ => True
  | .inr sIdx => sIdx < M_sess

@[expose] def FSMultiInvH {T RSt K I E : Type} (M_sess rem : ℕ)
    (h : FSMultiState T RSt K I E) : Prop :=
  h.sessions.length + rem ≤ M_sess ∧
  ∀ ep Tc σc k sIdx, h.cache ep = some (Tc, σc, k, some sIdx) → sIdx < M_sess

theorem off_liftFSMulti {T RSt K I SS RS M E α : Type} {M_sess sIdx : ℕ}
    (hs : sIdx < M_sess) (h : FSMultiState T RSt K I E)
    (x : _root_.CryptoGames.FSAEAD.AdversaryComp SS RS (Header T) M E α) :
    OffZeroBound (sessOffRange M_sess) (fun z : α × FSMultiState T RSt K I E => z.2 = h)
      ((liftFSMulti (T := T) sIdx x).run h) := by
  unfold liftFSMulti; rw [StateT.run_lift]
  refine OffZeroBound.bind (mid := fun _ => True) ?_ fun _ _ => OffZeroBound.pure rfl
  induction x using OracleComp.inductionOn with
  | pure a => change OffZeroBound _ _ (Pure.pure a); exact OffZeroBound.pure trivial
  | query_bind t k ih =>
    rw [simulateQ_query_bind]
    rcases t with n | qfs
    · exact OffZeroBound.query_bind rfl ih
    · exact OffZeroBound.query_bind (by simp [sessOffRange]; omega) ih

section OffFSMulti

variable {T RSt K I SS RS M E : Type} {M_sess : ℕ}

private theorem off_lookupMultiF [DecidableEq I] [SampleableType K]
    (Ik : I) (h : FSMultiState T RSt K I E) :
    OffZeroBound (sessOffRange M_sess)
      (fun z : K × FSMultiState T RSt K I E => z.2.sessions = h.sessions ∧ z.2.cache = h.cache)
      ((lookupMultiF (SS := SS) (RS := RS) (M := M) Ik).run h) := by
  unfold lookupMultiF; simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases h.table.lookup Ik with
  | some k => simp only [StateT.run_pure]; exact OffZeroBound.pure ⟨rfl, rfl⟩
  | none =>
    simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]
    exact (off_lift_sampleT (sessOffRange M_sess) (fun _ => rfl) K (fun s => s = h) h rfl).bind
      fun _ hz => by subst hz; exact OffZeroBound.pure ⟨rfl, rfl⟩

private theorem off_rootFSMulti {KR : Type} [DecidableEq I] [SampleableType I] [SampleableType K]
    (prng : PRFPRNG KR RSt I K) (mo : Mode) (ep : ℕ) (Ik : I) (σ : RSt)
    (h : FSMultiState T RSt K I E) :
    OffZeroBound (sessOffRange M_sess)
      (fun z : (RSt × K × Option I) × FSMultiState T RSt K I E =>
        z.2.sessions = h.sessions ∧ z.2.cache = h.cache ∧ (ep ≠ mo.tStar → z.1.2.2 = none))
      ((rootFSMulti (SS := SS) (RS := RS) (M := M) prng mo ep Ik σ).run h) := by
  unfold rootFSMulti; split_ifs with h1 h2 h3 h4
  · simp only [StateT.run_pure]; exact OffZeroBound.pure ⟨rfl, rfl, fun _ => rfl⟩
  · simp only [StateT.run_bind, StateT.run_pure]
    exact (off_lift_sampleT (sessOffRange M_sess) (fun _ => rfl) I (fun s => s = h) h rfl).bind
      fun z1 hz1 => (off_lift_sampleT (sessOffRange M_sess) (fun _ => rfl) K
        (fun s => s = z1.2) z1.2 rfl).bind fun _ hz2 => by
          rw [hz2, hz1]; exact OffZeroBound.pure ⟨rfl, rfl, fun hne => absurd h2 hne⟩
  · simp only [StateT.run_bind, StateT.run_pure]
    exact (off_lookupMultiF (SS := SS) (RS := RS) (M := M) Ik h).bind fun _ hz =>
      OffZeroBound.pure ⟨hz.1, hz.2, fun hne => absurd h2 hne⟩
  · simp only [StateT.run_bind, StateT.run_pure]
    exact (off_lift_sampleT (sessOffRange M_sess) (fun _ => rfl) I (fun s => s = h) h rfl).bind
      fun _ hz1 => by rw [hz1]; exact OffZeroBound.pure ⟨rfl, rfl, fun _ => rfl⟩
  · simp only [StateT.run_pure]; exact OffZeroBound.pure ⟨rfl, rfl, fun _ => rfl⟩

private theorem off_regSessMulti [DecidableEq I] (Ik : I) (h : FSMultiState T RSt K I E) :
    OffZeroBound (sessOffRange M_sess)
      (fun z : ℕ × FSMultiState T RSt K I E =>
        z.1 < z.2.sessions.length ∧ z.2.sessions.length ≤ h.sessions.length + 1 ∧ z.2.cache = h.cache)
      ((regSessMulti (SS := SS) (RS := RS) (M := M) Ik).run h) := by
  unfold regSessMulti; simp only [StateT.run_bind, StateT.run_get, pure_bind]
  by_cases hm : Ik ∈ h.sessions
  · simp only [hm, ↓reduceIte, StateT.run_pure]
    exact OffZeroBound.pure ⟨List.idxOf_lt_length_of_mem hm, Nat.le_succ _, rfl⟩
  · simp only [hm, ↓reduceIte, StateT.run_bind, StateT.run_set, pure_bind, StateT.run_pure]
    exact OffZeroBound.pure ⟨by simp [List.length_append], by simp [List.length_append], rfl⟩

private theorem off_regSessOptMulti [DecidableEq I] (sid : Option I) (h : FSMultiState T RSt K I E) :
    OffZeroBound (sessOffRange M_sess)
      (fun z : Option ℕ × FSMultiState T RSt K I E =>
        (∀ sIdx, z.1 = some sIdx → sIdx < z.2.sessions.length) ∧
        z.2.sessions.length ≤ h.sessions.length + (if sid.isSome then 1 else 0) ∧
        z.2.cache = h.cache)
      ((regSessOptMulti (SS := SS) (RS := RS) (M := M) sid).run h) := by
  cases sid with
  | none =>
    simp only [regSessOptMulti, StateT.run_pure, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, add_zero]
    exact OffZeroBound.pure ⟨(fun _ hc => by cases hc), le_rfl, rfl⟩
  | some Ik =>
    simp only [regSessOptMulti, map_eq_bind_pure_comp, Option.isSome_some, ↓reduceIte,
      StateT.run_bind, StateT.run_pure, Function.comp_def]
    exact (off_regSessMulti (SS := SS) (RS := RS) (M := M) Ik h).bind fun _ hz =>
      OffZeroBound.pure ⟨(fun _ hc => by cases hc; exact hz.1), hz.2.1, hz.2.2⟩

end OffFSMulti

theorem hooksFSMulti_inRange {KC Γ CCoins T I KR RSt K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka : ℕ) (mo : Mode) (la : Bool)
    (M_sess : ℕ) :
    HooksInRange (sessOffRange M_sess) (FSMultiInvH M_sess)
      (InRangeSum M_sess) (InRangeSum M_sess)
      (hooksFSMulti cka prng fs Δcka mo false la) where
  hInl _ := rfl
  mono hle h := ⟨by have := h.1; omega, h.2⟩
  startSend rem ctx Q t0 γ0 σ0 r0 h _ hH := by
    have hAfter : ∀ (coins : CCoins),
        OffZeroBound (sessOffRange M_sess)
          (fun z => FSMultiInvH M_sess rem z.2 ∧
            ∀ γ' T' σ' ssv, z.1 = some (γ', T', σ', ssv) → InRangeSum M_sess ssv)
          ((do
            let c := cka.send γ0 coins
            let (σ', k, sid) ← rootFSMulti prng mo t0 c.2.2 σ0
            let idx? ← regSessOptMulti sid
            modify fun s => { s with cache := Function.update s.cache t0 (some (c.2.1, σ', k, idx?)) }
            let ssv : SS ⊕ ℕ := match idx? with
              | none => .inl (fs.initSender k)
              | some sIdx => .inr sIdx
            return some (c.1, c.2.1, σ', ssv) :
            HM (FSMultiSpec SS RS T M E) (FSMultiState T RSt K I E) _).run h) := by
      intro coins
      simp only [StateT.run_bind]
      refine (off_rootFSMulti (SS := SS) (RS := RS) (M := M) prng mo t0 (cka.send γ0 coins).2.2 σ0 h).bind ?_
      rintro ⟨⟨σ', k0, sid⟩, h1⟩ ⟨hse1, hca1, _⟩
      refine (off_regSessOptMulti (SS := SS) (RS := RS) (M := M) sid h1).bind ?_
      rintro ⟨optIdx, h2⟩ ⟨hopt, hle2, hca2⟩
      dsimp only at hse1 hca1 hopt hle2 hca2
      simp only [StateT.run_modify, pure_bind, StateT.run_pure]
      have hlen1 : h1.sessions.length = h.sessions.length := congrArg List.length hse1
      have hlenH : h.sessions.length + (rem + 1) ≤ M_sess := hH.1
      have hlen2 : h2.sessions.length + rem ≤ M_sess := by
        cases sid <;> simp at hle2 <;> omega
      refine OffZeroBound.pure ⟨⟨hlen2, fun ep' Tc σc k sIdx hce => ?_⟩, ?_⟩
      · dsimp only at hce
        by_cases hep : ep' = t0
        · subst hep; simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hce
          have hlt := hopt sIdx hce.2.2.2; omega
        · simp only [Function.update_of_ne hep, hca2, hca1] at hce
          exact hH.2 ep' Tc σc k sIdx hce
      · rintro _ _ _ _ ⟨⟩
        rcases optIdx with _ | sIdx
        · trivial
        · have hlt := hopt sIdx rfl; dsimp only [InRangeSum]; omega
    dsimp only [hooksFSMulti]
    rcases r0 with _ | coins
    · simp only [StateT.run_bind]
      exact (off_lift_sampleT (sessOffRange M_sess) (fun _ => rfl) CCoins (fun s => s = h) h rfl).bind
        fun z hz => by rw [hz]; exact hAfter z.1
    · simp only [pure_bind]; exact hAfter coins
  startRecv rem ctx Q t0 γ0 σ0 tn0 h _ hH := by
    have hlenH : h.sessions.length + (rem + 1) ≤ M_sess := hH.1
    have hMiss : OffZeroBound (sessOffRange M_sess)
        (fun z => FSMultiInvH M_sess rem z.2 ∧
          ∀ γ' σ' rsv, z.1 = some (some (γ', σ', rsv)) → InRangeSum M_sess rsv)
        ((if mo.auth && t0 = mo.tStar then
            if mo.tL.isSome && mo.tStar = mo.tH then pure none
            else do
              let kk := cka.receive γ0 tn0
              let k' ← lookupMultiF kk.2
              let idx ← regSessMulti kk.2
              pure (some (some (kk.1, (prng.up σ0 kk.2).1, (.inr idx : RS ⊕ ℕ))))
          else pure (some none) :
          HM (FSMultiSpec SS RS T M E) (FSMultiState T RSt K I E) _).run h) := by
      split_ifs
      · simp only [StateT.run_pure]
        exact OffZeroBound.pure ⟨⟨by dsimp only; omega, hH.2⟩, fun _ _ _ hc => by cases hc⟩
      · simp only [StateT.run_bind]
        refine (off_lookupMultiF (SS := SS) (RS := RS) (M := M) (cka.receive γ0 tn0).2 h).bind ?_
        rintro ⟨_, h1⟩ ⟨hse1, hca1⟩
        refine (off_regSessMulti (SS := SS) (RS := RS) (M := M) (cka.receive γ0 tn0).2 h1).bind ?_
        rintro ⟨sIdx, h2⟩ ⟨hlt, hle2, hca2⟩
        dsimp only at hse1 hca1 hlt hle2 hca2
        simp only [StateT.run_pure]
        have hlen1 : h1.sessions.length = h.sessions.length := congrArg List.length hse1
        have hlen2 : h2.sessions.length + rem ≤ M_sess := by omega
        refine OffZeroBound.pure ⟨⟨hlen2, fun ep' Tc σc k j hce => ?_⟩, ?_⟩
        · rw [hca2, hca1] at hce; exact hH.2 ep' Tc σc k j hce
        · rintro _ _ _ ⟨⟩; dsimp only [InRangeSum]; omega
      · simp only [StateT.run_pure]
        exact OffZeroBound.pure ⟨⟨by dsimp only; omega, hH.2⟩, fun _ _ _ hc => by cases hc⟩
    dsimp only [hooksFSMulti]; simp only [StateT.run_bind, StateT.run_get, pure_bind]
    rcases hce : h.cache t0 with _ | ⟨Tc, σc, k, optIdx⟩
    · exact hMiss
    · by_cases hT : Tc = tn0
      · simp only [hT, ↓reduceIte, StateT.run_pure]
        refine OffZeroBound.pure ⟨⟨by dsimp only; omega, hH.2⟩, fun _ _ _ hc => ?_⟩
        cases hc; rcases optIdx with _ | sIdx
        · trivial
        · exact hH.2 t0 Tc σc k sIdx hce
      · simp only [hT, ↓reduceIte]; exact hMiss
  fsSend rem ctx Q t0 ssv hdr m pair h hssv hH := by
    dsimp only [hooksFSMulti]
    rcases ssv with ss | sIdx
    · simp only [StateT.run_pure]; exact OffZeroBound.pure ⟨hH, fun _ _ hc => by cases hc; trivial⟩
    · have hsM : sIdx < M_sess := hssv
      have hSendBody : ∀ (h1 : FSMultiState T RSt K I E), FSMultiInvH M_sess rem h1 →
          ∀ (qfs : _root_.CryptoGames.FSAEAD.AdversaryComp SS RS (Header T) M E (Option E)),
          OffZeroBound (sessOffRange M_sess)
            (fun z => FSMultiInvH M_sess rem z.2 ∧ ∀ ssv' e, z.1 = some (ssv', e) → InRangeSum M_sess ssv')
            ((do
              let e? ← liftFSMulti sIdx qfs
              match e? with
              | none => pure none
              | some e => do
                modify fun s =>
                  let b := (s.book sIdx).getD {}
                  let cnt' := b.fsCount + 1
                  let b' := { b with fsCount := cnt', fsTrans := (cnt', (hdr, e)) :: b.fsTrans }
                  { s with book := Function.update s.book sIdx (some b') }
                pure (some ((.inr sIdx : SS ⊕ ℕ), e)) :
              HM (FSMultiSpec SS RS T M E) (FSMultiState T RSt K I E) _).run h1) := by
        intro h1 hH1 qfs
        simp only [StateT.run_bind]
        refine (off_liftFSMulti hsM h1 qfs).bind fun z hz => ?_
        rw [hz]
        rcases z.1 with _ | e
        · simp only [StateT.run_pure]; exact OffZeroBound.pure ⟨hH1, fun _ _ hc => by cases hc⟩
        · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]
          exact OffZeroBound.pure ⟨hH1, fun _ _ hc => by cases hc; exact hsM⟩
      simp only [StateT.run_bind, StateT.run_get, pure_bind]
      by_cases hc1 : (!(ctx.safeCh (2 + Δcka) Q) && !((h.book sIdx).getD {}).sCorr) = true
      · simp only [hc1, ↓reduceIte]; cases la
        · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind]
          refine (off_liftFSMulti hsM h _).bind fun z hz => ?_
          rw [hz]
          rcases z.1 with _ | _
          · simp only [Bool.not_false, ↓reduceIte, StateT.run_pure]
            exact OffZeroBound.pure ⟨hH, fun _ _ hc => by cases hc⟩
          · simp only [StateT.run_bind, StateT.run_modify, Bool.not_true, Bool.false_eq_true,
              ↓reduceIte, pure_bind]
            rcases pair with _ | ⟨m₀, m₁⟩ <;> (dsimp only; exact hSendBody _ (by exact hH) _)
        · simp only [↓reduceIte, Bool.not_false, StateT.run_pure]
          exact OffZeroBound.pure ⟨hH, fun _ _ hc => by cases hc⟩
      · simp only [hc1, Bool.false_eq_true, Bool.not_true, ↓reduceIte]
        rcases pair with _ | ⟨m₀, m₁⟩ <;> (dsimp only; exact hSendBody h hH _)
  fsRecv rem ctx Q t0 rsv hdr e rec h hrsv hH := by
    dsimp only [hooksFSMulti]
    rcases rsv with rs | sIdx
    · simp only [StateT.run_pure]
      refine OffZeroBound.pure ⟨hH, fun _ _ _ hc => ?_⟩
      cases hrcv : fs.receive rs hdr e with
      | none => simp [hrcv] at hc
      | some tri => rcases tri with ⟨rs', i', m'⟩; simp [hrcv] at hc; rcases hc with ⟨rfl, _, _⟩; trivial
    · have hsM : sIdx < M_sess := hrsv
      have hRecvBody : ∀ (h1 : FSMultiState T RSt K I E), FSMultiInvH M_sess rem h1 →
          ∀ (qfs : _root_.CryptoGames.FSAEAD.AdversaryComp SS RS (Header T) M E (Option (ReceiveResult M))),
          OffZeroBound (sessOffRange M_sess)
            (fun z => FSMultiInvH M_sess rem z.2 ∧
              ∀ rsv' i m, z.1 = some (some (rsv', i, m)) → InRangeSum M_sess rsv')
            ((do
              let matched := ((h.book sIdx).getD {}).fsTrans.find? (fun x => x.2 == (hdr, e))
              let res ← liftFSMulti sIdx qfs
              match res with
              | none => pure none
              | some .rejected => pure (some none)
              | some (.accepted i mo') =>
                let s ← get
                if la && matched.isNone && !((s.book sIdx).getD {}).sCorr && ((s.book sIdx).getD {}).fsCount < i then
                  modify fun s => { s with lfWin := true }
                  pure none
                else
                  let drop := (matched.map Prod.fst).getD i
                  modify fun s =>
                    let b := (s.book sIdx).getD {}
                    let b' := { b with fsTrans := b.fsTrans.filter (·.1 != drop) }
                    { s with book := Function.update s.book sIdx (some b') }
                  match mo', rec with
                  | some m, _ => pure (some (some ((.inr sIdx : RS ⊕ ℕ), i, m)))
                  | none, some r => pure (some (some ((.inr sIdx : RS ⊕ ℕ), i, r.msg)))
                  | none, none => pure none :
              HM (FSMultiSpec SS RS T M E) (FSMultiState T RSt K I E) _).run h1) := by
        intro h1 hH1 qfs
        simp only [StateT.run_bind]
        refine (off_liftFSMulti hsM h1 qfs).bind fun z hz => ?_
        rw [hz]
        rcases z.1 with _ | (_ | ⟨i, mo'⟩)
        · simp only [StateT.run_pure]; exact OffZeroBound.pure ⟨hH1, fun _ _ _ hc => by cases hc⟩
        · simp only [StateT.run_pure]; exact OffZeroBound.pure ⟨hH1, fun _ _ _ hc => by cases hc⟩
        · simp only [StateT.run_bind, StateT.run_get, pure_bind]; split_ifs
          · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]
            exact OffZeroBound.pure ⟨hH1, fun _ _ _ hc => by cases hc⟩
          · simp only [StateT.run_bind, StateT.run_modify, pure_bind]
            rcases mo' with _ | m
            · rcases rec with _ | _ <;> simp only [StateT.run_pure]
              · exact OffZeroBound.pure ⟨hH1, fun _ _ _ hc => by cases hc⟩
              · exact OffZeroBound.pure ⟨hH1, fun _ _ _ hc => by cases hc; exact hsM⟩
            · simp only [StateT.run_pure]
              exact OffZeroBound.pure ⟨hH1, fun _ _ _ hc => by cases hc; exact hsM⟩
      simp only [StateT.run_bind, StateT.run_get, pure_bind]
      by_cases hc1 : ((((h.book sIdx).getD {}).fsTrans.find? (fun x => x.2 == (hdr, e))).isNone &&
          !(healedBy ctx.tL (2 + Δcka) t0) && !((h.book sIdx).getD {}).sCorr) = true
      · simp only [hc1, ↓reduceIte]; cases la
        · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind]
          refine (off_liftFSMulti hsM h _).bind fun z hz => ?_
          rw [hz]
          rcases z.1 with _ | _
          · simp only [Bool.not_false, ↓reduceIte, StateT.run_pure]
            exact OffZeroBound.pure ⟨hH, fun _ _ _ hc => by cases hc⟩
          · simp only [StateT.run_bind, StateT.run_modify, Bool.not_true, Bool.false_eq_true,
              ↓reduceIte, pure_bind]
            by_cases hm : (((h.book sIdx).getD {}).fsTrans.find? (fun x => x.2 == (hdr, e))).isSome = true <;>
              (simp only [hm, Bool.false_eq_true, ↓reduceIte]; exact hRecvBody _ (by exact hH) _)
        · simp only [↓reduceIte, Bool.not_false, StateT.run_pure]
          exact OffZeroBound.pure ⟨hH, fun _ _ _ hc => by cases hc⟩
      · simp only [hc1, Bool.false_eq_true, Bool.not_true, ↓reduceIte]
        by_cases hm : (((h.book sIdx).getD {}).fsTrans.find? (fun x => x.2 == (hdr, e))).isSome = true <;>
          (simp only [hm, Bool.false_eq_true, ↓reduceIte]; exact hRecvBody h hH _)
  commit rem _ _ _ new h hS hR hH := by
    simp only [hooksFSMulti, StateT.run_pure]
    exact OffZeroBound.pure ⟨hH, fun _ hc => by cases hc; exact ⟨hS, hR⟩⟩
  reveal rem _ _ vp h hS _ hH := by
    have hH' : FSMultiInvH M_sess rem h := ⟨by have := hH.1; omega, hH.2⟩
    dsimp only [hooksFSMulti]
    rcases hvS : vp.vS with _ | (ss | sIdx)
    · simp only [pure_bind]; split_ifs <;> simp only [StateT.run_pure] <;> exact OffZeroBound.pure hH'
    · simp only [pure_bind]; split_ifs <;> simp only [StateT.run_pure] <;> exact OffZeroBound.pure hH'
    · have hsM : sIdx < M_sess := hS (.inr sIdx) hvS
      cases la
      · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind]
        refine (off_liftFSMulti hsM h _).bind fun z hz => ?_
        rw [hz]; rcases z.1 with _ | _
        · simp only [StateT.run_pure, pure_bind]; exact OffZeroBound.pure hH'
        · simp only [StateT.run_bind, StateT.run_modify, pure_bind]
          split_ifs <;> simp only [StateT.run_pure] <;> exact OffZeroBound.pure hH'
      · simp only [↓reduceIte, StateT.run_pure, pure_bind]; exact OffZeroBound.pure hH'

theorem initFSMultiRaw_offZero {KC KR Γ T RSt SS RS M E CCoins K I : Type}
    [DecidableEq I] [SampleableType KR] [SampleableType KC] [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E)
    (lam : I) (mo : Mode) (b : Bool) {q M_sess : ℕ}
    (hqM : (if mo.tStar = 0 then 1 else 0) + q ≤ M_sess) :
    OffZeroBound (sessOffRange M_sess)
      (ESInv (FSMultiInvH M_sess) (InRangeSum M_sess) (InRangeSum M_sess) q)
      (initFSMultiRaw (SS := SS) (RS := RS) (M := M) (E := E) cka prng fs lam mo b) := by
  unfold initFSMultiRaw
  refine (off_sampleT (fun _ => rfl) KR).bind fun kr _ => ?_
  refine (off_sampleT (fun _ => rfl) KC).bind fun kc _ => ?_
  refine (off_rootFSMulti (SS := SS) (RS := RS) (M := M) prng mo 0 lam (prng.init kr) {}).bind ?_
  rintro ⟨⟨σ, k, sid⟩, h1⟩ ⟨hse1, hca1, hsid⟩
  refine (off_regSessOptMulti (SS := SS) (RS := RS) (M := M) sid h1).bind ?_
  rintro ⟨optIdx, h2⟩ ⟨hopt, hle2, hca2⟩
  dsimp only at hse1 hca1 hsid hopt hle2 hca2
  have hlen2 : h2.sessions.length + q ≤ M_sess := by
    have h0 : h1.sessions.length = 0 := congrArg List.length hse1
    by_cases ht0 : mo.tStar = 0
    · simp only [ht0, ↓reduceIte] at hqM; cases sid <;> simp at hle2 <;> omega
    · have hsn : sid = none := hsid (Ne.symm ht0)
      subst hsn; simp only [ht0, ↓reduceIte] at hqM; simp at hle2; omega
  refine OffZeroBound.pure ⟨fun Q => ⟨fun s hs => ?_, fun u r hr => ?_⟩, hlen2, ?_⟩
  · cases Q <;> simp only [mkParties] at hs
    · cases hs
    · cases hs; rcases optIdx with _ | sIdx
      · trivial
      · have hlt := hopt sIdx rfl; dsimp only [InRangeSum]; omega
  · cases Q <;> simp only [mkParties] at hr
    · split_ifs at hr; cases hr; rcases optIdx with _ | sIdx
      · trivial
      · have hlt := hopt sIdx rfl; dsimp only [InRangeSum]; omega
    · cases hr
  · intro ep Tc σc k' sIdx hce; rw [hca2, hca1] at hce; cases hce

theorem redFSAuthDFPaperMulti_offRange_gen {KC KR Γ T RSt SS RS M E CCoins K I : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E)
    (lam : I) (q M_sess : ℕ) (hqM : q + 1 ≤ M_sess)
    (Δcka qep : ℕ) (la : Bool) (tL : Option ℕ) (t : ℕ)
    (A : SchemeAdversaryDF Γ T RSt SS RS M CCoins E) (hq : MakesAtMostQueriesDF A q) :
    (redFSAuthDFPaperMulti cka prng fs lam Δcka qep la tL t A).IsQueryBoundP
      (fun u => sessOffRange M_sess u = true) 0 := by
  apply OffZeroBound.to_isQueryBoundP (post := fun _ => True)
  dsimp only [redFSAuthDFPaperMulti, runFSMultiDFPaper]; rw [bind_assoc]
  refine (initFSMultiRaw_offZero (q := q) cka prng fs lam ⟨true, tL, t⟩ false
    (by dsimp; split_ifs <;> omega)).bind fun es₀ hes₀ => ?_
  have hq' : A.IsQueryBoundP (fun x => x.isRight = true) q :=
    hq.of_imp fun x hx => by cases x <;> [cases hx; rfl]
  refine (hooksInRange_implEDFOpt_ok (hooksFSMulti_inRange cka prng fs Δcka ⟨true, tL, t⟩ la M_sess)
    none (2 + Δcka) qep fs.maxSkip (⟨true, tL, t⟩ : Mode).cfg (⟨true, tL, t⟩ : Mode).policy
    q A hq' es₀ hes₀).bind fun _ _ => OffZeroBound.pure trivial

theorem redFSAuthDFShiftedPaperMulti_offRange_gen {KC KR Γ T RSt SS RS M E CCoins K I : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E)
    (lam : I) (q M_sess Δcka qep l t : ℕ) (ht0 : 0 < t) (hqM : q ≤ M_sess) (la : Bool)
    (A : SchemeAdversaryDF Γ T RSt SS RS M CCoins E) (hq : MakesAtMostQueriesDF A q) :
    (redFSAuthDFShiftedPaperMulti cka prng fs lam Δcka qep l t la A).IsQueryBoundP
      (fun u => sessOffRange M_sess u = true) 0 := by
  apply OffZeroBound.to_isQueryBoundP (post := fun _ => True)
  unfold redFSAuthDFShiftedPaperMulti redFSAuthDFShiftedPaperMultiGen runFSMultiDFShiftedPaper
  have hImpl : implEDFShiftedPaperGen false l
      (hooksFSMulti cka prng fs Δcka ⟨true, some (l - 1), t⟩ false la)
      (2 + Δcka) qep fs.maxSkip t (⟨true, some (l - 1), t⟩ : Mode).cfg
      (⟨true, some (l - 1), t⟩ : Mode).policy =
    implEDFOpt (some l) (hooksFSMulti cka prng fs Δcka ⟨true, some (l - 1), t⟩ false la)
      (2 + Δcka) qep fs.maxSkip (⟨true, some (l - 1), t⟩ : Mode).cfg
      (⟨true, some (l - 1), t⟩ : Mode).policy := rfl
  simp only [Bool.not_true, hImpl, bind_assoc]
  have hmo : (⟨true, some (l - 1), t⟩ : Mode).tStar ≠ 0 := by dsimp; omega
  refine (initFSMultiRaw_offZero (q := q) cka prng fs lam ⟨true, some (l - 1), t⟩ false
    (by simp [hmo]; exact hqM)).bind fun es₀ hes₀ => ?_
  have hq' : A.IsQueryBoundP (fun x => x.isRight = true) q :=
    hq.of_imp fun x hx => by cases x <;> [cases hx; rfl]
  refine (hooksInRange_implEDFOpt_ok
    (hooksFSMulti_inRange cka prng fs Δcka ⟨true, some (l - 1), t⟩ la M_sess)
    (some l) (2 + Δcka) qep fs.maxSkip (⟨true, some (l - 1), t⟩ : Mode).cfg
    (⟨true, some (l - 1), t⟩ : Mode).policy q A hq' es₀ hes₀).bind fun _ _ => OffZeroBound.pure trivial

end OffRangeEngines

/-! ### 2. Generic `implEDFOpt_eqDist` for `implEDFOpt` -/

section EqDistPaper

theorem implEDFOpt_eqDist
    {K HS₁ HS₂ Γ T Sig SS RS M E CCoins Γv Sv SSv RSv : Type}
    [SampleableType K] [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    {R : HS₁ → HS₂ → (ℕ → Option K) → Prop}
    {hk₁ : Hooks _root_.CryptoGames.SM.Construction.AuthL11.nilSpec
      HS₁ Γ T Sig SS RS M E CCoins Γv Sv SSv RSv}
    {hk₂ : Hooks (multiSessSpec (keySlotSpec K))
      HS₂ Γ T Sig SS RS M E CCoins Γv Sv SSv RSv}
    (H : HooksEqDist (fun _ => R) hk₁ hk₂) (shift? : Option ℕ)
    (Δ qep maxSkip : ℕ) (cfg : Config M) (pol : Policy) {α : Type} :
    ∀ (oa : OracleComp (unifSpec + specDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E)) α)
      (g : Ctx Γv T Sv SSv RSv M E) (ab : Bool) (h₁ : HS₁) (h₂ : HS₂) (tbl : ℕ → Option K),
      R h₁ h₂ tbl →
      EqDistRel (fun z₁ z₂ =>
          z₁.1 = z₂.1.1 ∧ z₁.2.g = z₂.1.2.g ∧ z₁.2.abort = z₂.1.2.abort ∧
          R z₁.2.h z₂.1.2.h z₂.2)
        (simulateQ lImpl
          ((simulateQ (implEDFOpt shift? hk₁ Δ qep maxSkip cfg pol) oa).run { g := g, h := h₁, abort := ab }))
        ((simulateQ (lazyKeyImpl K)
          ((simulateQ (implEDFOpt shift? hk₂ Δ qep maxSkip cfg pol) oa).run { g := g, h := h₂, abort := ab })).run tbl) := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro g ab h₁ h₂ tbl hR
    simp only [simulateQ_pure, StateT.run_pure]; exact EqDistRel.pure ⟨rfl, rfl, rfl, hR⟩
  | query_bind t k ih =>
    intro g ab h₁ h₂ tbl hR
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind]
    have hStep : EqDistRel
        (fun z₁ z₂ => z₁.1 = z₂.1.1 ∧ z₁.2.g = z₂.1.2.g ∧ z₁.2.abort = z₂.1.2.abort ∧
          R z₁.2.h z₂.1.2.h z₂.2)
        (simulateQ lImpl ((implEDFOpt shift? hk₁ Δ qep maxSkip cfg pol t).run { g := g, h := h₁, abort := ab }))
        ((simulateQ (lazyKeyImpl K)
          ((implEDFOpt shift? hk₂ Δ qep maxSkip cfg pol t).run { g := g, h := h₂, abort := ab })).run tbl) := by
      rcases t with n | qr
      · cases shift? <;> (
          simp only [implEDFOpt, implEDFPaper, implEDFShiftedPaper, QueryImpl.add_apply_inl,
            coinsE, StateT.run_lift]
          erw [simulateQ_query_bind, simulateQ_query_bind, StateT.run_bind]
          dsimp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq]
          simp only [lImpl, QueryImpl.add_apply_inl, QueryImpl.ofLift_apply, lazyKeyImpl,
            sessLift_inl, QueryImpl.liftTarget_apply, StateT.run_monadLift, monadLift_self,
            simulateQ_pure, StateT.run_pure, bind_assoc, pure_bind]
          intro f₁ f₂ hf; simp only [bind_assoc, pure_bind]
          exact evalDist_bind_congr (liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp _) _ _
            fun u => hf _ _ ⟨rfl, rfl, rfl, hR⟩)
      · have hTx : ∀ x, EqDistRel (fun z₁ z₂ => z₁.1 = z₂.1.1 ∧ z₁.2.g = z₂.1.2.g ∧
              z₁.2.abort = z₂.1.2.abort ∧ R z₁.2.h z₂.1.2.h z₂.2)
            (simulateQ lImpl ((transmitE hk₁ Δ qep pol x).run { g := g, h := h₁, abort := ab }))
            ((simulateQ (lazyKeyImpl K) ((transmitE hk₂ Δ qep pol x).run { g := g, h := h₂, abort := ab })).run tbl) := by
          rintro ⟨Q, m, rc⟩
          simp only [transmitE, StateT.run_bind, StateT.run_get, pure_bind]
          split_ifs
          · simp only [StateT.run_pure, simulateQ_pure]; exact EqDistRel.pure ⟨rfl, rfl, rfl, hR⟩
          · rcases g.epMgmt Δ qep Q rc.isSome with _ | s₁
            · simp only [StateT.run_pure, simulateQ_pure]; exact EqDistRel.pure ⟨rfl, rfl, rfl, hR⟩
            · dsimp only; split_ifs
              · simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, simulateQ_pure]
                exact EqDistRel.pure ⟨rfl, rfl, rfl, hR⟩
              · simp only [liftH_run_eq, abortE, StateT.run_bind, bind_assoc, pure_bind, simulateQ_bind]
                refine (H.vSend_eqDist 0 s₁ Q (s₁.st Q) m none rc h₁ h₂ tbl hR).bind ?_
                rintro ⟨o₁, s₁'⟩ ⟨⟨o₂, s₂'⟩, tbl'⟩ ⟨hEq, hR'⟩; subst hEq
                rcases o₁ with _ | ⟨st', ct⟩ <;> exact EqDistRel.pure ⟨rfl, rfl, rfl, hR'⟩
        have hCh : ∀ x, EqDistRel (fun z₁ z₂ => z₁.1 = z₂.1.1 ∧ z₁.2.g = z₂.1.2.g ∧
              z₁.2.abort = z₂.1.2.abort ∧ R z₁.2.h z₂.1.2.h z₂.2)
            (simulateQ lImpl ((challE hk₁ Δ qep cfg pol x).run { g := g, h := h₁, abort := ab }))
            ((simulateQ (lazyKeyImpl K) ((challE hk₂ Δ qep cfg pol x).run { g := g, h := h₂, abort := ab })).run tbl) := by
          rintro ⟨Q, m₀, m₁, rc⟩
          simp only [challE, StateT.run_bind, StateT.run_get, pure_bind]
          by_cases hhalt : (ab || g.win) = true
          · simp only [hhalt, ↓reduceIte, StateT.run_pure, simulateQ_pure]
            exact EqDistRel.pure ⟨rfl, rfl, rfl, hR⟩
          · simp only [hhalt, Bool.false_eq_true, ↓reduceIte]
            rcases g.epMgmt Δ qep Q rc.isSome with _ | s₁
            · simp only [StateT.run_pure, simulateQ_pure]; exact EqDistRel.pure ⟨rfl, rfl, rfl, hR⟩
            · dsimp only
              by_cases hch : (!s₁.safeCh Δ Q || !cfg.challAllowedIn (s₁.epoch Q)) = true
              · simp only [hch, ↓reduceIte, StateT.run_pure, simulateQ_pure]
                exact EqDistRel.pure ⟨rfl, rfl, rfl, hR⟩
              · simp only [hch, Bool.false_eq_true, ↓reduceIte]
                by_cases hld : pol.leakDoom g s₁ = true
                · simp only [hld, ↓reduceIte, abortE, StateT.run_bind, StateT.run_modify,
                    StateT.run_pure, pure_bind, simulateQ_pure]
                  exact EqDistRel.pure ⟨rfl, rfl, rfl, hR⟩
                · simp only [hld, Bool.false_eq_true, ↓reduceIte, liftH_run_eq, abortE,
                    StateT.run_bind, bind_assoc, pure_bind, simulateQ_bind]
                  refine (H.vSend_eqDist 0 s₁ Q (s₁.st Q)
                    ((cfg.challMsg (s₁.epoch Q)).getD (if g.b then m₁ else m₀))
                    (some (m₀, m₁)) rc h₁ h₂ tbl hR).bind ?_
                  rintro ⟨o₁, s₁'⟩ ⟨⟨o₂, s₂'⟩, tbl'⟩ ⟨hEq, hR'⟩; subst hEq
                  rcases o₁ with _ | ⟨st', ct⟩ <;> exact EqDistRel.pure ⟨rfl, rfl, rfl, hR'⟩
        cases shift? <;>
          exact H.implDF_step_eqDist Δ qep maxSkip cfg
            (transmitE hk₁ Δ qep pol) (transmitE hk₂ Δ qep pol)
            (challE hk₁ Δ qep cfg pol) (challE hk₂ Δ qep cfg pol) _ _
            0 g ab h₁ h₂ tbl hR hTx hCh (fun Q => by
              simp only [corrEPaper, corrEShiftedPaper, StateT.run_bind, StateT.run_get, pure_bind]
              split_ifs
              · simp only [StateT.run_pure, simulateQ_pure]; exact EqDistRel.pure ⟨rfl, rfl, rfl, hR⟩
              · simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, simulateQ_pure]
                exact EqDistRel.pure ⟨rfl, rfl, rfl, hR⟩
              · simp only [liftH_run_eq, abortE, StateT.run_bind, bind_assoc, pure_bind, simulateQ_bind]
                refine (H.reveal 0 g Q (g.st Q) h₁ h₂ tbl hR).bind ?_
                rintro ⟨o₁, s₁'⟩ ⟨⟨o₂, s₂'⟩, tbl'⟩ ⟨hEq, hR'⟩; subst hEq
                rcases o₁ with _ | _
                · exact EqDistRel.pure ⟨rfl, rfl, rfl, hR'⟩
                · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, simulateQ_pure]
                  exact EqDistRel.pure ⟨rfl, rfl, rfl, hR'⟩) qr
    refine hStep.bind ?_
    rintro ⟨u₁, ⟨g₁, h₁', ab₁⟩⟩ ⟨⟨u₂, ⟨g₂, h₂', ab₂⟩⟩, tbl'⟩ ⟨hu, hg, hab, hR'⟩
    dsimp only at hu hg hab hR'; subst hu hg hab
    exact ih u₁ g₁ ab₁ h₁' h₂' tbl' hR'

end EqDistPaper

/-! ### 3. Shared `liftFSMulti` Evals, `Coupled2`/`Coupled3`, and Common Helpers -/

section SharedHelpers

theorem localAuthDFPaper_eq_zero_of_not_validGuess
    {KC Γ CCoins T I KR Sig K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E)
    (lam : I) (Δcka qep : ℕ) (tL : Option ℕ) (t : ℕ)
    (hvg : lastLeakGuessAdmissible (2 + Δcka) tL t = false)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    𝒟[localAuthDFPaper cka prng fs lam Δcka qep tL t A] {true} = 0 := by
  unfold localAuthDFPaper runLocDFPaper
  refine evalDist_bind_eq_zero _ _ fun r _ => ?_
  rcases r with ⟨_ | ⟨vA, vB⟩, h⟩
  · simp
  · refine evalDist_bind_eq_zero _ _ fun r' _ => ?_
    simp [authOut, Mode.policy, authLosingConditionsAvoided, hvg]

theorem injectL_lookahead_some_accepted {MK CK AD M C : Type}
    [SampleableType MK] [SampleableType CK] [DecidableEq AD] [DecidableEq C]
    (ae : AEADScheme MK (ℕ × AD) M C) (G : ℕ → _root_.PRGScheme CK (CK × MK)) (maxSkip : ℕ)
    {k : CK}
    {stR : _root_.CryptoGames.FSAEAD.State
      (_root_.CryptoGames.FSAEAD.RatchetSenderState CK)
      (_root_.CryptoGames.FSAEAD.RatchetReceiverState CK MK) AD M (ℕ × C)}
    {sM sL : _root_.CryptoGames.FSAEAD.Thm5.HSt CK MK AD M C}
    (hsync : _root_.CryptoGames.FSAEAD.Thm5.Ends.SyncRML ae G k stR sM sL)
    (a : AD) (i : ℕ) (e : C) (msg : M)
    (hend : sM.1.ended = false)
    (hany : (sM.1.inTransit.any (fun r => r.ad == a && r.ct == (i, e))) = false)
    (hcont : i ∉ sM.1.skipped)
    (hout : ¬ (i ≤ sM.1.receiverIdx ∨ maxSkip < i - sM.1.receiverIdx - 1))
    (_hlt : sM.1.lastSentIdx < i)
    (hdec : ae.dec (_root_.CryptoGames.FSAEAD.Thm5.Ends.keyAt G k (i - 1)) (i, a) e = some msg) :
    ∃ sL',
      (_root_.CryptoGames.FSAEAD.Thm5.injectH ae G maxSkip
        (_root_.CryptoGames.FSAEAD.Thm5.hp 0 0 true) (_root_.CryptoGames.FSAEAD.Thm5.DG G)
        (none : Option (_root_.CryptoGames.FSAEAD.Thm5.SpecialOps AD M C ProbComp))
        (a, i, e)).run sL = pure (some (.accepted i (some msg)), sL') := by
  have hsL1 := hsync.sL_eq
  unfold _root_.CryptoGames.FSAEAD.Thm5.injectH
  simp only [StateT.run_bind, _root_.CryptoGames.FSAEAD.Thm5.getH_run, pure_bind,
    show sL.1.ended = false by rw [hsL1]; exact hend,
    show (sL.1.inTransit.any (fun r => r.ad == a && r.ct == (i, e))) = false by rw [hsL1]; exact hany,
    Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    _root_.CryptoGames.FSAEAD.Thm5.Ends.receiveH_none_run_of_in_window ae G maxSkip true
      hsync.wf_seedL a e (by rw [hsL1]; exact hcont) (by rw [hsL1]; exact hout) (by simp),
    hdec, _root_.CryptoGames.FSAEAD.Thm5.modifyH_run, StateT.run_pure]
  exact ⟨_, rfl⟩

theorem liftFSMulti_inr_run {SS RS T M E Sig K I σ : Type}
    (impl : QueryImpl (unifSpec + FSMultiSpec SS RS T M E) (StateT σ ProbComp))
    (sIdx : ℕ) (q : (_root_.CryptoGames.FSAEAD.spec SS RS (Header T) M E).Domain)
    (h : FSMultiState T Sig K I E) (st : σ) :
    (simulateQ impl
      ((liftFSMulti sIdx
        (query (spec := unifSpec + _root_.CryptoGames.FSAEAD.spec SS RS (Header T) M E) (.inr q))).run h)).run st =
      ((impl (.inr ⟨sIdx, q⟩)).run st >>= fun p => pure ((p.1, h), p.2)) := by
  unfold liftFSMulti TComp FSMultiSpec at *
  rw [StateT.run_lift, _root_.CryptoGames.LibsignalSM.Proofs.IndexRestrictions.query_eq_liftM,
    simulateQ_query]
  dsimp only [OracleQuery.input_query, OracleQuery.cont_query]
  erw [_root_.CryptoGames.LibsignalSM.Proofs.IndexRestrictions.query_eq_liftM,
    simulateQ_bind, StateT.run_bind, simulateQ_map, simulateQ_query, id_map, id_map]
  change (do let p ← (impl (Sum.inr ⟨sIdx, q⟩)).run st; (simulateQ impl (pure (p.1, h))).run p.2) = _
  simp only [simulateQ_pure, StateT.run_pure]

theorem liftFSMulti_transmit_eval {Pt : Type} [DecidableEq Pt] {ℓ : ℕ}
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (la : Bool)
    (sIdx : ℕ) (h : Header Pt) (pm : LibsignalMsgPublicPart × Plain ℓ)
    (hM : FSMultiState Pt CryptoGames.Ratchet.RootKey (BitVec 256) Pt (ℕ × LibsignalCiphertextWithSalt32))
    (tbl : ℕ → SessHSt Pt ℓ) {u : Option (ℕ × LibsignalCiphertextWithSalt32)} {s' : SessHSt Pt ℓ}
    (hstep : (transmitHWith (lIdeal C protoSignalCodec ℓ encT)
        (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) (hp 0 0 la) (DG (lChainPRG C.F))
        (none : Option (SpecialOps _ _ _ ProbComp)) ((h, pm.1), pm.2)).run (tbl sIdx) =
      Pure.pure (u, s')) :
    (simulateQ (pubFsImplOpt C ℓ encT idOf la)
      ((liftFSMulti sIdx (transmitQuery (SenderState := RatchetSenderState (BitVec 256))
          (ReceiverState := RatchetReceiverState (BitVec 256) (BitVec 256)) h pm)).run hM)).run
      (fun _ => false, tbl) =
    Pure.pure ((u, hM), (fun _ => false, Function.update tbl sIdx s')) := by
  erw [_root_.CryptoGames.FSAEAD.transmitQuery.eq_def, liftFSMulti_inr_run,
    pubFsMultiImpl_transmit_run C ℓ encT idOf la sIdx h pm tbl hstep, pure_bind]; rfl

theorem liftFSMulti_corruptSender_eval {Pt : Type} [DecidableEq Pt] {ℓ : ℕ}
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (sIdx : ℕ)
    (hM : FSMultiState Pt CryptoGames.Ratchet.RootKey (BitVec 256) Pt (ℕ × LibsignalCiphertextWithSalt32))
    (tbl : ℕ → SessHSt Pt ℓ) {u : Option (RatchetSenderState (BitVec 256))} {s' : SessHSt Pt ℓ}
    (hstep : ((corruptSenderH (lChainPRG C.F) (hp 0 0 false) () :
        StateT (SessHSt Pt ℓ) ProbComp _)).run (tbl sIdx) = Pure.pure (u, s')) :
    (simulateQ (pubFsImplOpt C ℓ encT idOf false)
      ((liftFSMulti sIdx (corruptSenderQuery (SenderState := RatchetSenderState (BitVec 256))
          (ReceiverState := RatchetReceiverState (BitVec 256) (BitVec 256))
          (AssocData := Header Pt) (Message := LibsignalMsgPublicPart × Plain ℓ)
          (Ciphertext := ℕ × LibsignalCiphertextWithSalt32))).run hM)).run
      (fun _ => false, tbl) =
    Pure.pure ((u, hM), (fun _ => false, Function.update tbl sIdx s')) := by
  erw [_root_.CryptoGames.FSAEAD.corruptSenderQuery.eq_def, liftFSMulti_inr_run,
    pubFsMultiImpl_corruptSender_run C ℓ encT idOf sIdx tbl hstep, pure_bind]; rfl

theorem liftFSMulti_deliver_some_eval {Pt : Type} [DecidableEq Pt] {ℓ : ℕ}
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (la : Bool)
    (sIdx : ℕ) (h : Header Pt) (e : ℕ × LibsignalCiphertextWithSalt32)
    (p : LibsignalMsgPublicPart) (hp_pub : lPubOf protoSignalCodec e.2 = some p)
    (hM : FSMultiState Pt CryptoGames.Ratchet.RootKey (BitVec 256) Pt (ℕ × LibsignalCiphertextWithSalt32))
    (tbl : ℕ → SessHSt Pt ℓ) {u : Option (ReceiveResult (Plain ℓ))} {s' : SessHSt Pt ℓ}
    (hstep : (deliverH (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) maxForwardJumps
        (hp 0 0 la) (DG (lChainPRG C.F)) (none : Option (SpecialOps _ _ _ ProbComp))
        ((h, p), e)).run (tbl sIdx) = Pure.pure (u, s')) :
    (simulateQ (pubFsImplOpt C ℓ encT idOf la)
      ((liftFSMulti sIdx (deliverQuery (SenderState := RatchetSenderState (BitVec 256))
          (ReceiverState := RatchetReceiverState (BitVec 256) (BitVec 256))
          (Message := LibsignalMsgPublicPart × Plain ℓ) h e)).run hM)).run
      (fun _ => false, tbl) =
    Pure.pure ((u.map (withPub p), hM), (fun _ => false, Function.update tbl sIdx s')) := by
  rcases e with ⟨i, ct⟩
  erw [_root_.CryptoGames.FSAEAD.deliverQuery.eq_def, liftFSMulti_inr_run,
    pubFsMultiImpl_deliver_some_run C ℓ encT idOf la sIdx h i ct p hp_pub tbl hstep, pure_bind]; rfl

theorem liftFSMulti_inject_none_eval {Pt : Type} [DecidableEq Pt] {ℓ : ℕ}
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (la : Bool)
    (sIdx : ℕ) (h : Header Pt) (e : ℕ × LibsignalCiphertextWithSalt32)
    (hp_none : lPubOf protoSignalCodec e.2 = none)
    (hM : FSMultiState Pt CryptoGames.Ratchet.RootKey (BitVec 256) Pt (ℕ × LibsignalCiphertextWithSalt32))
    (tbl : ℕ → SessHSt Pt ℓ) :
    (simulateQ (pubFsImplOpt C ℓ encT idOf la)
      ((liftFSMulti sIdx (injectQuery (SenderState := RatchetSenderState (BitVec 256))
          (ReceiverState := RatchetReceiverState (BitVec 256) (BitVec 256))
          (Message := LibsignalMsgPublicPart × Plain ℓ) h e)).run hM)).run
      (fun _ => false, tbl) =
    Pure.pure ((some ReceiveResult.rejected, hM), (fun _ => false, tbl)) := by
  rcases e with ⟨i, ct⟩
  erw [_root_.CryptoGames.FSAEAD.injectQuery.eq_def, liftFSMulti_inr_run,
    pubFsMultiImpl_inject_none_run C ℓ encT idOf la sIdx h i ct hp_none tbl, pure_bind]; rfl

theorem liftFSMulti_inject_some_eval {Pt : Type} [DecidableEq Pt] {ℓ : ℕ}
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (la : Bool)
    (sIdx : ℕ) (h : Header Pt) (e : ℕ × LibsignalCiphertextWithSalt32)
    (p : LibsignalMsgPublicPart) (hp_pub : lPubOf protoSignalCodec e.2 = some p)
    (hM : FSMultiState Pt CryptoGames.Ratchet.RootKey (BitVec 256) Pt (ℕ × LibsignalCiphertextWithSalt32))
    (tbl : ℕ → SessHSt Pt ℓ) {u : Option (ReceiveResult (Plain ℓ))} {s' : SessHSt Pt ℓ}
    (hstep : (injectH (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) maxForwardJumps
        (hp 0 0 la) (DG (lChainPRG C.F)) (none : Option (SpecialOps _ _ _ ProbComp))
        ((h, p), e)).run (tbl sIdx) = Pure.pure (u, s')) :
    (simulateQ (pubFsImplOpt C ℓ encT idOf la)
      ((liftFSMulti sIdx (injectQuery (SenderState := RatchetSenderState (BitVec 256))
          (ReceiverState := RatchetReceiverState (BitVec 256) (BitVec 256))
          (Message := LibsignalMsgPublicPart × Plain ℓ) h e)).run hM)).run
      (fun _ => false, tbl) =
    Pure.pure ((u.map (withPub p), hM), (fun _ => false, Function.update tbl sIdx s')) := by
  rcases e with ⟨i, ct⟩
  erw [_root_.CryptoGames.FSAEAD.injectQuery.eq_def, liftFSMulti_inr_run,
    pubFsMultiImpl_inject_some_run C ℓ encT idOf la sIdx h i ct p hp_pub tbl hstep, pure_bind]; rfl

theorem activeSessInv_mono_phase {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    {phase1 phase1' : Bool} (himp : phase1' = true → phase1 = true)
    {k : BitVec 256} {ssLoc : RatchetSenderState (BitVec 256)}
    {rsLoc : RatchetReceiverState (BitVec 256) (BitVec 256)}
    {bk : FSMultiBook Pt (ℕ × LibsignalCiphertextWithSalt32)} {sM sL sL' : SessHSt Pt ℓ}
    (hL_eq : phase1' = true → sL' = sL)
    (hinv : ActiveSessInv C ℓ encT idOf phase1 k ssLoc rsLoc bk sM sL) :
    ActiveSessInv C ℓ encT idOf phase1' k ssLoc rsLoc bk sM sL' := by
  cases phase1' with
  | false =>
    cases phase1 with
    | false => rcases hinv with ⟨stR, h⟩; exact ⟨stR, { h with syncRML := fun hp1 => Bool.noConfusion hp1 }⟩
    | true => exact activeSessInv_to_phase2 C ℓ encT idOf hinv
  | true => rw [← himp rfl, hL_eq rfl]; exact hinv

theorem activeSessInv_false_set_sL {Pt : Type} [DecidableEq Pt]
    {C : Crypto} {ℓ : ℕ} {encT : Pt → PublicKey} {idOf : Party → IdentityKey}
    {k : BitVec 256} {ssLoc : RatchetSenderState (BitVec 256)}
    {rsLoc : RatchetReceiverState (BitVec 256) (BitVec 256)}
    {bk : FSMultiBook Pt (ℕ × LibsignalCiphertextWithSalt32)} {sM sL sL' : SessHSt Pt ℓ}
    (hinv : ActiveSessInv C ℓ encT idOf false k ssLoc rsLoc bk sM sL) :
    ActiveSessInv C ℓ encT idOf false k ssLoc rsLoc bk sM sL' :=
  activeSessInv_mono_phase C ℓ encT idOf (fun h => Bool.noConfusion h)
    (fun h => Bool.noConfusion h) hinv

theorem challE_auth_run_gen {ι : Type} {tspec : OracleSpec.{0, 0} ι}
    {HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv : Type}
    [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (Δ qep : ℕ) (tL : Option ℕ) (t : ℕ)
    (q : Party × M × M × Option CCoins)
    (es : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS) :
    (challE hk Δ qep (⟨true, tL, t⟩ : Mode).cfg (⟨true, tL, t⟩ : Mode).policy q).run es =
      pure (none, es) := by
  rcases q with ⟨P, m₀, m₁, rc⟩
  unfold challE; dsimp only [Mode.cfg, Config.auth]
  simp only [Bool.not_false, Bool.or_true, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind]
  split_ifs
  · simp
  · cases es.g.epMgmt Δ qep P rc.isSome <;> simp

theorem accept_update_st_self {St Msg C : Type}
    (s : GameState St Msg C) (P : Party) (st' : St) (pos : Pos) :
    { s.accept P st' pos with st := Function.update (s.accept P st' pos).st P st' } =
      s.accept P st' pos := by
  suffices hst : Function.update (s.accept P st' pos).st P st' = (s.accept P st' pos).st by rw [hst]
  funext Q; by_cases h : Q = P <;> simp [GameState.accept, GameState.delete, h]

theorem commitE_trivial_run {ι : Type} {tspec : OracleSpec.{0, 0} ι}
    {Γ T Sig SS RS M CCoins E HS Γv Sv SSv RSv : Type}
    [DecidableEq M] [DecidableEq T] [DecidableEq E] [Inhabited E]
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (hcom : ∀ s₁ P old new, hk.commit s₁ P old new = pure (some new))
    (s : Ctx Γv T Sv SSv RSv M E) (P : Party) (old new : VP Γv T Sv SSv RSv) (pos : Pos)
    (es : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS) :
    (commitE hk s P old new pos).run es = pure (some (s.accept P new pos), es) := by
  unfold commitE
  simp only [StateT.run_bind, liftH_run_eq, hcom, StateT.run_pure, pure_bind, accept_update_st_self]

theorem hdr_ct_beq_eq_decide {Pt : Type} [DecidableEq Pt]
    {inst : BEq (Header Pt × ℕ × LibsignalCiphertextWithSalt32)}
    [@LawfulBEq (Header Pt × ℕ × LibsignalCiphertextWithSalt32) inst]
    (x y : Header Pt × ℕ × LibsignalCiphertextWithSalt32) :
    @BEq.beq _ inst x y = decide (x = y) :=
  Bool.eq_iff_iff.2 (by simp [@beq_iff_eq _ inst _])

end SharedHelpers

end

end Computational.Proofs.E2E.SessionAuthMultiRealPaperAux
