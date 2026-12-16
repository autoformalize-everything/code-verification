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
import Computational.Proofs.E2E.SessionAuthWireEnd
import Computational.Proofs.E2E.SessionAuthPubToAD
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.IndexRestrictions
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.PubToAD
import Computational.Proofs.CryptoGames.SM.Theorem1.Queries
import Computational.Proofs.E2E.SpkHop2A
import Computational.Proofs.ReductionDsl.SM.Theorem1
import Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeForgedShallow

/-!
# Multi-Session Ideal-Cutoff (`multiSessEndWinProb = 0`) Base Helpers

Shared ideal-cutoff (`hpIdeal N la`) step lemmas, `PubLaSafe` / `CoinOnly` combinators,
`liftFSMulti` / `liftFSMultiDFBucket` support bridges, `SessStInv` / `IdleSessInv` session-state
invariants, and `hooksFSMulti` `la = true` safety used across `SessionAuthMultiEnd` and
`SessionAuthMultiEndBucketCore`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Computational.Proofs.E2E.SessionAuthMultiEnd

public section

open scoped ENNReal MeasureTheory
open OracleSpec OracleComp
open _root_.CryptoGames (Party AEADScheme)
open _root_.CryptoGames.FSAEAD (ReceiveResult RatchetSenderState RatchetReceiverState withPub)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.CKA (DHFun dhScheme)
open _root_.CryptoGames.SM (GameState Pos Record healedBy maxOpt)
open _root_.CryptoGames.SM.Construction.DeliverForge (AdversaryDF MakesAtMostQueriesDF)
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open _root_.CryptoGames.Ratchet.LibsignalInst (
  LibsignalMsgPublicPart LibsignalCiphertextWithSalt32 lFS lIdeal lAeadR lChainPRG lPubOf)
open _root_.CryptoGames.Ratchet.LibsignalSim (Fig8St Fig8C)
open _root_.CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open Computational.Proofs.E2E.SessionAuthBridge (authHopCutoff MultiSessPubFsAdv multiSessPubToAD)
open Computational.Proofs.E2E.SessionAuthPubToAD (multiSessPubToAD_isQueryBoundP_sessQueryAt)
open Computational.Proofs.SessionCostedFig8.TopAssembly (multiSessEndWinProb)
open _root_.CryptoVerification.E2E.Signed.SessionRouter (
  fwd lazyInit lazyInit_run_none' lazyInit_run_some'
  sessLift sessLift_inl sessLift_inr sessLiftCore multiSessSpec)
open _root_.CryptoGames.LibsignalSM.Proofs.IndexRestrictions (stateT_lift_run query_eq_liftM)
open _root_.CryptoGames.SM.Construction (
  Header Mode FSMultiState FSMultiDFBucketState FSMultiBook
  liftFSMulti liftFSMultiDFBucket lookupMultiF regSessMulti regSessOptMulti
  rootFSMulti hooksFSMulti initFSMultiRaw)
open _root_.CryptoGames.SM.Engine (VP Ctx EState Hooks HM EM liftH vSend vRecv coinsE)
open _root_.CryptoVerification.E2E.Signed.SessionFS (fsSpec fsInit fsImpl)
open _root_.CryptoVerification.E2E.Signed.SessionWire (
  hpIdeal sessQueryAt allSessions_hp_eq_hpIdeal_main allSessions_hp_eq_hpIdeal_la)
open _root_.CryptoGames.FSAEAD.Thm5 (
  HState HSt DG decIdx encIdxWith genUpTo receiveH
  transmitHWith challengeHWith corruptSenderH corruptReceiverH deliverH injectH
  getH getH_run onH modifyH modifyH_run hInit)
open _root_.CryptoGames.FSAEAD.Thm5.Ends (
  mem_support_genUpTo mem_support_decIdx mem_support_encIdx mem_support_senderKey)
open _root_.CryptoGames.SM.Construction.AuthL11 (evalDist_bind_eq_zero)

/-! ## 1. Common Type Abbreviations -/

abbrev SS256 := RatchetSenderState (BitVec 256)
abbrev RS256 := RatchetReceiverState (BitVec 256) (BitVec 256)
abbrev CT32 := ℕ × LibsignalCiphertextWithSalt32
abbrev MsgPub (ℓ : ℕ) := LibsignalMsgPublicPart × Plain ℓ

abbrev IdealHSt (Pt : Type) (ℓ : ℕ) :=
  HSt (BitVec 256) (BitVec 256) (Header Pt × LibsignalMsgPublicPart) (Plain ℓ)
    LibsignalCiphertextWithSalt32

abbrev FSPubSpec (Pt : Type) (ℓ : ℕ) :=
  fsSpec (BitVec 256) (BitVec 256) (Header Pt) (MsgPub ℓ) LibsignalCiphertextWithSalt32

abbrev FSAdSpec (Pt : Type) (ℓ : ℕ) :=
  fsSpec (BitVec 256) (BitVec 256) (Header Pt × LibsignalMsgPublicPart) (Plain ℓ)
    LibsignalCiphertextWithSalt32

abbrev PubMultiSpec (Pt : Type) (ℓ : ℕ) := unifSpec + multiSessSpec (FSPubSpec Pt ℓ)

abbrev EndVP (Pt : Type) :=
  VP (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt (BitVec 256) (SS256 ⊕ ℕ) (RS256 ⊕ ℕ)

abbrev EndCtx (Pt : Type) (ℓ : ℕ) :=
  Ctx (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt (BitVec 256) (SS256 ⊕ ℕ) (RS256 ⊕ ℕ)
    (MsgPub ℓ) CT32

abbrev PaperHState (Pt : Type) := FSMultiState Pt (BitVec 256) (BitVec 256) Pt CT32
abbrev PaperEState (Pt : Type) (ℓ : ℕ) := EState (EndVP Pt) (MsgPub ℓ) (Fig8C Pt) (PaperHState Pt)

abbrev BucketHState (Pt : Type) := FSMultiDFBucketState Pt (BitVec 256) (BitVec 256) Pt CT32
abbrev BucketEState (Pt : Type) (ℓ : ℕ) := EState (EndVP Pt) (MsgPub ℓ) (Fig8C Pt) (BucketHState Pt)

abbrev EndDFSpec (Pt : Type) (ℓ : ℕ) :=
  unifSpec + CryptoGames.SM.Construction.DeliverForge.specDF
    (Fig8St Pt) (MsgPub ℓ) (BitVec 256) (Fig8C Pt)

abbrev EndAdv (Pt : Type) (ℓ : ℕ) := AdversaryDF (Fig8St Pt) (MsgPub ℓ) (BitVec 256) (Fig8C Pt)

abbrev EndFS (Pt : Type) [DecidableEq Pt] (C : Crypto) (ℓ : ℕ)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :=
  lFS C protoSignalCodec ℓ encT idOf maxForwardJumps

/-! ## 2. Ideal-Cutoff (`hpIdeal N la`) Single-Session `HSt` Step Lemmas -/

section IdealHStSteps

variable {CK MK AD M C : Type}

theorem decIdx_hpIdeal_none [DecidableEq AD] [DecidableEq C]
    (ae : AEADScheme MK (ℕ × AD) M C) (N : ℕ) (la : Bool) (i : ℕ) (a : AD) (e : C)
    (s : HSt CK MK AD M C) (hc : s.1.isCompromised i = false) :
    (decIdx ae (hpIdeal N la)
      (none : Option (_root_.CryptoGames.FSAEAD.Thm5.SpecialOps AD M C ProbComp))
      none i a e).run s = pure (none, s) := by
  have hk : _root_.CryptoGames.FSAEAD.Thm5.kind (hpIdeal N la)
      (none : Option (_root_.CryptoGames.FSAEAD.Thm5.SpecialOps AD M C ProbComp)) s.1 i =
      .ideal := by
    simp [_root_.CryptoGames.FSAEAD.Thm5.kind, hpIdeal, hc]
  simp [decIdx, getH, onH, hk]

theorem isCompromised_of_senderCorruptedAt_none
    (st : HState CK MK AD M C) (h : st.senderCorruptedAt = none) (i : ℕ) :
    st.isCompromised i = false := by
  simp [HState.isCompromised, h]

theorem genUpTo_preserves_meta [SampleableType MK] [SampleableType CK]
    (G : ℕ → _root_.PRGScheme CK (CK × MK)) (P : _root_.CryptoGames.FSAEAD.Thm5.Params) (i : ℕ)
    (s s' : HSt CK MK AD M C) (u : Unit)
    (hmem : (u, s') ∈ support (StateT.run (m := ProbComp) (genUpTo G P (DG G) i) s)) :
    s'.1.senderCorruptedAt = s.1.senderCorruptedAt ∧ s'.1.lastSentIdx = s.1.lastSentIdx ∧
    s'.1.ended = s.1.ended ∧ s'.1.inTransit = s.1.inTransit := by
  rcases mem_support_genUpTo G hmem with ⟨_, hks⟩
  rw [hks]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem receiveH_hpIdeal_props [SampleableType MK] [SampleableType CK]
    [DecidableEq AD] [DecidableEq C]
    (ae : AEADScheme MK (ℕ × AD) M C) (G : ℕ → PRGScheme CK (CK × MK))
    (maxSkip N : ℕ) (la : Bool) (hint : Option M) (a : AD) (c : ℕ × C)
    (s s' : HSt CK MK AD M C) {r : Option (ℕ × M)}
    (hmem : (r, s') ∈ support ((receiveH ae G maxSkip (hpIdeal N la) (DG G)
      (none : Option (_root_.CryptoGames.FSAEAD.Thm5.SpecialOps AD M C ProbComp)) hint a c).run s)) :
    s'.1.senderCorruptedAt = s.1.senderCorruptedAt ∧ s'.1.lastSentIdx = s.1.lastSentIdx ∧
    s'.1.ended = s.1.ended ∧ s'.1.inTransit = s.1.inTransit ∧
    (∀ i' m', r = some (i', m') →
      i' = c.1 ∧
      (hint = none → s.1.isCompromised i' = true ∧ ∃ c₀, s.1.senderCorruptedAt = some c₀ ∧ c₀ < i') ∧
      (∀ m₀, hint = some m₀ → m' = m₀)) := by
  rcases c with ⟨i, e⟩
  unfold receiveH at hmem
  simp only [StateT.run_bind, getH_run, pure_bind] at hmem
  have hdec_acc : ∀ s₀ m₁ (s₁ : HSt CK MK AD M C),
      s₀.1.senderCorruptedAt = s.1.senderCorruptedAt →
      (some m₁, s₁) ∈ support ((decIdx (m := ProbComp) ae (hpIdeal N la) none hint i a e).run s₀) →
      (hint = none → s.1.isCompromised i = true ∧ ∃ c₀, s.1.senderCorruptedAt = some c₀ ∧ c₀ < i) ∧
      (∀ m₀, hint = some m₀ → m₁ = m₀) := by
    intro s₀ m₁ s₁ hsc hd
    refine ⟨fun hhint => ?_, fun m₀ hhint => ?_⟩
    · subst hhint
      cases hc : s.1.isCompromised i with
      | false =>
        have hc₀ : s₀.1.isCompromised i = false := by simpa [HState.isCompromised, hsc] using hc
        rw [decIdx_hpIdeal_none ae N la i a e s₀ hc₀, support_pure, Set.mem_singleton_iff,
          Prod.ext_iff] at hd
        exact nomatch hd.1
      | true =>
        cases hsc' : s.1.senderCorruptedAt with
        | none => simp [HState.isCompromised, hsc'] at hc
        | some c₀ =>
          simp only [HState.isCompromised, hsc', decide_eq_true_eq] at hc
          exact ⟨rfl, c₀, rfl, hc⟩
    · subst hhint
      simp only [decIdx, StateT.run_pure, support_pure, Set.mem_singleton_iff,
        Prod.mk.injEq, Option.some.injEq] at hd
      exact hd.1
  split at hmem
  · rw [StateT.run_bind, MonadAttach.mem_support_bind] at hmem
    rcases hmem with ⟨⟨m?, s₁⟩, hd, hm⟩
    have hs₁ := (mem_support_decIdx ae hd).1
    cases m? with
    | none =>
      simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.ext_iff] at hm
      rcases hm with ⟨rfl, hs'1, _⟩
      rw [hs'1, hs₁]
      exact ⟨rfl, rfl, rfl, rfl, fun _ _ h => nomatch h⟩
    | some msg =>
      simp only [StateT.run_bind, modifyH_run, pure_bind, StateT.run_pure, support_pure,
        Set.mem_singleton_iff, Prod.ext_iff] at hm
      rcases hm with ⟨hr, hs'1, _⟩
      refine ⟨by rw [hs'1, hs₁], by rw [hs'1, hs₁], by rw [hs'1, hs₁], by rw [hs'1, hs₁],
        fun i' m' hEq => ?_⟩
      rw [hr] at hEq
      rcases Prod.mk.inj (Option.some.inj hEq) with ⟨rfl, rfl⟩
      exact ⟨rfl, hdec_acc s msg s₁ rfl hd⟩
  · split at hmem
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.ext_iff] at hmem
      rcases hmem with ⟨rfl, hs'1, _⟩
      rw [hs'1]
      exact ⟨rfl, rfl, rfl, rfl, fun _ _ h => nomatch h⟩
    · split at hmem
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.ext_iff] at hmem
        rcases hmem with ⟨rfl, hs'1, _⟩
        rw [hs'1]
        exact ⟨rfl, rfl, rfl, rfl, fun _ _ h => nomatch h⟩
      · rw [StateT.run_bind, MonadAttach.mem_support_bind] at hmem
        rcases hmem with ⟨⟨_, s₁⟩, hg, hmem⟩
        rcases genUpTo_preserves_meta G (hpIdeal N la) i s s₁ _ hg with ⟨h1, h2, h3, h4⟩
        rw [StateT.run_bind, MonadAttach.mem_support_bind] at hmem
        rcases hmem with ⟨⟨m?, s₂⟩, hd, hm⟩
        have hs₂ := (mem_support_decIdx ae hd).1
        cases m? with
        | none =>
          simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.ext_iff] at hm
          rcases hm with ⟨rfl, hs'1, _⟩
          rw [hs'1, hs₂]
          exact ⟨h1, h2, h3, h4, fun _ _ h => nomatch h⟩
        | some msg =>
          simp only [StateT.run_bind, modifyH_run, pure_bind, StateT.run_pure, support_pure,
            Set.mem_singleton_iff, Prod.ext_iff] at hm
          rcases hm with ⟨hr, hs'1, _⟩
          refine ⟨by rw [hs'1, hs₂, h1], by rw [hs'1, hs₂, h2], by rw [hs'1, hs₂, h3],
            by rw [hs'1, hs₂, h4], fun i' m' hEq => ?_⟩
          rw [hr] at hEq
          rcases Prod.mk.inj (Option.some.inj hEq) with ⟨rfl, rfl⟩
          exact ⟨rfl, hdec_acc s₁ msg s₂ h1 hd⟩

theorem injectH_hpIdeal_uncorr_not_accepted [SampleableType MK] [SampleableType CK]
    [DecidableEq AD] [DecidableEq M] [DecidableEq C]
    (ae : AEADScheme MK (ℕ × AD) M C) (G : ℕ → PRGScheme CK (CK × MK))
    (maxSkip N : ℕ) (la : Bool) (q : AD × (ℕ × C))
    (s s' : HSt CK MK AD M C) (hcorr : s.1.senderCorruptedAt = none)
    {res : Option (ReceiveResult M)}
    (hmem : (res, s') ∈ support ((injectH ae G maxSkip (hpIdeal N la) (DG G)
      (none : Option (_root_.CryptoGames.FSAEAD.Thm5.SpecialOps AD M C ProbComp)) q).run s)) :
    s'.1.senderCorruptedAt = none ∧ ∀ i mo', res ≠ some (.accepted i mo') := by
  unfold injectH at hmem
  simp only [StateT.run_bind, getH_run, pure_bind] at hmem
  split at hmem
  · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.ext_iff] at hmem
    rcases hmem with ⟨rfl, hs'1, _⟩
    exact ⟨by rw [hs'1, hcorr], fun _ _ h => nomatch h⟩
  · rw [StateT.run_bind, MonadAttach.mem_support_bind] at hmem
    rcases hmem with ⟨⟨r, s₁⟩, hr₁, hr₂⟩
    rcases receiveH_hpIdeal_props ae G maxSkip N la none q.1 q.2 s s₁ hr₁ with
      ⟨hcorr₁, _, _, _, hacc⟩
    cases r with
    | none =>
      simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.ext_iff] at hr₂
      rcases hr₂ with ⟨rfl, hs'1, _⟩
      exact ⟨by rw [hs'1, hcorr₁, hcorr], fun _ _ h => nomatch h⟩
    | some im =>
      rcases (hacc im.1 im.2 rfl).2.1 rfl with ⟨_, c₀, hc₀, _⟩
      rw [hcorr] at hc₀
      exact nomatch hc₀

theorem fsImpl_hpIdeal_true_step [SampleableType MK] [SampleableType CK]
    [DecidableEq AD] [DecidableEq M] [DecidableEq C]
    (ideal : ℕ × AD → ProbComp C) (ae : AEADScheme MK (ℕ × AD) M C)
    (G : ℕ → PRGScheme CK (CK × MK)) (maxSkip N : ℕ) (q : (fsSpec CK MK AD M C).Domain)
    (s s' : HSt CK MK AD M C) (hcorr : s.1.senderCorruptedAt = none)
    {r : (fsSpec CK MK AD M C).Range q}
    (hmem : (r, s') ∈ support ((fsImpl ideal ae G maxSkip (hpIdeal N true) q).run s)) :
    s'.1.senderCorruptedAt = none := by
  unfold fsImpl _root_.CryptoGames.FSAEAD.Thm5.oraclesWith at hmem
  rcases q with ((((q_tr | q_ch) | q_cs) | q_cr) | q_dl) | q_ij
  · change (r, s') ∈ support ((transmitHWith ideal ae G (hpIdeal N true) (DG G) none q_tr).run s) at hmem
    unfold transmitHWith at hmem
    simp only [StateT.run_bind, getH_run, pure_bind] at hmem
    split at hmem
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.ext_iff] at hmem
      rw [hmem.2.1, hcorr]
    · simp only [StateT.run_bind, MonadAttach.mem_support_bind, modifyH_run, pure_bind,
        StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.ext_iff] at hmem
      rcases hmem with ⟨⟨_, s₁⟩, h₁, ⟨_, s₂⟩, h₂, _, hs'1, _⟩
      rcases mem_support_genUpTo G h₁ with ⟨_, hks⟩
      rw [hs'1, mem_support_encIdx ideal ae h₂, hks, hcorr]
  · change (r, s') ∈ support ((challengeHWith ideal ae G (hpIdeal N true) (DG G) none q_ch).run s) at hmem
    unfold challengeHWith at hmem
    simp only [StateT.run_bind, getH_run, pure_bind] at hmem
    split at hmem
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.ext_iff] at hmem
      rw [hmem.2.1, hcorr]
    · simp only [StateT.run_bind, MonadAttach.mem_support_bind, modifyH_run, pure_bind,
        StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.ext_iff] at hmem
      rcases hmem with ⟨⟨_, s₁⟩, h₁, ⟨_, s₂⟩, h₂, _, hs'1, _⟩
      rcases mem_support_genUpTo G h₁ with ⟨_, hks⟩
      rw [hs'1, mem_support_encIdx ideal ae h₂, hks, hcorr]
  · change (r, s') ∈ support ((corruptSenderH G (hpIdeal N true) q_cs).run s) at hmem
    unfold corruptSenderH at hmem
    simp only [StateT.run_bind, getH_run, pure_bind] at hmem
    split at hmem
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.ext_iff] at hmem
      rw [hmem.2.1, hcorr]
    · simp only [_root_.CryptoVerification.E2E.Signed.SessionWire.hpIdeal_la, ↓reduceIte,
        StateT.run_bind, modifyH_run, pure_bind, StateT.run_pure, support_pure,
        Set.mem_singleton_iff, Prod.ext_iff] at hmem
      rw [hmem.2.1, hcorr]
  · change (r, s') ∈ support ((corruptReceiverH G (hpIdeal N true) q_cr).run s) at hmem
    unfold corruptReceiverH at hmem
    simp only [StateT.run_bind, getH_run, pure_bind] at hmem
    split at hmem
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.ext_iff] at hmem
      rw [hmem.2.1, hcorr]
    · simp only [_root_.CryptoVerification.E2E.Signed.SessionWire.hpIdeal_la, ↓reduceIte,
        StateT.run_bind, modifyH_run, pure_bind, StateT.run_pure, support_pure,
        Set.mem_singleton_iff, Prod.ext_iff] at hmem
      rw [hmem.2.1, hcorr]
  · change (r, s') ∈ support ((deliverH ae G maxSkip (hpIdeal N true) (DG G) none q_dl).run s) at hmem
    unfold deliverH at hmem
    simp only [StateT.run_bind, getH_run, pure_bind] at hmem
    split at hmem
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.ext_iff] at hmem
      rw [hmem.2.1, hcorr]
    · cases hfind : s.1.inTransit.find? (fun rec => rec.ad == q_dl.1 && rec.ct == q_dl.2) with
      | none =>
        simp only [hfind, StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.ext_iff] at hmem
        rw [hmem.2.1, hcorr]
      | some rec =>
        simp only [hfind, StateT.run_bind, MonadAttach.mem_support_bind] at hmem
        rcases hmem with ⟨⟨ro, s₁⟩, hr₁, hr₂⟩
        have hcorr₁ := (receiveH_hpIdeal_props ae G maxSkip N true (some rec.msg) q_dl.1 q_dl.2 s s₁ hr₁).1
        cases ro <;>
          simp only [StateT.run_bind, modifyH_run, pure_bind, StateT.run_pure, support_pure,
            Set.mem_singleton_iff, Prod.ext_iff, HState.removeFromTransit] at hr₂ <;>
          (rw [hr₂.2.1]; exact hcorr₁.trans hcorr)
  · change (r, s') ∈ support ((injectH ae G maxSkip (hpIdeal N true) (DG G) none q_ij).run s) at hmem
    exact (injectH_hpIdeal_uncorr_not_accepted ae G maxSkip N true q_ij s s' hcorr hmem).1

theorem injectH_hpIdeal_false_step_spec [SampleableType MK] [SampleableType CK]
    [DecidableEq AD] [DecidableEq M] [DecidableEq C]
    (ae : AEADScheme MK (ℕ × AD) M C) (G : ℕ → _root_.PRGScheme CK (CK × MK)) (maxSkip N : ℕ)
    (q : AD × (ℕ × C)) (s s' : HSt CK MK AD M C) (res : Option (ReceiveResult M))
    (hmem : (res, s') ∈ support (StateT.run (m := ProbComp)
      (injectH ae G maxSkip (hpIdeal N false) (DG G) none q) s)) :
    s'.1.senderCorruptedAt = s.1.senderCorruptedAt ∧ s'.1.lastSentIdx = s.1.lastSentIdx ∧
    s'.1.ended = s.1.ended ∧ (∀ r' ∈ s'.1.inTransit, r' ∈ s.1.inTransit) ∧
    (∀ i' mo', res = some (.accepted i' mo') → i' = q.2.1 ∧ s.1.isCompromised i' = true) ∧
    ((∀ i' mo', res ≠ some (.accepted i' mo')) → s'.1.inTransit = s.1.inTransit) := by
  unfold injectH at hmem
  simp only [StateT.run_bind, getH_run, pure_bind] at hmem
  split_ifs at hmem
  · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, rfl, fun _ h => h, fun _ _ h => (by cases h), fun _ => rfl⟩
  · rw [StateT.run_bind, MonadAttach.mem_support_bind] at hmem
    rcases hmem with ⟨⟨ro, s₁⟩, hro, hs'⟩
    rcases receiveH_hpIdeal_props ae G maxSkip N false none q.1 q.2 s s₁ hro with
      ⟨h1, h2, h3, h4, hacc⟩
    cases ro with
    | none =>
      simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hs'
      rcases hs' with ⟨rfl, rfl⟩
      exact ⟨h1, h2, h3, fun _ h => h4 ▸ h, fun _ _ h => (by cases h), fun _ => h4⟩
    | some im =>
      rcases hacc im.1 im.2 rfl with ⟨him1, him2, _⟩
      simp only [hpIdeal, Bool.false_and, Bool.or_false, StateT.run_bind, modifyH_run,
        StateT.run_pure, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff,
        Prod.mk.injEq, HState.removeFromTransit] at hs'
      rcases hs' with ⟨_, rfl, rfl, rfl⟩
      refine ⟨h1, h2, h3, fun r' hr' => h4 ▸ (List.mem_filter.mp hr').1,
        fun i₀ _ ha => ?_, fun hn => (hn im.1 (some im.2) rfl).elim⟩
      rcases Option.some.inj ha with ha'
      injection ha' with hi₀ _
      exact ⟨hi₀ ▸ him1, hi₀ ▸ (him2 rfl).1⟩

theorem deliverH_hpIdeal_false_step_spec [SampleableType MK] [SampleableType CK]
    [DecidableEq AD] [DecidableEq M] [DecidableEq C]
    (ae : AEADScheme MK (ℕ × AD) M C) (G : ℕ → _root_.PRGScheme CK (CK × MK)) (maxSkip N : ℕ)
    (q : AD × (ℕ × C)) (s s' : HSt CK MK AD M C) (res : Option (ReceiveResult M))
    (hct_idx : ∀ r ∈ s.1.inTransit, r.ct.1 = r.idx)
    (hmem : (res, s') ∈ support (StateT.run (m := ProbComp)
      (deliverH ae G maxSkip (hpIdeal N false) (DG G) none q) s)) :
    (res = none ∧ s' = s) ∨
    ∃ r_fs ∈ s.1.inTransit,
      r_fs.ad = q.1 ∧ r_fs.ct = q.2 ∧ s'.1.senderCorruptedAt = s.1.senderCorruptedAt ∧
      s'.1.lastSentIdx = s.1.lastSentIdx ∧ s'.1.ended = s.1.ended ∧
      ((res = some .rejected ∧ s'.1.inTransit = s.1.inTransit) ∨
       (∃ mo', res = some (.accepted r_fs.idx mo') ∧
         s'.1.inTransit = s.1.inTransit.filter (·.idx != r_fs.idx))) := by
  unfold deliverH at hmem
  simp only [StateT.run_bind, getH_run, pure_bind] at hmem
  split_ifs at hmem
  · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    exact Or.inl hmem
  · cases hfind : s.1.inTransit.find? (fun r => r.ad == q.1 && r.ct == q.2) with
    | none =>
      simp only [hfind, StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
      exact Or.inl hmem
    | some r_fs =>
      have hr_mem := List.mem_of_find?_eq_some hfind
      have hr_pred := List.find?_some hfind
      simp only [Bool.and_eq_true, beq_iff_eq] at hr_pred
      simp only [hfind, StateT.run_bind, MonadAttach.mem_support_bind] at hmem
      rcases hmem with ⟨⟨ro, s₁⟩, hro, hs'⟩
      have hidx_eq : q.2.1 = r_fs.idx := by rw [← hr_pred.2, hct_idx r_fs hr_mem]
      rcases receiveH_hpIdeal_props ae G maxSkip N false (some r_fs.msg) q.1 q.2 s s₁ hro with
        ⟨h1, h2, h3, h4, hacc⟩
      refine Or.inr ⟨r_fs, hr_mem, hr_pred.1, hr_pred.2, ?_⟩
      cases ro with
      | none =>
        simp only [StateT.run_bind, modifyH_run, StateT.run_pure, MonadAttach.mem_support_bind,
          support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hs'
        rcases hs' with ⟨_, rfl, rfl, rfl⟩
        exact ⟨h1, h2, h3, Or.inl ⟨rfl, h4⟩⟩
      | some im =>
        have hi := (hacc im.1 im.2 rfl).1.trans hidx_eq
        simp only [StateT.run_bind, modifyH_run, StateT.run_pure, MonadAttach.mem_support_bind,
          support_pure, Set.mem_singleton_iff, Prod.mk.injEq, HState.removeFromTransit] at hs'
        rcases hs' with ⟨_, rfl, rfl, rfl⟩
        exact ⟨h1, h2, h3, Or.inr ⟨_, by rw [hi], by rw [hi, h4]⟩⟩

theorem transmitHWith_hpIdeal_false_step_spec [SampleableType MK] [SampleableType CK]
    [DecidableEq AD] [DecidableEq M] [DecidableEq C]
    (ideal : ℕ × AD → ProbComp C) (ae : AEADScheme MK (ℕ × AD) M C)
    (G : ℕ → _root_.PRGScheme CK (CK × MK)) (N : ℕ)
    (q : AD × M) (s s' : HSt CK MK AD M C) (res : Option (ℕ × C)) (hend : s.1.ended = false)
    (hmem : (res, s') ∈ support (StateT.run (m := ProbComp)
      (transmitHWith ideal ae G (hpIdeal N false) (DG G) none q) s)) :
    ∃ rawCt, res = some (s.1.lastSentIdx + 1, rawCt) ∧ s'.1.ended = false ∧
      s'.1.senderCorruptedAt = s.1.senderCorruptedAt ∧ s'.1.lastSentIdx = s.1.lastSentIdx + 1 ∧
      s'.1.inTransit = ⟨s.1.lastSentIdx + 1, q.1, q.2, (s.1.lastSentIdx + 1, rawCt)⟩ :: s.1.inTransit := by
  unfold transmitHWith at hmem
  simp only [StateT.run_bind, getH_run, pure_bind, hend, Bool.false_eq_true, ↓reduceIte,
    MonadAttach.mem_support_bind] at hmem
  rcases hmem with ⟨⟨_, s₁⟩, hgen, ⟨rawCt, s₂⟩, henc, hfin⟩
  rcases genUpTo_preserves_meta G (hpIdeal N false) (s.1.lastSentIdx + 1) s s₁ _ hgen with
    ⟨h1, _, h3, h4⟩
  rcases mem_support_encIdx ideal ae henc with rfl
  simp only [modifyH_run, StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hfin
  rcases hfin with ⟨_, rfl, rfl, rfl⟩
  exact ⟨rawCt, rfl, h3.trans hend, h1, rfl, by rw [h4]⟩

theorem corruptSenderH_hpIdeal_false_step_spec [SampleableType MK] [SampleableType CK]
    [DecidableEq AD] [DecidableEq M] [DecidableEq C]
    (G : ℕ → _root_.PRGScheme CK (CK × MK)) (N : ℕ)
    (s s' : HSt CK MK AD M C) (res : Option (RatchetSenderState CK)) (hend : s.1.ended = false)
    (hmem : (res, s') ∈ support (StateT.run (m := ProbComp)
      (corruptSenderH G (hpIdeal N false) ()) s)) :
    res.isSome = true ∧ s'.1.ended = false ∧
    s'.1.senderCorruptedAt = some (s.1.senderCorruptedAt.getD s.1.lastSentIdx) ∧
    s'.1.lastSentIdx = s.1.lastSentIdx ∧ s'.1.inTransit = s.1.inTransit := by
  unfold corruptSenderH at hmem
  simp only [StateT.run_bind, getH_run, pure_bind, hend, hpIdeal, Bool.false_eq_true, ↓reduceIte,
    MonadAttach.mem_support_bind] at hmem
  rcases hmem with ⟨⟨_, s₁⟩, hsk, hfin⟩
  have hsk_pres : s₁.1 = s.1 := mem_support_senderKey G hsk
  simp only [modifyH_run, StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hfin
  rcases hfin with ⟨_, rfl, rfl, rfl⟩
  simp [hsk_pres, hend]

end IdealHStSteps

/-! ## 3. Shared `SessStInv` / `IdleSessInv` & Pure GameState Helpers -/

section SharedSessionInvs

theorem healedBy_of_leak {St Msg C : Type} (g : GameState St Msg C) (l Δ t : ℕ)
    (hh : healedBy (g.leak l).tL Δ t = true) :
    healedBy g.tL Δ t = true := by
  cases htL : g.tL with
  | none => rfl
  | some _ =>
    simp only [GameState.leak, maxOpt, htL, healedBy, decide_eq_true_eq] at hh ⊢
    omega

theorem tL_mem_of_leak {St Msg C : Type} {g : GameState St Msg C} (l : ℕ) :
    ∀ cur, (g.leak l).tL = some cur → cur ∈ (g.leak l).leaks := by
  intro cur hcur
  simp only [GameState.leak, Option.some.injEq] at hcur ⊢
  subst hcur
  exact List.mem_cons_self

theorem healedBy_of_safeInj_next {St Msg C : Type} {g : GameState St Msg C} {Δcka : ℕ} {P : Party}
    (hsafe : g.safeInj (2 + Δcka) = true) :
    healedBy g.tL (2 + Δcka) (g.epoch P + 1) = true := by
  cases htL : g.tL with
  | none => rfl
  | some _ =>
    unfold GameState.safeInj healedBy at hsafe
    unfold healedBy
    rw [htL] at hsafe
    rw [decide_eq_true_eq] at hsafe ⊢
    cases P <;> simp at hsafe <;> omega

theorem inTransit_isSome_of_mem {St Msg C : Type} [DecidableEq C]
    {g : GameState St Msg C} {P : Party} {c : C} {r : Record Msg C}
    (hr : r ∈ g.trans) (hs : r.pos.sender = P) (hct : r.ct = c) :
    (g.inTransit P c).isSome = true := by
  unfold GameState.inTransit
  rw [Option.isSome_iff_ne_none]
  intro hfn
  have := List.find?_eq_none.mp hfn r hr
  simp [hs, hct] at this

/-- Unused/idle router session invariant (shared across Paper, Shifted, and Bucket proofs). -/
abbrev IdleSessInv {Pt : Type} {ℓ : ℕ} (st : IdealHSt Pt ℓ) : Prop :=
  st.1.ended = false ∧ st.1.senderCorruptedAt = none ∧
  st.1.inTransit = [] ∧ st.1.lastSentIdx = 0

/-- Active target-epoch router session invariant (shared across Paper, Shifted, and Bucket proofs). -/
abbrev SessStInv {Pt St : Type} {ℓ : ℕ} (Δcka t : ℕ)
    (g : GameState St (MsgPub ℓ) (Fig8C Pt)) (st : IdealHSt Pt ℓ) : Prop :=
  st.1.ended = false ∧
  (∀ r_fs ∈ st.1.inTransit, r_fs.ct.1 = r_fs.idx ∧ r_fs.idx ≤ st.1.lastSentIdx) ∧
  (∀ r ∈ g.trans, r.pos.epoch = t → r.pos.idx ≤ st.1.lastSentIdx) ∧
  (healedBy g.tL (2 + Δcka) t = true →
    st.1.senderCorruptedAt = none ∧
    ∀ r_fs ∈ st.1.inTransit,
      ∃ m, ⟨⟨Party.senderOf t, t, r_fs.idx⟩, m, (r_fs.ad.1, r_fs.ct)⟩ ∈ g.trans) ∧
  (∀ r ∈ g.trans, r.pos.epoch = t → r.pos ∉ g.comp →
    st.1.isCompromised r.pos.idx = false ∧
    ∀ r_fs ∈ st.1.inTransit, r_fs.idx = r.pos.idx → (r_fs.ad.1, r_fs.ct) = r.ct)

theorem SessStInv.of_idle {Pt St : Type} {ℓ : ℕ} {Δcka t : ℕ}
    {g : GameState St (MsgPub ℓ) (Fig8C Pt)} {st : IdealHSt Pt ℓ}
    (hidle : IdleSessInv st) (hno_t : ∀ r ∈ g.trans, r.pos.epoch ≠ t) :
    SessStInv Δcka t g st :=
  ⟨hidle.1, by simp [hidle.2.2.1], fun r hr hep => (hno_t r hr hep).elim,
    fun _ => ⟨hidle.2.1, by simp [hidle.2.2.1]⟩, fun r hr hep _ => (hno_t r hr hep).elim⟩

theorem IdleSessInv.of_hInit {Pt : Type} {ℓ : ℕ} (b : Bool) :
    IdleSessInv (Pt := Pt) (ℓ := ℓ) (hInit b .unknown) :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem SessStInv.of_meta_eq {Pt St : Type} {ℓ : ℕ} {Δcka t : ℕ}
    {g : GameState St (MsgPub ℓ) (Fig8C Pt)} {st₀ st' : IdealHSt Pt ℓ}
    (h : SessStInv Δcka t g st₀)
    (hsc : st'.1.senderCorruptedAt = st₀.1.senderCorruptedAt)
    (hls : st'.1.lastSentIdx = st₀.1.lastSentIdx)
    (hend : st'.1.ended = st₀.1.ended)
    (hit : st'.1.inTransit = st₀.1.inTransit) :
    SessStInv Δcka t g st' := by
  dsimp only [SessStInv]
  rw [hsc, hls, hend, hit]
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun r hr hep hnc => ?_⟩
  rcases h.2.2.2.2 r hr hep hnc with ⟨hc_f, hct_m⟩
  exact ⟨by simpa [HState.isCompromised, hsc] using hc_f, hct_m⟩

theorem SessStInv.of_corruptSender {Pt St : Type} {ℓ : ℕ} {Δcka t : ℕ}
    {g g' : GameState St (MsgPub ℓ) (Fig8C Pt)} {st₀ st₁ : IdealHSt Pt ℓ}
    (h : SessStInv Δcka t g st₀)
    (htr : g'.trans = g.trans) (hcp : ∀ p ∈ g.comp, p ∈ g'.comp)
    (hnot_heal : healedBy g'.tL (2 + Δcka) t = false)
    (hend₁ : st₁.1.ended = false)
    (hsc₁ : st₁.1.senderCorruptedAt = some (st₀.1.senderCorruptedAt.getD st₀.1.lastSentIdx))
    (hls₁ : st₁.1.lastSentIdx = st₀.1.lastSentIdx)
    (hit₁ : st₁.1.inTransit = st₀.1.inTransit) :
    SessStInv Δcka t g' st₁ := by
  refine ⟨hend₁, fun r_fs hr_fs => by rw [hit₁] at hr_fs; rw [hls₁]; exact h.2.1 r_fs hr_fs,
    fun r hr hep => hls₁ ▸ h.2.2.1 r (htr ▸ hr) hep,
    fun hh => Bool.noConfusion (hnot_heal.symm.trans hh), fun r hr hep hnc => ?_⟩
  rcases h.2.2.2.2 r (htr ▸ hr) hep (fun hc => hnc (hcp _ hc)) with ⟨hc_f, hct_m⟩
  have hle_ls := h.2.2.1 r (htr ▸ hr) hep
  refine ⟨?_, fun r_fs hr_fs => hct_m r_fs (hit₁ ▸ hr_fs)⟩
  cases hsc0 : st₀.1.senderCorruptedAt with
  | none => simp [HState.isCompromised, hsc₁, hsc0, Nat.not_lt.mpr hle_ls]
  | some _ => simpa [HState.isCompromised, hsc₁, hsc0] using hc_f

theorem SessStInv.of_transmit_record {Pt St : Type} {ℓ : ℕ} [DecidableEq Pt]
    {Δcka t : ℕ} {s₁ : GameState St (MsgPub ℓ) (Fig8C Pt)}
    {hdr : Header Pt} {pm : MsgPub ℓ} {rawCt : LibsignalCiphertextWithSalt32}
    {st₁ st₂ : IdealHSt Pt ℓ}
    (h : SessStInv Δcka t s₁ st₁) (hep_s₁ : s₁.epoch (Party.senderOf t) = t)
    (hls₁ : st₁.1.lastSentIdx = s₁.idx (Party.senderOf t))
    (hend₂ : st₂.1.ended = false)
    (hsc₂ : st₂.1.senderCorruptedAt = st₁.1.senderCorruptedAt)
    (hls₂ : st₂.1.lastSentIdx = st₁.1.lastSentIdx + 1)
    (hit₂ : st₂.1.inTransit =
      ⟨st₁.1.lastSentIdx + 1, (hdr, pm.1), pm.2, (st₁.1.lastSentIdx + 1, rawCt)⟩ :: st₁.1.inTransit)
    (st' : St) :
    SessStInv Δcka t
      (s₁.record (2 + Δcka) (Party.senderOf t) st'
        ⟨⟨Party.senderOf t, t, s₁.idx (Party.senderOf t) + 1⟩, pm,
          (hdr, (s₁.idx (Party.senderOf t) + 1, rawCt))⟩ false) st₂ := by
  refine ⟨hend₂, ?_, ?_, ?_, ?_⟩
  · intro r_fs hr_fs
    rw [hit₂, List.mem_cons] at hr_fs
    rcases hr_fs with rfl | hr_old
    · exact ⟨rfl, by rw [hls₂]⟩
    · rcases h.2.1 r_fs hr_old with ⟨h1, h2⟩
      exact ⟨h1, by rw [hls₂]; omega⟩
  · intro r hr hep
    simp only [GameState.record, List.mem_cons] at hr
    rcases hr with rfl | hr_old
    · rw [hls₂, hls₁]
    · have := h.2.2.1 r hr_old hep
      rw [hls₂]
      omega
  · intro hheal_g'
    rcases h.2.2.2.1 hheal_g' with ⟨hsc₁, htr₁⟩
    refine ⟨hsc₂.trans hsc₁, fun r_fs hr_fs => ?_⟩
    rw [hit₂, List.mem_cons] at hr_fs
    rcases hr_fs with rfl | hr_old
    · exact ⟨pm, by simp [GameState.record, hls₁]⟩
    · rcases htr₁ r_fs hr_old with ⟨m0, hm0⟩
      exact ⟨m0, by simp [GameState.record, hm0]⟩
  · intro r hr hep hnc
    simp only [GameState.record, List.mem_cons] at hr
    rcases hr with rfl | hr_old
    · have hsafe : s₁.safeCh (2 + Δcka) (Party.senderOf t) = true := by
        by_contra hns
        simp only [Bool.not_eq_true] at hns
        simp [GameState.record, hns] at hnc
      have hsc₁ := (h.2.2.2.1 (by simpa [GameState.safeCh, hep_s₁] using hsafe)).1
      refine ⟨isCompromised_of_senderCorruptedAt_none st₂.1 (hsc₂.trans hsc₁) _,
        fun r_fs hr_fs hidx_eq => ?_⟩
      rw [hit₂, List.mem_cons] at hr_fs
      rcases hr_fs with rfl | hr_old
      · simp [hls₁]
      · have := (h.2.1 r_fs hr_old).2
        simp only [hls₁] at this hidx_eq
        omega
    · have hnc_s₁ : r.pos ∉ s₁.comp := fun hc =>
        hnc (by simp only [GameState.record]; split_ifs <;> simp [hc])
      rcases h.2.2.2.2 r hr_old hep hnc_s₁ with ⟨hc_false, hct_match⟩
      refine ⟨by simpa [HState.isCompromised, hsc₂] using hc_false, fun r_fs hr_fs hidx_eq => ?_⟩
      rw [hit₂, List.mem_cons] at hr_fs
      rcases hr_fs with rfl | hr_fs_old
      · have := h.2.2.1 r hr_old hep
        simp only at hidx_eq
        omega
      · exact hct_match r_fs hr_fs_old hidx_eq

theorem SessStInv.of_record_ne {Pt St : Type} {ℓ : ℕ} {Δcka t : ℕ}
    {g s₁ : GameState St (MsgPub ℓ) (Fig8C Pt)} {st : IdealHSt Pt ℓ}
    {P : Party} {st' : St} {rec : Record (MsgPub ℓ) (Fig8C Pt)} {ch : Bool}
    (h : SessStInv Δcka t g st) (hne : rec.pos.epoch ≠ t)
    (htr : s₁.trans = g.trans) (hcp : s₁.comp = g.comp)
    (hheal : healedBy s₁.tL (2 + Δcka) t = true → healedBy g.tL (2 + Δcka) t = true) :
    SessStInv Δcka t (s₁.record (2 + Δcka) P st' rec ch) st := by
  refine ⟨h.1, h.2.1, ?_, ?_, ?_⟩
  · intro r hr hep
    simp only [GameState.record, List.mem_cons] at hr
    rcases hr with rfl | hr_old
    · exact (hne hep).elim
    · exact h.2.2.1 r (htr ▸ hr_old) hep
  · intro hh
    rcases h.2.2.2.1 (hheal hh) with ⟨hsc0, htr0⟩
    refine ⟨hsc0, fun r_fs hr_fs => ?_⟩
    rcases htr0 r_fs hr_fs with ⟨m0, hm0⟩
    exact ⟨m0, by simp [GameState.record, htr, hm0]⟩
  · intro r hr hep hnc
    simp only [GameState.record, List.mem_cons] at hr
    rcases hr with rfl | hr_old
    · exact (hne hep).elim
    · exact h.2.2.2.2 r (htr ▸ hr_old) hep
        (fun hc => hnc (by simp only [GameState.record, hcp]; split_ifs <;> simp [hc]))

theorem SessStInv.of_accept_ne {Pt St : Type} {ℓ : ℕ} {Δcka t : ℕ}
    {g : GameState St (MsgPub ℓ) (Fig8C Pt)} {st : IdealHSt Pt ℓ}
    {P : Party} {st' : St} {pos : Pos}
    (h : SessStInv Δcka t g st) (hne : pos.epoch ≠ t) :
    SessStInv Δcka t (g.accept P st' pos) st := by
  refine ⟨h.1, h.2.1,
    fun r hr hep => h.2.2.1 r (List.mem_filter.mp hr).1 hep,
    fun hh => let ⟨hsc0, htr0⟩ := h.2.2.2.1 hh
      ⟨hsc0, fun r_fs hr_fs => let ⟨m0, hm0⟩ := htr0 r_fs hr_fs
        ⟨m0, by
          have hne_pos : (⟨Party.senderOf t, t, r_fs.idx⟩ : Pos) ≠ pos :=
            fun hp => hne (by rw [← hp])
          simp [GameState.accept, GameState.delete, hm0, hne_pos]⟩⟩,
    fun r hr hep hnc => by
      simp only [GameState.accept, GameState.delete, List.mem_filter, bne_iff_ne] at hr
      exact h.2.2.2.2 r hr.1 hep (fun hc => hnc (by simp [GameState.accept, GameState.delete, hc, hr.2]))⟩

theorem SessStInv.of_leak_comp {Pt St : Type} {ℓ : ℕ} {Δcka t : ℕ}
    {g g' : GameState St (MsgPub ℓ) (Fig8C Pt)} {st : IdealHSt Pt ℓ}
    (h : SessStInv Δcka t g st) (htr : g'.trans = g.trans)
    (hcp : ∀ p ∈ g.comp, p ∈ g'.comp)
    (hheal : healedBy g'.tL (2 + Δcka) t = true → healedBy g.tL (2 + Δcka) t = true) :
    SessStInv Δcka t g' st :=
  ⟨h.1, h.2.1, fun r hr hep => h.2.2.1 r (htr ▸ hr) hep,
    fun hh => let ⟨hsc0, htr0⟩ := h.2.2.2.1 (hheal hh)
      ⟨hsc0, fun r_fs hr_fs => by simpa only [htr] using htr0 r_fs hr_fs⟩,
    fun r hr hep hnc => h.2.2.2.2 r (htr ▸ hr) hep (fun hc => hnc (hcp _ hc))⟩

end SharedSessionInvs

/-! ## 4. Ideal Pub Runner, `PubLaSafe`, `CoinOnly`, & Lift Support Bridges -/

theorem evalDist_fst_eq_zero_of_support_false {β : Type} {m : ProbComp (Bool × β)}
    (h : ∀ z ∈ support m, z.1 = false) : 𝒟[Prod.fst <$> m] {true} = 0 := by
  rw [map_eq_bind_pure_comp]
  exact evalDist_bind_eq_zero m (fun z => pure z.1) fun z hz => by simp [h z hz]

theorem multiSessEndWinProb_eq_zero_of_hpIdeal_gen {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (B qR : ℕ) (AdvPub : Bool → MultiSessPubFsAdv Pt ℓ) (la : Bool)
    (hqb : ∀ la' s, (AdvPub la').IsQueryBoundP (fun t => sessQueryAt s t = true) B)
    (hqR : B ≤ qR)
    (hsupp : ∀ z ∈ support
      ((simulateQ (sessLift (lazyInit fsInit (fsImpl
          (lIdeal C protoSignalCodec ℓ encT) (lAeadR C protoSignalCodec ℓ encT idOf)
          (lChainPRG C.F) maxForwardJumps (hpIdeal (authHopCutoff maxForwardJumps qR la) la))))
        (multiSessPubToAD protoSignalCodec (AdvPub la))).run (fun _ => none)), z.1 = false) :
    multiSessEndWinProb C ℓ encT idOf qR
      (fun la' => multiSessPubToAD protoSignalCodec (AdvPub la')) la = 0 := by
  unfold multiSessEndWinProb
  dsimp only
  have hqbAd : ∀ s, (multiSessPubToAD protoSignalCodec (AdvPub la)).IsQueryBoundP
      (fun t => sessQueryAt s t = true) B :=
    fun s => multiSessPubToAD_isQueryBoundP_sessQueryAt protoSignalCodec (AdvPub la) s B (hqb la s)
  cases la with
  | false =>
    rw [(allSessions_hp_eq_hpIdeal_main (lIdeal C protoSignalCodec ℓ encT)
      (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) maxForwardJumps
      (multiSessPubToAD protoSignalCodec (AdvPub false)) (fun _ => B) hqbAd
      (fun _ => by simpa [authHopCutoff] using hqR)).1]
    exact evalDist_fst_eq_zero_of_support_false hsupp
  | true =>
    rw [(allSessions_hp_eq_hpIdeal_la (lIdeal C protoSignalCodec ℓ encT)
      (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) maxForwardJumps
      (multiSessPubToAD protoSignalCodec (AdvPub true)) (fun _ => B) hqbAd
      (fun _ => by simp only [authHopCutoff, ↓reduceIte]; omega)).1]
    exact evalDist_fst_eq_zero_of_support_false hsupp

theorem multiSessEndWinProb_eq_zero_of_hpIdeal {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (q qR : ℕ) (AdvPub : Bool → MultiSessPubFsAdv Pt ℓ) (la : Bool)
    (hqb : ∀ la' s, (AdvPub la').IsQueryBoundP (fun t => sessQueryAt s t = true) (2 * q))
    (hqR : 2 * q ≤ qR)
    (hsupp : ∀ z ∈ support
      ((simulateQ (sessLift (lazyInit fsInit (fsImpl
          (lIdeal C protoSignalCodec ℓ encT) (lAeadR C protoSignalCodec ℓ encT idOf)
          (lChainPRG C.F) maxForwardJumps (hpIdeal (authHopCutoff maxForwardJumps qR la) la))))
        (multiSessPubToAD protoSignalCodec (AdvPub la))).run (fun _ => none)), z.1 = false) :
    multiSessEndWinProb C ℓ encT idOf qR
      (fun la' => multiSessPubToAD protoSignalCodec (AdvPub la')) la = 0 :=
  multiSessEndWinProb_eq_zero_of_hpIdeal_gen C ℓ encT idOf (2 * q) qR AdvPub la hqb hqR hsupp

section IdealPubRunner

@[expose] def pubMultiTag {Pt : Type} {ℓ : ℕ} (s : ℕ) : QueryImpl
    (unifSpec + FSAdSpec Pt ℓ) (OracleComp (unifSpec + multiSessSpec (FSAdSpec Pt ℓ)))
  | .inl n => query (spec := unifSpec + multiSessSpec (FSAdSpec Pt ℓ)) (.inl n)
  | .inr q => query (spec := unifSpec + multiSessSpec (FSAdSpec Pt ℓ)) (.inr ⟨s, q⟩)

@[expose] def pubMultiImpl {Pt : Type} {ℓ : ℕ} : QueryImpl (PubMultiSpec Pt ℓ)
    (StateT (ℕ → Bool) (OracleComp (unifSpec + multiSessSpec (FSAdSpec Pt ℓ))))
  | .inl n => StateT.lift (query (spec := unifSpec + multiSessSpec (FSAdSpec Pt ℓ)) (.inl n))
  | .inr ⟨s, q⟩ => StateT.mk fun st => do
      let r ← simulateQ (pubMultiTag s)
        ((_root_.CryptoGames.FSAEAD.pubRedImpl (SS := SS256) (RS := RS256)
          (AD := Header Pt) (M := Plain ℓ)
          (fun c : CT32 => lPubOf protoSignalCodec c.2) (.inr q)).run (st s))
      return (r.1, Function.update st s r.2)

abbrev idealSessImpl {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (N : ℕ) (la : Bool) :=
  sessLift (lazyInit fsInit (fsImpl (lIdeal C protoSignalCodec ℓ encT)
    (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) maxForwardJumps (hpIdeal N la)))

abbrev idealLazyImpl {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (N : ℕ) (la : Bool) :=
  lazyInit fsInit (fsImpl (lIdeal C protoSignalCodec ℓ encT)
    (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) maxForwardJumps (hpIdeal N la))

abbrev runPubIdeal {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (N : ℕ) (la : Bool)
    {α : Type} (x : OracleComp (PubMultiSpec Pt ℓ) α)
    (rc : ℕ → Bool) (σ : ℕ → Option (IdealHSt Pt ℓ)) :
    ProbComp ((α × (ℕ → Bool)) × (ℕ → Option (IdealHSt Pt ℓ))) :=
  (simulateQ (idealSessImpl C ℓ encT idOf N la) ((simulateQ pubMultiImpl x).run rc)).run σ

theorem lift_inr_query_eq {ι₁ ι₂ : Type} {s₁ : OracleSpec.{0, 0} ι₁} {s₂ : OracleSpec.{0, 0} ι₂}
    (q₀ : s₂.Domain) :
    (liftM (OracleSpec.query q₀) : OracleComp (s₁ + s₂) (s₂.Range q₀)) =
      liftM (OracleSpec.query (spec := s₁ + s₂) (Sum.inr q₀)) := rfl

theorem lift_inl_query_eq {ι₁ ι₂ : Type} {s₁ : OracleSpec.{0, 0} ι₁} {s₂ : OracleSpec.{0, 0} ι₂}
    (q₀ : s₁.Domain) :
    (liftM (OracleSpec.query q₀) : OracleComp (s₁ + s₂) (s₁.Range q₀)) =
      query (spec := s₁ + s₂) (Sum.inl q₀) := by rw [query_eq_liftM]; rfl

theorem liftFSMulti_run_query_eq {Pt Sig K I : Type} {ℓ : ℕ} (sIdx : ℕ)
    (q₀ : (FSPubSpec Pt ℓ).Domain) (h : FSMultiState Pt Sig K I CT32) :
    ((liftFSMulti (SS := SS256) (RS := RS256) (T := Pt) (M := MsgPub ℓ) (E := CT32)
      sIdx (liftM (OracleSpec.query q₀))).run h) =
    (query (spec := PubMultiSpec Pt ℓ) (Sum.inr ⟨sIdx, q₀⟩) >>= fun a => pure (a, h)) := by
  rw [lift_inr_query_eq]
  simp [liftFSMulti, StateT.run_lift]

theorem liftFSMultiDFBucket_run_query_eq {Pt Sig K I : Type} {ℓ : ℕ} (sIdx : ℕ)
    (q₀ : (FSPubSpec Pt ℓ).Domain) (h : FSMultiDFBucketState Pt Sig K I CT32) :
    ((liftFSMultiDFBucket (SS := SS256) (RS := RS256) (T := Pt) (M := MsgPub ℓ) (E := CT32)
      sIdx (liftM (OracleSpec.query q₀))).run h) =
    (query (spec := PubMultiSpec Pt ℓ) (Sum.inr ⟨sIdx, q₀⟩) >>= fun a => pure (a, h)) := by
  rw [lift_inr_query_eq]
  simp [liftFSMultiDFBucket, StateT.run_lift]

theorem liftH_run_eq {ι : Type} {tspec : OracleSpec.{0, 0} ι} {Vγ T VR VSg VRg M E HS α : Type}
    (x : HM tspec HS α) (es : EState (VP Vγ T VR VSg VRg) M (Header T × E) HS) :
    (liftH x).run es = (x.run es.h >>= fun p => pure (p.1, { es with h := p.2 })) := rfl

theorem runPubIdeal_bind_support_false {Pt α β : Type} [DecidableEq Pt]
    {C : Crypto} {ℓ : ℕ} {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {N : ℕ}
    (x : OracleComp (PubMultiSpec Pt ℓ) α) (f : α → OracleComp (PubMultiSpec Pt ℓ) β)
    (rc : ℕ → Bool) (σ : ℕ → Option (IdealHSt Pt ℓ))
    {w : (β × (ℕ → Bool)) × (ℕ → Option (IdealHSt Pt ℓ))}
    (hw : w ∈ support (runPubIdeal C ℓ encT idOf N false (x >>= f) rc σ)) :
    ∃ z ∈ support (runPubIdeal C ℓ encT idOf N false x rc σ),
      w ∈ support (runPubIdeal C ℓ encT idOf N false (f z.1.1) z.1.2 z.2) := by
  simpa only [runPubIdeal, simulateQ_bind, StateT.run_bind, MonadAttach.mem_support_bind] using hw

theorem runPubIdeal_liftH_bind_support {Pt Vγ T VR VSg VRg M E HS α β : Type} [DecidableEq Pt]
    {C : Crypto} {ℓ : ℕ} {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {N : ℕ}
    (x : HM (CryptoGames.SM.Construction.FSMultiSpec SS256 RS256 Pt (MsgPub ℓ) CT32) HS α)
    (k : α → StateT (EState (VP Vγ T VR VSg VRg) M (Header T × E) HS)
      (OracleComp (PubMultiSpec Pt ℓ)) β)
    (es : EState (VP Vγ T VR VSg VRg) M (Header T × E) HS)
    (rc : ℕ → Bool) (σ : ℕ → Option (IdealHSt Pt ℓ))
    {w : ((β × EState (VP Vγ T VR VSg VRg) M (Header T × E) HS) × (ℕ → Bool)) ×
      (ℕ → Option (IdealHSt Pt ℓ))}
    (hw : w ∈ support (runPubIdeal C ℓ encT idOf N false ((liftH x >>= k).run es) rc σ)) :
    ∃ w_vr ∈ support (runPubIdeal C ℓ encT idOf N false (x.run es.h) rc σ),
      w ∈ support (runPubIdeal C ℓ encT idOf N false
        ((k w_vr.1.1.1).run { es with h := w_vr.1.1.2 }) w_vr.1.2 w_vr.2) := by
  simp only [StateT.run_bind] at hw
  rcases runPubIdeal_bind_support_false _ _ rc σ hw with ⟨w_v, hw_v, hw_fin⟩
  change w_v ∈ support (runPubIdeal C ℓ encT idOf N false
    (x.run es.h >>= fun p => Pure.pure (p.1, { es with h := p.2 })) rc σ) at hw_v
  rcases runPubIdeal_bind_support_false _ _ rc σ hw_v with ⟨w_vr, hw_vr, hw_lp⟩
  simp only [runPubIdeal, simulateQ_pure, StateT.run_pure, support_pure,
    Set.mem_singleton_iff] at hw_lp
  subst hw_lp
  exact ⟨w_vr, hw_vr, hw_fin⟩

section WithParams

variable {Pt : Type} [DecidableEq Pt]
variable (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (N : ℕ)

theorem runPubIdeal_bind_eq {α β : Type} (la : Bool)
    (x : OracleComp (PubMultiSpec Pt ℓ) α) (f : α → OracleComp (PubMultiSpec Pt ℓ) β)
    (rc : ℕ → Bool) (σ : ℕ → Option (IdealHSt Pt ℓ)) :
    runPubIdeal C ℓ encT idOf N la (x >>= f) rc σ =
    (runPubIdeal C ℓ encT idOf N la x rc σ >>= fun v =>
      runPubIdeal C ℓ encT idOf N la (f v.1.1) v.1.2 v.2) := by
  simp [runPubIdeal, simulateQ_bind, StateT.run_bind]

theorem runPubIdeal_coinsE_support {Vγ T VR VSg VRg M E HS : Type} (n : ℕ)
    (es : EState (VP Vγ T VR VSg VRg) M (Header T × E) HS)
    (rc : ℕ → Bool) (σ : ℕ → Option (IdealHSt Pt ℓ))
    {v : ((Fin (n + 1) × EState (VP Vγ T VR VSg VRg) M (Header T × E) HS) × (ℕ → Bool)) ×
      (ℕ → Option (IdealHSt Pt ℓ))}
    (hv : v ∈ support (runPubIdeal C ℓ encT idOf N false
      ((coinsE (tspec := CryptoGames.SM.Construction.FSMultiSpec SS256 RS256 Pt (MsgPub ℓ) CT32) n).run es)
      rc σ)) :
    v.1.1.2 = es ∧ v.1.2 = rc ∧ v.2 = σ := by
  simp only [coinsE, stateT_lift_run] at hv
  change v ∈ support (runPubIdeal C ℓ encT idOf N false
    (query (spec := PubMultiSpec Pt ℓ) (.inl n) >>= fun u => Pure.pure (u, es)) rc σ) at hv
  simp only [runPubIdeal, simulateQ_bind, pubMultiImpl, StateT.run_bind, stateT_lift_run,
    simulateQ_HasQuery_query, idealSessImpl, sessLift_inl, QueryImpl.liftTarget_apply,
    QueryImpl.ofLift_apply, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind,
    simulateQ_pure, StateT.run_pure, MonadAttach.mem_support_bind, support_pure,
    Set.mem_singleton_iff] at hv
  rcases hv with ⟨_, _, rfl⟩
  exact ⟨rfl, rfl, rfl⟩

theorem multiSessPubToAD_support_of_runPubIdeal (la : Bool) (AdvPub : MultiSessPubFsAdv Pt ℓ)
    (h : ∀ w ∈ support (runPubIdeal C ℓ encT idOf N la AdvPub (fun _ => false) (fun _ => none)),
      w.1.1 = false) :
    ∀ z ∈ support ((simulateQ (idealSessImpl C ℓ encT idOf N la)
        (multiSessPubToAD protoSignalCodec AdvPub)).run (fun _ => none)), z.1 = false := by
  intro z hz
  change z ∈ support ((simulateQ (idealSessImpl C ℓ encT idOf N la)
    ((simulateQ pubMultiImpl AdvPub).run' (fun _ => false))).run (fun _ => none)) at hz
  rw [StateT.run'_eq, simulateQ_map, StateT.run_map, map_eq_bind_pure_comp,
    MonadAttach.mem_support_bind] at hz
  rcases hz with ⟨w, hw, hzw⟩
  simp only [Function.comp, support_pure, Set.mem_singleton_iff] at hzw
  subst hzw
  exact h w hw

@[expose] def LaRouterInv {Pt : Type} {ℓ : ℕ} (σ : ℕ → Option (IdealHSt Pt ℓ)) : Prop :=
  ∀ s st, σ s = some st → st.1.senderCorruptedAt = none

@[expose] def PubLaSafe {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (N : ℕ)
    {α : Type} (P : α → Prop) (x : OracleComp (PubMultiSpec Pt ℓ) α) : Prop :=
  ∀ rc σ, LaRouterInv σ →
    ∀ z ∈ support (runPubIdeal C ℓ encT idOf N true x rc σ), P z.1.1 ∧ LaRouterInv z.2

theorem PubLaSafe.pure {Pt : Type} [DecidableEq Pt]
    {C : Crypto} {ℓ : ℕ} {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {N : ℕ}
    {α : Type} {P : α → Prop} {a : α} (ha : P a) :
    PubLaSafe C ℓ encT idOf N P (Pure.pure a) := by
  intro rc σ hσ z hz
  simp only [runPubIdeal, simulateQ_pure, StateT.run_pure, support_pure,
    Set.mem_singleton_iff] at hz
  subst hz
  exact ⟨ha, hσ⟩

theorem PubLaSafe.mono {Pt : Type} [DecidableEq Pt]
    {C : Crypto} {ℓ : ℕ} {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {N : ℕ}
    {α : Type} {P Q : α → Prop} {x : OracleComp (PubMultiSpec Pt ℓ) α}
    (hx : PubLaSafe C ℓ encT idOf N P x) (hPQ : ∀ a, P a → Q a) :
    PubLaSafe C ℓ encT idOf N Q x :=
  fun rc σ hσ z hz => ⟨hPQ z.1.1 (hx rc σ hσ z hz).1, (hx rc σ hσ z hz).2⟩

theorem PubLaSafe.bind {Pt : Type} [DecidableEq Pt]
    {C : Crypto} {ℓ : ℕ} {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {N : ℕ}
    {α β : Type} {P : α → Prop} {Q : β → Prop}
    {x : OracleComp (PubMultiSpec Pt ℓ) α} {f : α → OracleComp (PubMultiSpec Pt ℓ) β}
    (hx : PubLaSafe C ℓ encT idOf N P x)
    (hf : ∀ a, P a → PubLaSafe C ℓ encT idOf N Q (f a)) :
    PubLaSafe C ℓ encT idOf N Q (x >>= f) := by
  intro rc σ hσ z hz
  simp only [runPubIdeal, simulateQ_bind, StateT.run_bind, MonadAttach.mem_support_bind] at hz
  rcases hz with ⟨w, hw, hzw⟩
  rcases hx rc σ hσ w hw with ⟨hwa, hwσ⟩
  exact hf w.1.1 hwa w.1.2 w.2 hwσ z hzw

theorem idealLazyImpl_support_cases (la : Bool) (q : (FSAdSpec Pt ℓ).Domain)
    (o : Option (IdealHSt Pt ℓ)) {w : (FSAdSpec Pt ℓ).Range q × Option (IdealHSt Pt ℓ)}
    (hw : w ∈ support ((idealLazyImpl C ℓ encT idOf N la q).run o)) :
    ∃ st₀ st', w.2 = some st' ∧
      ((o = none ∧ ∃ b, st₀ = hInit b .unknown) ∨ o = some st₀) ∧
      (w.1, st') ∈ support ((fsImpl (lIdeal C protoSignalCodec ℓ encT)
        (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) maxForwardJumps
        (hpIdeal N la) q).run st₀) := by
  cases o with
  | none =>
    simp only [idealLazyImpl, lazyInit_run_none', fsInit, bind_assoc, pure_bind,
      MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hw
    rcases hw with ⟨b, _, u, hu, rfl⟩
    exact ⟨hInit b .unknown, u.2, rfl, Or.inl ⟨rfl, b, rfl⟩, hu⟩
  | some st₀ =>
    rw [idealLazyImpl, lazyInit_run_some', map_eq_bind_pure_comp,
      MonadAttach.mem_support_bind] at hw
    rcases hw with ⟨u, hu, hwu⟩
    rw [Function.comp_apply, support_pure, Set.mem_singleton_iff] at hwu
    subst hwu
    exact ⟨st₀, u.2, rfl, Or.inr rfl, hu⟩

theorem lazyInit_hpIdeal_true_step (s₀ : ℕ) (q : (FSAdSpec Pt ℓ).Domain)
    (σ : ℕ → Option (IdealHSt Pt ℓ)) (hσ : LaRouterInv σ)
    {w : (FSAdSpec Pt ℓ).Range q × Option (IdealHSt Pt ℓ)}
    (hw : w ∈ support ((idealLazyImpl C ℓ encT idOf N true q).run (σ s₀))) :
    LaRouterInv (Function.update σ s₀ w.2) := by
  rcases idealLazyImpl_support_cases C ℓ encT idOf N true q (σ s₀) hw with
    ⟨st₀, st', hw2, hst₀, hu⟩
  intro s st hst
  by_cases hss : s = s₀
  · subst hss
    rw [Function.update_self, hw2] at hst
    injection hst with heq
    subst heq
    have hcorr₀ : st₀.1.senderCorruptedAt = none :=
      hst₀.elim (fun ⟨_, _, h⟩ => by subst h; rfl) (hσ s st₀)
    exact fsImpl_hpIdeal_true_step _ _ _ maxForwardJumps N q st₀ st' hcorr₀ hu
  · rw [Function.update_of_ne hss] at hst
    exact hσ s st hst

theorem run_idealSessImpl_pubMultiTag_inr (la : Bool) (s₀ : ℕ)
    (q : (FSAdSpec Pt ℓ).Domain) (σ : ℕ → Option (IdealHSt Pt ℓ)) :
    (simulateQ (idealSessImpl C ℓ encT idOf N la) (pubMultiTag s₀ (.inr q))).run σ =
    ((fun r => (r.1, Function.update σ s₀ r.2)) <$>
      (idealLazyImpl C ℓ encT idOf N la q).run (σ s₀)) := by
  dsimp only [pubMultiTag, idealSessImpl, idealLazyImpl]
  erw [query_eq_liftM, OracleSpec.query_def, simulateQ_query]
  change ((sessLift (idealLazyImpl C ℓ encT idOf N la) (Sum.inr ⟨s₀, q⟩)).run σ >>=
    pure ∘ fun a => (a.1, a.2)) = _
  simp [idealLazyImpl, sessLift_inr, sessLiftCore, map_eq_bind_pure_comp]

abbrev pubTagRun (la : Bool) (s₀ : ℕ) (q : (FSPubSpec Pt ℓ).Domain)
    (b : Bool) (σ : ℕ → Option (IdealHSt Pt ℓ)) :=
  (simulateQ (idealSessImpl C ℓ encT idOf N la) (simulateQ (pubMultiTag s₀)
    ((_root_.CryptoGames.FSAEAD.pubRedImpl (SS := SS256) (RS := RS256)
      (AD := Header Pt) (M := Plain ℓ)
      (fun c : CT32 => lPubOf protoSignalCodec c.2) (.inr q)).run b))).run σ

theorem runPubIdeal_query_inr_eq (la : Bool) (sIdx : ℕ) (q₀ : (FSPubSpec Pt ℓ).Domain)
    {HS : Type} (hs : HS) (rc : ℕ → Bool) (σ : ℕ → Option (IdealHSt Pt ℓ)) :
    runPubIdeal C ℓ encT idOf N la
      (query (spec := PubMultiSpec Pt ℓ) (Sum.inr ⟨sIdx, q₀⟩) >>= fun a => pure (a, hs)) rc σ =
    (pubTagRun C ℓ encT idOf N la sIdx q₀ (rc sIdx) σ >>=
      fun v => pure (((v.1.1, hs), Function.update rc sIdx v.1.2), v.2)) := by
  unfold runPubIdeal pubTagRun
  rw [query_eq_liftM, simulateQ_query_bind]
  dsimp only [pubMultiImpl, OracleQuery.input_query, OracleQuery.cont_query]
  simp [StateT.run_mk, map_eq_bind_pure_comp]

theorem pubTag_tr_eq (la : Bool) (s₀ : ℕ) (hdr : Header Pt) (pm : MsgPub ℓ)
    (b : Bool) (σ : ℕ → Option (IdealHSt Pt ℓ)) :
    pubTagRun C ℓ encT idOf N la s₀ (.inl (.inl (.inl (.inl (.inl (hdr, pm)))))) b σ =
    (((idealLazyImpl C ℓ encT idOf N la (.inl (.inl (.inl (.inl (.inl ((hdr, pm.1), pm.2))))))).run
      (σ s₀)) >>= fun w => pure ((w.1, b), Function.update σ s₀ w.2)) := by
  simp [pubTagRun, _root_.CryptoGames.FSAEAD.pubRedImpl, _root_.CryptoGames.FSAEAD.transmitQuery,
    StateT.run_lift, map_eq_bind_pure_comp]
  erw [run_idealSessImpl_pubMultiTag_inr]
  simp [map_eq_bind_pure_comp]

theorem pubTag_ch_eq (la : Bool) (s₀ : ℕ) (hdr : Header Pt) (pm₀ pm₁ : MsgPub ℓ)
    (b : Bool) (σ : ℕ → Option (IdealHSt Pt ℓ)) :
    pubTagRun C ℓ encT idOf N la s₀ (.inl (.inl (.inl (.inl (.inr (hdr, pm₀, pm₁)))))) b σ =
    (((idealLazyImpl C ℓ encT idOf N la
      (.inl (.inl (.inl (.inl (.inr ((hdr, pm₀.1), pm₀.2, pm₁.2))))))).run (σ s₀)) >>=
      fun w => pure ((w.1, b), Function.update σ s₀ w.2)) := by
  simp [pubTagRun, _root_.CryptoGames.FSAEAD.pubRedImpl, _root_.CryptoGames.FSAEAD.challengeQuery,
    StateT.run_lift, map_eq_bind_pure_comp]
  erw [run_idealSessImpl_pubMultiTag_inr]
  simp [map_eq_bind_pure_comp]

theorem pubTag_cs_eq (la : Bool) (s₀ : ℕ) (u : Unit)
    (b : Bool) (σ : ℕ → Option (IdealHSt Pt ℓ)) :
    pubTagRun C ℓ encT idOf N la s₀ (.inl (.inl (.inl (.inr u)))) b σ =
    (((idealLazyImpl C ℓ encT idOf N la (.inl (.inl (.inl (.inr ()))))).run (σ s₀)) >>=
      fun w => pure ((w.1, b), Function.update σ s₀ w.2)) := by
  simp [pubTagRun, _root_.CryptoGames.FSAEAD.pubRedImpl,
    _root_.CryptoGames.FSAEAD.corruptSenderQuery, StateT.run_lift, map_eq_bind_pure_comp]
  erw [run_idealSessImpl_pubMultiTag_inr]
  simp [map_eq_bind_pure_comp]

theorem pubTag_cr_eq (la : Bool) (s₀ : ℕ) (u : Unit)
    (b : Bool) (σ : ℕ → Option (IdealHSt Pt ℓ)) :
    pubTagRun C ℓ encT idOf N la s₀ (.inl (.inl (.inr u))) b σ =
    (((idealLazyImpl C ℓ encT idOf N la (.inl (.inl (.inr ())))).run (σ s₀)) >>=
      fun w => pure ((w.1, if w.1.isSome then true else b), Function.update σ s₀ w.2)) := by
  simp [pubTagRun, _root_.CryptoGames.FSAEAD.pubRedImpl,
    _root_.CryptoGames.FSAEAD.corruptReceiverQuery, StateT.run_bind, StateT.run_lift,
    map_eq_bind_pure_comp]
  erw [run_idealSessImpl_pubMultiTag_inr]
  simp [map_eq_bind_pure_comp]
  refine bind_congr fun ⟨w₁, w₂⟩ => ?_
  change Option _ at w₁
  cases w₁ <;> simp [StateT.run_set]

theorem pubTag_dl_eq (la : Bool) (s₀ : ℕ) (hdr : Header Pt) (e : CT32)
    (b : Bool) (σ : ℕ → Option (IdealHSt Pt ℓ)) :
    pubTagRun C ℓ encT idOf N la s₀ (.inl (.inr (hdr, e))) b σ =
    match lPubOf protoSignalCodec e.2 with
    | none => pure ((none, b), σ)
    | some p => (((idealLazyImpl C ℓ encT idOf N la (.inl (.inr ((hdr, p), e)))).run (σ s₀)) >>=
        fun w => pure ((w.1.map (withPub p), b), Function.update σ s₀ w.2)) := by
  cases hpub : lPubOf protoSignalCodec e.2
  · simp [pubTagRun, _root_.CryptoGames.FSAEAD.pubRedImpl, hpub]
  · simp [pubTagRun, _root_.CryptoGames.FSAEAD.pubRedImpl, _root_.CryptoGames.FSAEAD.deliverQuery,
      hpub, StateT.run_lift, map_eq_bind_pure_comp]
    erw [run_idealSessImpl_pubMultiTag_inr]
    simp [map_eq_bind_pure_comp]

theorem pubTag_ij_eq (la : Bool) (s₀ : ℕ) (hdr : Header Pt) (e : CT32)
    (b : Bool) (σ : ℕ → Option (IdealHSt Pt ℓ)) :
    pubTagRun C ℓ encT idOf N la s₀ (.inr (hdr, e)) b σ =
    match lPubOf protoSignalCodec e.2 with
    | none => pure (((if b then none else some .rejected), b), σ)
    | some p => (((idealLazyImpl C ℓ encT idOf N la (.inr ((hdr, p), e))).run (σ s₀)) >>=
        fun w => pure ((w.1.map (withPub p), b), Function.update σ s₀ w.2)) := by
  cases hpub : lPubOf protoSignalCodec e.2
  · simp [pubTagRun, _root_.CryptoGames.FSAEAD.pubRedImpl, hpub, StateT.run_map, StateT.run_get]
  · simp [pubTagRun, _root_.CryptoGames.FSAEAD.pubRedImpl, _root_.CryptoGames.FSAEAD.injectQuery,
      hpub, StateT.run_lift, map_eq_bind_pure_comp]
    erw [run_idealSessImpl_pubMultiTag_inr]
    simp [map_eq_bind_pure_comp]

theorem pubStep_la_preserves (s₀ : ℕ) (q : (FSPubSpec Pt ℓ).Domain)
    (b : Bool) (σ : ℕ → Option (IdealHSt Pt ℓ)) (hσ : LaRouterInv σ)
    {v : ((FSPubSpec Pt ℓ).Range q × Bool) × (ℕ → Option (IdealHSt Pt ℓ))}
    (hv : v ∈ support (pubTagRun C ℓ encT idOf N true s₀ q b σ)) :
    LaRouterInv v.2 := by
  have hstep : ∀ {q'} {f : _ → _}
      (h : v ∈ support (((idealLazyImpl C ℓ encT idOf N true q').run (σ s₀)) >>=
        fun w => pure (f w, Function.update σ s₀ w.2))),
      LaRouterInv v.2 := fun {q'} {_} h => by
    rw [MonadAttach.mem_support_bind] at h
    rcases h with ⟨w, hw, hvw⟩
    rw [support_pure, Set.mem_singleton_iff] at hvw
    subst hvw
    exact lazyInit_hpIdeal_true_step C ℓ encT idOf N s₀ q' σ hσ hw
  rcases q with ((((⟨hdr, pm⟩ | ⟨hdr, pm₀, pm₁⟩) | u) | u) | ⟨hdr, e⟩) | ⟨hdr, e⟩
  · rw [pubTag_tr_eq] at hv; exact hstep hv
  · rw [pubTag_ch_eq] at hv; exact hstep hv
  · rw [pubTag_cs_eq] at hv; exact hstep hv
  · rw [pubTag_cr_eq] at hv; exact hstep hv
  · rw [pubTag_dl_eq] at hv
    cases hpub : lPubOf protoSignalCodec e.2 with
    | none => rw [hpub, support_pure, Set.mem_singleton_iff] at hv; subst hv; exact hσ
    | some p => rw [hpub] at hv; exact hstep hv
  · rw [pubTag_ij_eq] at hv
    cases hpub : lPubOf protoSignalCodec e.2 with
    | none => rw [hpub, support_pure, Set.mem_singleton_iff] at hv; subst hv; exact hσ
    | some p => rw [hpub] at hv; exact hstep hv

theorem PubLaSafe.any {α : Type} (x : OracleComp (PubMultiSpec Pt ℓ) α) :
    PubLaSafe C ℓ encT idOf N (fun _ => True) x := by
  induction x using OracleComp.inductionOn with
  | pure _ => exact PubLaSafe.pure trivial
  | query_bind t r ih =>
    intro rc σ hσ z hz
    rcases t with n | ⟨s₀, q⟩
    · simp only [runPubIdeal, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
        OracleQuery.cont_query, id_map, pubMultiImpl, StateT.run_bind, stateT_lift_run,
        simulateQ_HasQuery_query, idealSessImpl, sessLift_inl, QueryImpl.liftTarget_apply,
        QueryImpl.ofLift_apply, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind,
        MonadAttach.mem_support_bind] at hz
      rcases hz with ⟨u, _, hzu⟩
      exact ih u rc σ hσ z hzu
    · simp only [runPubIdeal, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
        OracleQuery.cont_query, id_map, pubMultiImpl, StateT.run_bind, StateT.run_mk,
        bind_assoc, pure_bind, MonadAttach.mem_support_bind] at hz
      rcases hz with ⟨v, hv, hzv⟩
      exact ih v.1.1 (Function.update rc s₀ v.1.2) v.2
        (pubStep_la_preserves C ℓ encT idOf N s₀ q (rc s₀) σ hσ hv) z hzv

theorem pubQuery_inject_not_accepted_la (sIdx : ℕ) (hdr : Header Pt) (e : CT32)
    {HS : Type} (hs : HS) :
    PubLaSafe C ℓ encT idOf N (fun p => p.2 = hs ∧ ∀ i mo', p.1 ≠ some (.accepted i mo'))
      (query (spec := PubMultiSpec Pt ℓ) (Sum.inr ⟨sIdx, .inr (hdr, e)⟩) >>= fun a => pure (a, hs)) := by
  intro rc σ hσ z hz
  erw [runPubIdeal_query_inr_eq, pubTag_ij_eq] at hz
  cases hpub : lPubOf protoSignalCodec e.2 with
  | none =>
    erw [hpub, pure_bind, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨⟨rfl, fun _ _ hacc => by cases rc sIdx <;> simp at hacc⟩, hσ⟩
  | some p =>
    erw [hpub, bind_assoc, MonadAttach.mem_support_bind] at hz
    rcases hz with ⟨w, hw, hzw⟩
    erw [pure_bind, support_pure, Set.mem_singleton_iff] at hzw
    subst hzw
    have hσ' := lazyInit_hpIdeal_true_step C ℓ encT idOf N sIdx (.inr ((hdr, p), e)) σ hσ hw
    rcases idealLazyImpl_support_cases C ℓ encT idOf N true (.inr ((hdr, p), e)) (σ sIdx) hw with
      ⟨st₀, st', _, hst₀, hu⟩
    have hcorr₀ : st₀.1.senderCorruptedAt = none :=
      hst₀.elim (fun ⟨_, _, h⟩ => by subst h; rfl) (hσ sIdx st₀)
    have hnotacc := (injectH_hpIdeal_uncorr_not_accepted _ _ maxForwardJumps N true
      ((hdr, p), e) st₀ st' hcorr₀ hu).2
    refine ⟨⟨rfl, fun i mo' hacc => ?_⟩, hσ'⟩
    cases hw1 : w.1 with
    | none => simp [hw1] at hacc
    | some rr =>
      cases rr with
      | rejected => simp [hw1, withPub] at hacc
      | accepted idx mo0 => exact hnotacc idx mo0 hw1

@[expose] def CoinOnly {Pt α : Type} [DecidableEq Pt] (P : α → Prop)
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (N : ℕ)
    (x : OracleComp (PubMultiSpec Pt ℓ) α) : Prop :=
  ∀ rc σ, ∀ z ∈ support (runPubIdeal C ℓ encT idOf N false x rc σ), P z.1.1 ∧ z.1.2 = rc ∧ z.2 = σ

theorem CoinOnly.pure {Pt α : Type} [DecidableEq Pt] {P : α → Prop} {a : α} (ha : P a)
    {C : Crypto} {ℓ : ℕ} {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {N : ℕ} :
    CoinOnly P C ℓ encT idOf N (Pure.pure a) := by
  intro rc σ z hz
  simp only [runPubIdeal, simulateQ_pure, StateT.run_pure, support_pure,
    Set.mem_singleton_iff] at hz
  subst hz
  exact ⟨ha, rfl, rfl⟩

theorem CoinOnly.bind {Pt α β : Type} [DecidableEq Pt] {P : α → Prop} {Q : β → Prop}
    {C : Crypto} {ℓ : ℕ} {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {N : ℕ}
    {x : OracleComp (PubMultiSpec Pt ℓ) α} {f : α → OracleComp (PubMultiSpec Pt ℓ) β}
    (hx : CoinOnly P C ℓ encT idOf N x)
    (hf : ∀ a, P a → CoinOnly Q C ℓ encT idOf N (f a)) :
    CoinOnly Q C ℓ encT idOf N (x >>= f) := by
  intro rc σ z hz
  simp only [runPubIdeal, simulateQ_bind, StateT.run_bind, MonadAttach.mem_support_bind] at hz
  rcases hz with ⟨w, hw, hzw⟩
  rcases hx rc σ w hw with ⟨hp, hrc, hσ⟩
  rcases hf w.1.1 hp w.1.2 w.2 z hzw with ⟨hq, hrc', hσ'⟩
  exact ⟨hq, hrc'.trans hrc, hσ'.trans hσ⟩

theorem CoinOnly.sampleT {T₀ : Type} [SampleableType T₀] :
    CoinOnly (fun _ : T₀ => True) C ℓ encT idOf N
      (_root_.CryptoGames.SM.Construction.sampleT T₀) := by
  unfold _root_.CryptoGames.SM.Construction.sampleT
  rw [← liftComp_eq_liftM]
  induction ($ᵗ T₀ : ProbComp T₀) using OracleComp.inductionOn with
  | pure a =>
    intro rc σ z hz
    simp only [liftComp_pure, runPubIdeal, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hz
    rcases hz with rfl
    exact ⟨trivial, rfl, rfl⟩
  | query_bind t0 r ih =>
    intro rc σ z hz
    rw [liftComp_bind, liftComp_liftM_query, lift_inl_query_eq] at hz
    simp only [runPubIdeal, simulateQ_bind, pubMultiImpl, StateT.run_bind, stateT_lift_run,
      simulateQ_HasQuery_query, idealSessImpl, sessLift_inl, QueryImpl.liftTarget_apply,
      QueryImpl.ofLift_apply, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind,
      MonadAttach.mem_support_bind] at hz
    rcases hz with ⟨u, _, hzu⟩
    exact ih u rc σ z hzu

theorem runPubIdeal_query_bind_tr {HS β : Type} (sIdx : ℕ) (hdr : Header Pt) (pm : MsgPub ℓ)
    (hs : HS) (k : Option CT32 × HS → OracleComp (PubMultiSpec Pt ℓ) β)
    (rc : ℕ → Bool) (σ : ℕ → Option (IdealHSt Pt ℓ))
    {w : (β × (ℕ → Bool)) × (ℕ → Option (IdealHSt Pt ℓ))}
    (hw : w ∈ support (runPubIdeal C ℓ encT idOf N false
      ((query (spec := PubMultiSpec Pt ℓ) (Sum.inr ⟨sIdx, .inl (.inl (.inl (.inl (.inl (hdr, pm)))))⟩) >>=
        fun a => pure (a, hs)) >>= k) rc σ)) :
    ∃ u ∈ support ((idealLazyImpl C ℓ encT idOf N false
        (.inl (.inl (.inl (.inl (.inl ((hdr, pm.1), pm.2))))))).run (σ sIdx)),
      w ∈ support (runPubIdeal C ℓ encT idOf N false (k (u.1, hs)) rc (Function.update σ sIdx u.2)) := by
  rcases runPubIdeal_bind_support_false _ k rc σ hw with ⟨z, hz, hwz⟩
  erw [runPubIdeal_query_inr_eq, pubTag_tr_eq] at hz
  simp only [bind_assoc, pure_bind, MonadAttach.mem_support_bind, support_pure,
    Set.mem_singleton_iff] at hz
  rcases hz with ⟨u, hu, rfl⟩
  exact ⟨u, hu, by simpa only [Function.update_idem, Function.update_eq_self] using hwz⟩

theorem runPubIdeal_query_bind_cs {HS β : Type} (sIdx : ℕ) (hs : HS)
    (k : Option SS256 × HS → OracleComp (PubMultiSpec Pt ℓ) β)
    (rc : ℕ → Bool) (σ : ℕ → Option (IdealHSt Pt ℓ))
    {w : (β × (ℕ → Bool)) × (ℕ → Option (IdealHSt Pt ℓ))}
    (hw : w ∈ support (runPubIdeal C ℓ encT idOf N false
      ((query (spec := PubMultiSpec Pt ℓ) (Sum.inr ⟨sIdx, .inl (.inl (.inl (.inr ())))⟩) >>=
        fun a => pure (a, hs)) >>= k) rc σ)) :
    ∃ u ∈ support ((idealLazyImpl C ℓ encT idOf N false (.inl (.inl (.inl (.inr ()))))).run (σ sIdx)),
      w ∈ support (runPubIdeal C ℓ encT idOf N false (k (u.1, hs)) rc (Function.update σ sIdx u.2)) := by
  rcases runPubIdeal_bind_support_false _ k rc σ hw with ⟨z, hz, hwz⟩
  erw [runPubIdeal_query_inr_eq, pubTag_cs_eq] at hz
  simp only [bind_assoc, pure_bind, MonadAttach.mem_support_bind, support_pure,
    Set.mem_singleton_iff] at hz
  rcases hz with ⟨u, hu, rfl⟩
  exact ⟨u, hu, by simpa only [Function.update_idem, Function.update_eq_self] using hwz⟩

theorem runPubIdeal_query_bind_dl {HS β : Type} (sIdx : ℕ) (hdr : Header Pt) (e : CT32)
    (hs : HS) (k : Option (ReceiveResult (MsgPub ℓ)) × HS → OracleComp (PubMultiSpec Pt ℓ) β)
    (rc : ℕ → Bool) (σ : ℕ → Option (IdealHSt Pt ℓ))
    {w : (β × (ℕ → Bool)) × (ℕ → Option (IdealHSt Pt ℓ))}
    (hw : w ∈ support (runPubIdeal C ℓ encT idOf N false
      ((query (spec := PubMultiSpec Pt ℓ) (Sum.inr ⟨sIdx, .inl (.inr (hdr, e))⟩) >>=
        fun a => pure (a, hs)) >>= k) rc σ)) :
    (lPubOf protoSignalCodec e.2 = none ∧
      w ∈ support (runPubIdeal C ℓ encT idOf N false (k (none, hs)) rc σ)) ∨
    ∃ p, lPubOf protoSignalCodec e.2 = some p ∧
      ∃ u ∈ support ((idealLazyImpl C ℓ encT idOf N false (.inl (.inr ((hdr, p), e)))).run (σ sIdx)),
        w ∈ support (runPubIdeal C ℓ encT idOf N false
          (k (u.1.map (withPub p), hs)) rc (Function.update σ sIdx u.2)) := by
  rcases runPubIdeal_bind_support_false _ k rc σ hw with ⟨z, hz, hwz⟩
  erw [runPubIdeal_query_inr_eq, pubTag_dl_eq] at hz
  cases hp : lPubOf protoSignalCodec e.2 with
  | none =>
    erw [hp] at hz
    simp only [pure_bind, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact Or.inl ⟨rfl, by simpa only [Function.update_eq_self] using hwz⟩
  | some p =>
    erw [hp] at hz
    simp only [bind_assoc, pure_bind, MonadAttach.mem_support_bind, support_pure,
      Set.mem_singleton_iff] at hz
    rcases hz with ⟨u, hu, rfl⟩
    exact Or.inr ⟨p, rfl, u, hu, by simpa only [Function.update_idem, Function.update_eq_self] using hwz⟩

theorem runPubIdeal_query_bind_ij {HS β : Type} (sIdx : ℕ) (hdr : Header Pt) (e : CT32)
    (hs : HS) (k : Option (ReceiveResult (MsgPub ℓ)) × HS → OracleComp (PubMultiSpec Pt ℓ) β)
    (rc : ℕ → Bool) (σ : ℕ → Option (IdealHSt Pt ℓ))
    {w : (β × (ℕ → Bool)) × (ℕ → Option (IdealHSt Pt ℓ))}
    (hw : w ∈ support (runPubIdeal C ℓ encT idOf N false
      ((query (spec := PubMultiSpec Pt ℓ) (Sum.inr ⟨sIdx, .inr (hdr, e)⟩) >>=
        fun a => pure (a, hs)) >>= k) rc σ)) :
    (lPubOf protoSignalCodec e.2 = none ∧
      w ∈ support (runPubIdeal C ℓ encT idOf N false
        (k (if rc sIdx then none else some .rejected, hs)) rc σ)) ∨
    ∃ p, lPubOf protoSignalCodec e.2 = some p ∧
      ∃ u ∈ support ((idealLazyImpl C ℓ encT idOf N false (.inr ((hdr, p), e))).run (σ sIdx)),
        w ∈ support (runPubIdeal C ℓ encT idOf N false
          (k (u.1.map (withPub p), hs)) rc (Function.update σ sIdx u.2)) := by
  rcases runPubIdeal_bind_support_false _ k rc σ hw with ⟨z, hz, hwz⟩
  erw [runPubIdeal_query_inr_eq, pubTag_ij_eq] at hz
  cases hp : lPubOf protoSignalCodec e.2 with
  | none =>
    erw [hp] at hz
    simp only [pure_bind, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact Or.inl ⟨rfl, by simpa only [Function.update_eq_self] using hwz⟩
  | some p =>
    erw [hp] at hz
    simp only [bind_assoc, pure_bind, MonadAttach.mem_support_bind, support_pure,
      Set.mem_singleton_iff] at hz
    rcases hz with ⟨u, hu, rfl⟩
    exact Or.inr ⟨p, rfl, u, hu, by simpa only [Function.update_idem, Function.update_eq_self] using hwz⟩

theorem stateT_lift_la_safe {HS β : Type} (m : OracleComp (PubMultiSpec Pt ℓ) β) (hs : HS) :
    PubLaSafe C ℓ encT idOf N (fun p => p.2 = hs) ((StateT.lift m).run hs) := by
  rw [stateT_lift_run]
  exact (PubLaSafe.any C ℓ encT idOf N m).bind fun _ _ => PubLaSafe.pure rfl

/-! ## 5. Shared `hooksFSMulti` `la = true` Safety (`Paper` and `Shifted`) -/

section SharedHooksLaSafe

variable {KC Γ CCoins I KR RSt : Type}

theorem liftH_la_safe {α : Type}
    (x : HM (CryptoGames.SM.Construction.FSMultiSpec SS256 RS256 Pt (MsgPub ℓ) CT32)
      (FSMultiState Pt RSt (BitVec 256) I CT32) α)
    (es : EState (VP Γ Pt RSt (SS256 ⊕ ℕ) (RS256 ⊕ ℕ)) (MsgPub ℓ) (Fig8C Pt)
      (FSMultiState Pt RSt (BitVec 256) I CT32))
    (hx : PubLaSafe C ℓ encT idOf N (fun p => p.2.lfWin = false) (x.run es.h)) :
    PubLaSafe C ℓ encT idOf N (fun p => p.2.h.lfWin = false) ((liftH x).run es) :=
  hx.bind fun _ hh' => PubLaSafe.pure hh'

theorem lookupMultiF_la_safe [DecidableEq I]
    (Ik : I) (h : FSMultiState Pt RSt (BitVec 256) I CT32) (hlf : h.lfWin = false) :
    PubLaSafe C ℓ encT idOf N (fun p => p.2.lfWin = false)
      ((lookupMultiF (SS := SS256) (RS := RS256) (T := Pt) (M := MsgPub ℓ) (E := CT32) Ik).run h) := by
  unfold lookupMultiF
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases h.table.lookup Ik with
  | some _ => exact PubLaSafe.pure hlf
  | none =>
    simp only [StateT.run_bind]
    refine (stateT_lift_la_safe C ℓ encT idOf N _ h).bind ?_
    rintro ⟨_, _⟩ rfl
    simp only [StateT.run_modify, pure_bind, StateT.run_pure]
    exact PubLaSafe.pure hlf

theorem regSessMulti_la_safe [DecidableEq I]
    (Ik : I) (h : FSMultiState Pt RSt (BitVec 256) I CT32) (hlf : h.lfWin = false) :
    PubLaSafe C ℓ encT idOf N (fun p => p.2.lfWin = false)
      ((regSessMulti (SS := SS256) (RS := RS256) (T := Pt) (M := MsgPub ℓ) (E := CT32)
        (Sig := RSt) (K := BitVec 256) Ik).run h) := by
  unfold regSessMulti
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  split_ifs <;>
    (simp only [StateT.run_bind, StateT.run_set, pure_bind, StateT.run_pure]; exact PubLaSafe.pure hlf)

theorem regSessOptMulti_la_safe [DecidableEq I]
    (sid : Option I) (h : FSMultiState Pt RSt (BitVec 256) I CT32) (hlf : h.lfWin = false) :
    PubLaSafe C ℓ encT idOf N (fun p => p.2.lfWin = false)
      ((regSessOptMulti (SS := SS256) (RS := RS256) (T := Pt) (M := MsgPub ℓ) (E := CT32)
        (Sig := RSt) (K := BitVec 256) sid).run h) := by
  cases sid with
  | none => exact PubLaSafe.pure hlf
  | some Ik =>
    simp only [regSessOptMulti, map_eq_bind_pure_comp]
    exact (regSessMulti_la_safe C ℓ encT idOf N Ik h hlf).bind fun _ hp => PubLaSafe.pure hp

theorem rootFSMulti_la_safe [DecidableEq I] [SampleableType I] [SampleableType KR]
    (prng : _root_.CryptoGames.PRFPRNG KR RSt I (BitVec 256))
    (mo : Mode) (t0 : ℕ) (Ik : I) (σr : RSt)
    (h : FSMultiState Pt RSt (BitVec 256) I CT32) (hlf : h.lfWin = false) :
    PubLaSafe C ℓ encT idOf N (fun p => p.2.lfWin = false)
      ((rootFSMulti (SS := SS256) (RS := RS256) (T := Pt) (M := MsgPub ℓ) (E := CT32)
        prng mo t0 Ik σr).run h) := by
  unfold rootFSMulti
  split_ifs
  · exact PubLaSafe.pure hlf
  · simp only [StateT.run_bind]
    refine (stateT_lift_la_safe C ℓ encT idOf N
      (_root_.CryptoGames.SM.Construction.sampleT I) h).bind ?_
    rintro ⟨_, h⟩ rfl
    refine (stateT_lift_la_safe C ℓ encT idOf N
      (_root_.CryptoGames.SM.Construction.sampleT (BitVec 256)) h).bind ?_
    rintro ⟨_, h⟩ rfl
    exact PubLaSafe.pure hlf
  · simp only [StateT.run_bind]
    exact (lookupMultiF_la_safe C ℓ encT idOf N Ik h hlf).bind fun _ hh₁ => PubLaSafe.pure hh₁
  · simp only [StateT.run_bind]
    refine (stateT_lift_la_safe C ℓ encT idOf N
      (_root_.CryptoGames.SM.Construction.sampleT I) h).bind ?_
    rintro ⟨_, _⟩ rfl
    exact PubLaSafe.pure hlf
  · exact PubLaSafe.pure hlf

theorem initFSMultiRaw_la_safe [DecidableEq I] [SampleableType I] [SampleableType KR]
    [SampleableType KC]
    (cka : _root_.CryptoGames.CKAScheme KC Γ CCoins Pt I)
    (prng : _root_.CryptoGames.PRFPRNG KR RSt I (BitVec 256)) (lam : I) (mo : Mode) (b : Bool) :
    PubLaSafe C ℓ encT idOf N (fun es => es.h.lfWin = false)
      (initFSMultiRaw cka prng (EndFS Pt C ℓ encT idOf) lam mo b) := by
  unfold initFSMultiRaw
  refine (PubLaSafe.any C ℓ encT idOf N _).bind fun kr _ =>
    (PubLaSafe.any C ℓ encT idOf N _).bind fun _ _ => ?_
  refine (rootFSMulti_la_safe C ℓ encT idOf N prng mo 0 lam (prng.init kr) {} rfl).bind
    fun ⟨⟨_, _, sid⟩, h₁⟩ hh₁ => ?_
  exact (regSessOptMulti_la_safe C ℓ encT idOf N sid h₁ hh₁).bind fun _ hh₂ => PubLaSafe.pure hh₂

theorem hooksFSMulti_fsRecv_la_safe [DecidableEq I] [SampleableType I] [SampleableType CCoins]
    (cka : _root_.CryptoGames.CKAScheme KC Γ CCoins Pt I)
    (prng : _root_.CryptoGames.PRFPRNG KR RSt I (BitVec 256))
    (Δcka : ℕ) (mo : Mode) (gMain : Bool)
    (ctx : Ctx Γ Pt RSt (SS256 ⊕ ℕ) (RS256 ⊕ ℕ) (MsgPub ℓ) CT32)
    (P : Party) (t0 : ℕ) (rsv : RS256 ⊕ ℕ) (hdr : Header Pt) (e : CT32)
    (rec : Option (Record (MsgPub ℓ) (Fig8C Pt)))
    (h : FSMultiState Pt RSt (BitVec 256) I CT32) (hlf : h.lfWin = false) :
    PubLaSafe C ℓ encT idOf N (fun p => p.2.lfWin = false)
      (((hooksFSMulti cka prng (EndFS Pt C ℓ encT idOf) Δcka mo gMain true).fsRecv
        ctx P t0 rsv hdr e rec).run h) := by
  dsimp only [hooksFSMulti]
  cases rsv with
  | inl _ => exact PubLaSafe.pure hlf
  | inr sIdx =>
    rw [StateT.run_bind, StateT.run_get, pure_bind]
    generalize List.find? _ _ = mf
    cases mf with
    | some _ =>
      simp only [Option.isNone_some, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        StateT.run_bind, pure_bind, Bool.not_true, Option.isSome_some]
      erw [liftFSMulti_run_query_eq]
      refine ((PubLaSafe.any C ℓ encT idOf N _).bind fun _ _ =>
        PubLaSafe.pure (P := fun p : _ × FSMultiState Pt RSt (BitVec 256) I CT32 => p.2 = h) rfl).bind ?_
      rintro ⟨res, _⟩ rfl
      rcases res with _ | (_ | ⟨_, mo'⟩)
      · simp only [StateT.run_pure]; exact PubLaSafe.pure hlf
      · simp only [StateT.run_pure]; exact PubLaSafe.pure hlf
      · simp only [StateT.run_bind, StateT.run_get, pure_bind, Bool.true_and, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte, StateT.run_modify]
        cases mo' <;> cases rec <;> (simp only [StateT.run_pure]; exact PubLaSafe.pure hlf)
    | none =>
      by_cases hlazy :
          (!healedBy ctx.tL (2 + Δcka) t0 && !((h.book sIdx).getD {}).sCorr) = true
      · simp only [Option.isNone_none, Bool.true_and, hlazy, ↓reduceIte, StateT.run_pure,
          pure_bind, Bool.not_false]
        exact PubLaSafe.pure hlf
      · simp only [Option.isNone_none, Bool.true_and, Bool.not_eq_true _ |>.mp hlazy,
          Option.isSome_none, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, pure_bind,
          Bool.not_true]
        erw [liftFSMulti_run_query_eq]
        refine (pubQuery_inject_not_accepted_la C ℓ encT idOf N sIdx hdr e h).bind ?_
        rintro ⟨res, _⟩ ⟨rfl, hnotacc⟩
        rcases res with _ | (_ | ⟨i, mo'⟩)
        · simp only [StateT.run_pure]; exact PubLaSafe.pure hlf
        · simp only [StateT.run_pure]; exact PubLaSafe.pure hlf
        · exact (hnotacc i mo' rfl).elim

theorem hooksFSMulti_reveal_la_safe [DecidableEq I] [SampleableType I] [SampleableType CCoins]
    (cka : _root_.CryptoGames.CKAScheme KC Γ CCoins Pt I)
    (prng : _root_.CryptoGames.PRFPRNG KR RSt I (BitVec 256))
    (Δcka : ℕ) (mo : Mode) (gMain : Bool) (ctx : _) (P : Party) (vp : _)
    (h : FSMultiState Pt RSt (BitVec 256) I CT32) (hlf : h.lfWin = false) :
    PubLaSafe C ℓ encT idOf N (fun p => p.2.lfWin = false)
      (((hooksFSMulti cka prng (EndFS Pt C ℓ encT idOf) Δcka mo gMain true).reveal
        ctx P vp).run h) := by
  dsimp only [hooksFSMulti]
  cases vp.vS with
  | none =>
    simp only [pure_bind]
    split_ifs <;> (simp only [StateT.run_pure]; exact PubLaSafe.pure hlf)
  | some v =>
    cases v <;> simp only [↓reduceIte, StateT.run_pure, pure_bind] <;>
      (try split_ifs) <;> exact PubLaSafe.pure hlf

theorem vSend_hooksFSMulti_la_safe [DecidableEq I] [SampleableType I] [SampleableType CCoins]
    [SampleableType KR]
    (cka : _root_.CryptoGames.CKAScheme KC Γ CCoins Pt I)
    (prng : _root_.CryptoGames.PRFPRNG KR RSt I (BitVec 256))
    (Δcka : ℕ) (mo : Mode) (gMain : Bool)
    (ctx : Ctx Γ Pt RSt (SS256 ⊕ ℕ) (RS256 ⊕ ℕ) (MsgPub ℓ) CT32)
    (P : Party) (vp : VP Γ Pt RSt (SS256 ⊕ ℕ) (RS256 ⊕ ℕ))
    (m : MsgPub ℓ) (pair : Option (MsgPub ℓ × MsgPub ℓ))
    (r : Option CCoins) (h : FSMultiState Pt RSt (BitVec 256) I CT32) (hlf : h.lfWin = false) :
    PubLaSafe C ℓ encT idOf N (fun p => p.2.lfWin = false)
      ((vSend (hooksFSMulti cka prng (EndFS Pt C ℓ encT idOf) Δcka mo gMain true)
        ctx P vp m pair r).run h) := by
  have hstartSend : ∀ t0 γ σr (h₀ : FSMultiState Pt RSt (BitVec 256) I CT32), h₀.lfWin = false →
      PubLaSafe C ℓ encT idOf N (fun p => p.2.lfWin = false)
        (((hooksFSMulti cka prng (EndFS Pt C ℓ encT idOf) Δcka mo gMain true).startSend
          ctx P t0 γ σr r).run h₀) := by
    intro t0 γ σr h₀ hh₀
    dsimp only [hooksFSMulti]
    rcases r with _ | coins
    on_goal 1 =>
      rw [StateT.run_bind]
      refine (stateT_lift_la_safe C ℓ encT idOf N _ h₀).bind ?_
      rintro ⟨coins, h'⟩ hEq
      dsimp only at hEq
      subst h'
    on_goal 2 => simp only [pure_bind]
    all_goals
      rw [StateT.run_bind]
      refine (rootFSMulti_la_safe C ℓ encT idOf N prng mo t0
        (cka.send γ coins).2.2 σr h₀ hh₀).bind fun ⟨⟨_, _, sid⟩, h₁⟩ hh₁ => ?_
      rw [StateT.run_bind]
      refine (regSessOptMulti_la_safe C ℓ encT idOf N sid h₁ hh₁).bind fun ⟨_, _⟩ hh₂ => ?_
      simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]
      exact PubLaSafe.pure hh₂
  have hfsSend : ∀ t0 v hdr (h₁ : FSMultiState Pt RSt (BitVec 256) I CT32), h₁.lfWin = false →
      PubLaSafe C ℓ encT idOf N (fun p => p.2.lfWin = false)
        (((hooksFSMulti cka prng (EndFS Pt C ℓ encT idOf) Δcka mo gMain true).fsSend
          ctx P t0 v hdr m pair).run h₁) := by
    intro t0 v hdr h₁ hh₁
    dsimp only [hooksFSMulti]
    cases v with
    | inl _ => simp only [StateT.run_pure]; exact PubLaSafe.pure hh₁
    | inr sIdx =>
      simp only [StateT.run_bind, StateT.run_get, pure_bind]
      by_cases hcond : (!(ctx.safeCh (2 + Δcka) P) && !((h₁.book sIdx).getD {}).sCorr) = true
      · simp only [hcond, ↓reduceIte, StateT.run_pure, Bool.not_false]
        exact PubLaSafe.pure hh₁
      · simp only [Bool.not_eq_true _ |>.mp hcond, Bool.false_eq_true, ↓reduceIte, Bool.not_true]
        cases pair
        all_goals
          dsimp only
          rw [StateT.run_bind]
          erw [liftFSMulti_run_query_eq]
          refine ((PubLaSafe.any C ℓ encT idOf N _).bind fun _ _ =>
            PubLaSafe.pure (P := fun p : _ × FSMultiState Pt RSt (BitVec 256) I CT32 => p.2 = h₁) rfl).bind ?_
          rintro ⟨e?, h'⟩ hEq
          dsimp only at hEq
          subst h'
          cases e? <;>
            (simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]; exact PubLaSafe.pure hh₁)
  unfold vSend
  by_cases hsIn : vp.id.sendsIn (vp.tcur + 1) = true
  · simp only [hsIn, ↓reduceIte, pure_bind]
    rw [StateT.run_bind]
    refine (hstartSend (vp.tcur + 1) vp.γ vp.root h hlf).bind fun ⟨res, h₁⟩ hh₁ => ?_
    cases res with
    | none => simp only [StateT.run_pure]; exact PubLaSafe.pure hh₁
    | some out =>
      rcases out with ⟨_, T', _, ss⟩
      dsimp only
      rw [StateT.run_bind]
      refine (hfsSend (vp.tcur + 1) ss (vp.tcur + 1, some T') h₁ hh₁).bind fun ⟨res2, _⟩ hh₂ => ?_
      cases res2 <;> (simp only [StateT.run_pure]; exact PubLaSafe.pure hh₂)
  · simp only [Bool.not_eq_true _ |>.mp hsIn, Bool.false_eq_true, ↓reduceIte, pure_bind]
    cases vp.vS with
    | none => simp only [StateT.run_pure]; exact PubLaSafe.pure hlf
    | some v =>
      dsimp only
      rw [StateT.run_bind]
      refine (hfsSend vp.tcur v (vp.tcur, vp.curCkaMsg) h hlf).bind fun ⟨res2, _⟩ hh₂ => ?_
      cases res2 <;> (simp only [StateT.run_pure]; exact PubLaSafe.pure hh₂)

theorem vRecv_hooksFSMulti_la_safe [DecidableEq I] [SampleableType I] [SampleableType CCoins]
    (cka : _root_.CryptoGames.CKAScheme KC Γ CCoins Pt I)
    (prng : _root_.CryptoGames.PRFPRNG KR RSt I (BitVec 256))
    (Δcka : ℕ) (mo : Mode) (gMain : Bool)
    (ctx : Ctx Γ Pt RSt (SS256 ⊕ ℕ) (RS256 ⊕ ℕ) (MsgPub ℓ) CT32)
    (P : Party) (vp : VP Γ Pt RSt (SS256 ⊕ ℕ) (RS256 ⊕ ℕ))
    (c : Fig8C Pt) (rec : Option (Record (MsgPub ℓ) (Fig8C Pt)))
    (h : FSMultiState Pt RSt (BitVec 256) I CT32) (hlf : h.lfWin = false) :
    PubLaSafe C ℓ encT idOf N (fun p => p.2.lfWin = false)
      ((vRecv (hooksFSMulti cka prng (EndFS Pt C ℓ encT idOf) Δcka mo gMain true)
        ctx P vp c rec).run h) := by
  unfold vRecv
  by_cases hbad : (vp.id.sendsIn c.1.1 || decide (vp.tcur + 1 < c.1.1)) = true
  · simp only [hbad, ↓reduceIte, StateT.run_pure]; exact PubLaSafe.pure hlf
  · simp only [Bool.not_eq_true _ |>.mp hbad, Bool.false_eq_true, ↓reduceIte]
    by_cases hc1 : c.1.1 = vp.tcur + 1
    · simp only [hc1, ↓reduceIte]
      cases c.1.2 with
      | none => simp only [pure_bind, StateT.run_pure]; exact PubLaSafe.pure hlf
      | some Tn =>
        have hstart : PubLaSafe C ℓ encT idOf N (fun p => p.2.lfWin = false)
            (((hooksFSMulti cka prng (EndFS Pt C ℓ encT idOf) Δcka mo gMain true).startRecv
              ctx P (vp.tcur + 1) vp.γ vp.root Tn).run h) := by
          dsimp only [hooksFSMulti]
          simp only [StateT.run_bind, StateT.run_get, pure_bind]
          have hfallback :
              PubLaSafe C ℓ encT idOf N (fun p : _ × FSMultiState Pt RSt (BitVec 256) I CT32 =>
                p.2.lfWin = false)
              ((if gMain = true then pure (some none)
                else if (mo.auth && decide (vp.tcur + 1 = mo.tStar)) = true then
                  if (mo.tL.isSome && decide (mo.tStar = mo.tH)) = true then pure none
                  else do
                    let kk := cka.receive vp.γ Tn
                    let _ ← lookupMultiF kk.2
                    let sIdx ← regSessMulti kk.2
                    pure (some (some (kk.1, (prng.up vp.root kk.2).1, (Sum.inr sIdx : RS256 ⊕ ℕ))))
                else pure (some none)).run h) := by
            split_ifs
            · exact PubLaSafe.pure hlf
            · exact PubLaSafe.pure hlf
            · simp only [StateT.run_bind]
              exact (lookupMultiF_la_safe C ℓ encT idOf N _ h hlf).bind fun ⟨_, h₁⟩ hh₁ =>
                (regSessMulti_la_safe C ℓ encT idOf N _ h₁ hh₁).bind fun ⟨_, _⟩ hh₂ =>
                  PubLaSafe.pure hh₂
            · exact PubLaSafe.pure hlf
          cases h.cache (vp.tcur + 1) with
          | none => exact hfallback
          | some q =>
            rcases q with ⟨Tc, _, _, _⟩
            by_cases hTc : Tc = Tn <;> simp only [hTc, ↓reduceIte]
            · exact PubLaSafe.pure hlf
            · exact hfallback
        rw [StateT.run_bind]
        refine hstart.bind fun ⟨res, h₁⟩ hh₁ => ?_
        rcases res with _ | (_ | ⟨_, _, rsv⟩)
        · simp only [pure_bind, StateT.run_pure]; exact PubLaSafe.pure hh₁
        · simp only [pure_bind, StateT.run_pure]; exact PubLaSafe.pure hh₁
        · simp only [pure_bind, Function.update_self]
          rw [StateT.run_bind]
          refine (hooksFSMulti_fsRecv_la_safe C ℓ encT idOf N cka prng Δcka mo gMain
            ctx P _ rsv _ _ rec h₁ hh₁).bind fun ⟨ro, _⟩ hh₂ => ?_
          rcases ro with _ | (_ | _) <;> (simp only [StateT.run_pure]; exact PubLaSafe.pure hh₂)
    · simp only [hc1, ↓reduceIte, pure_bind]
      cases vp.vR c.1.1 with
      | none => simp only [StateT.run_pure]; exact PubLaSafe.pure hlf
      | some v =>
        rw [StateT.run_bind]
        refine (hooksFSMulti_fsRecv_la_safe C ℓ encT idOf N cka prng Δcka mo gMain
          ctx P c.1.1 v c.1 c.2 rec h hlf).bind fun ⟨ro, _⟩ hh₂ => ?_
        rcases ro with _ | (_ | _) <;> (simp only [StateT.run_pure]; exact PubLaSafe.pure hh₂)

end SharedHooksLaSafe

end WithParams

end IdealPubRunner

end

end Computational.Proofs.E2E.SessionAuthMultiEnd
