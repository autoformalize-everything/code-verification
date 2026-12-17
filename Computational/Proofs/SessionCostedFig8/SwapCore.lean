/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Fig8SchemeBridge -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuth -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperDefs -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperShiftedFS -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperShiftedCKA -- proof-setup: allow-public-import

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party CKAScheme PRFPRNG FSAEADScheme)
open CryptoGames.CKA (DHFun dhScheme)
open CryptoGames.SM (Record Config Pos)
open CryptoGames.SM.Engine (Policy VP Ctx EState Hooks
  vSend vSendStep1 vSend_eq_bind vRecv commitE abortE transmitE challE deliverE injectE
  corrE coinsE implE run_liftH_bind epMgmt_st_eq)
open CryptoGames.SM.Construction (PartyState SchemeAdversary Header Mode CKAState
  sampleT hooksCKA hooksCKA_startRecv_rs initCKA initCKARaw)
open CryptoGames.SM.Construction.DeliverForge (deliverForgeEGen deliverForgeE deliverForgeEB1
  injectEB1 corrEPaper corrEShiftedPaper afterCorrShifted implEDFPaper)
open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuth (bucketAuthCfg
  hooksCKABucket implCKABucket runCKAAuthBucket)
open Computational.Proofs.ReductionDsl.Fig8Atomic (dhSchemeFb)
open CryptoVerification.LibsignalSession.Fig8SchemeBridge (DdhRoleOk CkaStateInv
  OptPartySync OptCKASync ckaFullImpl optPartySync_of_epoch_eq simulateQ_ckaFullImpl_liftProb
  ddhRoleOk_initA ddhRoleOk_initB record_st_eq)

namespace Computational.Proofs.SessionCostedFig8.SwapCore

local notation "DdhSt" Pt:arg => CryptoGames.CKA.DDH.State (BitVec 256) Pt

/-! ## Unified CKA-sync engine lemmas -/

section CkaSyncEngine

/-- Hook-level synchronization invariants between `dhSchemeFb` and `dhScheme` CKA hooks. -/
structure CkaSyncPkg {Pt RSt SS RS M E HS : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited E]
    (Dh : DHFun (BitVec 256) Pt) (Δgame tStarGame : ℕ)
    (hk₁ hk₂ : Hooks (CryptoGames.CKA.spec (DdhSt Pt) (BitVec 256) Pt Pt) HS
      (DdhSt Pt) Pt RSt SS RS M E (BitVec 256) (Option (DdhSt Pt)) RSt SS RS) : Prop where
  vSend_sync : ∀ ctx P s m pair r h sc,
    CkaStateInv sc → OptPartySync sc P s →
    (simulateQ (ckaFullImpl (dhScheme Dh) Δgame tStarGame)
      ((vSend hk₁ ctx P s m pair r).run h)).run sc =
    (simulateQ (ckaFullImpl (dhScheme Dh) Δgame tStarGame)
      ((vSend hk₂ ctx P s m pair r).run h)).run sc ∧
    ∀ z ∈ support ((simulateQ (ckaFullImpl (dhScheme Dh) Δgame tStarGame)
      ((vSend hk₂ ctx P s m pair r).run h)).run sc),
      CkaStateInv z.2 ∧
      ∀ st' ct, z.1.1 = some (st', ct) →
        OptPartySync z.2 P st' ∧ ∀ Q, Q ≠ P → z.2.epoch Q = sc.epoch Q
  vRecv_pure : ∀ ctx P s c rec_ h sc,
    OptPartySync sc P s →
    (vRecv hk₁ ctx P s c rec_).run h = (vRecv hk₂ ctx P s c rec_).run h ∧
    ∃ out,
      (vRecv hk₂ ctx P s c rec_).run h = pure out ∧
      ∀ st' t' i' m', out.1 = some (some (st', t', i', m')) →
        st'.id = P ∧
        (((decide (s.tcur < st'.tcur) && s.γ.isNone) = false ∧ OptPartySync sc P st') ∨
         ((decide (s.tcur < st'.tcur) && s.γ.isNone) = true ∧ st'.γ = none ∧
          st'.tcur = sc.epoch P + 1))
  commit_sync : ∀ s P old new pos es sc,
    CkaStateInv sc →
    (∀ Q, OptPartySync sc Q (s.st Q)) →
    (es.abort = false → ∀ Q, OptPartySync sc Q (es.g.st Q)) →
    (new.id = P ∧
      (((decide (old.tcur < new.tcur) && old.γ.isNone) = false ∧ OptPartySync sc P new) ∨
       ((decide (old.tcur < new.tcur) && old.γ.isNone) = true ∧ new.γ = none ∧
        new.tcur = sc.epoch P + 1))) →
    (commitE hk₁ s P old new pos).run es = (commitE hk₂ s P old new pos).run es ∧
    ∀ z ∈ support ((simulateQ (ckaFullImpl (dhScheme Dh) Δgame tStarGame)
      ((commitE hk₂ s P old new pos).run es)).run sc),
      CkaStateInv z.2 ∧
      (z.1.1 = none → OptCKASync z.1.2 z.2) ∧
      (∀ s₁, z.1.1 = some s₁ → z.1.2.abort = es.abort ∧ ∀ Q, OptPartySync z.2 Q (s₁.st Q))
  reveal_sync :
    hk₁.reveal = hk₂.reveal ∧
    ∀ ctx P vp h sc, CkaStateInv sc →
      ∀ z ∈ support ((simulateQ (ckaFullImpl (dhScheme Dh) Δgame tStarGame)
        ((hk₂.reveal ctx P vp).run h)).run sc), z.2 = sc

lemma vSend_ckaSync_of_step1 {Pt RSt SS RS M E HS : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited E]
    {Dh : DHFun (BitVec 256) Pt} {Δgame tStarGame : ℕ}
    {hk₁ hk₂ : Hooks (CryptoGames.CKA.spec (DdhSt Pt) (BitVec 256) Pt Pt) HS
      (DdhSt Pt) Pt RSt SS RS M E (BitVec 256) (Option (DdhSt Pt)) RSt SS RS}
    (hFsEq : hk₁.fsSend = hk₂.fsSend)
    (hFsPure : ∀ ctx P t ss hdr m pair, ∃ ss' e,
      hk₂.fsSend ctx P t ss hdr m pair = pure (some (ss', e)))
    {ctx : Ctx (Option (DdhSt Pt)) Pt RSt SS RS M E} {P : Party}
    {s : VP (Option (DdhSt Pt)) Pt RSt SS RS} {m : M} {pair : Option (M × M)}
    {r : Option (BitVec 256)} {h : HS} {sc : CryptoGames.CKA.GameState (DdhSt Pt) Pt}
    (hStep1 :
      (simulateQ (ckaFullImpl (dhScheme Dh) Δgame tStarGame)
        ((vSendStep1 hk₁ ctx P s r).run h)).run sc =
      (simulateQ (ckaFullImpl (dhScheme Dh) Δgame tStarGame)
        ((vSendStep1 hk₂ ctx P s r).run h)).run sc ∧
      ∀ w ∈ support ((simulateQ (ckaFullImpl (dhScheme Dh) Δgame tStarGame)
        ((vSendStep1 hk₂ ctx P s r).run h)).run sc),
        CkaStateInv w.2 ∧
        ∀ s₁, w.1.1 = some s₁ → OptPartySync w.2 P s₁ ∧ ∀ Q, Q ≠ P → w.2.epoch Q = sc.epoch Q) :
    (simulateQ (ckaFullImpl (dhScheme Dh) Δgame tStarGame)
      ((vSend hk₁ ctx P s m pair r).run h)).run sc =
    (simulateQ (ckaFullImpl (dhScheme Dh) Δgame tStarGame)
      ((vSend hk₂ ctx P s m pair r).run h)).run sc ∧
    ∀ z ∈ support ((simulateQ (ckaFullImpl (dhScheme Dh) Δgame tStarGame)
      ((vSend hk₂ ctx P s m pair r).run h)).run sc),
      CkaStateInv z.2 ∧
      ∀ st' ct, z.1.1 = some (st', ct) →
        OptPartySync z.2 P st' ∧ ∀ Q, Q ≠ P → z.2.epoch Q = sc.epoch Q := by
  rw [vSend_eq_bind, vSend_eq_bind, StateT.run_bind, StateT.run_bind,
    simulateQ_bind, simulateQ_bind, StateT.run_bind, StateT.run_bind, hStep1.1, hFsEq]
  refine ⟨rfl, fun z hz => ?_⟩
  rw [mem_support_bind_iff] at hz
  obtain ⟨⟨⟨s₁?, h₁⟩, sc₁⟩, hw, hz⟩ := hz
  have ⟨hsc₁, hs₁Sync⟩ := hStep1.2 _ hw
  rcases s₁? with _ | s₁
  · simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz; exact ⟨hsc₁, fun _ _ hEq => by cases hEq⟩
  · have ⟨hs₁P, hepQ⟩ := hs₁Sync s₁ rfl
    rcases hvS : s₁.vS with _ | v
    · simp only [hvS, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz; exact ⟨hsc₁, fun _ _ hEq => by cases hEq; exact ⟨hs₁P, hepQ⟩⟩
    · obtain ⟨ss', e', hfs⟩ := hFsPure ctx P s₁.tcur v (s₁.tcur, s₁.curCkaMsg) m pair
      simp only [hvS, hfs, pure_bind, StateT.run_pure, simulateQ_pure, support_pure,
        Set.mem_singleton_iff] at hz
      subst hz; exact ⟨hsc₁, fun _ _ hEq => by cases hEq; exact ⟨hs₁P, hepQ⟩⟩

variable {Pt RSt SS RS M E HS : Type}
  [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited E]

lemma transmitE_ckaSync_eq
    {Dh : DHFun (BitVec 256) Pt} {Δgame tStarGame : ℕ}
    {hk₁ hk₂ : Hooks (CryptoGames.CKA.spec (DdhSt Pt) (BitVec 256) Pt Pt) HS
      (DdhSt Pt) Pt RSt SS RS M E (BitVec 256) (Option (DdhSt Pt)) RSt SS RS}
    (pkg : CkaSyncPkg Dh Δgame tStarGame hk₁ hk₂)
    (Δ qep : ℕ) (π : Policy) (P : Party) (m : M) (r : Option (BitVec 256))
    (es : EState (VP (Option (DdhSt Pt)) Pt RSt SS RS) M (Header Pt × E) HS)
    (sc : CryptoGames.CKA.GameState (DdhSt Pt) Pt) (hSync : OptCKASync es sc) :
    (simulateQ (ckaFullImpl (dhScheme Dh) Δgame tStarGame)
      ((transmitE hk₁ Δ qep π (P, m, r)).run es)).run sc =
    (simulateQ (ckaFullImpl (dhScheme Dh) Δgame tStarGame)
      ((transmitE hk₂ Δ qep π (P, m, r)).run es)).run sc ∧
    ∀ z ∈ support ((simulateQ (ckaFullImpl (dhScheme Dh) Δgame tStarGame)
      ((transmitE hk₂ Δ qep π (P, m, r)).run es)).run sc),
      OptCKASync z.1.2 z.2 := by
  unfold transmitE abortE
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  by_cases hab : (es.abort || es.g.win) = true
  · simp only [hab, ↓reduceIte, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff]
    exact ⟨trivial, fun _ h => by subst h; exact hSync⟩
  · have habF : es.abort = false := (Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hab)).1
    simp only [hab, Bool.false_eq_true, ↓reduceIte]
    rcases hep : es.g.epMgmt Δ qep P r.isSome with _ | s₁
    · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff]
      exact ⟨trivial, fun _ h => by subst h; exact hSync⟩
    · by_cases hdoom : π.leakDoom es.g s₁ = true
      · simp only [hdoom, ↓reduceIte, StateT.run_bind, StateT.run_modify, StateT.run_pure,
          pure_bind, simulateQ_pure, support_pure, Set.mem_singleton_iff]
        exact ⟨trivial, fun _ h => by subst h; exact ⟨hSync.1, fun h' => nomatch h'⟩⟩
      · have hs₁All : ∀ Q, OptPartySync sc Q (s₁.st Q) := fun Q => by
          rw [epMgmt_st_eq hep]; exact hSync.2 habF Q
        have hvs := pkg.vSend_sync s₁ P (s₁.st P) m none r es.h sc hSync.1 (hs₁All P)
        simp only [hdoom, Bool.false_eq_true, ↓reduceIte]
        rw [run_liftH_bind, run_liftH_bind]
        simp only [simulateQ_bind, StateT.run_bind, hvs.1]
        refine ⟨trivial, fun z hz => ?_⟩
        rw [mem_support_bind_iff] at hz
        obtain ⟨⟨⟨vsRes, h'⟩, sc₁⟩, hvsMem, hz⟩ := hz
        have ⟨hsc₁, hvsPost⟩ := hvs.2 _ hvsMem
        rcases vsRes with _ | ⟨st', ct⟩
        · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
            simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
          subst hz; exact ⟨hsc₁, fun h' => nomatch h'⟩
        · obtain ⟨hst'P, hepQ⟩ := hvsPost st' ct rfl
          simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
            simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
          subst hz
          refine ⟨hsc₁, fun _ Q => ?_⟩
          by_cases hQP : Q = P
          · subst hQP; simp [record_st_eq, hst'P]
          · simp [record_st_eq, Function.update_of_ne hQP]
            exact optPartySync_of_epoch_eq (hs₁All Q) (hepQ Q hQP)

lemma challE_ckaSync_eq
    {Dh : DHFun (BitVec 256) Pt} {Δgame tStarGame : ℕ}
    {hk₁ hk₂ : Hooks (CryptoGames.CKA.spec (DdhSt Pt) (BitVec 256) Pt Pt) HS
      (DdhSt Pt) Pt RSt SS RS M E (BitVec 256) (Option (DdhSt Pt)) RSt SS RS}
    (pkg : CkaSyncPkg Dh Δgame tStarGame hk₁ hk₂)
    (Δ qep : ℕ) (cfg : Config M) (π : Policy) (P : Party) (m₀ m₁ : M) (r : Option (BitVec 256))
    (es : EState (VP (Option (DdhSt Pt)) Pt RSt SS RS) M (Header Pt × E) HS)
    (sc : CryptoGames.CKA.GameState (DdhSt Pt) Pt) (hSync : OptCKASync es sc) :
    (simulateQ (ckaFullImpl (dhScheme Dh) Δgame tStarGame)
      ((challE hk₁ Δ qep cfg π (P, m₀, m₁, r)).run es)).run sc =
    (simulateQ (ckaFullImpl (dhScheme Dh) Δgame tStarGame)
      ((challE hk₂ Δ qep cfg π (P, m₀, m₁, r)).run es)).run sc ∧
    ∀ z ∈ support ((simulateQ (ckaFullImpl (dhScheme Dh) Δgame tStarGame)
      ((challE hk₂ Δ qep cfg π (P, m₀, m₁, r)).run es)).run sc),
      OptCKASync z.1.2 z.2 := by
  unfold challE abortE
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  by_cases hab : (es.abort || es.g.win) = true
  · simp only [hab, ↓reduceIte, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff]
    exact ⟨trivial, fun _ h => by subst h; exact hSync⟩
  · have habF : es.abort = false := (Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hab)).1
    simp only [hab, Bool.false_eq_true, ↓reduceIte]
    rcases hep : es.g.epMgmt Δ qep P r.isSome with _ | s₁
    · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff]
      exact ⟨trivial, fun _ h => by subst h; exact hSync⟩
    · by_cases hch : (!(s₁.safeCh Δ P) || !(cfg.challAllowedIn (s₁.epoch P))) = true
      · simp only [hch, ↓reduceIte, StateT.run_pure, simulateQ_pure, support_pure,
          Set.mem_singleton_iff]
        exact ⟨trivial, fun _ h => by subst h; exact hSync⟩
      · simp only [hch, Bool.false_eq_true, ↓reduceIte]
        by_cases hdoom : π.leakDoom es.g s₁ = true
        · simp only [hdoom, ↓reduceIte, StateT.run_bind, StateT.run_modify, StateT.run_pure,
            pure_bind, simulateQ_pure, support_pure, Set.mem_singleton_iff]
          exact ⟨trivial, fun _ h => by subst h; exact ⟨hSync.1, fun h' => nomatch h'⟩⟩
        · have hs₁All : ∀ Q, OptPartySync sc Q (s₁.st Q) := fun Q => by
            rw [epMgmt_st_eq hep]; exact hSync.2 habF Q
          have hvs := pkg.vSend_sync s₁ P (s₁.st P)
            ((cfg.challMsg (s₁.epoch P)).getD (if es.g.b then m₁ else m₀))
            (some (m₀, m₁)) r es.h sc hSync.1 (hs₁All P)
          simp only [hdoom, Bool.false_eq_true, ↓reduceIte]
          rw [run_liftH_bind, run_liftH_bind]
          simp only [simulateQ_bind, StateT.run_bind, hvs.1]
          refine ⟨trivial, fun z hz => ?_⟩
          rw [mem_support_bind_iff] at hz
          obtain ⟨⟨⟨vsRes, h'⟩, sc₁⟩, hvsMem, hz⟩ := hz
          have ⟨hsc₁, hvsPost⟩ := hvs.2 _ hvsMem
          rcases vsRes with _ | ⟨st', ct⟩
          · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
              simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
            subst hz; exact ⟨hsc₁, fun h' => nomatch h'⟩
          · obtain ⟨hst'P, hepQ⟩ := hvsPost st' ct rfl
            simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
              simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
            subst hz
            refine ⟨hsc₁, fun _ Q => ?_⟩
            by_cases hQP : Q = P
            · subst hQP; simp [record_st_eq, hst'P]
            · simp [record_st_eq, Function.update_of_ne hQP]
              exact optPartySync_of_epoch_eq (hs₁All Q) (hepQ Q hQP)

lemma deliverE_ckaSync_eq [DecidableEq M] [DecidableEq E]
    {Dh : DHFun (BitVec 256) Pt} {Δgame tStarGame : ℕ}
    {hk₁ hk₂ : Hooks (CryptoGames.CKA.spec (DdhSt Pt) (BitVec 256) Pt Pt) HS
      (DdhSt Pt) Pt RSt SS RS M E (BitVec 256) (Option (DdhSt Pt)) RSt SS RS}
    (pkg : CkaSyncPkg Dh Δgame tStarGame hk₁ hk₂)
    (maxSkip : ℕ) (cfg : Config M) (P : Party) (c : Header Pt × E)
    (es : EState (VP (Option (DdhSt Pt)) Pt RSt SS RS) M (Header Pt × E) HS)
    (sc : CryptoGames.CKA.GameState (DdhSt Pt) Pt) (hSync : OptCKASync es sc) :
    (simulateQ (ckaFullImpl (dhScheme Dh) Δgame tStarGame)
      ((deliverE hk₁ maxSkip cfg (P, c)).run es)).run sc =
    (simulateQ (ckaFullImpl (dhScheme Dh) Δgame tStarGame)
      ((deliverE hk₂ maxSkip cfg (P, c)).run es)).run sc ∧
    ∀ z ∈ support ((simulateQ (ckaFullImpl (dhScheme Dh) Δgame tStarGame)
      ((deliverE hk₂ maxSkip cfg (P, c)).run es)).run sc),
      OptCKASync z.1.2 z.2 := by
  unfold deliverE abortE
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  by_cases hab : (es.abort || es.g.win) = true
  · simp only [hab, ↓reduceIte, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff]
    exact ⟨trivial, fun _ h => by subst h; exact hSync⟩
  · have habF : es.abort = false := (Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hab)).1
    simp only [hab, Bool.false_eq_true, ↓reduceIte]
    rcases htr : es.g.inTransit P.other c with _ | r
    · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff]
      exact ⟨trivial, fun _ h => by subst h; exact hSync⟩
    · obtain ⟨hvrEq, ⟨⟨vrRes, h'⟩, hvrPure, hvrPost⟩⟩ :=
        pkg.vRecv_pure es.g P (es.g.st P) c (some r) es.h sc (hSync.2 habF P)
      rw [run_liftH_bind, run_liftH_bind]
      simp only [hvrEq, hvrPure, pure_bind]
      rcases vrRes with _ | _ | ⟨st', t', i', m'⟩
      · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
          simulateQ_pure, support_pure, Set.mem_singleton_iff]
        exact ⟨trivial, fun _ h => by subst h; exact ⟨hSync.1, fun h' => nomatch h'⟩⟩
      · split_ifs <;>
          (simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
             simulateQ_pure, support_pure, Set.mem_singleton_iff]
           exact ⟨trivial, fun _ h => by subst h; exact hSync⟩)
      · have hcm := pkg.commit_sync es.g P (es.g.st P) st' r.pos { es with h := h' } sc
          hSync.1 (hSync.2 habF) hSync.2 (hvrPost st' t' i' m' rfl)
        simp only [StateT.run_bind, simulateQ_bind, hcm.1]
        refine ⟨trivial, fun z hz => ?_⟩
        rw [mem_support_bind_iff] at hz
        obtain ⟨⟨⟨cmRes, es₁⟩, sc₁⟩, hcmMem, hz⟩ := hz
        obtain ⟨hsc₁, hcmNone, hcmSome⟩ := hcm.2 _ hcmMem
        rcases cmRes with _ | s₁
        · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
          subst hz; exact hcmNone rfl
        · obtain ⟨_, hs₁Sync⟩ := hcmSome s₁ rfl
          simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
            simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
          subst hz; refine ⟨hsc₁, fun _ Q => ?_⟩; split_ifs <;> exact hs₁Sync Q

lemma injectE_ckaSync_eq [DecidableEq E]
    {Dh : DHFun (BitVec 256) Pt} {Δgame tStarGame : ℕ}
    {hk₁ hk₂ : Hooks (CryptoGames.CKA.spec (DdhSt Pt) (BitVec 256) Pt Pt) HS
      (DdhSt Pt) Pt RSt SS RS M E (BitVec 256) (Option (DdhSt Pt)) RSt SS RS}
    (pkg : CkaSyncPkg Dh Δgame tStarGame hk₁ hk₂)
    (Δ qep : ℕ) (cfg : Config M) (P : Party) (c : Header Pt × E)
    (es : EState (VP (Option (DdhSt Pt)) Pt RSt SS RS) M (Header Pt × E) HS)
    (sc : CryptoGames.CKA.GameState (DdhSt Pt) Pt) (hSync : OptCKASync es sc) :
    (simulateQ (ckaFullImpl (dhScheme Dh) Δgame tStarGame)
      ((injectE hk₁ Δ qep cfg (P, c)).run es)).run sc =
    (simulateQ (ckaFullImpl (dhScheme Dh) Δgame tStarGame)
      ((injectE hk₂ Δ qep cfg (P, c)).run es)).run sc ∧
    ∀ z ∈ support ((simulateQ (ckaFullImpl (dhScheme Dh) Δgame tStarGame)
      ((injectE hk₂ Δ qep cfg (P, c)).run es)).run sc),
      OptCKASync z.1.2 z.2 := by
  unfold injectE abortE
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  by_cases href :
      (es.abort || es.g.win || (es.g.inTransit P.other c).isSome || !(es.g.safeInj Δ)) = true
  · simp only [href, ↓reduceIte, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff]
    exact ⟨trivial, fun _ h => by subst h; exact hSync⟩
  · have habF : es.abort = false := by
      cases h : es.abort
      · rfl
      · simp [h] at href
    obtain ⟨hvrEq, ⟨⟨vrRes, h'⟩, hvrPure, hvrPost⟩⟩ :=
      pkg.vRecv_pure es.g P (es.g.st P) c none es.h sc (hSync.2 habF P)
    simp only [href, Bool.false_eq_true, ↓reduceIte]
    rw [run_liftH_bind, run_liftH_bind]
    simp only [hvrEq, hvrPure, pure_bind]
    rcases vrRes with _ | _ | ⟨st', t', i', m'⟩
    · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
        simulateQ_pure, support_pure, Set.mem_singleton_iff]
      exact ⟨trivial, fun _ h => by subst h; exact ⟨hSync.1, fun h' => nomatch h'⟩⟩
    · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff]
      exact ⟨trivial, fun _ h => by subst h; exact hSync⟩
    · by_cases hqep : qep + 1 < t'
      · simp only [hqep, ↓reduceIte, StateT.run_pure, simulateQ_pure, support_pure,
          Set.mem_singleton_iff]
        exact ⟨trivial, fun _ h => by subst h; exact hSync⟩
      · simp only [hqep, ↓reduceIte]
        by_cases htriv : es.g.trivial Δ ⟨P.other, t', i'⟩ = true
        · have hcm := pkg.commit_sync es.g P (es.g.st P) st' ⟨P.other, t', i'⟩
            { es with h := h' } sc hSync.1 (hSync.2 habF) hSync.2 (hvrPost st' t' i' m' rfl)
          simp only [htriv, ↓reduceIte, StateT.run_bind, simulateQ_bind, hcm.1]
          refine ⟨trivial, fun z hz => ?_⟩
          rw [mem_support_bind_iff] at hz
          obtain ⟨⟨⟨cmRes, es₁⟩, sc₁⟩, hcmMem, hz⟩ := hz
          obtain ⟨hsc₁, hcmNone, hcmSome⟩ := hcm.2 _ hcmMem
          rcases cmRes with _ | s₁
          · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
            subst hz; exact hcmNone rfl
          · obtain ⟨_, hs₁Sync⟩ := hcmSome s₁ rfl
            simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
              simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
            subst hz; exact ⟨hsc₁, fun _ => hs₁Sync⟩
        · simp only [htriv, Bool.false_eq_true, ↓reduceIte]
          split_ifs <;>
            (simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
               simulateQ_pure, support_pure, Set.mem_singleton_iff]
             exact ⟨trivial, fun _ h => by subst h; exact hSync⟩)

lemma injectEB1_ckaSync_eq [DecidableEq M] [DecidableEq E]
    {Dh : DHFun (BitVec 256) Pt} {Δgame tStarGame : ℕ}
    {hk₁ hk₂ : Hooks (CryptoGames.CKA.spec (DdhSt Pt) (BitVec 256) Pt Pt) HS
      (DdhSt Pt) Pt RSt SS RS M E (BitVec 256) (Option (DdhSt Pt)) RSt SS RS}
    (pkg : CkaSyncPkg Dh Δgame tStarGame hk₁ hk₂)
    (qep tStar : ℕ) (cfg : Config M) (P : Party) (c : Header Pt × E)
    (es : EState (VP (Option (DdhSt Pt)) Pt RSt SS RS) M (Header Pt × E) HS)
    (sc : CryptoGames.CKA.GameState (DdhSt Pt) Pt) (hSync : OptCKASync es sc) :
    (simulateQ (ckaFullImpl (dhScheme Dh) Δgame tStarGame)
      ((injectEB1 hk₁ qep tStar cfg (P, c)).run es)).run sc =
    (simulateQ (ckaFullImpl (dhScheme Dh) Δgame tStarGame)
      ((injectEB1 hk₂ qep tStar cfg (P, c)).run es)).run sc ∧
    ∀ z ∈ support ((simulateQ (ckaFullImpl (dhScheme Dh) Δgame tStarGame)
      ((injectEB1 hk₂ qep tStar cfg (P, c)).run es)).run sc),
      OptCKASync z.1.2 z.2 := by
  unfold injectEB1 abortE
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  by_cases href :
      (es.abort || es.g.win || (es.g.inTransit P.other c).isSome || !(es.g.safeInj 2)) = true
  · simp only [href, ↓reduceIte, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff]
    exact ⟨trivial, fun _ h => by subst h; exact hSync⟩
  · have habF : es.abort = false := by
      cases h : es.abort
      · rfl
      · simp [h] at href
    obtain ⟨hvrEq, ⟨⟨vrRes, h'⟩, hvrPure, hvrPost⟩⟩ :=
      pkg.vRecv_pure es.g P (es.g.st P) c none es.h sc (hSync.2 habF P)
    simp only [href, Bool.false_eq_true, ↓reduceIte]
    rw [run_liftH_bind, run_liftH_bind]
    simp only [hvrEq, hvrPure, pure_bind]
    rcases vrRes with _ | _ | ⟨st', t', i', m'⟩
    · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
        simulateQ_pure, support_pure, Set.mem_singleton_iff]
      exact ⟨trivial, fun _ h => by subst h; exact ⟨hSync.1, fun h' => nomatch h'⟩⟩
    · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff]
      exact ⟨trivial, fun _ h => by subst h; exact hSync⟩
    · by_cases hqep : qep + 1 < t'
      · simp only [hqep, ↓reduceIte, StateT.run_pure, simulateQ_pure, support_pure,
          Set.mem_singleton_iff]
        exact ⟨trivial, fun _ h => by subst h; exact hSync⟩
      · simp only [hqep, ↓reduceIte]
        by_cases htriv :
            CryptoGames.SM.Construction.DeliverForge.trivB1 tStar es.g ⟨P.other, t', i'⟩ = true
        · have hcm := pkg.commit_sync es.g P (es.g.st P) st' ⟨P.other, t', i'⟩
            { es with h := h' } sc hSync.1 (hSync.2 habF) hSync.2 (hvrPost st' t' i' m' rfl)
          simp only [htriv, ↓reduceIte, StateT.run_bind, simulateQ_bind, hcm.1]
          refine ⟨trivial, fun z hz => ?_⟩
          rw [mem_support_bind_iff] at hz
          obtain ⟨⟨⟨cmRes, es₁⟩, sc₁⟩, hcmMem, hz⟩ := hz
          obtain ⟨hsc₁, hcmNone, hcmSome⟩ := hcm.2 _ hcmMem
          rcases cmRes with _ | s₁
          · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
            subst hz; exact hcmNone rfl
          · obtain ⟨_, hs₁Sync⟩ := hcmSome s₁ rfl
            simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
              simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
            subst hz; exact ⟨hsc₁, fun _ => hs₁Sync⟩
        · simp only [htriv, Bool.false_eq_true, ↓reduceIte]
          split_ifs <;>
            (simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
               simulateQ_pure, support_pure, Set.mem_singleton_iff]
             exact ⟨trivial, fun _ h => by subst h; exact hSync⟩)

lemma deliverForgeEGen_ckaSync_eq [DecidableEq E]
    {Dh : DHFun (BitVec 256) Pt} {Δgame tStarGame : ℕ}
    {hk₁ hk₂ : Hooks (CryptoGames.CKA.spec (DdhSt Pt) (BitVec 256) Pt Pt) HS
      (DdhSt Pt) Pt RSt SS RS M E (BitVec 256) (Option (DdhSt Pt)) RSt SS RS}
    (pkg : CkaSyncPkg Dh Δgame tStarGame hk₁ hk₂)
    (qep : ℕ) (cfg : Config M)
    (triv : CryptoGames.SM.GameState (VP (Option (DdhSt Pt)) Pt RSt SS RS) M (Header Pt × E) → Pos → Bool)
    (P : Party) (c c' : Header Pt × E)
    (es : EState (VP (Option (DdhSt Pt)) Pt RSt SS RS) M (Header Pt × E) HS)
    (sc : CryptoGames.CKA.GameState (DdhSt Pt) Pt) (hSync : OptCKASync es sc) :
    (simulateQ (ckaFullImpl (dhScheme Dh) Δgame tStarGame)
      ((deliverForgeEGen hk₁ qep cfg triv (P, c, c')).run es)).run sc =
    (simulateQ (ckaFullImpl (dhScheme Dh) Δgame tStarGame)
      ((deliverForgeEGen hk₂ qep cfg triv (P, c, c')).run es)).run sc ∧
    ∀ z ∈ support ((simulateQ (ckaFullImpl (dhScheme Dh) Δgame tStarGame)
      ((deliverForgeEGen hk₂ qep cfg triv (P, c, c')).run es)).run sc),
      OptCKASync z.1.2 z.2 := by
  unfold deliverForgeEGen abortE
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  by_cases hab : (es.abort || es.g.win) = true
  · simp only [hab, ↓reduceIte, StateT.run_pure, simulateQ_pure, support_pure,
      Set.mem_singleton_iff]
    exact ⟨trivial, fun _ h => by subst h; exact hSync⟩
  · have habF : es.abort = false := (Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hab)).1
    simp only [hab, Bool.false_eq_true, ↓reduceIte]
    rcases htr : es.g.inTransit P.other c with _ | r
    · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff]
      exact ⟨trivial, fun _ h => by subst h; exact hSync⟩
    · dsimp only
      by_cases href :
          ((es.g.inTransit P.other c').isSome || es.g.comp.contains r.pos || c.1 != c'.1) = true
      · simp only [href, ↓reduceIte, StateT.run_pure, simulateQ_pure, support_pure,
          Set.mem_singleton_iff]
        exact ⟨trivial, fun _ h => by subst h; exact hSync⟩
      · simp only [href, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hvrEq, ⟨⟨vrRes, h'⟩, hvrPure, hvrPost⟩⟩ :=
          pkg.vRecv_pure es.g P (es.g.st P) c' none es.h sc (hSync.2 habF P)
        rw [run_liftH_bind, run_liftH_bind]
        simp only [hvrEq, hvrPure, pure_bind]
        rcases vrRes with _ | _ | ⟨st', t', i', m'⟩
        · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
            simulateQ_pure, support_pure, Set.mem_singleton_iff]
          exact ⟨trivial, fun _ h => by subst h; exact ⟨hSync.1, fun h' => nomatch h'⟩⟩
        · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff]
          exact ⟨trivial, fun _ h => by subst h; exact hSync⟩
        · dsimp only
          by_cases hqep : (decide (qep + 1 < t') || (t' != r.pos.epoch)) = true
          · simp only [hqep, ↓reduceIte, StateT.run_pure, simulateQ_pure, support_pure,
              Set.mem_singleton_iff]
            exact ⟨trivial, fun _ h => by subst h; exact hSync⟩
          · simp only [hqep, Bool.false_eq_true, ↓reduceIte]
            split_ifs with htriv
            · have hcm := pkg.commit_sync es.g P (es.g.st P) st' ⟨P.other, t', i'⟩
                { es with h := h' } sc hSync.1 (hSync.2 habF) hSync.2 (hvrPost st' t' i' m' rfl)
              simp only [StateT.run_bind, simulateQ_bind, hcm.1]
              refine ⟨trivial, fun z hz => ?_⟩
              rw [mem_support_bind_iff] at hz
              obtain ⟨⟨⟨cmRes, es₁⟩, sc₁⟩, hcmMem, hz⟩ := hz
              obtain ⟨hsc₁, hcmNone, hcmSome⟩ := hcm.2 _ hcmMem
              rcases cmRes with _ | s₁
              · simp only [StateT.run_pure, simulateQ_pure, support_pure,
                  Set.mem_singleton_iff] at hz
                subst hz; exact hcmNone rfl
              · obtain ⟨_, hs₁Sync⟩ := hcmSome s₁ rfl
                simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
                  simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
                subst hz; exact ⟨hsc₁, fun _ => hs₁Sync⟩
            · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
                simulateQ_pure, support_pure, Set.mem_singleton_iff]
              exact ⟨trivial, fun _ h => by subst h; exact hSync⟩
            · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff]
              exact ⟨trivial, fun _ h => by subst h; exact hSync⟩

lemma corrE_ckaSync_eq
    {Dh : DHFun (BitVec 256) Pt} {Δgame tStarGame : ℕ}
    {hk₁ hk₂ : Hooks (CryptoGames.CKA.spec (DdhSt Pt) (BitVec 256) Pt Pt) HS
      (DdhSt Pt) Pt RSt SS RS M E (BitVec 256) (Option (DdhSt Pt)) RSt SS RS}
    (pkg : CkaSyncPkg Dh Δgame tStarGame hk₁ hk₂)
    (π : Policy) (P : Party)
    (es : EState (VP (Option (DdhSt Pt)) Pt RSt SS RS) M (Header Pt × E) HS)
    (sc : CryptoGames.CKA.GameState (DdhSt Pt) Pt) (hSync : OptCKASync es sc) :
    (simulateQ (ckaFullImpl (dhScheme Dh) Δgame tStarGame)
      ((corrE hk₁ π P).run es)).run sc =
    (simulateQ (ckaFullImpl (dhScheme Dh) Δgame tStarGame)
      ((corrE hk₂ π P).run es)).run sc ∧
    ∀ z ∈ support ((simulateQ (ckaFullImpl (dhScheme Dh) Δgame tStarGame)
      ((corrE hk₂ π P).run es)).run sc),
      OptCKASync z.1.2 z.2 := by
  unfold corrE abortE
  simp only [StateT.run_bind, StateT.run_get, pure_bind, pkg.reveal_sync.1]
  refine ⟨trivial, fun z hz => ?_⟩
  by_cases href : (es.abort || es.g.win || !(es.g.corrAllowed P)) = true
  · simp only [href, ↓reduceIte, StateT.run_pure, simulateQ_pure, support_pure,
      Set.mem_singleton_iff] at hz; subst hz; exact hSync
  · simp only [href, Bool.false_eq_true, ↓reduceIte] at hz
    by_cases hdoom : (π.leakDoom es.g (es.g.afterCorr P) || π.corrDoom es.g P) = true
    · simp only [hdoom, ↓reduceIte, StateT.run_bind, StateT.run_modify, StateT.run_pure,
        pure_bind, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz; exact ⟨hSync.1, fun h' => nomatch h'⟩
    · simp only [hdoom, Bool.false_eq_true, ↓reduceIte] at hz
      rw [run_liftH_bind] at hz
      simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
      obtain ⟨⟨⟨revRes, h'⟩, sc₁⟩, hrev, hz⟩ := hz
      have hsc₁_eq := pkg.reveal_sync.2 es.g P (es.g.st P) es.h sc hSync.1 _ hrev
      subst hsc₁_eq
      rcases revRes with _ | stP <;>
        (simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
           simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz)
      · exact ⟨hSync.1, fun h' => nomatch h'⟩
      · exact hSync

lemma corrEPaper_ckaSync_eq
    {Dh : DHFun (BitVec 256) Pt} {Δgame tStarGame : ℕ}
    {hk₁ hk₂ : Hooks (CryptoGames.CKA.spec (DdhSt Pt) (BitVec 256) Pt Pt) HS
      (DdhSt Pt) Pt RSt SS RS M E (BitVec 256) (Option (DdhSt Pt)) RSt SS RS}
    (pkg : CkaSyncPkg Dh Δgame tStarGame hk₁ hk₂)
    (π : Policy) (P : Party)
    (es : EState (VP (Option (DdhSt Pt)) Pt RSt SS RS) M (Header Pt × E) HS)
    (sc : CryptoGames.CKA.GameState (DdhSt Pt) Pt) (hSync : OptCKASync es sc) :
    (simulateQ (ckaFullImpl (dhScheme Dh) Δgame tStarGame)
      ((corrEPaper hk₁ π P).run es)).run sc =
    (simulateQ (ckaFullImpl (dhScheme Dh) Δgame tStarGame)
      ((corrEPaper hk₂ π P).run es)).run sc ∧
    ∀ z ∈ support ((simulateQ (ckaFullImpl (dhScheme Dh) Δgame tStarGame)
      ((corrEPaper hk₂ π P).run es)).run sc),
      OptCKASync z.1.2 z.2 := by
  unfold corrEPaper abortE
  simp only [StateT.run_bind, StateT.run_get, pure_bind, pkg.reveal_sync.1]
  refine ⟨trivial, fun z hz => ?_⟩
  by_cases href : (es.abort || es.g.win || !(es.g.corrAllowedPaper P)) = true
  · simp only [href, ↓reduceIte, StateT.run_pure, simulateQ_pure, support_pure,
      Set.mem_singleton_iff] at hz; subst hz; exact hSync
  · simp only [href, Bool.false_eq_true, ↓reduceIte] at hz
    by_cases hdoom : (π.leakDoom es.g (es.g.afterCorr P) || π.corrDoom es.g P) = true
    · simp only [hdoom, ↓reduceIte, StateT.run_bind, StateT.run_modify, StateT.run_pure,
        pure_bind, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz; exact ⟨hSync.1, fun h' => nomatch h'⟩
    · simp only [hdoom, Bool.false_eq_true, ↓reduceIte] at hz
      rw [run_liftH_bind] at hz
      simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
      obtain ⟨⟨⟨revRes, h'⟩, sc₁⟩, hrev, hz⟩ := hz
      have hsc₁_eq := pkg.reveal_sync.2 es.g P (es.g.st P) es.h sc hSync.1 _ hrev
      subst hsc₁_eq
      rcases revRes with _ | stP <;>
        (simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
           simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz)
      · exact ⟨hSync.1, fun h' => nomatch h'⟩
      · exact hSync

lemma corrEShiftedPaper_ckaSync_eq
    {Dh : DHFun (BitVec 256) Pt} {Δgame tStarGame : ℕ}
    {hk₁ hk₂ : Hooks (CryptoGames.CKA.spec (DdhSt Pt) (BitVec 256) Pt Pt) HS
      (DdhSt Pt) Pt RSt SS RS M E (BitVec 256) (Option (DdhSt Pt)) RSt SS RS}
    (pkg : CkaSyncPkg Dh Δgame tStarGame hk₁ hk₂)
    (l : ℕ) (π : Policy) (P : Party)
    (es : EState (VP (Option (DdhSt Pt)) Pt RSt SS RS) M (Header Pt × E) HS)
    (sc : CryptoGames.CKA.GameState (DdhSt Pt) Pt) (hSync : OptCKASync es sc) :
    (simulateQ (ckaFullImpl (dhScheme Dh) Δgame tStarGame)
      ((corrEShiftedPaper l hk₁ π P).run es)).run sc =
    (simulateQ (ckaFullImpl (dhScheme Dh) Δgame tStarGame)
      ((corrEShiftedPaper l hk₂ π P).run es)).run sc ∧
    ∀ z ∈ support ((simulateQ (ckaFullImpl (dhScheme Dh) Δgame tStarGame)
      ((corrEShiftedPaper l hk₂ π P).run es)).run sc),
      OptCKASync z.1.2 z.2 := by
  have hAfterSt : ∀ (s : CryptoGames.SM.GameState (VP (Option (DdhSt Pt)) Pt RSt SS RS)
      M (Header Pt × E)), (afterCorrShifted l s P).st = s.st := fun s => by
    unfold afterCorrShifted CryptoGames.SM.GameState.leak; split_ifs <;> rfl
  unfold corrEShiftedPaper abortE
  simp only [StateT.run_bind, StateT.run_get, pure_bind, pkg.reveal_sync.1]
  refine ⟨trivial, fun z hz => ?_⟩
  by_cases href : (es.abort || es.g.win || !(es.g.corrAllowedPaper P)) = true
  · simp only [href, ↓reduceIte, StateT.run_pure, simulateQ_pure, support_pure,
      Set.mem_singleton_iff] at hz; subst hz; exact hSync
  · simp only [href, Bool.false_eq_true, ↓reduceIte] at hz
    by_cases hdoom : (π.leakDoom es.g (afterCorrShifted l es.g P) || π.corrDoom es.g P) = true
    · simp only [hdoom, ↓reduceIte, StateT.run_bind, StateT.run_modify, StateT.run_pure,
        pure_bind, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz; exact ⟨hSync.1, fun h' => nomatch h'⟩
    · simp only [hdoom, Bool.false_eq_true, ↓reduceIte] at hz
      rw [run_liftH_bind] at hz
      simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
      obtain ⟨⟨⟨revRes, h'⟩, sc₁⟩, hrev, hz⟩ := hz
      have hsc₁_eq := pkg.reveal_sync.2 es.g P (es.g.st P) es.h sc hSync.1 _ hrev
      subst hsc₁_eq
      rcases revRes with _ | stP <;>
        (simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
           simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz)
      · exact ⟨hSync.1, fun h' => nomatch h'⟩
      · exact ⟨hSync.1, fun hab Q => by rw [hAfterSt]; exact hSync.2 hab Q⟩

lemma implE_ckaSync_eq [DecidableEq M] [DecidableEq E]
    {Dh : DHFun (BitVec 256) Pt} {Δgame tStarGame : ℕ}
    {hk₁ hk₂ : Hooks (CryptoGames.CKA.spec (DdhSt Pt) (BitVec 256) Pt Pt) HS
      (DdhSt Pt) Pt RSt SS RS M E (BitVec 256) (Option (DdhSt Pt)) RSt SS RS}
    (pkg : CkaSyncPkg Dh Δgame tStarGame hk₁ hk₂)
    (Δ qep maxSkip : ℕ) (cfg : Config M) (π : Policy)
    (es : EState (VP (Option (DdhSt Pt)) Pt RSt SS RS) M (Header Pt × E) HS)
    (sc : CryptoGames.CKA.GameState (DdhSt Pt) Pt)
    (t : (CryptoGames.SM.spec (PartyState (DdhSt Pt) Pt RSt SS RS) M (BitVec 256)
      (Header Pt × E)).Domain)
    (hSync : OptCKASync es sc) :
    (simulateQ (ckaFullImpl (dhScheme Dh) Δgame tStarGame)
      ((implE hk₁ Δ qep maxSkip cfg π (.inr t)).run es)).run sc =
    (simulateQ (ckaFullImpl (dhScheme Dh) Δgame tStarGame)
      ((implE hk₂ Δ qep maxSkip cfg π (.inr t)).run es)).run sc ∧
    ∀ z ∈ support ((simulateQ (ckaFullImpl (dhScheme Dh) Δgame tStarGame)
      ((implE hk₂ Δ qep maxSkip cfg π (.inr t)).run es)).run sc),
      OptCKASync z.1.2 z.2 := by
  rcases t with (((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P
  · exact transmitE_ckaSync_eq pkg Δ qep π P m r es sc hSync
  · exact challE_ckaSync_eq pkg Δ qep cfg π P m₀ m₁ r es sc hSync
  · exact deliverE_ckaSync_eq pkg maxSkip cfg P c es sc hSync
  · exact injectE_ckaSync_eq pkg Δ qep cfg P c es sc hSync
  · exact corrE_ckaSync_eq pkg π P es sc hSync

lemma implEDFPaper_ckaSync_eq [DecidableEq M] [DecidableEq E]
    {Dh : DHFun (BitVec 256) Pt} {Δgame tStarGame : ℕ}
    {hk₁ hk₂ : Hooks (CryptoGames.CKA.spec (DdhSt Pt) (BitVec 256) Pt Pt) HS
      (DdhSt Pt) Pt RSt SS RS M E (BitVec 256) (Option (DdhSt Pt)) RSt SS RS}
    (pkg : CkaSyncPkg Dh Δgame tStarGame hk₁ hk₂)
    (Δ qep maxSkip : ℕ) (cfg : Config M) (π : Policy)
    (es : EState (VP (Option (DdhSt Pt)) Pt RSt SS RS) M (Header Pt × E) HS)
    (sc : CryptoGames.CKA.GameState (DdhSt Pt) Pt)
    (t : (CryptoGames.SM.specDF (PartyState (DdhSt Pt) Pt RSt SS RS) M (BitVec 256)
      (Header Pt × E)).Domain)
    (hSync : OptCKASync es sc) :
    (simulateQ (ckaFullImpl (dhScheme Dh) Δgame tStarGame)
      ((implEDFPaper hk₁ Δ qep maxSkip cfg π (.inr t)).run es)).run sc =
    (simulateQ (ckaFullImpl (dhScheme Dh) Δgame tStarGame)
      ((implEDFPaper hk₂ Δ qep maxSkip cfg π (.inr t)).run es)).run sc ∧
    ∀ z ∈ support ((simulateQ (ckaFullImpl (dhScheme Dh) Δgame tStarGame)
      ((implEDFPaper hk₂ Δ qep maxSkip cfg π (.inr t)).run es)).run sc),
      OptCKASync z.1.2 z.2 := by
  rcases t with ((((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩
  · exact transmitE_ckaSync_eq pkg Δ qep π P m r es sc hSync
  · exact challE_ckaSync_eq pkg Δ qep cfg π P m₀ m₁ r es sc hSync
  · exact deliverE_ckaSync_eq pkg maxSkip cfg P c es sc hSync
  · exact injectE_ckaSync_eq pkg Δ qep cfg P c es sc hSync
  · exact corrEPaper_ckaSync_eq pkg π P es sc hSync
  · exact deliverForgeEGen_ckaSync_eq pkg qep cfg (fun s pos => s.trivial Δ pos) P c c' es sc hSync

omit [DecidableEq Pt] [Inhabited E] in
lemma coinsE_ckaSync_support
    (Dh : DHFun (BitVec 256) Pt) (Δgame tStarGame : ℕ) (n : ℕ)
    (es : EState (VP (Option (DdhSt Pt)) Pt RSt SS RS) M (Header Pt × E) HS)
    (sc : CryptoGames.CKA.GameState (DdhSt Pt) Pt)
    {u : Fin (n + 1)} {es' : EState (VP (Option (DdhSt Pt)) Pt RSt SS RS) M (Header Pt × E) HS}
    {sc' : CryptoGames.CKA.GameState (DdhSt Pt) Pt}
    (hmem : ((u, es'), sc') ∈ support
      ((simulateQ (ckaFullImpl (dhScheme Dh) Δgame tStarGame)
        (((coinsE n).run es :
          OracleComp (unifSpec + CryptoGames.CKA.spec (DdhSt Pt) (BitVec 256) Pt Pt) _))).run sc)) :
    es' = es ∧ sc' = sc := by
  simp only [coinsE, StateT.run_lift, simulateQ_bind, simulateQ_HasQuery_query,
    simulateQ_pure, StateT.run_bind, StateT.run_pure] at hmem
  have hInlQ : ckaFullImpl (dhScheme Dh) Δgame tStarGame (Sum.inl n) =
      StateT.lift ($ᵗ (Fin (n + 1)) : ProbComp (Fin (n + 1))) := rfl
  rw [hInlQ, StateT.run_lift] at hmem
  simp only [bind_assoc, pure_bind, mem_support_bind_iff, support_pure,
    Set.mem_singleton_iff] at hmem
  obtain ⟨_, _, hEq⟩ := hmem
  rcases Prod.mk.inj hEq with ⟨hEq1, hscEq⟩
  rcases Prod.mk.inj hEq1 with ⟨_, hesEq⟩
  exact ⟨hesEq, hscEq⟩

omit [DecidableEq Pt] [Inhabited E] in
lemma simulateQ_ckaSync_of_step {ι : Type} {G : OracleSpec.{0, 0} ι} {α : Type}
    {Dh : DHFun (BitVec 256) Pt} {Δgame tStarGame : ℕ}
    (impl₁ impl₂ : QueryImpl (unifSpec + G)
      (StateT (EState (VP (Option (DdhSt Pt)) Pt RSt SS RS) M (Header Pt × E) HS)
        (OracleComp (unifSpec + CryptoGames.CKA.spec (DdhSt Pt) (BitVec 256) Pt Pt))))
    (hInl₁ : ∀ n es, (impl₁ (.inl n)).run es = (coinsE n).run es)
    (hInl₂ : ∀ n es, (impl₂ (.inl n)).run es = (coinsE n).run es)
    (hStep : ∀ es sc t, OptCKASync es sc →
      (simulateQ (ckaFullImpl (dhScheme Dh) Δgame tStarGame) ((impl₁ (.inr t)).run es)).run sc =
      (simulateQ (ckaFullImpl (dhScheme Dh) Δgame tStarGame) ((impl₂ (.inr t)).run es)).run sc ∧
      ∀ z ∈ support ((simulateQ (ckaFullImpl (dhScheme Dh) Δgame tStarGame)
        ((impl₂ (.inr t)).run es)).run sc), OptCKASync z.1.2 z.2)
    (oa : OracleComp (unifSpec + G) α)
    (es : EState (VP (Option (DdhSt Pt)) Pt RSt SS RS) M (Header Pt × E) HS)
    (sc : CryptoGames.CKA.GameState (DdhSt Pt) Pt) (hSync : OptCKASync es sc) :
    (simulateQ (ckaFullImpl (dhScheme Dh) Δgame tStarGame)
      ((simulateQ impl₁ oa).run es)).run sc =
    (simulateQ (ckaFullImpl (dhScheme Dh) Δgame tStarGame)
      ((simulateQ impl₂ oa).run es)).run sc := by
  induction oa using OracleComp.inductionOn generalizing es sc with
  | pure _ => simp only [simulateQ_pure, StateT.run_pure]
  | query_bind qy mx ih =>
    rw [simulateQ_query_bind, simulateQ_query_bind, StateT.run_bind, StateT.run_bind,
      simulateQ_bind, simulateQ_bind, StateT.run_bind, StateT.run_bind]
    have hLift : ∀ {M' : Type → Type} [Monad M'] {σ' α' : Type} (m : StateT σ' M' α') (s : σ'),
        (liftM m : StateT σ' M' α').run s = m.run s := fun _ _ => rfl
    rw [hLift, hLift]; simp only [OracleQuery.input_query, OracleQuery.cont_query]
    rcases qy with n | t_sm
    · rw [hInl₁, hInl₂]
      refine OracleComp.bind_congr_of_forall_mem_support _ fun ⟨⟨u, es'⟩, sc'⟩ hmem => ?_
      obtain ⟨hesEq, hscEq⟩ := coinsE_ckaSync_support Dh Δgame tStarGame n es sc hmem
      rw [hesEq, hscEq]
      exact ih u es sc hSync
    · obtain ⟨hEq, hPost⟩ := hStep es sc t_sm hSync
      rw [hEq]
      exact OracleComp.bind_congr_of_forall_mem_support _ fun ⟨⟨u, es'⟩, sc'⟩ hmem =>
        ih u es' sc' (hPost _ hmem)

lemma simulateQ_implE_ckaSync_eq [DecidableEq M] [DecidableEq E]
    {Dh : DHFun (BitVec 256) Pt} {Δgame tStarGame : ℕ} {α : Type}
    {hk₁ hk₂ : Hooks (CryptoGames.CKA.spec (DdhSt Pt) (BitVec 256) Pt Pt) HS
      (DdhSt Pt) Pt RSt SS RS M E (BitVec 256) (Option (DdhSt Pt)) RSt SS RS}
    (pkg : CkaSyncPkg Dh Δgame tStarGame hk₁ hk₂)
    (Δ qep maxSkip : ℕ) (cfg : Config M) (π : Policy)
    (oa : OracleComp (unifSpec + CryptoGames.SM.spec (PartyState (DdhSt Pt) Pt RSt SS RS)
      M (BitVec 256) (Header Pt × E)) α)
    (es : EState (VP (Option (DdhSt Pt)) Pt RSt SS RS) M (Header Pt × E) HS)
    (sc : CryptoGames.CKA.GameState (DdhSt Pt) Pt) (hSync : OptCKASync es sc) :
    (simulateQ (ckaFullImpl (dhScheme Dh) Δgame tStarGame)
      ((simulateQ (implE hk₁ Δ qep maxSkip cfg π) oa).run es)).run sc =
    (simulateQ (ckaFullImpl (dhScheme Dh) Δgame tStarGame)
      ((simulateQ (implE hk₂ Δ qep maxSkip cfg π) oa).run es)).run sc :=
  simulateQ_ckaSync_of_step _ _ (fun _ _ => rfl) (fun _ _ => rfl)
    (fun es' sc' t hS => implE_ckaSync_eq pkg Δ qep maxSkip cfg π es' sc' t hS) oa es sc hSync

lemma simulateQ_implEDFPaper_ckaSync_eq [DecidableEq M] [DecidableEq E]
    {Dh : DHFun (BitVec 256) Pt} {Δgame tStarGame : ℕ} {α : Type}
    {hk₁ hk₂ : Hooks (CryptoGames.CKA.spec (DdhSt Pt) (BitVec 256) Pt Pt) HS
      (DdhSt Pt) Pt RSt SS RS M E (BitVec 256) (Option (DdhSt Pt)) RSt SS RS}
    (pkg : CkaSyncPkg Dh Δgame tStarGame hk₁ hk₂)
    (Δ qep maxSkip : ℕ) (cfg : Config M) (π : Policy)
    (oa : OracleComp (unifSpec + CryptoGames.SM.specDF (PartyState (DdhSt Pt) Pt RSt SS RS)
      M (BitVec 256) (Header Pt × E)) α)
    (es : EState (VP (Option (DdhSt Pt)) Pt RSt SS RS) M (Header Pt × E) HS)
    (sc : CryptoGames.CKA.GameState (DdhSt Pt) Pt) (hSync : OptCKASync es sc) :
    (simulateQ (ckaFullImpl (dhScheme Dh) Δgame tStarGame)
      ((simulateQ (implEDFPaper hk₁ Δ qep maxSkip cfg π) oa).run es)).run sc =
    (simulateQ (ckaFullImpl (dhScheme Dh) Δgame tStarGame)
      ((simulateQ (implEDFPaper hk₂ Δ qep maxSkip cfg π) oa).run es)).run sc :=
  simulateQ_ckaSync_of_step _ _ (fun _ _ => rfl) (fun _ _ => rfl)
    (fun es' sc' t hS => implEDFPaper_ckaSync_eq pkg Δ qep maxSkip cfg π es' sc' t hS) oa es sc hSync

omit [DecidableEq Pt] [Inhabited E] in
lemma initCKA_optCKASync {KR K : Type} [SampleableType KR]
    (Dh : DHFun (BitVec 256) Pt) (prng : PRFPRNG KR RSt Pt K)
    (fs : FSAEADScheme K SS RS (Header Pt) M E) (lam : Pt)
    (Δgame tStarGame : ℕ) (mo : Mode) (bSM : Bool)
    (sc : CryptoGames.CKA.GameState (DdhSt Pt) Pt) (hsc : CkaStateInv sc)
    (hep₀ : ∀ P, sc.epoch P = 0)
    {vs : Option (VP (Option (DdhSt Pt)) Pt RSt SS RS × VP (Option (DdhSt Pt)) Pt RSt SS RS)}
    {h : CKAState Pt Pt} {sc₁ : CryptoGames.CKA.GameState (DdhSt Pt) Pt}
    (hmem : ((vs, h), sc₁) ∈ support
      ((simulateQ (ckaFullImpl (dhScheme Dh) Δgame tStarGame)
        ((initCKA (dhScheme Dh) prng fs lam mo).run {})).run sc)) :
    sc₁ = sc ∧ ∀ vA vB, vs = some (vA, vB) →
      OptCKASync (M := M) (E := Header Pt × E)
        { g := { st := fun P => match P with | .A => vA | .B => vB, b := bSM }, h := h } sc := by
  unfold initCKA at hmem
  simp only [StateT.run_bind, StateT.run_lift, simulateQ_bind, bind_assoc, pure_bind] at hmem
  rw [sampleT, simulateQ_ckaFullImpl_liftProb] at hmem
  simp only [bind_assoc, pure_bind, mem_support_bind_iff] at hmem
  obtain ⟨kr, _, hmem⟩ := hmem
  rcases htL : mo.tL with _ | tLv
  · simp only [htL, StateT.run_bind, StateT.run_lift, StateT.run_pure,
      simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind] at hmem
    rw [sampleT, simulateQ_ckaFullImpl_liftProb] at hmem
    simp only [bind_assoc, pure_bind, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hmem
    obtain ⟨kc, _, hmem⟩ := hmem
    rcases Prod.mk.inj hmem with ⟨hEq1, hscEq⟩
    rcases Prod.mk.inj hEq1 with ⟨hvs, _⟩
    refine ⟨hscEq, fun vA vB hEq => ?_⟩
    rw [hvs, Option.some.injEq] at hEq; cases hEq
    refine ⟨hsc, fun _ P => ?_⟩
    cases P
    · exact ⟨rfl, ddhRoleOk_initA Dh kc⟩
    · exact ⟨rfl, ddhRoleOk_initB Dh kc⟩
  · simp only [htL, StateT.run_pure, simulateQ_pure, support_pure,
      Set.mem_singleton_iff] at hmem
    rcases Prod.mk.inj hmem with ⟨hEq1, hscEq⟩
    rcases Prod.mk.inj hEq1 with ⟨hvs, _⟩
    refine ⟨hscEq, fun vA vB hEq => ?_⟩
    rw [hvs, Option.some.injEq] at hEq; cases hEq
    exact ⟨hsc, fun _ P => by cases P <;> exact ⟨rfl, (hep₀ _).symm⟩⟩

end CkaSyncEngine

/-! ## Shared `BucketCKA` helpers -/

section BucketCKAShared

lemma startRecv_hooksCKABucket_eq
    {KC Γ CCoins T I KR Sig K SS RS M E : Type} [DecidableEq T] [SampleableType CCoins]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka : ℕ) (tL : Option ℕ)
    (ctx : Ctx (Option Γ) T Sig SS RS M E) (P : Party) (t : ℕ)
    (γv : Option Γ) (σ : Sig) (Tn : T) :
    (hooksCKABucket cka prng fs Δcka tL).startRecv ctx P t γv σ Tn =
      (hooksCKA cka prng fs Δcka
        ⟨true, tL, if CryptoGames.SM.lastLeakGuessAdmissible (2 + Δcka) tL t then t else t + 1⟩).startRecv
        ctx P t γv σ Tn := by
  ext h
  simp only [hooksCKABucket, hooksCKA, StateT.run_bind, StateT.run_get, pure_bind]
  cases h.cache t with
  | none =>
    cases CryptoGames.SM.lastLeakGuessAdmissible (2 + Δcka) tL t <;> simp
    rfl
  | some pair =>
    rcases pair with ⟨Tc, Ik⟩
    by_cases hTc : Tc = Tn
    · simp [hTc]
    · cases CryptoGames.SM.lastLeakGuessAdmissible (2 + Δcka) tL t <;> simp [hTc]
      rfl

lemma vRecv_hooksCKABucket_eq
    {KC Γ CCoins T I KR Sig K SS RS M E : Type} [DecidableEq T] [SampleableType CCoins]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka : ℕ) (tL : Option ℕ)
    (ctx : Ctx (Option Γ) T Sig SS RS M E) (P : Party)
    (vp : PartyState (Option Γ) T Sig SS RS) (c : Header T × E)
    (rec : Option (Record M (Header T × E))) :
    vRecv (hooksCKABucket cka prng fs Δcka tL) ctx P vp c rec =
      vRecv (hooksCKA cka prng fs Δcka
        ⟨true, tL, if CryptoGames.SM.lastLeakGuessAdmissible (2 + Δcka) tL c.1.1 then c.1.1 else c.1.1 + 1⟩)
        ctx P vp c rec := by
  unfold vRecv
  by_cases h1 : (vp.id.sendsIn c.1.1 || decide (vp.tcur + 1 < c.1.1)) = true
  · simp only [h1, ↓reduceIte]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : c.1.1 = vp.tcur + 1
    · simp only [h2, ↓reduceIte, startRecv_hooksCKABucket_eq]; rfl
    · simp only [h2, ↓reduceIte]; rfl

lemma hooksCKABucket_startRecv_rs
    {KC Γ CCoins T I KR RSt K SS RS M E : Type} [DecidableEq T] [SampleableType CCoins]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka : ℕ) (tL : Option ℕ)
    {VROk : RS → Prop} (hInitR : ∀ k, VROk (fs.initReceiver k))
    (ctx : Ctx (Option Γ) T RSt SS RS M E) (P : Party) (t0 : ℕ)
    (γ0 : Option Γ) (σ0 : RSt) (tn0 : T) (h : CKAState T I)
    (res : Option (Option (Option Γ × RSt × RS)) × CKAState T I)
    (hmem : res ∈ support ((hooksCKABucket cka prng fs Δcka tL).startRecv
      ctx P t0 γ0 σ0 tn0 |>.run h))
    (γ' : Option Γ) (σ' : RSt) (rs : RS) (hEq : res.1 = some (some (γ', σ', rs))) :
    VROk rs := by
  rw [startRecv_hooksCKABucket_eq] at hmem
  exact hooksCKA_startRecv_rs cka prng fs Δcka _ hInitR ctx P t0 γ0 σ0 tn0 h res hmem γ' σ' rs hEq

@[expose] def ckaBucketUpdateWinEp {Γ T Sig SS RS M E I CCoins : Type}
    (es0 es' : EState (VP (Option Γ) T Sig SS RS) M (Header T × E) (CKAState T I))
    (qy : (unifSpec + CryptoGames.SM.spec (PartyState Γ T Sig SS RS) M CCoins (Header T × E)).Domain)
    (winEp0 : Option ℕ) : Option ℕ :=
  match qy with
  | .inr (.inl (.inr x)) => if !es0.g.win && es'.g.win then some x.2.1.1 else winEp0
  | _ => winEp0

private lemma noDoom_leakDoom {St M C : Type} (s s' : CryptoGames.SM.GameState St M C) :
    (⟨false, none, 0⟩ : Policy).leakDoom s s' = false := by
  simp [Policy.leakDoom, CryptoGames.SM.ltOpt]

private lemma noDoom_corrDoom {St M C : Type} (s : CryptoGames.SM.GameState St M C) (P : Party) :
    (⟨false, none, 0⟩ : Policy).corrDoom s P = false := by
  simp [Policy.corrDoom]

lemma implCKABucket_run_eq_implE
    {KC Γ CCoins T I KR Sig K SS RS M E : Type}
    [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E] [SampleableType CCoins]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep : ℕ) (tL : Option ℕ)
    (qy : (unifSpec + CryptoGames.SM.spec (PartyState Γ T Sig SS RS) M CCoins (Header T × E)).Domain)
    (es0 : EState (VP (Option Γ) T Sig SS RS) M (Header T × E) (CKAState T I))
    (winEp0 : Option ℕ) :
    (implCKABucket cka prng fs Δcka qep tL qy).run (es0, winEp0) =
      ((implE (hooksCKABucket cka prng fs Δcka tL) (2 + Δcka) qep fs.maxSkip
          (bucketAuthCfg Δcka tL) ⟨false, none, 0⟩ qy).run es0 >>=
        fun res => pure (res.1, (res.2, ckaBucketUpdateWinEp es0 res.2 qy winEp0))) := by
  rcases qy with n | ((((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P)
  · dsimp only [implCKABucket, implE, QueryImpl.add_apply, coinsE, ckaBucketUpdateWinEp]
    simp [StateT.run_lift]
  · dsimp only [implCKABucket, implE, QueryImpl.add_apply, transmitE, ckaBucketUpdateWinEp]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    by_cases hcond : (es0.abort || es0.g.win) = true
    · simp [hcond]
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      cases hep : es0.g.epMgmt (2 + Δcka) qep P r.isSome with
      | none => simp
      | some s₁ =>
        simp only [noDoom_leakDoom, Bool.false_eq_true, ↓reduceIte]
        rw [StateT.run_bind, StateT.run_lift, run_liftH_bind]
        simp only [bind_assoc, pure_bind]
        refine bind_congr fun ⟨res, h'⟩ => ?_
        rcases res with _ | ⟨st', ct⟩ <;> simp [abortE]
  · dsimp only [implCKABucket, implE, QueryImpl.add_apply, challE,
      bucketAuthCfg, ckaBucketUpdateWinEp]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    by_cases hcond : (es0.abort || es0.g.win) = true
    · simp [hcond]
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      cases hep : es0.g.epMgmt (2 + Δcka) qep P r.isSome <;> simp
  · dsimp only [implCKABucket, implE, QueryImpl.add_apply, ckaBucketUpdateWinEp]
    simp [StateT.run_lift]
  · dsimp only [implCKABucket, implE, QueryImpl.add_apply, ckaBucketUpdateWinEp]
    simp only [StateT.run_bind, StateT.run_get, StateT.run_lift, StateT.run_set,
      StateT.run_pure, bind_assoc, pure_bind]
    refine bind_congr fun ⟨out, es'⟩ => rfl
  · dsimp only [implCKABucket, implE, QueryImpl.add_apply, corrE, ckaBucketUpdateWinEp]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    by_cases hcond : (es0.abort || es0.g.win || !es0.g.corrAllowed P) = true
    · simp [hcond]
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte,
        noDoom_leakDoom, noDoom_corrDoom, Bool.or_self]
      rw [StateT.run_bind, StateT.run_lift, run_liftH_bind]
      simp only [bind_assoc, pure_bind]
      refine bind_congr fun ⟨res, h'⟩ => ?_
      cases res <;> simp [abortE]

lemma runCKAAuthBucket_eq_bind_initCKARaw
    {KC Γ CCoins T I KR RSt K SS RS M E : Type}
    [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep : ℕ) (tL : Option ℕ)
    (A : SchemeAdversary Γ T RSt SS RS M CCoins E) :
    runCKAAuthBucket cka prng fs lam Δcka qep tL A =
      (do
        let es₀ ← initCKARaw cka prng fs lam ⟨true, tL, 0⟩ false
        let res ← (simulateQ (implCKABucket cka prng fs Δcka qep tL) A).run (es₀, none)
        return some (res.1, res.2.1, res.2.2)) := by
  unfold runCKAAuthBucket initCKA initCKARaw
  simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
  refine bind_congr fun kr => ?_
  rcases tL with _ | l
  · simp only [StateT.run_bind, StateT.run_lift, StateT.run_pure, bind_assoc, pure_bind,
      bind_map_left]; rfl
  · simp only [StateT.run_pure, pure_bind]; rfl

end BucketCKAShared

end Computational.Proofs.SessionCostedFig8.SwapCore
