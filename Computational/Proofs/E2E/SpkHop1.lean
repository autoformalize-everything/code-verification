/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.SpkHop1F -- proof-setup: allow-public-import

/-!
# Hop 2 Window Invariant and Phase 2 Coupling

Defines the receiver-chain window invariant `Hop2WindowInv`, proves its preservation across session
steps, and bounds deliver/inject steps in Phase 2 of the Hop 2 hybrid transition.
-/

public section

set_option linter.unusedSectionVars false

open OracleComp OracleSpec ENNReal

namespace CryptoVerification.E2E.SpkHop1

open CryptoGames CryptoGames.SM CryptoGames.Ratchet CryptoGames.Ratchet.LibsignalInst
  CryptoGames.LibsignalSession CBC
  CryptoVerification.LibsignalProtoCodec CryptoVerification.LibsignalSession
  CryptoVerification.E2E CryptoVerification.E2E.Relabel CryptoVerification.E2E.Relabel.GameEq

section Hop2Coupling

open CryptoGames.CKA CryptoGames.LibsignalSM.Proofs.Refinement
open HMAC HKDF MACScheme

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
variable {PQC : Type} [SampleableType PQC]

def Hop2WindowStateA {ℓ : ℕ} (P : Params Bytes PQC)
    (s : SM.GameState (GhostState Bytes) (CBC.Plain ℓ) Bytes) : Prop :=
  let csA := (s.st .A).session.receiverChains
  let csB := (s.st .B).session.receiverChains
  let nA := csA.length
  s.epoch .B ≤ 2 * nA - 2 ∧
  (∃ scA, (s.st .A).session.senderChain = some scA ∧
    NoKeyInChains scA.ratchetKey.publicKey csB) ∧
  (∀ r ∈ s.trans, r.pos.sender = .A →
    r.pos.epoch ≤ 2 * nA - 2 ∨
    (∀ msg, SignalMessage.tryFrom P.codec r.ct = .ok msg →
      NoKeyInChains msg.senderRatchetKey csB))

def Hop2WindowStateB {ℓ : ℕ} (P : Params Bytes PQC)
    (s : SM.GameState (GhostState Bytes) (CBC.Plain ℓ) Bytes) : Prop :=
  let csA := (s.st .A).session.receiverChains
  let nA := csA.length
  (∃ scB, (s.st .B).session.senderChain = some scB ∧
    NoKeyInChains scB.ratchetKey.publicKey csA) ∧
  (∀ r ∈ s.trans, r.pos.sender = .B →
    r.pos.epoch ≤ 2 * nA - 2 ∨
    (∀ msg, SignalMessage.tryFrom P.codec r.ct = .ok msg →
      NoKeyInChains msg.senderRatchetKey csA))

structure Hop2WindowCore {ℓ : ℕ} (P : Params Bytes PQC)
    (s : SM.GameState (GhostState Bytes) (CBC.Plain ℓ) Bytes) : Prop where
  tL_none : s.tL = none
  comp_nil : s.comp = []
  nA_pos : 1 ≤ (s.st .A).session.receiverChains.length
  nA_le : (s.st .A).session.receiverChains.length ≤ 5
  csB_le : (s.st .B).session.receiverChains.length ≤ 5
  epochs_len_A : (s.st .A).chainEpochs.length = (s.st .A).session.receiverChains.length
  pos_tail_A : ∀ e ∈ (s.st .A).chainEpochs.tail, 0 < e
  epA_le : s.epoch .A ≤ 2 * (s.st .A).session.receiverChains.length - 1
  epB_le : s.epoch .B ≤ 2 * (s.st .A).session.receiverChains.length
  trans_le : ∀ r ∈ s.trans, r.pos.epoch ≤ s.epoch r.pos.sender
  phase : Hop2WindowStateA P s ∨ Hop2WindowStateB P s

@[expose] def Hop2WindowInv {ℓ : ℕ} (P : Params Bytes PQC)
    (s : SM.GameState (GhostState Bytes) (CBC.Plain ℓ) Bytes) : Prop :=
  (∀ e ∈ (s.st .A).chainEpochs, 0 < e) ∨ Hop2WindowCore P s

theorem hop2WindowInv_init {ℓ : ℕ} (P : Params Bytes PQC)
    (b : Bool) (rk1 : Ratchet.RootKey) (ck0 x alice pqr ck1 : BitVec 256) :
    let spk := (KeyPair.generate P.C x).publicKey
    let sessA := ((SessionState.new currentVersion P.idA P.idB rk1
      (P.spqr.init .a2b pqr)).addReceiverChain spk ⟨ck0, 0⟩).setSenderChain
      (KeyPair.generate P.C alice) ⟨ck1, 0⟩
    let stA : GhostState Bytes := ⟨.A, sessA.setUnacknowledgedPreKeyMessage, 0, [0]⟩
    let stB := P.initB ⟨0, ck0, x, alice, pqr⟩
    let initSt : SM.GameState (GhostState Bytes) (CBC.Plain ℓ) Bytes :=
      { st := fun Q => match Q with | .A => stA | .B => stB, b := b }
    Hop2WindowInv P initSt := by
  intro spk sessA stA stB initSt
  exact Or.inr ⟨rfl, rfl, le_rfl, (by change 1 ≤ 5; decide), Nat.zero_le 5, rfl,
    fun _ h => (by cases h), Nat.zero_le _, Nat.zero_le _, fun _ h => (by cases h),
    Or.inl ⟨Nat.zero_le _, ⟨⟨KeyPair.generate P.C alice, ⟨ck1, 0⟩⟩, rfl, fun _ h => (by cases h)⟩,
      fun _ h => (by cases h)⟩⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem corrOK_eq_false_of_epoch_A_lt_10 {ℓ : ℕ}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (s : SM.GameState (GhostState Bytes) (CBC.Plain ℓ) Bytes)
    (Q : Party) (h : s.epoch .A < 10) :
    (configRefuseEarlyBobCorr decT encT).corrOK s Q = false := by
  dsimp only [configRefuseEarlyBobCorr, configR1OnCurve, SM.configR1]
  cases Q <;> simp [SM.noAliceCorrWhileAliceBelowEpoch10, noBobCorrWhileAliceBelowEpoch10, h]

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem hop2WindowCore_of_not_absorbed {ℓ : ℕ} {P : Params Bytes PQC}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {st : Hop2State Pt ℓ}
    (hinv : Hop2GameInv P decT encT st)
    (hwin : Hop2WindowInv P st.1)
    (hnabs : ¬ Hop2Absorbed st) :
    Hop2WindowCore P st.1 := by
  rcases hwin with hpos | hcore
  · exact absurd (Or.inr (Or.inr ⟨hinv.party_eq .A, hinv.party_eq .B, hpos⟩)) hnabs
  · exact hcore

theorem epMgmt_of_tL_none {ℓ : ℕ}
    {s s₁ : SM.GameState (GhostState Bytes) (CBC.Plain ℓ) Bytes}
    {qep : ℕ} {Q : Party} {bad : Bool}
    (htL : s.tL = none)
    (hep : s.epMgmt 3 qep Q bad = some s₁) :
    s₁.st = s.st ∧ s₁.tL = none ∧ s₁.comp = s.comp ∧ s₁.trans = s.trans ∧
    (∀ R, s.epoch R ≤ s₁.epoch R) ∧
    (∀ R, R ≠ Q → s₁.epoch R = s.epoch R) ∧
    (s₁.epoch Q = s.epoch Q ∨ (Q.sendsIn (s.epoch Q + 1) = true ∧ s₁.epoch Q = s.epoch Q + 1)) := by
  unfold SM.GameState.epMgmt at hep
  have hsafe : s.safeCh 3 Q = true := by unfold SM.GameState.safeCh SM.healedBy; simp [htL]
  by_cases hsends : Q.sendsIn (s.epoch Q + 1) = true
  · simp only [hsends, ↓reduceIte] at hep
    split at hep
    · cases hep
    · simp only [hsafe, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        Option.some.injEq] at hep
      subst hep
      refine ⟨rfl, htL, rfl, rfl, fun R => ?_, fun R hR => Function.update_of_ne hR _ _,
        Or.inr ⟨hsends, Function.update_self _ _ _⟩⟩
      by_cases hR : R = Q
      · subst hR; simp [Function.update_self]
      · simp [Function.update_of_ne hR]
  · simp only [hsends, Bool.false_eq_true, ↓reduceIte] at hep
    split at hep
    · cases hep
    · simp only [Option.some.injEq] at hep; subst hep
      exact ⟨rfl, htL, rfl, rfl, fun _ => le_rfl, fun _ _ => rfl, Or.inl rfl⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem record_send_preserves_hop2WindowInv {ℓ : ℕ} (P : Params Bytes PQC)
    (hcodec : P.codec = protoSignalCodec) (hL : LengthsOk P ℓ)
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {st : Hop2State Pt ℓ}
    (hinv : Hop2GameInv P decT encT st)
    (hwin : Hop2WindowInv P st.1)
    {qep : ℕ} {Q : Party} {m : CBC.Plain ℓ} {coins : PQC} {bad isChall : Bool}
    {s₁ : SM.GameState (GhostState Bytes) (CBC.Plain ℓ) Bytes}
    (hep : st.1.epMgmt 3 qep Q bad = some s₁) :
    Hop2WindowInv P
      (s₁.record 3 Q ((sessionSchemeU P ℓ).send (s₁.st Q) m coins).1
        ⟨⟨Q, s₁.epoch Q, s₁.idx Q + 1⟩, m, ((sessionSchemeU P ℓ).send (s₁.st Q) m coins).2⟩
        isChall) := by
  rcases hwin with hpos | hcore
  · obtain ⟨hst1, _⟩ := GameEq.epMgmt_st_trans hep
    left; unfold SM.GameState.record; dsimp only []; rw [hst1]
    by_cases hQ : Party.A = Q
    · subst hQ; rw [Function.update_self, (sessionSchemeU_send_props P (st.1.st .A) m coins).2.1]
      exact hpos
    · rw [Function.update_of_ne hQ]; exact hpos
  · obtain ⟨hst1, htL1, hcomp1, htr1, hep_le, hep_ne, hep_Q⟩ :=
      epMgmt_of_tL_none hcore.tL_none hep
    have hsafe1 : s₁.safeCh 3 Q = true := by unfold SM.GameState.safeCh SM.healedBy; simp [htL1]
    set out := (sessionSchemeU P ℓ).send (st.1.st Q) m coins
    set r_new : SM.Record (CBC.Plain ℓ) Bytes := ⟨⟨Q, s₁.epoch Q, s₁.idx Q + 1⟩, m, out.2⟩
    set s' := s₁.record 3 Q out.1 r_new isChall
    rw [hst1]; change Hop2WindowInv P s'
    have hrc_eq : ∀ R, (s'.st R).session.receiverChains = (st.1.st R).session.receiverChains := by
      intro R; dsimp only [s', out, SM.GameState.record]; rw [hst1]
      by_cases hR : R = Q
      · subst hR; rw [Function.update_self]; exact (sessionSchemeU_send_props P _ m coins).2.2.2.2
      · rw [Function.update_of_ne hR]
    have hce_eq : (s'.st .A).chainEpochs = (st.1.st .A).chainEpochs := by
      dsimp only [s', out, SM.GameState.record]; rw [hst1]
      by_cases hQ : Party.A = Q
      · subst hQ; rw [Function.update_self]; exact (sessionSchemeU_send_props P _ m coins).2.1
      · rw [Function.update_of_ne hQ]
    have hB_step : ∀ {k : ℕ}, st.1.epoch .B ≤ 2 * k → s₁.epoch .B ≤ 2 * k := by
      intro k hle; cases Q with
      | A => exact (hep_ne .B (by decide)).trans_le hle
      | B =>
        rcases hep_Q with heq | ⟨hsends, heq⟩
        · exact heq.trans_le hle
        · rw [heq]; unfold Party.sendsIn at hsends; simp only [beq_iff_eq] at hsends; omega
    have hepA_s1 : s₁.epoch .A ≤ 2 * (st.1.st .A).session.receiverChains.length - 1 := by
      cases Q with
      | B => exact (hep_ne .A (by decide)).trans_le hcore.epA_le
      | A =>
        rcases hep_Q with heq | ⟨hsends, heq⟩
        · exact heq.trans_le hcore.epA_le
        · rw [heq]; unfold Party.sendsIn at hsends; simp only [beq_iff_eq] at hsends
          have := hcore.nA_pos; have := hcore.epA_le; omega
    have hphase_step : ∀ (S : Party) (cs : List ReceiverChain),
        (∃ sc, (st.1.st S).session.senderChain = some sc ∧ NoKeyInChains sc.ratchetKey.publicKey cs) →
        (∀ r ∈ st.1.trans, r.pos.sender = S →
          r.pos.epoch ≤ 2 * (st.1.st .A).session.receiverChains.length - 2 ∨
          (∀ msg, SignalMessage.tryFrom P.codec r.ct = .ok msg →
            NoKeyInChains msg.senderRatchetKey cs)) →
        (∃ sc, (s'.st S).session.senderChain = some sc ∧ NoKeyInChains sc.ratchetKey.publicKey cs) ∧
        (∀ r ∈ s'.trans, r.pos.sender = S →
          r.pos.epoch ≤ 2 * (s'.st .A).session.receiverChains.length - 2 ∨
          (∀ msg, SignalMessage.tryFrom P.codec r.ct = .ok msg →
            NoKeyInChains msg.senderRatchetKey cs)) := by
      rintro S cs ⟨scS, hscS, hnoS⟩ htrS
      refine ⟨?_, fun r hr hsender => ?_⟩
      · dsimp only [s', out, SM.GameState.record]; rw [hst1]
        by_cases hSQ : S = Q
        · subst hSQ; rw [Function.update_self]
          obtain ⟨sck', hsck'⟩ := send_preserves_senderChain_ratchetKey P (st.1.st S)
            scS.ratchetKey scS.chainKey m.toList coins hscS
          exact ⟨⟨scS.ratchetKey, sck'⟩, hsck', hnoS⟩
        · rw [Function.update_of_ne hSQ]; exact ⟨scS, hscS, hnoS⟩
      · rw [hrc_eq .A]
        dsimp only [s', SM.GameState.record] at hr
        rcases List.mem_cons.mp hr with rfl | hr_old
        · dsimp only [r_new] at hsender ⊢; subst hsender
          right; intro msg htry
          obtain ⟨sc, hsc, hkey⟩ :=
            send_tryFrom_senderRatchetKey P hcodec hL (st.1.st Q) (hinv.sender_inv Q).1 m coins msg htry
          rw [hscS] at hsc; injection hsc with hsc_eq; subst hsc_eq
          exact hkey.symm ▸ hnoS
        · exact htrS r (htr1 ▸ hr_old) hsender
    right
    refine ⟨htL1, by dsimp only [s', SM.GameState.record]; simp [hsafe1, hcomp1, hcore.comp_nil],
      hrc_eq .A ▸ hcore.nA_pos, hrc_eq .A ▸ hcore.nA_le, hrc_eq .B ▸ hcore.csB_le,
      by rw [hce_eq, hrc_eq .A]; exact hcore.epochs_len_A, hce_eq ▸ hcore.pos_tail_A,
      hrc_eq .A ▸ hepA_s1, hrc_eq .A ▸ hB_step hcore.epB_le, fun r hr => ?_, ?_⟩
    · dsimp only [s', SM.GameState.record] at hr ⊢
      rcases List.mem_cons.mp hr with rfl | hr_old
      · exact le_rfl
      · exact (hcore.trans_le r (htr1 ▸ hr_old)).trans (hep_le r.pos.sender)
    · rcases hcore.phase with ⟨hB_le, hscA, htrA⟩ | ⟨hscB, htrB⟩
      · left; unfold Hop2WindowStateA; dsimp only []; rw [hrc_eq .B]
        refine ⟨?_, ?_⟩
        · rw [hrc_eq .A]
          have h2 : 2 * (st.1.st .A).session.receiverChains.length - 2 =
              2 * ((st.1.st .A).session.receiverChains.length - 1) := by omega
          exact h2.symm ▸ hB_step (h2 ▸ hB_le)
        · exact hphase_step .A (st.1.st .B).session.receiverChains hscA htrA
      · right; unfold Hop2WindowStateB; dsimp only []
        have h := hphase_step .B (st.1.st .A).session.receiverChains hscB htrB
        refine ⟨hrc_eq .A ▸ h.1, fun r hr hs => ?_⟩
        rcases h.2 r hr hs with hle | himp
        · exact Or.inl hle
        · exact Or.inr fun msg htry => hrc_eq .A ▸ himp msg htry

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem transmitR_support_hop2WindowInv {ℓ : ℕ} (P : Params Bytes PQC)
    (hcodec : P.codec = protoSignalCodec) (hL : LengthsOk P ℓ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (qep : ℕ) (x : Party × CBC.Plain ℓ × Option PQC)
    (st : Hop2State Pt ℓ) (hinv : Hop2GameInv P decT encT st)
    (hwin : Hop2WindowInv P st.1) :
    ∀ z ∈ support ((SM.transmitR (sessionSchemeU P ℓ) 3 qep (configRefuseEarlyBobCorr decT encT) x).run st.1),
      Hop2WindowInv P z.2 :=
  transmitR_support_of_record (Hop2WindowInv P) hwin
    fun _ hep => record_send_preserves_hop2WindowInv P hcodec hL hinv hwin hep

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem challR_support_hop2WindowInv {ℓ : ℕ} (P : Params Bytes PQC)
    (hcodec : P.codec = protoSignalCodec) (hL : LengthsOk P ℓ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (qep : ℕ) (x : Party × CBC.Plain ℓ × CBC.Plain ℓ × Option PQC)
    (st : Hop2State Pt ℓ) (hinv : Hop2GameInv P decT encT st)
    (hwin : Hop2WindowInv P st.1) :
    ∀ z ∈ support ((SM.challR (sessionSchemeU P ℓ) 3 qep (configRefuseEarlyBobCorr decT encT) x).run st.1),
      Hop2WindowInv P z.2 :=
  challR_support_of_record (Hop2WindowInv P) hwin
    fun _ hep => record_send_preserves_hop2WindowInv P hcodec hL hinv hwin hep

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem corrR_support_hop2WindowInv {ℓ : ℕ} (P : Params Bytes PQC)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (x : Party)
    (s : SM.GameState (GhostState Bytes) (CBC.Plain ℓ) Bytes)
    (hwin : Hop2WindowInv P s) :
    ∀ z ∈ support ((SM.corrR (configRefuseEarlyBobCorr decT encT) x).run s),
      Hop2WindowInv P z.2 := by
  intro z hz; unfold SM.corrR at hz
  rcases hwin with hpos | hcore
  · simp only [StateT.run_bind, StateT.run_get, pure_bind] at hz
    split at hz <;> simp [StateT.run_set, StateT.run_pure] at hz <;> exact hz ▸ Or.inl hpos
  · have hfalse := corrOK_eq_false_of_epoch_A_lt_10 decT encT s x
      (by have := hcore.nA_le; have := hcore.epA_le; omega)
    simp [StateT.run_bind, StateT.run_get, hfalse, StateT.run_pure] at hz
    exact hz ▸ Or.inr hcore

omit [SampleableType Pt] in
theorem hop2InjectPost_preserves_hop2WindowInv {ℓ : ℕ} (P : Params Bytes PQC)
    (Dh : DHFun (BitVec 256) Pt) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (qep : ℕ) (s : BitVec 256) (h : Hop2Hyb Pt)
    (Q : Party) (c : Bytes) (rc : BitVec 256)
    (st : Hop2State Pt ℓ) (tbl : List (Pt × BitVec 256))
    (hwin : Hop2WindowInv P st.1)
    (z : (Hop2Out Pt ℓ × Hop2State Pt ℓ) × List (Pt × BitVec 256))
    (hz : z ∈ support ((simulateQ (lazyImpl (Pt := Pt))
      ((hop2Recv P Dh encT decT h (st.1.st Q) c rc).run st)).run tbl)) :
    Hop2WindowInv P (hop2InjectPost P qep s Q c (st.1.st Q) z.1.1 z.1.2).2.1 := by
  have hdone := hop2Recv_support_done P Dh encT decT h (st.1.st Q) c rc st tbl z hz
  cases ho : z.1.1 with
  | none => dsimp only [hop2InjectPost]; exact hdone.1 ▸ hwin
  | some val =>
    rcases val with ⟨⟨st', t', i', m'⟩, u⟩
    dsimp only [hop2InjectPost]; rw [hdone.1]
    rcases hwin with hpos | hcore
    · split_ifs
      · exact Or.inl hpos
      · left; dsimp only [SM.GameState.accept, SM.GameState.delete]
        cases Q with
        | A => rw [Function.update_self]; exact (hdone.2.2 st' t' i' m' u ho).2 hpos
        | B => rw [Function.update_of_ne (by decide)]; exact hpos
      · exact Or.inl hpos
    · have htriv : st.1.trivial 3 ⟨Q.other, t', i'⟩ = false := by
        unfold SM.GameState.trivial SM.healedBy; simp [hcore.tL_none, hcore.comp_nil]
      by_cases hqep : qep + 1 < t'
      · simp only [hqep, ↓reduceIte]; exact Or.inr hcore
      · simp only [hqep, htriv, Bool.false_eq_true, ↓reduceIte]
        exact Or.inr ⟨hcore.tL_none, hcore.comp_nil, hcore.nA_pos, hcore.nA_le, hcore.csB_le,
          hcore.epochs_len_A, hcore.pos_tail_A, hcore.epA_le, hcore.epB_le, hcore.trans_le,
          hcore.phase⟩

omit [SampleableType Pt] in
theorem hop2DeliverPost_preserves_hop2WindowInv {ℓ : ℕ} (P : Params Bytes PQC)
    (Dh : DHFun (BitVec 256) Pt) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (s : BitVec 256) (h : Hop2Hyb Pt)
    (Q : Party) (c : Bytes) (r_rec : SM.Record (CBC.Plain ℓ) Bytes) (rc : BitVec 256)
    (st : Hop2State Pt ℓ) (tbl : List (Pt × BitVec 256))
    (hwin : Hop2WindowInv P st.1)
    (hin : st.1.inTransit Q.other c = some r_rec)
    (hgood : hasKeyInChainsBool (KeyPair.generate P.C rc).publicKey
      (st.1.st Q.other).session.receiverChains = false)
    (z : (Hop2Out Pt ℓ × Hop2State Pt ℓ) × List (Pt × BitVec 256))
    (hz : z ∈ support ((simulateQ (lazyImpl (Pt := Pt))
      ((hop2Recv P Dh encT decT h (st.1.st Q) c rc).run st)).run tbl)) :
    Hop2WindowInv P (hop2DeliverPost P s Q c (st.1.st Q) r_rec z.1.1 z.1.2).2.1 := by
  have hdone := hop2Recv_support_done P Dh encT decT h (st.1.st Q) c rc st tbl z hz
  cases ho : z.1.1 with
  | none => dsimp only [hop2DeliverPost]; exact hdone.1 ▸ hwin
  | some val =>
    rcases val with ⟨⟨st', t', i', m'⟩, u⟩
    dsimp only [hop2DeliverPost]; rw [hdone.1]
    rcases hwin with hpos | hcore
    · left; dsimp only [SM.GameState.accept, SM.GameState.delete]
      cases Q with
      | A => rw [Function.update_self]; exact (hdone.2.2 st' t' i' m' u ho).2 hpos
      | B => rw [Function.update_of_ne (by decide)]; exact hpos
    · have hr_mem : r_rec ∈ st.1.trans := List.mem_of_find?_eq_some hin
      have hr_pred := List.find?_some hin
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hr_pred
      rcases hr_pred with ⟨hr_sender, hr_ct⟩
      have hno_rc := noKeyInChains_of_hasKeyInChainsBool_false _ _ hgood
      obtain ⟨msg, htry, hcases⟩ :=
        hop2Recv_support_window_props P Dh encT decT h (st.1.st Q) c rc st tbl z hz st' t' i' m' u ho
      set s' := st.1.accept Q st' r_rec.pos
      have htL' : s'.tL = none := hcore.tL_none
      have hcomp' : s'.comp = [] := by
        dsimp only [s', SM.GameState.accept, SM.GameState.delete]; rw [hcore.comp_nil]; rfl
      have htr_sub : ∀ r' ∈ s'.trans, r' ∈ st.1.trans := fun r' hr' => (List.mem_filter.mp hr').1
      have hep_self : s'.epoch Q = max (st.1.epoch Q) r_rec.pos.epoch := Function.update_self _ _ _
      have hep_ne : ∀ R ≠ Q, s'.epoch R = st.1.epoch R := fun R hR => Function.update_of_ne hR _ _
      have hst_self : s'.st Q = st' := Function.update_self _ _ _
      have hst_ne : ∀ R ≠ Q, s'.st R = st.1.st R := fun R hR => Function.update_of_ne hR _ _
      have htr_le' : ∀ r' ∈ s'.trans, r'.pos.epoch ≤ s'.epoch r'.pos.sender := fun r' hr' => by
        refine (hcore.trans_le r' (htr_sub r' hr')).trans ?_
        by_cases hR : r'.pos.sender = Q
        · subst hR; rw [hep_self]; exact le_max_left _ _
        · rw [hep_ne _ hR]
      rcases hcases with ⟨idx, hfind, hep_eq, hce_eq, hsc_eq, hlen_eq, hno_imp⟩ |
        ⟨hfind_none, hep_eq, hce_eq, ⟨ckR, hlen_eq⟩, hno_imp, ⟨sck, hsc_eq⟩⟩
      · have hrc_len : ∀ R, (s'.st R).session.receiverChains.length =
            (st.1.st R).session.receiverChains.length := fun R => by
          by_cases hR : R = Q; subst hR; rw [hst_self, hlen_eq]; rw [hst_ne R hR]
        have hsc_all : ∀ R, (s'.st R).session.senderChain = (st.1.st R).session.senderChain := fun R => by
          by_cases hR : R = Q; subst hR; rw [hst_self, hsc_eq]; rw [hst_ne R hR]
        have hno_all : ∀ R pk, NoKeyInChains pk (st.1.st R).session.receiverChains →
            NoKeyInChains pk (s'.st R).session.receiverChains := fun R pk hno => by
          by_cases hR : R = Q; subst hR; rw [hst_self]; exact hno_imp pk hno; rw [hst_ne R hR]; exact hno
        have hce_A : (s'.st .A).chainEpochs = (st.1.st .A).chainEpochs := by
          by_cases hQ : Party.A = Q
          · subst hQ
            rw [hst_self, hce_eq, hlen_eq, ← hcore.epochs_len_A, Nat.sub_self, List.drop_zero]
          · rw [hst_ne .A hQ]
        right
        refine ⟨htL', hcomp', hrc_len .A ▸ hcore.nA_pos, hrc_len .A ▸ hcore.nA_le,
          hrc_len .B ▸ hcore.csB_le, by rw [hce_A, hrc_len .A]; exact hcore.epochs_len_A,
          hce_A ▸ hcore.pos_tail_A, ?_, ?_, htr_le', ?_⟩
        · rw [hrc_len .A]
          cases Q with
          | B => rw [hep_ne .A (by decide)]; exact hcore.epA_le
          | A =>
            dsimp only [Party.other] at hr_sender; rw [hep_self]
            refine max_le hcore.epA_le ?_
            rcases hcore.phase with ⟨hB_le, _⟩ | ⟨_, htrB⟩
            · have := hcore.trans_le r_rec hr_mem; rw [hr_sender] at this
              have := hcore.nA_pos; omega
            · rcases htrB r_rec hr_mem hr_sender with hle | himp
              · have := hcore.nA_pos; omega
              · rw [findIdx?_eq_none_of_noKeyInChains _ _ (himp msg (hr_ct.symm ▸ htry))] at hfind
                cases hfind
        · rw [hrc_len .A]
          cases Q with
          | A => rw [hep_ne .B (by decide)]; exact hcore.epB_le
          | B =>
            dsimp only [Party.other] at hr_sender; rw [hep_self]
            have := hcore.trans_le r_rec hr_mem; rw [hr_sender] at this
            have := hcore.epA_le; exact max_le hcore.epB_le (by omega)
        · rcases hcore.phase with ⟨hB_le, ⟨scA, hscA, hnoA⟩, htrA⟩ | ⟨⟨scB, hscB, hnoB⟩, htrB⟩
          · left
            refine ⟨?_, ⟨scA, (hsc_all .A).trans hscA, hno_all .B _ hnoA⟩, fun r' hr' hs' => ?_⟩
            · rw [hrc_len .A]
              cases Q with
              | A => rw [hep_ne .B (by decide)]; exact hB_le
              | B =>
                dsimp only [Party.other] at hr_sender; rw [hep_self]
                refine max_le hB_le ?_
                rcases htrA r_rec hr_mem hr_sender with hle | himp
                · exact hle
                · rw [findIdx?_eq_none_of_noKeyInChains _ _ (himp msg (hr_ct.symm ▸ htry))] at hfind
                  cases hfind
            · rw [hrc_len .A]
              rcases htrA r' (htr_sub r' hr') hs' with hle | himp
              · exact Or.inl hle
              · exact Or.inr fun msg' htry' => hno_all .B _ (himp msg' htry')
          · right
            refine ⟨⟨scB, (hsc_all .B).trans hscB, hno_all .A _ hnoB⟩, fun r' hr' hs' => ?_⟩
            rw [hrc_len .A]
            rcases htrB r' (htr_sub r' hr') hs' with hle | himp
            · exact Or.inl hle
            · exact Or.inr fun msg' htry' => hno_all .A _ (himp msg' htry')
      · cases Q with
        | B =>
          dsimp only [Party.other] at hr_sender hno_rc
          have hstA : s'.st .A = st.1.st .A := hst_ne .A (by decide)
          have hstB : s'.st .B = st' := hst_self
          have h5 : (RatchetState.evictReceiverChains
              ((st.1.st .B).session.receiverChains ++ [⟨msg.senderRatchetKey, some ckR, []⟩])).length
              ≤ 5 := by unfold RatchetState.evictReceiverChains maxReceiverChains; simp; omega
          right
          refine ⟨htL', hcomp', hstA ▸ hcore.nA_pos, hstA ▸ hcore.nA_le,
            by rw [hstB, hlen_eq]; exact h5, hstA ▸ hcore.epochs_len_A, hstA ▸ hcore.pos_tail_A,
            by rw [hstA, hep_ne .A (by decide)]; exact hcore.epA_le, ?_, htr_le', Or.inr ?_⟩
          · rw [hstA, hep_self]
            have := hcore.trans_le r_rec hr_mem; rw [hr_sender] at this
            have := hcore.epA_le; exact max_le hcore.epB_le (by omega)
          · unfold Hop2WindowStateB; dsimp only []; rw [hstA, hstB]
            refine ⟨⟨⟨KeyPair.generate P.C rc, sck⟩, hsc_eq, hno_rc⟩, fun r' hr' hs' => ?_⟩
            rcases hcore.phase with ⟨hB_le, _⟩ | ⟨_, htrB⟩
            · have := hcore.trans_le r' (htr_sub r' hr'); rw [hs'] at this
              exact Or.inl (this.trans hB_le)
            · exact htrB r' (htr_sub r' hr') hs'
        | A =>
          dsimp only [Party.other] at hr_sender hno_rc
          have hstA : s'.st .A = st' := hst_self
          have hstB : s'.st .B = st.1.st .B := hst_ne .B (by decide)
          set k_A := (st.1.st .A).session.receiverChains.length - 1
          have hk_len : (st.1.st .A).session.receiverChains.length = k_A + 1 := by
            have := hcore.nA_pos; omega
          have hk_le : k_A ≤ 4 := by have := hcore.nA_le; omega
          by_cases hklt : k_A < 4
          · have hlen_new : st'.session.receiverChains.length = (k_A + 1) + 1 :=
              hlen_eq.trans (evictReceiverChains_append_length_lt _ _ k_A hk_len hklt)
            have hce_new := chainEpochs_step_lt (st.1.st .A).chainEpochs ((st.1.st .A).epoch + 1)
              k_A (hcore.epochs_len_A.trans hk_len) hcore.pos_tail_A (Nat.succ_pos _)
            rw [← hlen_new, ← hce_eq] at hce_new
            have hepA := hcore.epA_le; have hepB := hcore.epB_le
            rw [hk_len] at hepA hepB
            right
            refine ⟨htL', hcomp', by rw [hstA, hlen_new]; omega, by rw [hstA, hlen_new]; omega,
              hstB ▸ hcore.csB_le, hstA ▸ hce_new.1, hstA ▸ hce_new.2, ?_, ?_, htr_le', Or.inl ?_⟩
            · rw [hstA, hlen_new, hep_self]
              have hr_ep := hcore.trans_le r_rec hr_mem; rw [hr_sender] at hr_ep; omega
            · rw [hstA, hlen_new, hep_ne .B (by decide)]; omega
            · unfold Hop2WindowStateA; dsimp only []; rw [hstA, hstB, hlen_new]
              refine ⟨by rw [hep_ne .B (by decide)]; omega,
                ⟨⟨KeyPair.generate P.C rc, sck⟩, hsc_eq, hno_rc⟩, fun r' hr' hs' => ?_⟩
              left; have hr_ep := hcore.trans_le r' (htr_sub r' hr'); rw [hs'] at hr_ep; omega
          · have hlen5 : st'.session.receiverChains.length = 5 :=
              hlen_eq.trans (evictReceiverChains_append_length_four _ _ (hk_len.trans (by omega)))
            have hce_pos := chainEpochs_step_four (st.1.st .A).chainEpochs ((st.1.st .A).epoch + 1)
              (hcore.epochs_len_A.trans (hk_len.trans (by omega))) hcore.pos_tail_A (Nat.succ_pos _)
            rw [← hlen5, ← hce_eq] at hce_pos
            exact Or.inl (hstA ▸ hce_pos)

theorem evalDist_runHop2_phase2_recv_rc_le {ℓ : ℕ} {P : Params Bytes PQC}
    (hcodec : P.codec = protoSignalCodec)
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (hX : X25519RealizesDh P.C Dh encPt encT) (hz : ∀ x, Dh.dh x 0 = 0)
    {qep : ℕ} {s : BitVec 256} {k : ℕ} (rc_L : Ratchet.RootKey × BitVec 256)
    {u_chall : BitVec 256} {Q_create : Pt}
    {st_L : Hop2State Pt ℓ} {tbl : List (Pt × BitVec 256)} {st_R : Hop2State Pt ℓ}
    (hrel : Hop2Phase2Rel P decT encT k u_chall Q_create st_L tbl st_R)
    (Q : Party) (c : Bytes) (rc : BitVec 256)
    (horc : ratchetKeyAdmissible protoSignalCodec decT encT c = true)
    (post : Hop2Out Pt ℓ → Hop2State Pt ℓ → Option (SM.RecvResult (CBC.Plain ℓ)) × Hop2State Pt ℓ)
    (hpost : IsDeliverOrInjectPost (Pt := Pt) P qep s Q c (st_R.1.st Q) post)
    (cont_L cont_R : Option (SM.RecvResult (CBC.Plain ℓ)) → Hop2State Pt ℓ →
        List (Pt × BitVec 256) → ProbComp Bool)
    (d : ℝ≥0∞)
    (hcont : ∀ r sL tL sR, Hop2Phase2Rel P decT encT k u_chall Q_create sL tL sR →
      (∃ z ∈ support ((simulateQ (lazyImpl (Pt := Pt))
          ((hop2Recv P Dh encT decT (hop2HybPrg P encPt (k +
              1) u_chall) (st_R.1.st Q) c rc).run st_R)).run []),
        post z.1.1 z.1.2 = (r, sR)) →
      𝒟[cont_L r sL tL] {true} ≤ 𝒟[cont_R r sR []] {true} + d) :
    𝒟[(do
      let z ← (simulateQ (lazyImpl (Pt := Pt))
        ((hop2Recv P Dh encT decT (hop2HybPrf k rc_L) (st_L.1.st Q) c rc).run st_L)).run tbl
      cont_L (post z.1.1 z.1.2).1 (post z.1.1 z.1.2).2 z.2)] {true} ≤
    𝒟[(do
      let z ← (simulateQ (lazyImpl (Pt := Pt))
        ((hop2Recv P Dh encT decT (hop2HybPrg P encPt (k +
            1) u_chall) (st_R.1.st Q) c rc).run st_R)).run []
      cont_R (post z.1.1 z.1.2).1 (post z.1.1 z.1.2).2 z.2)] {true} + d := by
  rcases party_eq_partyOfParity_or_succ k Q with rfl | rfl
  · obtain ⟨o_L, o_R, hrun_L, hrun_R, hout_eq, hrel'⟩ :=
      hop2Phase2Rel_of_post_pk hcodec hX hz (rc_L := rc_L) hrel rc horc hpost
    rw [hrun_L, hrun_R]; simp only [simulateQ_pure, StateT.run_pure, pure_bind]; rw [hout_eq]
    exact hcont _ _ _ _ hrel' ⟨((o_R, st_R), []), by rw [hrun_R]; simp [simulateQ_pure, StateT.run_pure], rfl⟩
  · set Q1 := partyOfParity (k + 1)
    set rk_chall := (Ratchet.rootExpand P.C.F (keyToBytes32 u_chall)).1
    have hidx_ne_k2 : st_R.2.idx Q1 ≠ some (k + 2) := by
      rcases hrel.idx_pk1_R with h0 | h0 <;> simp [h0, Q1]
    have hg_eq : st_L.1.st Q1 = st_R.1.st Q1 :=
      hrel.st1_eq ▸ patchPartyIdx_of_ne (k + 2) rk_chall (st_R.2.idx Q1) (st_R.1.st Q1) hidx_ne_k2
    have hp_R : (st_R.1.st Q1).party = Q1 := hrel.inv_R.party_eq Q1
    have hfinish : ∀ (o : Hop2Out Pt ℓ) (st2_R : Hop2State Pt ℓ) (tbl' : List (Pt × BitVec 256)),
        ((o, st2_R), []) ∈ support ((simulateQ (lazyImpl (Pt := Pt))
          ((hop2Recv P Dh encT decT (hop2HybPrg P encPt (k + 1) u_chall)
            (st_R.1.st Q1) c rc).run st_R)).run []) →
        Hop2StatePres st_R st2_R →
        tbl'.lookup Q_create = some u_chall →
        (∀ Q' ≠ Q_create, tbl'.lookup Q' = st2_R.2.lazy.lookup (k + 1, Q')) →
        (∀ x ∈ o, x.2 = none ∨ ∃ rc', x.2 = some ⟨none, rc', none⟩) →
        𝒟[cont_L (post o st_L).1 (post o st_L).2 tbl'] {true} ≤
          𝒟[cont_R (post o st2_R).1 (post o st2_R).2 []] {true} + d := by
      intro o st2_R tbl' hsupp hR2 htc hto ho_upd
      have hinv' := hpost.preserves_hop2GameInv hrel.inv_R ((o, st2_R), []) hsupp
      have hpr := hop2Phase2Rel_of_post_pk1 hrel hpost o st_L st2_R tbl' hinv'
        ⟨rfl, rfl, rfl, rfl, rfl⟩ hR2 htc hto ho_upd
      rw [hpr.1]; exact hcont _ _ _ _ hpr.2 ⟨((o, st2_R), []), hsupp, rfl⟩
    rcases hrel.idx_pk1_R with hnone_R | hsome_R
    · have hrun_L := hop2Recv_run_of_idx_none P Dh encT decT (hop2HybPrf k rc_L)
        (st_L.1.st Q1) c rc st_L (by rw [hg_eq, hp_R, hrel.idx_pk1_eq]; exact hnone_R)
      have hrun_R := hop2Recv_run_of_idx_none P Dh encT decT (hop2HybPrg P encPt (k + 1) u_chall)
        (st_R.1.st Q1) c rc st_R (by rw [hp_R]; exact hnone_R)
      rw [hrun_L, hrun_R, hg_eq]; simp only [simulateQ_pure, StateT.run_pure, pure_bind]
      refine hfinish _ st_R tbl (by rw [hrun_R]; simp [simulateQ_pure, StateT.run_pure])
        ⟨rfl, rfl, rfl, rfl, rfl⟩ hrel.tbl_create hrel.tbl_other fun x hx => ?_
      simp only [Option.mem_def, Option.map_eq_some_iff] at hx
      rcases hx with ⟨_, _, hp⟩; exact Or.inl (Prod.mk.inj hp).2.symm
    · set g := st_R.1.st Q1
      have hidx_R : st_R.2.idx g.party = some (k + 1) := hp_R ▸ hsome_R
      have hidx_L : st_L.2.idx g.party = some (k + 1) := by rw [hp_R, hrel.idx_pk1_eq]; exact hsome_R
      have hcoins_eq : st_L.2.coins g.party = st_R.2.coins g.party := hp_R ▸ hrel.coins_pk1 hsome_R
      by_cases hdh : ∃ msg T sc,
          SignalMessage.tryFrom P.codec c = .ok msg ∧
          (g.session.receiverChains.findIdx? (·.senderRatchetKey == msg.senderRatchetKey)).isNone =
              true ∧
          decT msg.senderRatchetKey = some T ∧
          ¬ (T = 0 ∨ encT T ≠ msg.senderRatchetKey) ∧
          g.session.senderChain = some sc ∧
          Dh.dh (st_R.2.coins g.party) T ≠ 0
      · rcases hdh with ⟨msg, T, sc, htry, hfind, hdec, hT, hsc, hQ0_R⟩
        have hrun_L := hop2Recv_run_at_succ P Dh encT decT k rc_L g c rc st_L msg T sc
          hidx_L htry hfind hdec hT hsc (hcoins_eq.symm ▸ hQ0_R)
        rw [hg_eq, hrun_L, hcoins_eq]
        set Q' := Dh.dh (st_R.2.coins g.party) T
        have h_upd : ∀ u x, x ∈ hop2OffChainOut (Pt := Pt) P ℓ g msg sc rc u →
            x.2 = none ∨ ∃ rc', x.2 = some ⟨none, rc', none⟩ := fun u ⟨⟨st', t', i', m'⟩, upd⟩ hx =>
          Or.inr ⟨rc, (hop2OffChainOut_some_props P g msg sc rc u (hrel.inv_R.sender_inv Q1)
            st' t' i' m' upd hx).1⟩
        by_cases hQ_eq : Q' = Q_create
        · have hmade_R : st_R.2.made.lookup (k + 1, Dh.dh (st_R.2.coins g.party) T) =
              some (Ratchet.rootExpand P.C.F (keyToBytes32 u_chall)).2 := by
            change st_R.2.made.lookup (k + 1, Q') = _; rw [hQ_eq]; exact hrel.made_create
          have hrun_R := hop2Recv_run_at_succ_made_some P Dh encPt encT decT hX k u_chall
            g c rc st_R msg T sc hidx_R htry hfind hdec hT hsc hQ0_R hmade_R
          rw [hrun_R, simulateQ_lazyImpl_map_evalQuery,
            show tbl.lookup (Dh.dh (st_R.2.coins g.party) T) = some u_chall by
              change tbl.lookup Q' = _; rw [hQ_eq]; exact hrel.tbl_create]
          simp only [pure_bind, simulateQ_pure, StateT.run_pure]
          exact hfinish _ st_R tbl (by rw [hrun_R]; simp [simulateQ_pure, StateT.run_pure])
            ⟨rfl, rfl, rfl, rfl, rfl⟩ hrel.tbl_create hrel.tbl_other (h_upd u_chall)
        · have hrun_R := hop2Recv_run_at_succ_made_none P Dh encT decT
            (hop2HybPrg P encPt (k + 1) u_chall) g c rc st_R msg T sc
            hidx_R htry hfind hdec hT hsc hQ0_R (hrel.made_other Q' hQ_eq)
          rw [hrun_R, simulateQ_lazyImpl_map_evalQuery, simulateQ_lazyImpl_map_hop2Lazy]
          simp only [hop2HybPrg_k]
          have hlazy_eq : st_R.2.lazy.lookup (k + 1, Dh.dh (st_R.2.coins g.party) T) =
              tbl.lookup (Dh.dh (st_R.2.coins g.party) T) := (hrel.tbl_other Q' hQ_eq).symm
          rw [hlazy_eq]
          cases hlook : tbl.lookup (Dh.dh (st_R.2.coins g.party) T) with
          | some u0 =>
            simp only [pure_bind]
            refine hfinish _ st_R tbl ?_ ⟨rfl, rfl, rfl, rfl, rfl⟩ hrel.tbl_create hrel.tbl_other (h_upd u0)
            rw [hrun_R, simulateQ_lazyImpl_map_hop2Lazy]
            simp only [hop2HybPrg_k, hlazy_eq, hlook, support_pure, Set.mem_singleton_iff]
          | none =>
            simp only [map_eq_bind_pure_comp, Function.comp_apply, bind_assoc, pure_bind]
            refine bind_evalDist_true_le_add_of_support_window ($ᵗ BitVec 256) _ _ d fun u0 _ => ?_
            set st2_R : Hop2State Pt ℓ := (st_R.1, { st_R.2 with lazy := ((k + 1, Q'), u0) :: st_R.2.lazy })
            refine hfinish _ st2_R ((Q', u0) :: tbl) ?_ ⟨rfl, rfl, rfl, rfl, rfl⟩
              (by simp [List.lookup, beq_eq_false_iff_ne.mpr (Ne.symm hQ_eq), hrel.tbl_create])
              (fun Q'' hQ'' => by
                dsimp only [st2_R, List.lookup]
                rw [show (((k + 1, Q'') == (k + 1, Q')) : Bool) = (Q'' == Q') by simp]
                cases Q'' == Q'; exact hrel.tbl_other Q'' hQ''; rfl) (h_upd u0)
            rw [hrun_R, simulateQ_lazyImpl_map_hop2Lazy]
            simp only [hop2HybPrg_k, hlazy_eq, hlook, map_eq_bind_pure_comp, Function.comp_apply,
              MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff]
            exact ⟨u0, by simp, rfl⟩
      · have hrun_L := hop2Recv_run_of_idx_some_non_dh P Dh encT decT (hop2HybPrf k rc_L)
          (k + 1) g c rc st_L hidx_L (hcoins_eq.symm ▸ hdh)
        have hrun_R := hop2Recv_run_of_idx_some_non_dh P Dh encT decT
          (hop2HybPrg P encPt (k + 1) u_chall) (k + 1) g c rc st_R hidx_R hdh
        rw [hg_eq, hrun_L, hrun_R]; simp only [simulateQ_pure, StateT.run_pure, pure_bind]
        exact hfinish _ st_R tbl (by rw [hrun_R]; simp [simulateQ_pure, StateT.run_pure])
          ⟨rfl, rfl, rfl, rfl, rfl⟩ hrel.tbl_create hrel.tbl_other
          fun x hx => Or.inl (hop2NonDhOut_snd_none P g c rc x hx)

theorem evalDist_runHop2_phase2_deliver_le {ℓ : ℕ} {P : Params Bytes PQC}
    (hcodec : P.codec = protoSignalCodec)
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (hX : X25519RealizesDh P.C Dh encPt encT) (hdec : ∀ T, decT (encT T) = some T)
    (hz : ∀ x, Dh.dh x 0 = 0)
    {qep : ℕ} {s : BitVec 256} {k : ℕ} (rc_L : Ratchet.RootKey × BitVec 256)
    {u_chall : BitVec 256} {Q_create : Pt}
    {st_L : Hop2State Pt ℓ} {tbl : List (Pt × BitVec 256)} {st_R : Hop2State Pt ℓ}
    (hrel : Hop2Phase2Rel P decT encT k u_chall Q_create st_L tbl st_R)
    (hcore : Hop2WindowCore P st_R.1)
    (Q : Party) (c : Bytes)
    (cont_L cont_R : Option (SM.RecvResult (CBC.Plain ℓ)) → Hop2State Pt ℓ →
        List (Pt × BitVec 256) → ProbComp Bool)
    (d : ℝ≥0∞)
    (hcont : ∀ r sL tL sR, Hop2Phase2Rel P decT encT k u_chall Q_create sL tL sR →
      Hop2WindowInv P sR.1 →
      𝒟[cont_L r sL tL] {true} ≤ 𝒟[cont_R r sR []] {true} + d) :
    𝒟[(do
      let z ← (simulateQ (lazyImpl (Pt := Pt))
        ((hop2Deliver P Dh encT decT s (hop2HybPrf k rc_L) (Q, c)).run st_L)).run tbl
      cont_L z.1.1 z.1.2 z.2)] {true} ≤
    𝒟[(do
      let z ← (simulateQ (lazyImpl (Pt := Pt))
        ((hop2Deliver P Dh encT decT s (hop2HybPrg P encPt (k + 1) u_chall) (Q,
            c)).run st_R)).run []
      cont_R z.1.1 z.1.2 z.2)] {true} + d + (5 : ℝ≥0∞) * hop2GuessUnit Dh := by
  have hwin_eq : st_L.1.win = st_R.1.win := hrel.st1_eq ▸ rfl
  have hin_eq : st_L.1.inTransit Q.other c = st_R.1.inTransit Q.other c := hrel.st1_eq ▸ rfl
  by_cases hwin : st_R.1.win = true
  · unfold hop2Deliver
    simp only [StateT.run_bind, StateT.run_get, pure_bind, hwin_eq.trans hwin, hwin, ↓reduceIte,
      StateT.run_pure, simulateQ_pure]
    exact (hcont none st_L tbl st_R hrel (Or.inr hcore)).trans le_self_add
  · have hwin_R : st_R.1.win = false := Bool.eq_false_iff.mpr hwin
    cases hin_R : st_R.1.inTransit Q.other c with
    | none =>
      unfold hop2Deliver
      simp only [StateT.run_bind, StateT.run_get, pure_bind, hwin_eq.trans hwin_R, hwin_R,
        Bool.false_eq_true, ↓reduceIte, hin_eq.trans hin_R, hin_R, StateT.run_pure, simulateQ_pure]
      exact (hcont none st_L tbl st_R hrel (Or.inr hcore)).trans le_self_add
    | some r =>
      have hpost_eq : hop2DeliverPost (Pt := Pt) P s Q c (st_L.1.st Q) r =
          hop2DeliverPost (Pt := Pt) P s Q c (st_R.1.st Q) r := by
        rw [hrel.st1_eq]
        exact hop2DeliverPost_patchPartyIdx P s Q c (k + 2) _ (st_R.2.idx Q) (st_R.1.st Q) r
      rw [hop2Deliver_run_eq_post P Dh encT decT s (hop2HybPrf k rc_L) Q c st_L r
          (hwin_eq.trans hwin_R) (hin_eq.trans hin_R),
        hop2Deliver_run_eq_post P Dh encT decT s (hop2HybPrg P encPt (k + 1) u_chall) Q c st_R r
          hwin_R hin_R, hpost_eq]
      simp only [simulateQ_bind, StateT.run_bind, simulateQ_lazyImpl_hop2Unif,
        stateT_lift_probComp_run, bind_assoc, pure_bind, simulateQ_pure, StateT.run_pure]
      have hcs_le : ((st_R.1.st Q.other).session.receiverChains.length : ℝ≥0∞) ≤ 5 := by
        cases Q.other; exact_mod_cast hcore.nA_le; exact_mod_cast hcore.csB_le
      have hbad_le : 𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>=
          fun rc => pure (hasKeyInChainsBool (KeyPair.generate P.C rc).publicKey
            (st_R.1.st Q.other).session.receiverChains)] {true} ≤ (5 : ℝ≥0∞) * hop2GuessUnit Dh :=
        (hasKeyInChainsBool_prob_le_hop2GuessUnit P Dh encPt decT encT hX hdec _).trans
          (mul_le_mul_of_nonneg_right hcs_le zero_le)
      refine (bind_apply_le_add_of_evalDist_le_on_good_window ($ᵗ BitVec 256) _ _
        (fun rc => hasKeyInChainsBool (KeyPair.generate P.C rc).publicKey
          (st_R.1.st Q.other).session.receiverChains) d fun rc hgood => ?_).trans
        (add_le_add_right hbad_le _)
      exact evalDist_runHop2_phase2_recv_rc_le (qep := qep) hcodec hX hz rc_L hrel Q c rc
        (inTransit_hop2GameInv hrel.inv_R hin_R) _ (Or.inl ⟨r, rfl⟩) cont_L cont_R d
        fun r' sL tL sR hrel' ⟨z, hz_R, hpost_z⟩ => by
          have hwin' := hop2DeliverPost_preserves_hop2WindowInv P Dh encT decT s
            (hop2HybPrg P encPt (k + 1) u_chall) Q c r rc st_R [] (Or.inr hcore) hin_R hgood z hz_R
          rw [hpost_z] at hwin'; exact hcont r' sL tL sR hrel' hwin'

theorem evalDist_runHop2_phase2_inject_le {ℓ : ℕ} {P : Params Bytes PQC}
    (hcodec : P.codec = protoSignalCodec)
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (hX : X25519RealizesDh P.C Dh encPt encT) (hz : ∀ x, Dh.dh x 0 = 0)
    {qep : ℕ} {s : BitVec 256} {k : ℕ} (rc_L : Ratchet.RootKey × BitVec 256)
    {u_chall : BitVec 256} {Q_create : Pt}
    {st_L : Hop2State Pt ℓ} {tbl : List (Pt × BitVec 256)} {st_R : Hop2State Pt ℓ}
    (hrel : Hop2Phase2Rel P decT encT k u_chall Q_create st_L tbl st_R)
    (hwin_inv : Hop2WindowInv P st_R.1)
    (Q : Party) (c : Bytes)
    (cont_L cont_R : Option (SM.RecvResult (CBC.Plain ℓ)) → Hop2State Pt ℓ →
        List (Pt × BitVec 256) → ProbComp Bool)
    (d : ℝ≥0∞)
    (hcont : ∀ r sL tL sR, Hop2Phase2Rel P decT encT k u_chall Q_create sL tL sR →
      Hop2WindowInv P sR.1 →
      𝒟[cont_L r sL tL] {true} ≤ 𝒟[cont_R r sR []] {true} + d) :
    𝒟[(do
      let z ← (simulateQ (lazyImpl (Pt := Pt))
        ((hop2Inject P Dh encT decT qep s (hop2HybPrf k rc_L) (Q, c)).run st_L)).run tbl
      cont_L z.1.1 z.1.2 z.2)] {true} ≤
    𝒟[(do
      let z ← (simulateQ (lazyImpl (Pt := Pt))
        ((hop2Inject P Dh encT decT qep s (hop2HybPrg P encPt (k + 1) u_chall) (Q,
            c)).run st_R)).run []
      cont_R z.1.1 z.1.2 z.2)] {true} + d := by
  have hg_eq : (st_L.1.win || (st_L.1.inTransit Q.other c).isSome || !(st_L.1.safeInj 3) ||
      !(ratchetKeyAdmissible protoSignalCodec decT encT c)) =
      (st_R.1.win || (st_R.1.inTransit Q.other c).isSome || !(st_R.1.safeInj 3) ||
      !(ratchetKeyAdmissible protoSignalCodec decT encT c)) := hrel.st1_eq ▸ rfl
  by_cases hg : (st_R.1.win || (st_R.1.inTransit Q.other c).isSome || !(st_R.1.safeInj 3) ||
      !(ratchetKeyAdmissible protoSignalCodec decT encT c)) = true
  · unfold hop2Inject
    simp only [StateT.run_bind, StateT.run_get, pure_bind, hg_eq.trans hg, hg, ↓reduceIte,
      StateT.run_pure, simulateQ_pure]
    exact hcont none st_L tbl st_R hrel hwin_inv
  · have hg_R := Bool.eq_false_iff.mpr hg
    have hpost_eq : hop2InjectPost (Pt := Pt) (ℓ := ℓ) P qep s Q c (st_L.1.st Q) =
        hop2InjectPost (Pt := Pt) (ℓ := ℓ) P qep s Q c (st_R.1.st Q) := by
      rw [hrel.st1_eq]
      exact hop2InjectPost_patchPartyIdx P qep s Q c (k + 2) _ (st_R.2.idx Q) (st_R.1.st Q)
    rw [hop2Inject_run_eq_post P Dh encT decT qep s (hop2HybPrf k rc_L) Q c st_L (hg_eq.trans hg_R),
      hop2Inject_run_eq_post P Dh encT decT qep s (hop2HybPrg P encPt (k + 1) u_chall) Q c st_R hg_R,
      hpost_eq]
    have horc : ratchetKeyAdmissible protoSignalCodec decT encT c = true := by
      cases h : ratchetKeyAdmissible protoSignalCodec decT encT c
      · simp [h] at hg_R
      · rfl
    simp only [simulateQ_bind, StateT.run_bind, simulateQ_lazyImpl_hop2Unif,
      stateT_lift_probComp_run, bind_assoc, pure_bind, simulateQ_pure, StateT.run_pure]
    refine bind_evalDist_true_le_add_of_support_window ($ᵗ BitVec 256) _ _ d fun rc _ => ?_
    exact evalDist_runHop2_phase2_recv_rc_le hcodec hX hz rc_L hrel Q c rc horc
      _ (Or.inr rfl) cont_L cont_R d fun r' sL tL sR hrel' ⟨z, hz_R, hpost_z⟩ => by
        have hwin' := hop2InjectPost_preserves_hop2WindowInv P Dh encT decT qep s
          (hop2HybPrg P encPt (k + 1) u_chall) Q c rc st_R [] hwin_inv z hz_R
        rw [hpost_z] at hwin'; exact hcont r' sL tL sR hrel' hwin'

end Hop2Coupling
end CryptoVerification.E2E.SpkHop1
