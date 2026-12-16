/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.SpkHop1A -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.SpkHop2Red -- proof-setup: allow-public-import
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Refinement.GhostStep
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Refinement.RecvCoins
import Computational.Proofs.E2E.SpkHop2A

/-!
# Hop 2 Unit Bounds, Root-Key Patching, and Lazy-Table Helpers

Establishes single-query unit bounds (`hop2GuessUnit`, `hop2CollUnit`, `hop2FreshUnit`,
`hop2CreateCollUnit`), root-key patching under the `DEV-LS34` window corruption refusal, and
lazy-table simulation helpers (`lazyImpl`, `LookupEq`) for Hop 2 coupling.
-/

public section

open OracleComp OracleSpec ENNReal

namespace CryptoVerification.E2E.SpkHop1

open CryptoGames CryptoGames.SM CryptoGames.Ratchet CryptoGames.Ratchet.LibsignalInst
  CryptoGames.LibsignalSession CBC
  CryptoVerification.LibsignalProtoCodec CryptoVerification.LibsignalSession
  CryptoVerification.E2E CryptoVerification.E2E.Relabel CryptoVerification.E2E.Relabel.GameEq

set_option linter.unusedSectionVars false

section Hop2Coupling

open CryptoGames.CKA CryptoGames.LibsignalSM.Proofs.Refinement
open HMAC HKDF MACScheme

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
variable {PQ PQC : Type} [Inhabited PQ] [SampleableType PQC] {ℓ : ℕ}

/-! ## Key-conversion and KDF identities -/

private theorem extractLsb'_bytesToKey32 (bs : List (BitVec 8)) (j : Nat)
    (hj : j < bs.length) (h32 : j < 32) :
    (HKDF.bytesToKey32 bs).extractLsb' (8 * j) 8 = bs[j] := by
  induction bs generalizing j with
  | nil => simp at hj
  | cons b rest ih =>
    cases j with
    | zero =>
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [HKDF.bytesToKey32, hi, show i < 256 by omega]
    | succ j =>
      have hsucc : ((HKDF.bytesToKey32 rest <<< 8) ||| b.zeroExtend 256).extractLsb' (8 * (j + 1)) 8 =
          (HKDF.bytesToKey32 rest).extractLsb' (8 * j) 8 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have hb : b.getLsbD (8 * (j + 1) + i) = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
        simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
          BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
        simp [show ¬ (8 * (j + 1) + i < 8) by omega,
          show 8 * (j + 1) + i < 256 by omega, show 8 * (j + 1) + i - 8 = 8 * j + i by omega, hb]
      exact hsucc.trans (ih j (by simpa using hj) (by omega))

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem rootExpand_extractPRF_eq_rootPRNG_up (F : ShaState → List (BitVec 8) → ShaState)
    (encPt : Pt → Bytes) (rk : Ratchet.RootKey) (I : Pt) :
    Ratchet.rootExpand F (keyToBytes32 ((extractPRF F encPt).tag rk I)) =
      (rootPRNG F encPt).up rk I := by
  have hlen : (HKDF.hkdfExtract F (rootSalt rk) (encPt I)).length = 32 := by
    unfold HKDF.hkdfExtract HMAC.hmacWith HMAC.sha256With
    generalize (HMAC.chunks64 _).foldl F HMAC.sha256IV = st
    rcases st with ⟨l, hl⟩; simp [HMAC.toBEBytes, List.length_flatMap]
  have hrt : keyToBytes32 (HKDF.bytesToKey32 (HKDF.hkdfExtract F (rootSalt rk) (encPt I))) =
      HKDF.hkdfExtract F (rootSalt rk) (encPt I) := by
    refine List.ext_getElem (by simp [keyToBytes32, hlen]) fun j _ h2 => ?_
    simp only [keyToBytes32, List.getElem_ofFn]
    exact extractLsb'_bytesToKey32 _ j h2 (by omega)
  dsimp only [extractPRF, rootPRNG, rootKdf, HKDF.hkdf, Ratchet.rootExpand]; rw [hrt]

/-! ## Single-query unit bounds -/

private theorem evalDist_unif_decide_le {p : BitVec 256 → Prop} [DecidablePred p] {u : ℝ≥0∞}
    (h : 𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256))] {x | p x} ≤ u) :
    𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun x => pure (decide (p x))] {true} ≤ u := by
  rw [evalDist_bind_of_discrete,
    MeasureTheory.Measure.bind_apply (MeasurableSet.singleton true) Measurable.of_discrete.aemeasurable]
  calc ∫⁻ x, 𝒟[pure (decide (p x))] {true} ∂𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256))]
      = ∫⁻ x, Set.indicator {x | p x} 1 x ∂𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256))] :=
        MeasureTheory.lintegral_congr fun x => by by_cases hx : p x <;> simp [hx]
    _ = 𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256))] {x | p x} :=
        MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete
    _ ≤ u := h

/-- Single-point supremum unit of `spkSwapHiddenScalarGuessTerm`. -/
@[expose] noncomputable def hop2GuessUnit (Dh : DHFun (BitVec 256) Pt) : ℝ≥0∞ :=
  ⨆ P_pt : Pt, 𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256))] {x | Dh.dh x Dh.base = P_pt}

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem hop2GuessTerm_eq_mul_unit (Dh : DHFun (BitVec 256) Pt) (q : ℕ) :
    spkSwapHiddenScalarGuessTerm Dh q = ((6 * q : ℕ) : ℝ≥0∞) * hop2GuessUnit Dh := rfl

omit [Zero Pt] [SampleableType Pt] in
theorem dh_base_eq_prob_le_hop2GuessUnit (Dh : DHFun (BitVec 256) Pt) (P_pt : Pt) :
    𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun x => pure (decide (Dh.dh x Dh.base =
        P_pt))] {true} ≤
      hop2GuessUnit Dh :=
  evalDist_unif_decide_le (le_iSup (fun Q : Pt =>
    𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256))] {x | Dh.dh x Dh.base = Q}) P_pt)

/-- Single-query supremum unit of `spkSwapCreationPointHitTerm`. -/
noncomputable def hop2CollUnit (Dh : DHFun (BitVec 256) Pt) : ℝ≥0∞ :=
  ⨆ (a : BitVec 256) (T : Pt),
    𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256))] {r | Dh.dh a (Dh.dh r Dh.base) = Dh.dh a T}

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem hop2CollTerm_eq_mul_unit (Dh : DHFun (BitVec 256) Pt) (q : ℕ) :
    spkSwapCreationPointHitTerm Dh q = ((q + 1 : ℕ) : ℝ≥0∞) * hop2CollUnit Dh := by
  simp [spkSwapCreationPointHitTerm, hop2CollUnit]

omit [Zero Pt] [SampleableType Pt] in
theorem dh_coll_prob_le_hop2CollUnit (Dh : DHFun (BitVec 256) Pt) (a : BitVec 256) (T : Pt) :
    𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>=
        fun r => pure (decide (Dh.dh a (Dh.dh r Dh.base) = Dh.dh a T))] {true} ≤
      hop2CollUnit Dh :=
  evalDist_unif_decide_le (by unfold hop2CollUnit; exact le_iSup_of_le a (le_iSup_of_le T le_rfl))

/-- Single-query supremum unit of `spkSwapSpuriousStepTerm`. -/
@[expose] noncomputable def hop2FreshUnit (F : ShaState → List (BitVec 8) → ShaState) : ℝ≥0∞ :=
  ⨆ (c : ℕ) (_ : c < 2 ^ 32) (salt : Salt) (ids : LibsignalAead.SerializedIdentityKeys) (ser : List (BitVec 8))
    (_ : ser.length < 2 ^ 32) (tag : BitVec 64),
    ((Ratchet.expandPRG F).prgAdvantage (LibsignalSim.wireMacVerifiesTest F c salt ids ser tag) +
      𝒟[PRGScheme.prgIdealExperiment (LibsignalSim.wireMacVerifiesTest F c salt ids ser tag)] {true})

theorem hop2FreshTerm_eq_mul_unit (F : ShaState → List (BitVec 8) → ShaState) (q : ℕ) :
    spkSwapSpuriousStepTerm F q = (q : ℝ≥0∞) * hop2FreshUnit F := rfl

omit [Inhabited PQ] [SampleableType PQC] in
theorem testSpk_expandPRG_le_hop2FreshUnit (P : Params PQ PQC) (pqrState : PQ) (c :
    List (BitVec 8)) (hc : ∀ msg, SignalMessage.tryFrom P.codec c = .ok msg → c.length < 2 ^ 32) :
    𝒟[(do let prk ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))
          pure (testSpk P pqrState c ((Ratchet.expandPRG P.C.F).gen prk).2) :
              ProbComp Bool)] {true} ≤
      hop2FreshUnit P.C.F := by
  unfold testSpk
  cases htry : SignalMessage.tryFrom P.codec c with
  | error _ => dsimp only; rw [OracleComp.evalDist_bind_const ($ᵗ BitVec 256)]; simp
  | ok msg =>
    dsimp only
    cases P.spqr.recv pqrState msg.pqRatchet with
    | error _ => dsimp only; rw [OracleComp.evalDist_bind_const ($ᵗ BitVec 256)]; simp
    | ok ps =>
      dsimp only
      have hser_lt : (msg.serialized.take (msg.serialized.length - macLength)).length < 2 ^ 32 := by
        rw [tryFrom_serialized_eq P.codec c msg htry, List.length_take]
        exact lt_of_le_of_lt (Nat.min_le_right _ _) (hc msg htry)
      refine (prgReal_true_le (Ratchet.expandPRG P.C.F)
        (LibsignalSim.wireMacVerifiesTest P.C.F msg.counter.toNat ps.2 (macIds P.idB P.idA)
          (msg.serialized.take (msg.serialized.length - macLength))
          (bytesToWord64LE (msg.serialized.drop (msg.serialized.length - macLength))))).trans ?_
      unfold hop2FreshUnit
      exact le_iSup₂_of_le msg.counter.toNat msg.counter.isLt (le_iSup_of_le ps.2
        (le_iSup_of_le (macIds P.idB P.idA) (le_iSup₂_of_le _ hser_lt (le_iSup_of_le _ le_rfl))))

/-- Single-query supremum unit of `hop2CreateCollTerm`. -/
@[expose] noncomputable def hop2CreateCollUnit (Dh : DHFun (BitVec 256) Pt) : ℝ≥0∞ :=
  ⨆ (T : Pt) (Q : Pt),
    if Q = 0 then 0 else 𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256))] {r | Dh.dh r T = Q}

omit [SampleableType Pt] in
theorem dh_createColl_single_le_hop2CreateCollUnit (Dh : DHFun (BitVec 256) Pt) (T Q : Pt)
    (hQ : Q ≠ 0) :
    𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256))] {r | Dh.dh r T = Q} ≤
      hop2CreateCollUnit Dh := by
  unfold hop2CreateCollUnit; exact le_iSup_of_le T (le_iSup_of_le Q (by simp [hQ]))

omit [SampleableType Pt] in
theorem dh_createColl_prob_le_hop2CreateCollUnit (Dh : DHFun (BitVec 256) Pt) (T Q : Pt)
    (hQ : Q ≠ 0) :
    𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>=
        fun r => pure (decide (Dh.dh r T = Q))] {true} ≤
      hop2CreateCollUnit Dh :=
  evalDist_unif_decide_le (dh_createColl_single_le_hop2CreateCollUnit Dh T Q hQ)

/-! ## Root-key patching and `DEV-LS34` window corruption refusal -/

@[expose] def setRootKey (rk : Ratchet.RootKey) (g : GhostState PQ) : GhostState PQ :=
  { g with session := { g.session with rootKey := rk } }

omit [SampleableType PQC] in
theorem send_preserves_senderChain_ratchetKey (P : Params PQ PQC) (g : GhostState PQ)
    (kp : KeyPair) (ck : LibsignalSession.ChainKey) (m : List (BitVec 8)) (r : PQC)
    (hsc : g.session.senderChain = some ⟨kp, ck⟩) :
    ∃ ck', (P.send g m r).1.session.senderChain = some ⟨kp, ck'⟩ := by
  have hf : (Mut.exec OutgoingTripleRatchet.fromSessionState g.session).2.senderChain =
      g.session.senderChain := by
    unfold OutgoingTripleRatchet.fromSessionState SessionState.version
    simp only [Mut_exec_bind, Mut_exec_get, hsc, Mut_exec_takePqRatchetState]
    by_cases hv : 256 ≤ (if g.session.sessionVersion = 0 then (2 : BitVec 32) else g.session.sessionVersion).toNat
    · simp only [hv, ↓reduceIte, Mut_exec_throw, Mut_exec_bind]
    · simp only [hv, ↓reduceIte]; cases g.session.remoteIdentity <;> rfl
  unfold Params.send SessionState.messageEncrypt SessionState.encryptAddresses
    OutgoingTripleRatchet.applyToSessionState
  rcases h_out : Mut.exec OutgoingTripleRatchet.fromSessionState g.session with ⟨_ | o, _⟩
  · exact ⟨ck, hsc⟩
  · dsimp only
    rcases Mut.exec (OutgoingTripleRatchet.encrypt P.C P.codec P.spqr m
      (if g.session.pendingPreKey then P.sendAddrs g.party else none) r) o with ⟨_ | _, s_enc⟩
    · exact ⟨ck, hsc⟩
    · exact ⟨s_enc.senderChainKey, by rw [h_out] at hf; dsimp only at hf; simp [hf, hsc]⟩

theorem receive_setRootKey_of_findIdx_some (P : Params PQ PQC) (rk : Ratchet.RootKey)
    (g : GhostState PQ) (c : List (BitVec 8)) (rc : BitVec 256) (msg : SignalMessage) (idx : ℕ)
    (htry : SignalMessage.tryFrom P.codec c = .ok msg)
    (hidx : g.session.receiverChains.findIdx? (·.senderRatchetKey == msg.senderRatchetKey) =
        some idx) :
    P.receive (setRootKey rk g) c rc =
      (P.receive g c rc).map (fun x => (setRootKey rk x.1, x.2)) ∧
    ∀ g' t' i' m', P.receive g c rc = some (g', t', i', m') →
      g'.session.senderChain = g.session.senderChain ∧
      g'.epoch = g.epoch ∧
      t' = g.chainEpochs.getD idx 0 := by
  set r0 := SpkHop2.spkRState g.session
  set step := ratchetDecryptStep P.C msg.senderRatchetKey msg.counter .whisper rc
  have hrat : Mut.exec step (withSender r0 rk g.session.senderChain) =
      ((Mut.exec step r0).1, withSender (Mut.exec step r0).2 rk g.session.senderChain) ∧
      (Mut.exec step r0).2.senderChain = g.session.senderChain := by
    unfold step ratchetDecryptStep RatchetState.ensureReceiverChain RatchetState.findReceiverChainKey
      RatchetState.findReceiverChainIndex
    dsimp only [r0, SpkHop2.spkRState, withSender]
    simp only [Mut_exec_bind, Mut_exec_get, Mut_exec_liftE, hidx]
    cases g.session.receiverChains[idx]? with
    | none => simp
    | some ch =>
      cases hck : ch.chainKey with
      | none => simp [hck]
      | some ck =>
        simp only [hck, Mut_exec_pure]
        have hself := exec_consumeMessageKey_withSender P.C.F msg.senderRatchetKey ck
          msg.counter .whisper r0 r0.rootKey r0.senderChain
        rw [withSender_self] at hself
        exact ⟨exec_consumeMessageKey_withSender P.C.F msg.senderRatchetKey ck msg.counter
          .whisper r0 rk r0.senderChain, by simpa [withSender] using congrArg (fun p => p.2.senderChain) hself⟩
  have hdec1 := SpkHop2.spk_tryDecrypt_of_ratchet_map (P := P) (expected := P.expectedAddrs g.party)
    (msg := msg) (rc := rc) (s := g.session) (prev := g.session.previousCounter) (rk' := rk)
    (rc' := g.session.receiverChains) (sc' := g.session.senderChain)
    (f := fun r => withSender r rk g.session.senderChain)
    (g := fun s => { s with rootKey := rk, senderChain := g.session.senderChain })
    (by
      have h1 := hrat.1; dsimp only [step, r0, withSender] at h1
      rw [h1]; rcases Mut.exec _ (SpkHop2.spkRState g.session) with ⟨_ | _, _⟩ <;> rfl)
    (fun _ _ => rfl)
  unfold Params.receive; rw [htry]; dsimp only [setRootKey]
  change SessionState.tryDecryptFromRecord P.C P.spqr (P.expectedAddrs g.party) msg .whisper rc
    { g.session with rootKey := rk } = _ at hdec1
  rw [hdec1]
  rcases htr : SessionState.tryDecryptFromRecord P.C P.spqr (P.expectedAddrs g.party) msg .whisper rc
    g.session with ⟨_ | m, s_p⟩
  · simp
  · obtain ⟨_, r', pqr', hst, rfl⟩ := SpkHop2.spk_tryDecrypt_ok_ratchet (P := P) htr
    have hsc_p : r'.senderChain = g.session.senderChain := by
      rw [show r' = (Mut.exec step r0).2 by rw [hst]]; exact hrat.2
    have hs_eq : { SpkHop2.spkApplyRatchet g.session r' pqr' with
        rootKey := rk, senderChain := g.session.senderChain } =
        { SpkHop2.spkApplyRatchet g.session r' pqr' with rootKey := rk } := by
      simp [hsc_p]
    dsimp only; rw [hs_eq, hidx]
    refine ⟨rfl, fun g' t' i' m' hsome => ?_⟩
    injection hsome with htuple; rcases Prod.mk.inj htuple with ⟨rfl, hrest⟩
    rcases Prod.mk.inj hrest with ⟨rfl, _⟩; exact ⟨hsc_p, rfl, rfl⟩

theorem exec_ensureReceiverChain_evict_append (C : Crypto) (r : RatchetState)
    (their : PublicKey) (ck : LibsignalSession.ChainKey) (coins : BitVec 256)
    (hnone : r.receiverChains.findIdx? (fun c => c.senderRatchetKey == their) = none) :
    let r' : RatchetState :=
      { r with receiverChains :=
          RatchetState.evictReceiverChains (r.receiverChains ++ [⟨their, some ck, []⟩]) }
    Mut.exec (RatchetState.ensureReceiverChain C their coins) r' = (.ok ck, r') := by
  intro r'
  set L := List.drop ((r.receiverChains.length + 1) - 5) r.receiverChains
  have hevict : r'.receiverChains = L ++ [⟨their, some ck, []⟩] :=
    evictReceiverChains_append_singleton r.receiverChains ⟨their, some ck, []⟩
  have hfind : r'.findReceiverChainIndex their = some L.length := by
    unfold RatchetState.findReceiverChainIndex; rw [hevict]
    exact findIdx_append_singleton_of_none L ⟨their, some ck, []⟩ (fun c => c.senderRatchetKey == their)
      (findIdx_drop_none_of_none r.receiverChains (fun c => c.senderRatchetKey == their) _ hnone)
      (beq_self_eq_true their)
  have hget : r'.receiverChains[L.length]? = some ⟨their, some ck, []⟩ := by
    rw [hevict, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  unfold RatchetState.ensureReceiverChain RatchetState.findReceiverChainKey
  simp [Mut_exec_bind, Mut_exec_get, hfind, hget, Mut_exec_liftE, Mut_exec_pure]

theorem tryDecryptFromRecord_stepped_error_of_testSpk_false (P : Params Bytes PQC)
    (g : GhostState Bytes) (c : Bytes) (msg : SignalMessage) (rc : BitVec 256)
    (prev : BitVec 32) (rk2 : Ratchet.RootKey) (ckR : BitVec 256) (sc' : Option SenderChain)
    (hparty : g.party = .A)
    (hrem : g.session.remoteIdentity = some P.idB)
    (hloc : g.session.localIdentity = P.idA)
    (htry : SignalMessage.tryFrom P.codec c = .ok msg)
    (hnone : g.session.receiverChains.findIdx? (·.senderRatchetKey == msg.senderRatchetKey) = none)
    (htest : testSpk P g.session.pqRatchetState c ckR = false) :
    let sess' : SessionState Bytes :=
      { g.session with
        previousCounter := prev
        rootKey := rk2
        receiverChains := RatchetState.evictReceiverChains
          (g.session.receiverChains ++ [⟨msg.senderRatchetKey, some ⟨ckR, 0⟩, []⟩])
        senderChain := sc' }
    ∃ e s_out,
      SessionState.tryDecryptFromRecord P.C P.spqr (P.expectedAddrs g.party) msg .whisper rc sess' =
        (.error e, s_out) := by
  intro sess'; rw [hparty]
  set dec := SessionState.tryDecryptFromRecord P.C P.spqr (P.expectedAddrs .A) msg .whisper rc
  rcases hdec : dec sess' with ⟨_ | _, s_out⟩
  · exact ⟨_, s_out, rfl⟩
  · exfalso; dsimp only [dec] at hdec; rw [tryDecryptFromRecord_eq] at hdec; split_ifs at hdec
    · simp at hdec
    · have hrem' : sess'.remoteIdentity = some P.idB := hrem
      rw [hrem'] at hdec; dsimp only at hdec
      set r_stepped : RatchetState :=
        ⟨rk2, sc', RatchetState.evictReceiverChains
          (g.session.receiverChains ++ [⟨msg.senderRatchetKey, some ⟨ckR, 0⟩, []⟩]),
          prev, maxForwardJumps⟩
      set cmk := RatchetState.consumeMessageKey P.C.F msg.senderRatchetKey ⟨ckR, 0⟩ msg.counter .whisper
      have hens := exec_ensureReceiverChain_evict_append P.C
        ⟨rk2, sc', g.session.receiverChains, prev, maxForwardJumps⟩ msg.senderRatchetKey ⟨ckR, 0⟩ rc hnone
      have hrat : Mut.exec (ratchetDecryptStep P.C msg.senderRatchetKey msg.counter .whisper rc) r_stepped =
          Mut.exec cmk r_stepped := by unfold ratchetDecryptStep; rw [Mut_exec_bind, hens]
      change (match Mut.exec (ratchetDecryptStep P.C msg.senderRatchetKey msg.counter .whisper rc) r_stepped with
        | _ => _) = _ at hdec
      rw [hrat] at hdec
      rcases hcmk : Mut.exec cmk r_stepped with ⟨_ | gen, _⟩
      · rw [hcmk] at hdec; simp at hdec
      · rw [hcmk] at hdec; dsimp only [postRatchetDecrypt] at hdec
        unfold testSpk at htest; rw [htry] at htest; dsimp only at htest
        split_ifs at hdec
        · simp at hdec
        cases hpqr : P.spqr.recv g.session.pqRatchetState msg.pqRatchet with
        | error b => rw [hpqr] at hdec; cases b <;> simp at hdec
        | ok ps =>
          rw [hpqr] at hdec htest; dsimp only at hdec htest
          obtain ⟨ckOut, rfl, hckOut⟩ := consumeMessageKey_zero_key P.C.F msg.senderRatchetKey ckR
            msg.counter .whisper _ _ gen hcmk
          have hloc' : sess'.localIdentity = P.idA := hloc
          rw [hloc'] at hdec
          by_cases hmac : msg.verifyMacWithAddresses P.C.F (P.expectedAddrs .A)
            P.idB P.idA ((ckOut.messageKeys P.C.F).generateKeys P.C.F ps.2).macKey = true
          · have hsp := verifyMacWithAddresses_implies_spurPred P.C.F
              msg.counter.toNat ps.2 (P.expectedAddrs .A) P.idB P.idA msg ckOut ckR hckOut hmac
            change spurPred P.C.F msg.counter.toNat ps.2 (macIds P.idB P.idA)
              (msg.serialized.take (msg.serialized.length - macLength))
              (bytesToWord64LE (msg.serialized.drop (msg.serialized.length - macLength))) ckR = false at htest
            rw [hsp] at htest; cases htest
          · simp [hmac] at hdec

/-! ## Lazy-table simulation and `hop2DH` equivalence -/

@[expose] def lazyStep : QueryImpl (prfSpec Pt (BitVec 256)) (StateT (List (Pt × BitVec 256)) ProbComp) :=
  fun x => do
    let tbl ← get
    match tbl.lookup x with
    | some v => return v
    | none =>
      let v ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))
      set ((x, v) :: tbl)
      return v

/-- Query implementation for `Hop2Comp Pt` backed by a lazy random-oracle table. -/
@[expose] def lazyImpl : QueryImpl (unifSpec + prfSpec Pt (BitVec 256))
    (StateT (List (Pt × BitVec 256)) ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (List (Pt × BitVec 256)) ProbComp) +
    lazyStep (Pt := Pt)

omit [Zero Pt] [SampleableType Pt] in
@[local simp]
theorem simulateQ_lazyImpl_evalQuery (x : Pt) :
    simulateQ (lazyImpl (Pt := Pt)) (evalQuery (Input := Pt) (Tag := BitVec 256) x) =
        lazyStep x := by
  simp [evalQuery, lazyImpl]

omit [Zero Pt] [SampleableType Pt] in
@[local simp]
theorem simulateQ_lazyImpl_hop2Unif :
    simulateQ (lazyImpl (Pt := Pt)) (hop2Unif (Pt := Pt)) =
      (StateT.lift ($ᵗ BitVec 256 : ProbComp (BitVec 256)) :
        StateT (List (Pt × BitVec 256)) ProbComp (BitVec 256)) := by
  simp [hop2Unif, lazyImpl, QueryImpl.simulateQ_add_liftM_left]; rfl

omit [Zero Pt] [SampleableType Pt] in
theorem evalDist_branch_true_eq_lazyImpl {Key : Type} [SampleableType Key]
    (mac : MACScheme Key Pt (BitVec 256)) (comp : Hop2Comp Pt Bool) :
    𝒟[mac.branch true comp] = 𝒟[(simulateQ lazyImpl comp).run' []] := by
  have hrun : ∀ {α : Type} (key : Key) (c : Hop2Comp Pt α) (tbl : List (Pt × BitVec 256)),
      (simulateQ (prfOracleImpl mac) c).run ⟨key, true, tbl⟩ =
        (fun r => (r.1, ⟨key, true, r.2⟩)) <$> (simulateQ lazyImpl c).run tbl := by
    intro α key c tbl
    induction c using OracleComp.inductionOn generalizing tbl with
    | pure _ => simp [StateT.run_pure]
    | query_bind t _ ih =>
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, StateT.run_bind, map_bind]
      cases t with
      | inl u =>
        simp only [prfOracleImpl, lazyImpl, QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply,
          QueryImpl.ofLift_apply, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind]
        exact bind_congr fun a => ih a tbl
      | inr x =>
        simp only [prfOracleImpl, lazyImpl, QueryImpl.add_apply_inr,
          MACScheme.prfEval, lazyStep, StateT.run_bind, StateT.run_get, pure_bind, ↓reduceIte]
        cases tbl.lookup x with
        | some v => simp only [StateT.run_pure, pure_bind]; exact ih v tbl
        | none =>
          simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
            StateT.run_pure, bind_assoc, pure_bind]
          exact bind_congr fun v => ih v ((x, v) :: tbl)
  unfold MACScheme.branch
  have h : ∀ k : Key,
      (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
        (StateT (PRFState Key Pt (BitVec 256)) ProbComp) + mac.prfEval) comp).run'
        { key := k, b := true } = (simulateQ lazyImpl comp).run' [] := fun k => by
    change (simulateQ (prfOracleImpl mac) comp).run' { key := k, b := true } = _
    rw [StateT.run'_eq, StateT.run'_eq, hrun k comp [], Functor.map_map]
  simp only [h, OracleComp.evalDist_bind_const]

/-- Two association lists are lookup-equivalent if they agree on `List.lookup` at every key. -/
@[expose] def LookupEq {κ ν : Type} [BEq κ] (l₁ l₂ : List (κ × ν)) : Prop :=
  ∀ x, l₁.lookup x = l₂.lookup x

theorem LookupEq.cons {κ ν : Type} [BEq κ] {l₁ l₂ : List (κ × ν)}
    (h : LookupEq l₁ l₂) (k : κ) (v : ν) :
    LookupEq ((k, v) :: l₁) ((k, v) :: l₂) := fun x => by
  simp only [List.lookup]; rw [h x]

theorem LookupEq.swap_cons {κ ν : Type} [BEq κ] [LawfulBEq κ] (k₁ k₂ : κ) (v₁ v₂ : ν)
    (l : List (κ × ν)) (hne : k₁ ≠ k₂) :
    LookupEq ((k₁, v₁) :: (k₂, v₂) :: l) ((k₂, v₂) :: (k₁, v₁) :: l) := fun x => by
  simp only [List.lookup]
  by_cases h1 : (x == k₁) = true
  · have hx : x = k₁ := eq_of_beq h1; subst hx; simp [beq_eq_false_iff_ne.mpr hne]
  · simp [h1]

omit [Zero Pt] [SampleableType Pt] in
private theorem simulateQ_lazyImpl_run'_inl {α : Type} {q_u : unifSpec.Domain}
    (k : unifSpec.Range q_u → Hop2Comp Pt α) (t0 : List (Pt × BitVec 256)) :
    (simulateQ lazyImpl (liftM (OracleSpec.query (spec := unifSpec + prfSpec Pt (BitVec 256)) (.inl q_u)) >>= k)).run' t0 =
      ((liftM (OracleSpec.query (spec := unifSpec) q_u) : ProbComp _) >>= fun a =>
        (simulateQ lazyImpl (k a)).run' t0) := by
  simp [StateT.run'_eq, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
    OracleQuery.cont_query, lazyImpl, QueryImpl.add_apply_inl, StateT.run_bind,
    StateT.run_monadLift, monadLift_self, map_eq_bind_pure_comp, bind_assoc]

omit [Zero Pt] [SampleableType Pt] in
private theorem simulateQ_lazyImpl_run'_inr {α : Type} (x : Pt)
    (k : BitVec 256 → Hop2Comp Pt α) (t0 : List (Pt × BitVec 256)) :
    (simulateQ lazyImpl (liftM (OracleSpec.query (spec := unifSpec + prfSpec Pt (BitVec 256)) (.inr x)) >>= k)).run' t0 =
      match t0.lookup x with
      | some v => (simulateQ lazyImpl (k v)).run' t0
      | none => ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun v =>
          (simulateQ lazyImpl (k v)).run' ((x, v) :: t0) := by
  simp only [StateT.run'_eq, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
    OracleQuery.cont_query, id_map, lazyImpl, QueryImpl.add_apply_inr, lazyStep,
    StateT.run_bind, StateT.run_get, pure_bind]
  cases t0.lookup x <;>
    simp [StateT.run_pure, StateT.run_monadLift, monadLift_self, StateT.run_set,
      map_eq_bind_pure_comp, bind_assoc]

omit [Zero Pt] [SampleableType Pt] in
private theorem simulateQ_lazyImpl_run'_congr {α : Type}
    (comp : Hop2Comp Pt α) {tbl₁ tbl₂ : List (Pt × BitVec 256)}
    (hlook : LookupEq tbl₁ tbl₂) :
    (simulateQ lazyImpl comp).run' tbl₁ = (simulateQ lazyImpl comp).run' tbl₂ := by
  induction comp using OracleComp.inductionOn generalizing tbl₁ tbl₂ with
  | pure _ => rfl
  | query_bind t k ih =>
    cases t with
    | inl q_u =>
      rw [simulateQ_lazyImpl_run'_inl, simulateQ_lazyImpl_run'_inl]
      exact bind_congr fun a => ih a hlook
    | inr x =>
      rw [simulateQ_lazyImpl_run'_inr, simulateQ_lazyImpl_run'_inr, hlook x]
      cases tbl₂.lookup x with
      | some v => exact ih v hlook
      | none => exact bind_congr fun v => ih v (hlook.cons x v)

omit [Zero Pt] [SampleableType Pt] in
theorem evalDist_lazyImpl_cons_fresh
    (comp : Hop2Comp Pt Bool) (x₀ : Pt) (tbl : List (Pt × BitVec 256))
    (hnone : tbl.lookup x₀ = none) :
    𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun u =>
      (simulateQ lazyImpl comp).run' ((x₀, u) :: tbl)] =
      𝒟[(simulateQ lazyImpl comp).run' tbl] := by
  set u256 := ($ᵗ BitVec 256 : ProbComp (BitVec 256))
  induction comp using OracleComp.inductionOn generalizing tbl with
  | pure _ => simp [StateT.run'_eq, StateT.run_pure]
  | query_bind t k ih =>
    cases t with
    | inl q_u =>
      simp only [simulateQ_lazyImpl_run'_inl]
      rw [OracleComp.evalDist_bind_bind_swap u256]
      exact evalDist_bind_congr _ _ _ fun a => ih a tbl hnone
    | inr x =>
      simp only [simulateQ_lazyImpl_run'_inr]
      by_cases hx : x = x₀
      · subst hx; simp [List.lookup, hnone, u256]
      · have hbeq : (x == x₀) = false := beq_eq_false_iff_ne.mpr hx
        have hbeq' : (x₀ == x) = false := beq_eq_false_iff_ne.mpr (Ne.symm hx)
        simp only [List.lookup, hbeq]
        cases hlook : tbl.lookup x with
        | some v => exact ih v tbl hnone
        | none =>
          have hswap : ∀ u, (($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun v =>
                (simulateQ lazyImpl (k v)).run' ((x, v) :: (x₀, u) :: tbl)) =
              (u256 >>= fun v => (simulateQ lazyImpl (k v)).run' ((x₀, u) :: (x, v) :: tbl)) := fun u =>
            bind_congr fun v => simulateQ_lazyImpl_run'_congr (k v) (LookupEq.swap_cons x x₀ v u tbl hx)
          simp only [hswap]
          rw [OracleComp.evalDist_bind_bind_swap u256 u256]
          exact evalDist_bind_congr u256 _ _ fun v =>
            ih v ((x, v) :: tbl) (by simp [List.lookup, hbeq', hnone])

omit [Zero Pt] [SampleableType Pt] in
theorem evalDist_lazyStep_discard
    (x₀ : Pt) (comp : Hop2Comp Pt Bool) (tbl : List (Pt × BitVec 256)) :
    𝒟[(do let _ ← lazyStep x₀; simulateQ lazyImpl comp).run' tbl] =
      𝒟[(simulateQ lazyImpl comp).run' tbl] := by
  have hrun : (do let _ ← lazyStep x₀; simulateQ lazyImpl comp).run' tbl =
      match tbl.lookup x₀ with
      | some _ => (simulateQ lazyImpl comp).run' tbl
      | none => ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun u =>
          (simulateQ lazyImpl comp).run' ((x₀, u) :: tbl) := by
    unfold lazyStep
    simp only [StateT.run'_eq, StateT.run_bind, StateT.run_get, pure_bind, map_eq_bind_pure_comp]
    cases tbl.lookup x₀ <;>
      simp [StateT.run_pure, StateT.run_monadLift, monadLift_self, StateT.run_set, bind_assoc]
  rw [hrun]
  cases hlook : tbl.lookup x₀ with
  | some _ => rfl
  | none => exact evalDist_lazyImpl_cons_fresh comp x₀ tbl hlook

/-- Base session state after the receiving half of `hop2DH`. -/
@[expose] def steppedSessBase (g : GhostState PQ) (msg : SignalMessage) (prev : BitVec 32)
    (ckR : BitVec 256) : SessionState PQ :=
  { g.session with
    previousCounter := prev
    rootKey := 0
    receiverChains := RatchetState.evictReceiverChains
      (g.session.receiverChains ++ [⟨msg.senderRatchetKey, some ⟨ckR, 0⟩, []⟩])
    senderChain := none }

theorem tryDecryptFromRecord_steppedSess (P : Params PQ PQC)
    (g : GhostState PQ) (msg : SignalMessage) (rc : BitVec 256)
    (prev : BitVec 32) (rk2 : Ratchet.RootKey) (ckR : BitVec 256) (sc' : Option SenderChain)
    (hnone : g.session.receiverChains.findIdx? (·.senderRatchetKey == msg.senderRatchetKey) =
        none) :
    let base := steppedSessBase g msg prev ckR
    SessionState.tryDecryptFromRecord P.C P.spqr (P.expectedAddrs g.party) msg .whisper rc
      { base with rootKey := rk2, senderChain := sc' } =
    ( (SessionState.tryDecryptFromRecord P.C P.spqr (P.expectedAddrs g.party) msg .whisper rc
        base).1,
      { (SessionState.tryDecryptFromRecord P.C P.spqr (P.expectedAddrs g.party) msg .whisper rc
          base).2
        with rootKey := rk2, senderChain := sc' } ) := by
  intro base
  set step := ratchetDecryptStep P.C msg.senderRatchetKey msg.counter .whisper rc
  have h := SpkHop2.spk_tryDecrypt_of_ratchet_map (P := P) (expected := P.expectedAddrs g.party)
    (msg := msg) (rc := rc) (s := base) (prev := base.previousCounter) (rk' := rk2)
    (rc' := base.receiverChains) (sc' := sc')
    (f := fun r => withSender r rk2 sc') (g := fun s => { s with rootKey := rk2, senderChain := sc' })
    (by
      have heq : Mut.exec step ⟨rk2, sc', base.receiverChains, base.previousCounter, maxForwardJumps⟩ =
          ((Mut.exec step (SpkHop2.spkRState base)).1, withSender (Mut.exec step (SpkHop2.spkRState base)).2 rk2 sc') := by
        unfold step ratchetDecryptStep; dsimp only [base, steppedSessBase, SpkHop2.spkRState, withSender]
        rw [Mut_exec_bind, Mut_exec_bind,
          exec_ensureReceiverChain_evict_append P.C ⟨rk2, sc', g.session.receiverChains, prev, maxForwardJumps⟩
            msg.senderRatchetKey ⟨ckR, 0⟩ rc hnone,
          exec_ensureReceiverChain_evict_append P.C ⟨0, none, g.session.receiverChains, prev, maxForwardJumps⟩
            msg.senderRatchetKey ⟨ckR, 0⟩ rc hnone]
        exact exec_consumeMessageKey_withSender P.C.F msg.senderRatchetKey ⟨ckR, 0⟩ msg.counter .whisper
          ⟨0, none, _, prev, maxForwardJumps⟩ rk2 sc'
      change match Mut.exec step (SpkHop2.spkRState base) with | _ => _
      rw [heq]; rcases Mut.exec step (SpkHop2.spkRState base) with ⟨_ | _, _⟩ <;> rfl)
    (fun _ _ => rfl)
  change SessionState.tryDecryptFromRecord P.C P.spqr (P.expectedAddrs g.party) msg .whisper rc
    { base with rootKey := rk2, senderChain := sc' } = _ at h
  rw [h]
  rcases htr : SessionState.tryDecryptFromRecord P.C P.spqr (P.expectedAddrs g.party) msg .whisper rc base
    with ⟨_ | _, s_err⟩
  · have herr : s_err = base := by
      unfold SessionState.tryDecryptFromRecord at htr; split_ifs at htr
      · cases htr; rfl
      · rcases hm : Mut.exec (SessionState.tryDecryptWithState P.C P.spqr (P.expectedAddrs g.party) msg .whisper rc) base
          with ⟨_ | _, _⟩ <;> rw [hm] at htr <;> cases htr; rfl
    subst herr; rfl
  · rfl

@[expose] def patchPartyIdx (m : ℕ) (rk : Ratchet.RootKey) (idx : Option ℕ) (g : GhostState PQ) :
    GhostState PQ :=
  if idx = some m then setRootKey rk g else g

omit [Inhabited PQ] in
@[simp]
theorem patchPartyIdx_some_self (m : ℕ) (rk : Ratchet.RootKey) (g : GhostState PQ) :
    patchPartyIdx m rk (some m) g = setRootKey rk g := by simp [patchPartyIdx]

omit [Inhabited PQ] in
@[simp]
theorem patchPartyIdx_none (m : ℕ) (rk : Ratchet.RootKey) (g : GhostState PQ) :
    patchPartyIdx m rk none g = g := by simp [patchPartyIdx]

omit [Inhabited PQ] in
theorem patchPartyIdx_of_ne (m : ℕ) (rk : Ratchet.RootKey) (idx : Option ℕ) (g : GhostState PQ)
    (hne : idx ≠ some m) :
    patchPartyIdx m rk idx g = g := by simp [patchPartyIdx, hne]

omit [SampleableType PQC] in
@[simp]
theorem send_patchPartyIdx_eq (P : Params PQ PQC) (m : ℕ) (rk : Ratchet.RootKey)
    (idx : Option ℕ) (g : GhostState PQ) (msg : List (BitVec 8)) (r : PQC) :
    P.send (patchPartyIdx m rk idx g) msg r =
      (patchPartyIdx m rk idx (P.send g msg r).1, (P.send g msg r).2) := by
  unfold patchPartyIdx; split
  · exact send_with_rk_rc P g (fun _ => rk) id msg r
  · rfl

/-- Shows `hop2Recv` steps identically to `(sessionSchemeU P ℓ).receive` on `patchPartyIdx m rk`
when the party's index is `none` or strictly above `k`. -/
theorem hop2Recv_patchPartyIdx_eq
    (P : Params Bytes PQC) (hcodec : P.codec = protoSignalCodec)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (hX : X25519RealizesDh P.C Dh encPt encT) (hz : ∀ x, Dh.dh x 0 = 0)
    (k m : ℕ) (hkm : k < m) (rk : Ratchet.RootKey) (c_chall : BitVec 256)
    (g : GhostState Bytes) (c : Bytes) (rc : BitVec 256)
    (st : GameSt Bytes ℓ × Hop2Aux Pt)
    (horc : ratchetKeyAdmissible protoSignalCodec decT encT c = true)
    (hidx_cases : st.2.idx g.party = none ∨
      (st.2.idx g.party = some m ∧
        ∃ ckS0, g.session.senderChain =
          some ⟨KeyPair.generate P.C (st.2.coins g.party), ckS0⟩)) :
    let h : Hop2Hyb Pt := ⟨k, (rk, c_chall), fun I => pure ((extractPRF P.C.F encPt).tag rk I)⟩
    ∃ opt : Hop2Out Pt ℓ,
      (hop2Recv (ℓ := ℓ) P Dh encT decT h g c rc).run st = pure (opt, st) ∧
      opt.map (fun r =>
        (patchPartyIdx m rk ((hop2Commit st.2 g.party r.2).idx g.party) r.1.1, r.1.2)) =
        (sessionSchemeU P ℓ).receive (patchPartyIdx m rk (st.2.idx g.party) g) c rc ∧
      ∀ r ∈ opt,
        ((hop2Commit st.2 g.party r.2).idx g.party = none ∨
          ((hop2Commit st.2 g.party r.2).idx g.party = some m ∧
            ∃ ckS0, r.1.1.session.senderChain =
              some ⟨KeyPair.generate P.C ((hop2Commit st.2 g.party r.2).coins g.party), ckS0⟩)) ∧
        (∀ Q ≠ g.party, (hop2Commit st.2 g.party r.2).idx Q = st.2.idx Q ∧
          (hop2Commit st.2 g.party r.2).coins Q = st.2.coins Q) ∧
        (hop2Commit st.2 g.party r.2).made = st.2.made ∧
        (hop2Commit st.2 g.party r.2).lazy = st.2.lazy ∧
        (hop2Commit st.2 g.party r.2).bad = st.2.bad := by
  intro h
  rcases hidx_cases with hnone_idx | ⟨hsome_idx, ckS0, hsc⟩
  · refine ⟨((sessionSchemeU P ℓ).receive g c rc).map (fun r => (r, none)), ?_, ?_, ?_⟩
    · unfold hop2Recv
      cases htry : SignalMessage.tryFrom P.codec c with
      | error _ => simp [StateT.run_pure, sessionSchemeU, Params.receive, htry]
      | ok _ => simp [StateT.run_bind, StateT.run_get, hnone_idx, StateT.run_pure]
    · rw [hnone_idx, patchPartyIdx_none]
      cases (sessionSchemeU P ℓ).receive g c rc <;> simp [hop2Commit, hnone_idx]
    · intro r hr; simp only [Option.mem_def, Option.map_eq_some_iff] at hr
      rcases hr with ⟨_, _, rfl⟩; simp [hop2Commit, hnone_idx]
  · unfold hop2Recv
    cases htry : SignalMessage.tryFrom P.codec c with
    | error _ =>
      exact ⟨none, by simp [StateT.run_pure], by simp [sessionSchemeU, Params.receive, hsome_idx, setRootKey, htry], by simp⟩
    | ok msg =>
      simp only [StateT.run_bind, StateT.run_get, pure_bind, hsome_idx]
      cases hfind : g.session.receiverChains.findIdx? (·.senderRatchetKey == msg.senderRatchetKey) with
      | some i =>
        simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
        have hrecv_eq := receive_setRootKey_of_findIdx_some P rk g c rc msg i htry hfind
        refine ⟨((sessionSchemeU P ℓ).receive g c rc).map (fun r => (r, none)), rfl, ?_, ?_⟩
        · simp only [hop2Commit, patchPartyIdx_some_self, sessionSchemeU, hrecv_eq.1]
          cases P.receive g c rc <;> simp [hsome_idx, patchPartyIdx_some_self]
        · intro r hr
          simp only [Option.mem_def, Option.map_eq_some_iff, sessionSchemeU] at hr
          rcases hr with ⟨⟨g', t', i', m'⟩, ⟨⟨g0, t0, i0, m0⟩, hrec0, htuple⟩, rfl⟩
          rcases Prod.mk.inj htuple with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, h3⟩
          rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩
          exact ⟨Or.inr ⟨hsome_idx, ckS0, (hrecv_eq.2 g0 t0 i0 m0 hrec0).1.trans hsc⟩,
            fun _ _ => ⟨rfl, rfl⟩, rfl, rfl, rfl⟩
      | none =>
        simp only [Option.isNone_none, ↓reduceIte]
        have hM := libX25519Rel_model hX
        obtain ⟨T, hdecT, hencT⟩ :=
          SpkHop2.ratchetKeyOnCurve_of_tryFrom decT encT c msg horc (hcodec ▸ htry)
        have hpub : msg.senderRatchetKey.bytes.toList = encPt T := hencT ▸ encT_bytes_toList hX T
        set s_rk := (setRootKey rk g).session
        set sc_p := st.2.coins g.party
        set dec := SessionState.tryDecryptFromRecord P.C P.spqr (P.expectedAddrs g.party) msg .whisper rc
        have hens_s := SpkHop2.spk_ensureReceiverChain_of_none (C := P.C)
          (their := msg.senderRatchetKey) (rc := rc) (rk := rk)
          (sc := ⟨KeyPair.generate P.C sc_p, ckS0⟩) (rcs := g.session.receiverChains)
          (prev := g.session.previousCounter) (mf := maxForwardJumps) hfind
        have hens_srk : SpkHop2.spkRState s_rk =
            ⟨rk, some ⟨KeyPair.generate P.C sc_p, ckS0⟩, g.session.receiverChains,
              g.session.previousCounter, maxForwardJumps⟩ := by
          simp [SpkHop2.spkRState, s_rk, setRootKey, hsc]
        rw [← hens_srk] at hens_s
        have hnone_of_err : ∀ {e'}, (dec s_rk).1 = .error e' →
            none = (sessionSchemeU P ℓ).receive (patchPartyIdx m rk (some m) g) c rc := by
          intro e' herr
          simp only [patchPartyIdx_some_self, sessionSchemeU, Params.receive]
          have hp : (setRootKey rk g).party = g.party := rfl
          rw [htry, hp]; dsimp only
          rcases htr : dec s_rk with ⟨r_tr, _⟩
          rw [htr] at herr; dsimp only at herr; subst herr
          dsimp only [dec, s_rk] at htr; rw [htr]; rfl
        unfold hop2DH; rw [hdecT]; dsimp only
        by_cases hT0 : T = 0
        · subst hT0; simp only [true_or, ↓reduceIte, StateT.run_pure]
          have hcc1 := rootCreateChain_generate_zero P.C hM hz rk sc_p hpub
          obtain ⟨_, herr⟩ := SpkHop2.tryDecryptFromRecord_err_of_ensure (P := P) (s := s_rk)
            (e := .invalidKeyAgreement) (by rw [hens_s, hcc1])
          exact ⟨none, rfl, hnone_of_err herr, by simp⟩
        · have hnot : ¬ (T = 0 ∨ encT T ≠ msg.senderRatchetKey) := fun h => h.elim hT0 (· hencT)
          have hQ0 : Dh.dh sc_p T ≠ 0 := hM.dh_ne_zero sc_p T hT0
          set up := (rootPRNG P.C.F encPt).up rk (Dh.dh sc_p T)
          have hrecvHalf : (hop2RecvHalf (ℓ := ℓ) P h (some m) g.session.rootKey
              msg.senderRatchetKey (KeyPair.generate P.C sc_p).privateKey (Dh.dh sc_p T)).run st =
              pure (some (none, up.1, up.2), st) := by
            unfold hop2RecvHalf; simp [h, hQ0, Nat.not_le.mpr hkm, rootExpand_extractPRF_eq_rootPRNG_up, up]
          have hcc1 : rootCreateChain P.C rk msg.senderRatchetKey (KeyPair.generate P.C sc_p).privateKey =
              .ok (up.1, ⟨up.2, 0⟩) := rootCreateChain_generate_honest P.C hM rk sc_p hT0 hpub
          simp only [hnot, ↓reduceIte, hsc, StateT.run_bind, hrecvHalf, pure_bind]
          unfold hop2SendHalf; dsimp only
          cases hcc2 : rootCreateChain P.C up.1 msg.senderRatchetKey (KeyPair.generate P.C rc).privateKey with
          | error e =>
            simp only [StateT.lift, StateT.run, pure_bind]
            obtain ⟨_, herr⟩ := SpkHop2.tryDecryptFromRecord_err_of_ensure (P := P) (s := s_rk)
              (e := e) (by rw [hens_s, hcc1]; dsimp only; rw [hcc2])
            exact ⟨none, rfl, hnone_of_err herr, by simp⟩
          | ok pair2 =>
            rcases pair2 with ⟨rk2, ck2⟩
            have hck2 : (⟨ck2.key, 0⟩ : LibsignalSession.ChainKey) = ck2 := by
              have hrc2 := rootCreateChain_generate_honest P.C hM up.1 rc hT0 hpub
              rw [hcc2] at hrc2; injection hrc2 with hp; rcases Prod.mk.inj hp with ⟨_, rfl⟩; rfl
            simp only [StateT.lift, StateT.run, pure_bind, hck2]
            set prev : BitVec 32 := if ckS0.index = 0 then 0 else ckS0.index - 1
            set rcs' := RatchetState.evictReceiverChains
              (g.session.receiverChains ++ [⟨msg.senderRatchetKey, some ⟨up.2, 0⟩, []⟩])
            set step := ratchetDecryptStep P.C msg.senderRatchetKey msg.counter .whisper rc
            have hok := SpkHop2.spk_tryDecrypt_of_ratchet_map (P := P) (expected := P.expectedAddrs g.party)
              (msg := msg) (rc := rc) (s := s_rk) (prev := prev) (rk' := rk2) (rc' := rcs')
              (sc' := some ⟨KeyPair.generate P.C rc, ck2⟩) (f := id) (g := id) (by
                have heq := exec_ensureReceiverChain_evict_append P.C
                  ⟨rk2, some ⟨KeyPair.generate P.C rc, ck2⟩, g.session.receiverChains, prev, maxForwardJumps⟩
                  msg.senderRatchetKey ⟨up.2, 0⟩ rc hfind
                have hstep : Mut.exec step ⟨rk2, some ⟨KeyPair.generate P.C rc, ck2⟩, rcs', prev, maxForwardJumps⟩ =
                    Mut.exec step (SpkHop2.spkRState s_rk) := by
                  unfold step ratchetDecryptStep; rw [Mut_exec_bind, Mut_exec_bind, heq, hens_s, hcc1]
                  dsimp only; rw [hcc2]
                change match Mut.exec step (SpkHop2.spkRState s_rk) with | _ => _
                rw [hstep]; rcases Mut.exec step (SpkHop2.spkRState s_rk) with ⟨_ | _, _⟩ <;> rfl) (fun _ _ => rfl)
            dsimp only [s_rk, setRootKey, prev, rcs'] at hok; rw [hok]
            rcases htr : dec s_rk with ⟨_ | m_plain, s_out⟩
            · have htr' := htr; dsimp only [dec, s_rk, setRootKey] at htr'; rw [htr']
              exact ⟨none, rfl, hnone_of_err (by rw [htr]), by simp⟩
            · have htr' := htr; dsimp only [dec, s_rk, setRootKey] at htr'; rw [htr']
              refine ⟨_, rfl, ?_, fun r hr => ?_⟩
              · simp only [Option.map_some, hop2Commit, Function.update_self, patchPartyIdx_none,
                  patchPartyIdx_some_self, sessionSchemeU, Params.receive, setRootKey]
                rw [htry]; dsimp only; rw [htr', hfind]; simp [Option.map_some, List.length_append]
              · simp only [Option.mem_def, Option.some.injEq] at hr; subst hr
                exact ⟨Or.inl (Function.update_self _ _ _),
                  fun Q hQ => ⟨Function.update_of_ne hQ _ _, Function.update_of_ne hQ _ _⟩,
                  rfl, rfl, rfl⟩

end Hop2Coupling
end CryptoVerification.E2E.SpkHop1
