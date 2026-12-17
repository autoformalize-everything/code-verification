/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Refinement.GhostStep -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Refinement.SpuriousBounds -- proof-setup: allow-public-import
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Refinement.RecvCoins
import Computational.Proofs.CryptoGames.AEAD.HKDFProofDefs

/-!
# Spurious-step and zero-point rejection lemmas

**Checked by Lean.** No theorem of `Computational/Theorems/` unfolds a definition of this file, and
Lean's kernel checks every proof in it: you do not need to read it to trust those theorems.

Bounds spurious MAC-verification events on new receiver chains and proves that `Params.receive`
rejects evicted honest ratchet keys, zero-point ratchet keys (DEV-LS11), malformed wires, and
mismatched addresses.
-/

public section

open OracleComp OracleSpec ENNReal MeasureTheory

namespace CryptoGames.LibsignalSM.Proofs.Refinement

open CryptoGames.Ratchet CryptoGames.CKA CryptoGames.SM CryptoGames.SM.Construction
open CryptoGames.LibsignalSession CryptoGames.Ratchet.LibsignalInst CryptoGames.Ratchet.LibsignalSim
open HMAC HKDF CBC LibsignalAead WireAEAD FSAEAD

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {Pt PQ PQC : Type} [Zero Pt] [DecidableEq Pt] [SampleableType Pt] [Inhabited PQ]
  [SampleableType PQC]

local macro "Bytes" : term => `(List (BitVec 8))
local macro "BV256" : term => `(BitVec 256)
local macro "unif256" : term => `(($ᵗ BitVec 256 : ProbComp (BitVec 256)))

section SpurDefs
variable (P : Params PQ PQC) (encPt : Pt → Bytes) (Dh : DHFun BV256 Pt)

/-- Point-generalized boolean predicate for whether a candidate eager sending key `x` triggers a
spurious MAC match on wire `w` with salt `salt` and ratchet public point `T`. -/
@[expose] def spurBadSinglePt (Q : Party) (rk : Ratchet.RootKey) (curCkaMsg : Pt)
    (w : Bytes) (salt : Salt) (T : Pt) (x : BV256) : Bool :=
  let ser := w.take (w.length - 8)
  let tag := bytesToWord64LE (w.drop (w.length - 8))
  if w.length < 2 ^ 32 then
    match (signalWireCodec P.codec).parse ser with
    | none => false
    | some (h, _) =>
      let p₁ := (pointSpuriousStepPrg P.C.F encPt Dh rk curCkaMsg T).gen x
      let ck := (List.range h.counter.toNat).foldl
        (fun k _ => (hmacPRF P.C.F).tag k Ratchet.chainKeySeed) p₁.2
      let mk := deriveMessageKeys P.C.F salt (Ratchet.chainHmac P.C.F ck Ratchet.messageKeySeed)
      (hmacScheme P.C.F).tag mk.2 ((macIds (idOfP P Q.other) (idOfP P Q)).toList ++ ser) == tag
  else false

/-- Boolean predicate for whether a candidate eager sending key `x` triggers a spurious MAC match
on wire `w` with salt `salt` and evicted honest ratchet secret `y`. -/
@[expose] def spurBadSingle (Q : Party) (rk : Ratchet.RootKey) (curCkaMsg : Pt)
    (w : Bytes) (salt : Salt) (y x : BV256) : Bool :=
  spurBadSinglePt P encPt Dh Q rk curCkaMsg w salt (Dh.dh y Dh.base) x

theorem spurBadSingle_effSalt (Q : Party) (rk : Ratchet.RootKey) (curCkaMsg : Pt)
    (w : Bytes) (salt : Salt) (y x : BV256) :
    spurBadSingle P encPt Dh Q rk curCkaMsg w (some (effectiveHkdfSalt32 salt)) y x =
      spurBadSingle P encPt Dh Q rk curCkaMsg w salt y x := by
  unfold spurBadSingle spurBadSinglePt; simp only [← msgKeys_effSalt]

@[expose] def spurBadList (Q : Party) (rk : Ratchet.RootKey) (curCkaMsg : Pt)
    (L : List (Bytes × Salt × BV256)) (x : BV256) : Bool :=
  L.any fun ⟨w, salt, y⟩ => spurBadSingle P encPt Dh Q rk curCkaMsg w salt y x

private theorem bool_any_prob_le {α : Type} (p : α → BV256 → Bool) (B : ℝ≥0∞)
    (h : ∀ a, 𝒟[unif256] {x | p a x = true} ≤ B) (L : List α) :
    𝒟[unif256] {x | L.any (fun a => p a x) = true} ≤ (L.length : ℝ≥0∞) * B := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have hsub : {x : BV256 | (a :: L).any (fun b => p b x) = true} ⊆
        {x | p a x = true} ∪ {x | L.any (fun b => p b x) = true} :=
      fun _ hx => by simpa [Bool.or_eq_true] using hx
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    exact (add_le_add (h a) ih).trans_eq (by simp [List.length_cons, add_mul, one_mul, add_comm])

private theorem spurBadSinglePt_prob_core (Q : Party) (rk : Ratchet.RootKey) (curCkaMsg : Pt)
    (w : Bytes) (salt : Salt) (T : Pt) (B : ℝ≥0∞)
    (hB : ∀ h : SignalHeader, (w.take (w.length - 8)).length < 2 ^ 32 →
      𝒟[(pointSpuriousStepPrg P.C.F encPt Dh rk curCkaMsg T).prgRealExperiment
        (wireMacVerifiesTest P.C.F h.counter.toNat salt (macIds (idOfP P Q.other) (idOfP P Q))
          (w.take (w.length - 8)) (bytesToWord64LE (w.drop (w.length - 8))))] {true} ≤ B) :
    𝒟[unif256] {x | spurBadSinglePt P encPt Dh Q rk curCkaMsg w salt T x = true} ≤ B := by
  by_cases hw : w.length < 2 ^ 32
  · have hser : (w.take (w.length - 8)).length < 2 ^ 32 :=
      lt_of_le_of_lt (by rw [List.length_take]; exact Nat.min_le_right _ _) hw
    cases hparse : (signalWireCodec P.codec).parse (w.take (w.length - 8)) with
    | none => simp [spurBadSinglePt, hw, hparse]
    | some hb =>
      rcases hb with ⟨h, _⟩
      have hmeas : 𝒟[unif256] {x | spurBadSinglePt P encPt Dh Q rk curCkaMsg w salt T x = true} =
          𝒟[unif256 >>= fun x => pure (spurBadSinglePt P encPt Dh Q rk curCkaMsg w salt T x)] {true} := by
        rw [evalDist_bind_of_discrete,
          Measure.bind_apply (MeasurableSet.singleton true) Measurable.of_discrete.aemeasurable,
          ← lintegral_indicator_one (MeasurableSet.of_discrete (s := {x | _}))]
        exact lintegral_congr fun x => by cases hx : spurBadSinglePt P encPt Dh Q rk curCkaMsg w salt T x <;> simp [hx]
      rw [hmeas]
      have hexp :
          (unif256 >>= fun x => pure (spurBadSinglePt P encPt Dh Q rk curCkaMsg w salt T x)) =
          (pointSpuriousStepPrg P.C.F encPt Dh rk curCkaMsg T).prgRealExperiment
            (wireMacVerifiesTest P.C.F h.counter.toNat salt (macIds (idOfP P Q.other) (idOfP P Q))
              (w.take (w.length - 8)) (bytesToWord64LE (w.drop (w.length - 8)))) := by
        unfold spurBadSinglePt PRGScheme.prgRealExperiment wireMacVerifiesTest
        simp only [hw, ↓reduceIte, hparse]
      rw [hexp]; exact hB h hser
  · have hw' : ¬ w.length < 4294967296 := hw; simp [spurBadSinglePt, hw, hw']

theorem spurBadList_prob_le (Q : Party) (rk : Ratchet.RootKey) (curCkaMsg : Pt)
    (L : List (Bytes × Salt × BV256)) :
    𝒟[unif256] {x | spurBadList P encPt Dh Q rk curCkaMsg L x = true} ≤
      (L.length : ℝ≥0∞) * spurUnit P.C.F encPt Dh := by
  unfold spurBadList
  exact bool_any_prob_le (fun ⟨w, salt, y⟩ x => spurBadSingle P encPt Dh Q rk curCkaMsg w salt y x)
    (spurUnit P.C.F encPt Dh)
    (fun ⟨w, salt, y⟩ => spurBadSinglePt_prob_core P encPt Dh Q rk curCkaMsg w salt (Dh.dh y Dh.base) _
      fun h hser => by
        simpa [evictedKeySpuriousStepPrg, pointSpuriousStepPrg] using
          spurSingle_le_spurUnit P.C.F encPt Dh rk curCkaMsg y h.counter.toNat h.counter.isLt salt
            (macIds (idOfP P Q.other) (idOfP P Q)) (w.take (w.length - 8)) hser
            (bytesToWord64LE (w.drop (w.length - 8)))) L

theorem badCoin_prob_le (δ : ℝ≥0∞) (hδ : ∀ R : Pt, 𝒟[unif256] {x | Dh.dh x Dh.base = R} ≤ δ)
    (Q : Party) (rk : Ratchet.RootKey) (curCkaMsg : Pt)
    (L : List (Bytes × Salt × BV256)) (pts : List Pt) :
    𝒟[unif256]
      {x | (spurBadList P encPt Dh Q rk curCkaMsg L x || decide (Dh.dh x Dh.base ∈ pts)) = true} ≤
      (L.length : ℝ≥0∞) * spurUnit P.C.F encPt Dh + (pts.length : ℝ≥0∞) * δ := by
  have hpts : 𝒟[unif256] {x | decide (Dh.dh x Dh.base ∈ pts) = true} ≤ (pts.length : ℝ≥0∞) * δ := by
    rw [show {x : BV256 | decide (Dh.dh x Dh.base ∈ pts) = true} =
      {x | pts.any (fun R => decide (Dh.dh x Dh.base = R)) = true} by ext; simp]
    exact bool_any_prob_le (fun R x => decide (Dh.dh x Dh.base = R)) δ
      (fun R => by simpa [decide_eq_true_eq] using hδ R) pts
  have hsub : {x : BV256 | (spurBadList P encPt Dh Q rk curCkaMsg L x || decide (Dh.dh x Dh.base ∈ pts)) = true} ⊆
      {x | spurBadList P encPt Dh Q rk curCkaMsg L x = true} ∪ {x | decide (Dh.dh x Dh.base ∈ pts) = true} :=
    fun _ hx => by simpa [Bool.or_eq_true] using hx
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add (spurBadList_prob_le P encPt Dh Q rk curCkaMsg L) hpts))

theorem spurBadSinglePt_prob_le (Q : Party) (rk : Ratchet.RootKey) (curCkaMsg : Pt)
    (hTcur : curCkaMsg ≠ 0) (w : Bytes) (salt : Salt) (T : Pt) (hT : T ≠ 0) :
    𝒟[unif256] {x | spurBadSinglePt P encPt Dh Q rk curCkaMsg w salt T x = true} ≤
      spurUnitPt P.C.F encPt Dh :=
  spurBadSinglePt_prob_core P encPt Dh Q rk curCkaMsg w salt T _ fun h hser =>
    spurSinglePt_le_spurUnitPt P.C.F encPt Dh rk curCkaMsg hTcur T hT h.counter.toNat
      h.counter.isLt salt (macIds (idOfP P Q.other) (idOfP P Q)) (w.take (w.length - 8)) hser
      (bytesToWord64LE (w.drop (w.length - 8)))

end SpurDefs

private theorem exec_advanceChain_foldl (F : ShaCompress) (s : RatchetState) (ci : ℕ)
    (their : PublicKey) (c₀ : Option LibsignalSession.ChainKey) (counter : BitVec 32)
    (hfind : s.findReceiverChainIndex their = some ci) (k : ℕ) :
    ∀ (p : ℕ) (w : BV256) (mks : List MessageKeyGenerator), p + k = counter.toNat →
      ∃ mks', Mut.exec (RatchetState.advanceChain F their counter k ⟨w, BitVec.ofNat 32 p⟩)
          { s with receiverChains := s.receiverChains.set ci ⟨their, c₀, mks⟩ } =
        (.ok ⟨(List.range k).foldl (fun key _ => (hmacPRF F).tag key Ratchet.chainKeySeed) w, counter⟩,
          { s with receiverChains := s.receiverChains.set ci ⟨their, c₀, mks'⟩ }) := by
  have hci_lt : ci < s.receiverChains.length := by
    rcases getElem?_of_findIdx_some s.receiverChains their ci hfind with ⟨_, hget, _⟩
    rcases List.getElem?_eq_some_iff.1 hget with ⟨h, _⟩; exact h
  induction k with
  | zero =>
    intro p w mks hp
    exact ⟨mks, by simp [RatchetState.advanceChain, show BitVec.ofNat 32 p = counter by simp [show p = counter.toNat by omega], Mut.exec_pure]⟩
  | succ k ih =>
    intro p w mks hp
    have hctr_lt := counter.isLt
    have hbv_lt : (BitVec.ofNat 32 p < counter) = true := by simp [BitVec.lt_def, BitVec.toNat_ofNat]; omega
    set key_p := ChainKey.messageKeys F ⟨w, BitVec.ofNat 32 p⟩
    set mks₁ := if maxMessageKeys < (key_p :: mks).length then (key_p :: mks).dropLast else key_p :: mks
    have hstore : Mut.exec (RatchetState.storeSkippedKey their key_p)
        { s with receiverChains := s.receiverChains.set ci ⟨their, c₀, mks⟩ } =
        (.ok (), { s with receiverChains := s.receiverChains.set ci ⟨their, c₀, mks₁⟩ }) := by
      unfold RatchetState.storeSkippedKey RatchetState.findReceiverChainIndex
      simp [Mut.exec_bind, Mut.exec_get, findIdx_set_same_key s.receiverChains their ci hfind ⟨their, c₀, mks⟩ rfl,
        List.getElem?_set_self hci_lt, Mut.exec_set, List.set_set, mks₁]
    rcases ih (p + 1) ((hmacPRF F).tag w Ratchet.chainKeySeed) mks₁ (by omega) with ⟨mks', hih⟩
    refine ⟨mks', ?_⟩
    unfold RatchetState.advanceChain
    simp only [hbv_lt, ↓reduceIte, Mut.exec_bind, hstore, key_p, nextChainKey_of_lt F w (n := p) (by omega), Mut.exec_liftE_ok]
    rw [hih, List.range_succ_eq_map, List.foldl_cons, List.foldl_map]

private theorem receive_eq_none_of_stepChain_err (P : Params PQ PQC) (Q : Party) (g_in : GhostState PQ)
    (hparty : g_in.party = Q) (hrem : g_in.session.remoteIdentity = some (idOfP P Q.other))
    (w : Bytes) (hw_len : ¬ w.length < 9) (h : SignalHeader) (body : Bytes)
    (hparse : (signalWireCodec P.codec).parse (w.take (w.length - 8)) = some (h, body))
    (rc : BV256) (e : SignalProtocolError) (r_err : RatchetState)
    (hstep : Mut.exec (do
        let ck' ← RatchetState.ensureReceiverChain P.C h.senderRatchetKey rc
        RatchetState.consumeMessageKey P.C.F h.senderRatchetKey ck' h.counter .whisper)
      ⟨g_in.session.rootKey, g_in.session.senderChain, g_in.session.receiverChains,
        g_in.session.previousCounter, 25000⟩ = (.error e, r_err)) :
    P.receive g_in w rc = none := by
  classical
  have htry := tryFrom_of_parse P.codec w h body hw_len hparse
  rcases tryDecryptFromRecord_of_stepChain_error P Q
      ⟨h.messageVersion, h.senderRatchetKey, h.counter, h.previousCounter, body, h.pqRatchet, h.addresses, w⟩
      rc g_in.session hrem e r_err hstep with ⟨_, hdec_err⟩
  unfold Params.receive; rw [htry, hparty]; dsimp only; rw [hdec_err]

section RecvSpur
variable (P : Params PQ PQC) (Dh : DHFun BV256 Pt) (encPt : Pt → Bytes)
  (encT : Pt → PublicKey) (hX : X25519RealizesDh P.C Dh encPt encT)
include P Dh encPt encT hX

section RecvSpurPair
variable (Q : Party) (g_in : GhostState PQ) (hparty : g_in.party = Q)
  (hver : g_in.session.sessionVersion = BitVec.ofNat 32 currentVersion.toNat)
  (hloc : g_in.session.localIdentity = idOfP P Q)
  (hrem : g_in.session.remoteIdentity = some (idOfP P Q.other))
  (rk : Ratchet.RootKey) (curCkaMsg : Pt) (x ck_prev : BV256) (idx_prev : BitVec 32)
  (hrk : g_in.session.rootKey = (rootKdf P.C.F rk (encPt (Dh.dh x curCkaMsg))).1)
  (hsc : g_in.session.senderChain = some ⟨KeyPair.generate P.C x, ⟨ck_prev, idx_prev⟩⟩)
  (w : Bytes) (hw_len : ¬ w.length < 9) (hw32 : w.length < 2 ^ 32)
  (h : SignalHeader) (body : Bytes)
  (hparse : (signalWireCodec P.codec).parse (w.take (w.length - 8)) = some (h, body))
  (haddrs : addressCheckPasses h.addresses (P.expectedAddrs Q) = true)
  (pq' : PQ) (salt : Salt)
  (hspqr : P.spqr.recv g_in.session.pqRatchetState h.pqRatchet = .ok (pq', salt))
  (hfind_none : g_in.session.receiverChains.findIdx? (·.senderRatchetKey == h.senderRatchetKey) = none)
include Q g_in hparty hver hloc hrem rk curCkaMsg x ck_prev idx_prev hrk hsc w hw_len hw32 h body hparse haddrs pq' salt hspqr hfind_none

theorem receive_newChain_eq_none_of_spurBadSinglePt_false
    (T : Pt) (hT_ne0 : T ≠ 0) (hkey : encT T = h.senderRatchetKey)
    (hnot_spur : spurBadSinglePt P encPt Dh Q rk curCkaMsg w salt T x = false) (rc : BV256) :
    P.receive g_in w rc = none := by
  classical
  have _ := And.intro hver haddrs
  have htry := tryFrom_of_parse P.codec w h body hw_len hparse
  set msg : SignalMessage := ⟨h.messageVersion, h.senderRatchetKey, h.counter, h.previousCounter, body, h.pqRatchet, h.addresses, w⟩
  set p₁ := (pointSpuriousStepPrg P.C.F encPt Dh rk curCkaMsg T).gen x
  set p₂ := (rootPRNG P.C.F encPt).up p₁.1 (Dh.dh rc T)
  set r_in : RatchetState := ⟨g_in.session.rootKey, g_in.session.senderChain, g_in.session.receiverChains, g_in.session.previousCounter, 25000⟩
  set L₁ := List.drop (g_in.session.receiverChains.length + 1 - 5) g_in.session.receiverChains
  set r_mid : RatchetState :=
    ⟨p₂.1, some ⟨KeyPair.generate P.C rc, ⟨p₂.2, 0⟩⟩,
      RatchetState.evictReceiverChains (g_in.session.receiverChains ++ [⟨h.senderRatchetKey, some ⟨p₁.2, 0⟩, []⟩]),
      if idx_prev = 0 then 0 else idx_prev - 1, 25000⟩
  have hens : Mut.exec (RatchetState.ensureReceiverChain P.C h.senderRatchetKey rc) r_in = (.ok ⟨p₁.2, 0#32⟩, r_mid) := by
    rw [exec_ensureReceiverChain_new P.C r_in h.senderRatchetKey rc hfind_none]; dsimp only [r_in]; rw [hrk, hsc]
    exact exec_dhRatchetStep_honest P Dh encPt encT hX _ x ck_prev idx_prev _ _ h.senderRatchetKey T hT_ne0 hkey rc
  have hmid_rc : r_mid.receiverChains = L₁ ++ [⟨h.senderRatchetKey, some ⟨p₁.2, 0⟩, []⟩] :=
    evictReceiverChains_append_singleton g_in.session.receiverChains _
  set ci_new := L₁.length
  have hfind_mid : r_mid.findReceiverChainIndex h.senderRatchetKey = some ci_new := by
    unfold RatchetState.findReceiverChainIndex; rw [hmid_rc]
    exact findIdx_append_singleton_of_none L₁ _ _ (findIdx_drop_none_of_none _ _ _ hfind_none) (by simp)
  have hset_mid : { r_mid with receiverChains := r_mid.receiverChains.set ci_new ⟨h.senderRatchetKey, some ⟨p₁.2, 0#32⟩, []⟩ } = r_mid :=
    updChain_eq_self r_mid ci_new h.senderRatchetKey (some ⟨p₁.2, 0#32⟩) [] []
      (by rw [hmid_rc, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl)
  have hbv_lt : (h.counter < BitVec.ofNat 32 0) = false := by simp [BitVec.lt_def, BitVec.toNat_ofNat]
  have hjump : (h.counter - BitVec.ofNat 32 0).toNat = h.counter.toNat := by simp
  by_cases hj_gt : 25000 < h.counter.toNat
  · refine receive_eq_none_of_stepChain_err P Q g_in hparty hrem w hw_len h body hparse rc
      (.invalidMessage .whisper .tooFarInFuture) r_mid ?_
    change Mut.exec _ r_in = _
    simp [Mut.exec_bind, hens, RatchetState.consumeMessageKey, hbv_lt, hjump, Mut.exec_get,
      show r_mid.maxForwardJumps = 25000 from rfl, Nat.mod_eq_of_lt h.counter.isLt, hj_gt, Mut.exec_throw]
  · rcases exec_advanceChain_foldl P.C.F r_mid ci_new h.senderRatchetKey (some ⟨p₁.2, 0#32⟩)
      h.counter hfind_mid h.counter.toNat 0 p₁.2 [] (Nat.zero_add _) with ⟨mks', hadv⟩
    rw [hset_mid] at hadv
    set ck := (List.range h.counter.toNat).foldl (fun key _ => (hmacPRF P.C.F).tag key Ratchet.chainKeySeed) p₁.2
    set r_adv : RatchetState := { r_mid with receiverChains := r_mid.receiverChains.set ci_new ⟨h.senderRatchetKey, some ⟨p₁.2, 0#32⟩, mks'⟩ }
    by_cases hi_ge : 2 ^ 32 ≤ h.counter.toNat + 1
    · rcases nextChainKey_counter_of_ge P.C.F ck h.counter hi_ge with ⟨e, hnext_err⟩
      refine receive_eq_none_of_stepChain_err P Q g_in hparty hrem w hw_len h body hparse rc e r_adv ?_
      change Mut.exec _ r_in = _
      simp [Mut.exec_bind, hens, RatchetState.consumeMessageKey, hbv_lt, hjump, Mut.exec_get,
        show r_mid.maxForwardJumps = 25000 from rfl, Nat.mod_eq_of_lt h.counter.isLt, hj_gt, hadv, hnext_err, Mut.exec_liftE_error, r_adv]
    · have hnext := nextChainKey_counter_of_lt P.C.F ck h.counter (by omega)
      set nextCk : LibsignalSession.ChainKey := ⟨((lChainPRG P.C.F h.counter.toNat).gen ck).1, BitVec.ofNat 32 (h.counter.toNat + 1)⟩
      have hci_lt : ci_new < r_mid.receiverChains.length := by
        rcases getElem?_of_findIdx_some r_mid.receiverChains h.senderRatchetKey ci_new hfind_mid with ⟨_, hget, _⟩
        rcases List.getElem?_eq_some_iff.1 hget with ⟨h, _⟩; exact h
      set r_out : RatchetState := { r_mid with receiverChains := r_mid.receiverChains.set ci_new ⟨h.senderRatchetKey, some nextCk, mks'⟩ }
      have hset : Mut.exec (RatchetState.setReceiverChainKey h.senderRatchetKey nextCk) r_adv = (.ok (), r_out) := by
        unfold RatchetState.setReceiverChainKey RatchetState.findReceiverChainIndex
        simp [Mut.exec_bind, Mut.exec_get, findIdx_set_same_key r_mid.receiverChains h.senderRatchetKey ci_new hfind_mid ⟨h.senderRatchetKey, some ⟨p₁.2, 0#32⟩, mks'⟩ rfl,
          show r_adv.receiverChains[ci_new]? = some ⟨h.senderRatchetKey, some ⟨p₁.2, 0#32⟩, mks'⟩ by simp [r_adv, List.getElem?_set_self hci_lt],
          Mut.exec_set, r_adv, r_out, List.set_set]
      have hcons : Mut.exec (RatchetState.consumeMessageKey P.C.F h.senderRatchetKey ⟨p₁.2, 0#32⟩ h.counter .whisper) r_mid =
          (.ok (ChainKey.messageKeys P.C.F ⟨ck, h.counter⟩), r_out) := by
        unfold RatchetState.consumeMessageKey
        simp only [hbv_lt, Bool.false_eq_true, ↓reduceIte, hjump, Mut.exec_bind, Mut.exec_get,
          show r_mid.maxForwardJumps = 25000 from rfl, hj_gt, hadv, hnext, Mut.exec_liftE_ok, hset, Mut.exec_pure]
      have hmac_false : SignalMessage.verifyMacWithAddresses P.C.F msg (P.expectedAddrs Q) (idOfP P Q.other) g_in.session.localIdentity
          ((ChainKey.messageKeys P.C.F ⟨ck, h.counter⟩).generateKeys P.C.F salt).macKey = false := by
        have hv : SignalMessage.verifyMac P.C.F msg (idOfP P Q.other) (idOfP P Q)
            ((ChainKey.messageKeys P.C.F ⟨ck, h.counter⟩).generateKeys P.C.F salt).macKey = false := by
          unfold SignalMessage.verifyMac; dsimp only [msg]
          rw [show macLength = 8 from rfl,
            computeMac_beq_eq_hmacScheme_beq P.C.F (idOfP P Q.other) (idOfP P Q) _
              (w.take (w.length - 8)) (w.drop (w.length - 8)) (by simp [List.length_drop]; omega)]
          unfold spurBadSinglePt at hnot_spur; simp only [hw32, ↓reduceIte, hparse] at hnot_spur; exact hnot_spur
        unfold SignalMessage.verifyMacWithAddresses; rw [hloc, hv, Bool.false_and]
      unfold Params.receive; rw [htry, hparty]; dsimp only; unfold SessionState.tryDecryptFromRecord
      by_cases hver_chk : g_in.session.version.toNat ≠ msg.messageVersion.toNat
      · rw [ite_eq_left hver_chk]
      · rw [ite_eq_right hver_chk]
        unfold SessionState.tryDecryptWithState TripleRatchet.fromSessionState
          SessionState.takeRatchetState SessionState.takePqRatchetState TripleRatchet.decrypt TripleRatchet.onRatchet zoom
        cases hpan : P.spqr.recvPanics g_in.session.pqRatchetState h.pqRatchet <;>
          simp [show msg.senderRatchetKey = h.senderRatchetKey from rfl, show msg.counter = h.counter from rfl,
            show msg.pqRatchet = h.pqRatchet from rfl, Mut.exec_bind, Mut.exec_modifyGet, Mut.exec_get, Mut.exec_set,
            hrem, Mut.exec_pure, show maxForwardJumps = 25000 from rfl, r_in, hens, hcons, Mut.exec_liftE_ok,
            hspqr, hmac_false, Mut.exec_throw, Mut.exec_liftE_error, hpan]

/-- When `spurBadSingle ... = false`, `P.receive g_in w rc` on a wire `w` whose ratchet key
`h.senderRatchetKey = encT (Dh.dh y Dh.base)` is not in `g_in.session.receiverChains` returns `none`. -/
theorem receive_evicted_honest_eq_none
    (y : BV256) (hy_ne0 : Dh.dh y Dh.base ≠ 0) (hkey : encT (Dh.dh y Dh.base) = h.senderRatchetKey)
    (hnot_spur : spurBadSingle P encPt Dh Q rk curCkaMsg w salt y x = false) (rc : BV256) :
    P.receive g_in w rc = none :=
  receive_newChain_eq_none_of_spurBadSinglePt_false P Dh encPt encT hX Q g_in hparty hver hloc
    hrem rk curCkaMsg x ck_prev idx_prev hrk hsc w hw_len hw32 h body hparse haddrs pq' salt
    hspqr hfind_none (Dh.dh y Dh.base) hy_ne0 hkey hnot_spur rc

end RecvSpurPair

/-- When `h.senderRatchetKey = encT 0` is not in `g_in.session.receiverChains` and
`∀ x, Dh.dh x 0 = 0`, `dhRatchetStep` fails on the zero DH output and `P.receive g_in w rc = none`. -/
theorem receive_eq_none_of_encT_zero (hz : ∀ x, Dh.dh x 0 = 0)
    (Q : Party) (g_in : GhostState PQ) (hparty : g_in.party = Q)
    (hver : g_in.session.sessionVersion = BitVec.ofNat 32 currentVersion.toNat)
    (hloc : g_in.session.localIdentity = idOfP P Q)
    (hrem : g_in.session.remoteIdentity = some (idOfP P Q.other))
    (x ck_prev : BV256) (idx_prev : BitVec 32)
    (hsc : g_in.session.senderChain = some ⟨KeyPair.generate P.C x, ⟨ck_prev, idx_prev⟩⟩)
    (w : Bytes) (hw_len : ¬ w.length < 9) (h : SignalHeader) (body : Bytes)
    (hparse : (signalWireCodec P.codec).parse (w.take (w.length - 8)) = some (h, body))
    (haddrs : addressCheckPasses h.addresses (P.expectedAddrs Q) = true)
    (pq' : PQ) (salt : Salt)
    (hspqr : P.spqr.recv g_in.session.pqRatchetState h.pqRatchet = .ok (pq', salt))
    (hfind_none : g_in.session.receiverChains.findIdx? (·.senderRatchetKey == h.senderRatchetKey) = none)
    (hkey : encT 0 = h.senderRatchetKey) (rc : BV256) :
    P.receive g_in w rc = none := by
  classical
  have _ := And.intro hver (And.intro hloc (And.intro haddrs hspqr))
  set r_in : RatchetState := ⟨g_in.session.rootKey, g_in.session.senderChain, g_in.session.receiverChains, g_in.session.previousCounter, 25000⟩
  have hrc_zero := rootCreateChain_generate_zero P.C (libX25519Rel_model hX) hz g_in.session.rootKey x
    (hkey ▸ encT_bytes_toList hX 0)
  refine receive_eq_none_of_stepChain_err P Q g_in hparty hrem w hw_len h body hparse rc
    .invalidKeyAgreement { r_in with rootKey := 0 } ?_
  change Mut.exec _ r_in = _
  rw [Mut.exec_bind, exec_ensureReceiverChain_new P.C r_in h.senderRatchetKey rc hfind_none]
  unfold RatchetState.dhRatchetStep RatchetState.takeRootKey
  simp [r_in, hsc, Mut.exec_bind, Mut.exec_get, Mut.exec_modifyGet, hrc_zero, Mut.exec_liftE_error]

end RecvSpur

section RecvReject
variable (P : Params PQ PQC)

theorem receive_eq_none_of_parse_fail (g_in : GhostState PQ) (w : Bytes)
    (hfail : w.length < 9 ∨ (signalWireCodec P.codec).parse (w.take (w.length - 8)) = none)
    (rc : BV256) : P.receive g_in w rc = none := by
  rcases tryFrom_isError_of_parse_none P.codec w hfail with ⟨_, herr⟩; simp [Params.receive, herr]

private theorem receive_eq_none_of_post_fail (Q : Party) (g_in : GhostState PQ)
    (hparty : g_in.party = Q) (w : Bytes) (hw_len : ¬ w.length < 9)
    (h : SignalHeader) (body : Bytes)
    (hparse : (signalWireCodec P.codec).parse (w.take (w.length - 8)) = some (h, body))
    (rc : BV256)
    (hpost : addressCheckPasses h.addresses (P.expectedAddrs Q) = false ∨
      ∃ e_pq, P.spqr.recv g_in.session.pqRatchetState h.pqRatchet = .error e_pq) :
    P.receive g_in w rc = none := by
  classical
  have htry := tryFrom_of_parse P.codec w h body hw_len hparse
  unfold Params.receive; rw [htry, hparty]; dsimp only; unfold SessionState.tryDecryptFromRecord
  by_cases hver : g_in.session.version.toNat ≠ h.messageVersion.toNat
  · rw [ite_eq_left hver]
  · rw [ite_eq_right hver]
    unfold SessionState.tryDecryptWithState TripleRatchet.fromSessionState
      SessionState.takeRatchetState SessionState.takePqRatchetState TripleRatchet.decrypt TripleRatchet.onRatchet zoom
    simp only [Mut.exec_bind, Mut.exec_modifyGet, Mut.exec_get, Mut.exec_set]
    cases g_in.session.remoteIdentity with
    | none => simp [Mut.exec_throw]
    | some _ =>
      dsimp only [Mut.exec_pure]
      rcases h_ens : Mut.exec (RatchetState.ensureReceiverChain P.C h.senderRatchetKey rc)
        ⟨g_in.session.rootKey, g_in.session.senderChain, g_in.session.receiverChains,
          g_in.session.previousCounter, maxForwardJumps⟩ with ⟨r_ens, s_ens⟩
      cases r_ens with
      | error _ => simp [h_ens, Mut.exec_liftE_error]
      | ok ck =>
        rcases h_con : Mut.exec (RatchetState.consumeMessageKey P.C.F h.senderRatchetKey ck h.counter .whisper)
          s_ens with ⟨r_con, _⟩
        cases r_con with
        | error _ => simp [h_ens, h_con, Mut.exec_liftE_ok, Mut.exec_liftE_error]
        | ok _ =>
          rcases hpost with haddrs | ⟨e_pq, hspqr⟩
          · cases h_pq : P.spqr.recv g_in.session.pqRatchetState h.pqRatchet with
            | error b =>
              cases b <;> cases hpan : P.spqr.recvPanics g_in.session.pqRatchetState h.pqRatchet <;>
                simp [h_ens, h_con, h_pq, Mut.exec_liftE_ok, Mut.exec_throw, Mut.exec_liftE_error, hpan]
            | ok _ =>
              cases hpan : P.spqr.recvPanics g_in.session.pqRatchetState h.pqRatchet <;>
                simp [h_ens, h_con, h_pq, SignalMessage.verifyMacWithAddresses, haddrs,
                  Mut.exec_liftE_ok, Mut.exec_pure, Mut.exec_throw, Mut.exec_liftE_error, hpan]
          · cases e_pq <;> cases hpan : P.spqr.recvPanics g_in.session.pqRatchetState h.pqRatchet <;>
              simp [h_ens, h_con, hspqr, Mut.exec_liftE_ok, Mut.exec_throw, Mut.exec_liftE_error, hpan]

theorem receive_eq_none_of_addrsOk_false (Q : Party) (g_in : GhostState PQ) (hparty : g_in.party = Q)
    (w : Bytes) (hw_len : ¬ w.length < 9) (h : SignalHeader) (body : Bytes)
    (hparse : (signalWireCodec P.codec).parse (w.take (w.length - 8)) = some (h, body))
    (haddrs : addressCheckPasses h.addresses (P.expectedAddrs Q) = false) (rc : BV256) :
    P.receive g_in w rc = none :=
  receive_eq_none_of_post_fail P Q g_in hparty w hw_len h body hparse rc (Or.inl haddrs)

theorem receive_eq_none_of_spqr_error (Q : Party) (g_in : GhostState PQ) (hparty : g_in.party = Q)
    (w : Bytes) (hw_len : ¬ w.length < 9) (h : SignalHeader) (body : Bytes)
    (hparse : (signalWireCodec P.codec).parse (w.take (w.length - 8)) = some (h, body))
    (e_pq : Bool) (hspqr : P.spqr.recv g_in.session.pqRatchetState h.pqRatchet = .error e_pq)
    (rc : BV256) : P.receive g_in w rc = none :=
  receive_eq_none_of_post_fail P Q g_in hparty w hw_len h body hparse rc (Or.inr ⟨e_pq, hspqr⟩)

end RecvReject

end CryptoGames.LibsignalSM.Proofs.Refinement
