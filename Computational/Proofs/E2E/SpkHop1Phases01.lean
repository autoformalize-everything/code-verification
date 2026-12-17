/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.SpkHop1Phases01A -- proof-setup: allow-public-import

/-!
# Parameterized Hop-2 Phase 0, PRF-to-PRG Step, and Reference SPK Receive Steps

Couples `hop2HybPrf k` and `hop2HybPrg (k + 1)` in Phase 0 for any `Hop2RunCfg`, proves the
generic PRF-to-PRG hybrid transition (`evalDist_hop2Cfg_prf_le_prg_succ`) and its plain
specialization (`evalDist_hop2PrfRedK_true_le_hop2PrgRedK_succ`), and defines the parameterized
`spkOracleCfgImpl` / `spkStepCfgImpl` evaluators and `SpkRefInv` lemmas for `h_init`.
-/

public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Classical OracleComp OracleSpec ENNReal

namespace CryptoVerification.E2E.SpkHop1

open CryptoGames CryptoGames.SM CryptoGames.Ratchet CryptoGames.Ratchet.LibsignalInst
  CryptoGames.LibsignalSession CryptoGames.HMAC CryptoGames.MACScheme CBC
  CryptoVerification.LibsignalProtoCodec CryptoVerification.LibsignalSession
  CryptoVerification.E2E CryptoVerification.E2E.Relabel CryptoVerification.E2E.Relabel.GameEq
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSM.Proofs.Refinement (GameSt)

/-! ## Parameterized Phase 0 -/

section Phase0

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
variable {PQC : Type} [SampleableType PQC]

local notation "AdSpec" ℓ:arg =>
  unifSpec + SM.spec (GhostState Bytes) (CBC.Plain ℓ) PQC Bytes

/-- Initial Hop-2 game/auxiliary state with sender chain key `ck1` and epoch-0 key `ck0`. -/
@[expose] def hop2InitState {ℓ : ℕ} (P : Params Bytes PQC) (Dh : DHFun (BitVec 256) Pt)
    (b : Bool) (ck0 x alice pqr ck1 : BitVec 256) : Hop2State Pt ℓ :=
  let I0 := Dh.dh x (Dh.dh alice Dh.base)
  let spk := (KeyPair.generate P.C x).publicKey
  let sessA := ((SessionState.new currentVersion P.idA P.idB 0
    (P.spqr.init .a2b pqr)).addReceiverChain spk ⟨ck0, 0⟩).setSenderChain
    (KeyPair.generate P.C alice) ⟨ck1, 0⟩
  let stA : GhostState Bytes := ⟨.A, sessA.setUnacknowledgedPreKeyMessage, 0, [0]⟩
  let stB := P.initB ⟨0, ck0, x, alice, pqr⟩
  let initSt : GameSt Bytes ℓ := { st := fun Q => match Q with | .A => stA | .B => stB, b := b }
  let aux0 : Hop2Aux Pt :=
    { made := [((0, I0), ck1)]
      idx := fun Q => match Q with | .A => some 1 | .B => some 0
      coins := fun Q => match Q with | .A => alice | .B => x }
  (initSt, aux0)

/-- Phase 0 invariant at stage `m < k`, before table `k` is created. -/
structure Hop2Phase0Inv {ℓ : ℕ} (P : Params Bytes PQC)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (m : ℕ) (st : Hop2State Pt ℓ) : Prop where
  inv : Hop2FullInv P decT encT st
  idx_pm : st.2.idx (partyOfParity m) = none ∨ st.2.idx (partyOfParity m) = some m
  idx_pm1 : st.2.idx (partyOfParity (m + 1)) = none ∨ st.2.idx (partyOfParity (m + 1)) = some (m + 1)
  made_gt : ∀ t > m, ∀ Q, st.2.made.lookup (t, Q) = none
  lazy_gt : ∀ t > m + 1, ∀ Q, st.2.lazy.lookup (t, Q) = none

omit [Zero Pt] [SampleableType Pt] in
theorem Hop2Phase0Inv.of_st1_step {ℓ : ℕ} {P : Params Bytes PQC}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {m : ℕ} {st : Hop2State Pt ℓ}
    (h0 : Hop2Phase0Inv P decT encT m st) (st1' : GameSt Bytes ℓ)
    (hinv' : Hop2FullInv P decT encT (st1', st.2)) :
    Hop2Phase0Inv P decT encT m (st1', st.2) :=
  ⟨hinv', h0.idx_pm, h0.idx_pm1, h0.made_gt, h0.lazy_gt⟩

omit [Zero Pt] [SampleableType Pt] in
theorem hop2Phase1Rel_of_phase0_self {ℓ : ℕ} {P : Params Bytes PQC}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} (k : ℕ) (st : Hop2State Pt ℓ)
    (h0 : Hop2Phase0Inv P decT encT k st) (hlazy_k1 : ∀ Q, st.2.lazy.lookup (k + 1, Q) = none) :
    Hop2Phase1Rel P decT encT k st [] st :=
  ⟨h0.inv, rfl, rfl, rfl, rfl, rfl, h0.idx_pm, h0.idx_pm1,
    h0.made_gt (k + 1) (Nat.lt_succ_self k), fun _ _ _ => rfl, fun Q => (hlazy_k1 Q).symm⟩

omit [Zero Pt] [SampleableType Pt] in
theorem hop2Phase0Inv_init {ℓ : ℕ} (P : Params Bytes PQC) (Dh : DHFun (BitVec 256) Pt)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (b : Bool) (ck0 x alice pqr ck1 : BitVec 256) :
    Hop2Phase0Inv P decT encT 0 (hop2InitState (ℓ := ℓ) P Dh b ck0 x alice pqr ck1) := by
  refine ⟨hop2FullInv_init P decT encT b ck0 x alice pqr ck1 (Dh.dh x (Dh.dh alice Dh.base)),
    .inr rfl, .inr rfl, fun t ht Q => ?_, fun _ _ _ => rfl⟩
  have hne : ((t, Q) == (0, Dh.dh x (Dh.dh alice Dh.base))) = false :=
    beq_eq_false_iff_ne.mpr fun h => by rcases Prod.mk.inj h with ⟨h1, _⟩; omega
  dsimp only [hop2InitState, List.lookup]; rw [hne]

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem IsDeliverOrInjectPost.aux_cases {ℓ : ℕ} {P : Params Bytes PQC}
    {qep : ℕ} {s : BitVec 256} {Q : Party} {c : Bytes} {g₀ : GhostState Bytes}
    {post : Hop2Out Pt ℓ → Hop2State Pt ℓ → Option (SM.RecvResult (CBC.Plain ℓ)) × Hop2State Pt ℓ}
    (hpost : IsDeliverOrInjectPost (Pt := Pt) P qep s Q c g₀ post)
    (o : Hop2Out Pt ℓ) (st2 : Hop2State Pt ℓ) :
    (post o st2).2.2.lazy = st2.2.lazy ∧
    (((post o st2).2.2.idx = st2.2.idx ∧ (post o st2).2.2.made = st2.2.made) ∨
      ∃ st' t' i' m' u, o = some ((st', t', i', m'), u) ∧
        (post o st2).2.2.idx = (hop2Commit st2.2 Q u).idx ∧
        (post o st2).2.2.made = (hop2Commit st2.2 Q u).made) := by
  rcases hpost with ⟨r, rfl⟩ | rfl
  · cases o with
    | none => exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
    | some val =>
      rcases val with ⟨⟨st', t', i', m'⟩, u⟩
      exact ⟨by cases u <;> rfl, .inr ⟨st', t', i', m', u, rfl, rfl, rfl⟩⟩
  · cases o with
    | none => exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
    | some val =>
      rcases val with ⟨⟨st', t', i', m'⟩, u⟩; dsimp only [hop2InjectPost]
      by_cases hqep : qep + 1 < t'
      · simp [hqep]
      · by_cases htriv : st2.1.trivial 3 ⟨Q.other, t', i'⟩ = true
        · simp only [hqep, ↓reduceIte, htriv]
          exact ⟨by cases u <;> rfl, .inr ⟨st', t', i', m', u, rfl,
            by cases u <;> rfl, by cases u <;> rfl⟩⟩
        · simp [hqep, Bool.eq_false_iff.mpr htriv]

omit [Zero Pt] [SampleableType Pt] in
theorem hop2Phase0Inv_of_post {ℓ : ℕ} {P : Params Bytes PQC}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {qep : ℕ} {s : BitVec 256} {m : ℕ} {Q : Party} {c : Bytes} {st : Hop2State Pt ℓ}
    (h0 : Hop2Phase0Inv P decT encT m st)
    {post : Hop2Out Pt ℓ → Hop2State Pt ℓ → Option (SM.RecvResult (CBC.Plain ℓ)) × Hop2State Pt ℓ}
    (hpost : IsDeliverOrInjectPost (Pt := Pt) P qep s Q c (st.1.st Q) post)
    (o : Hop2Out Pt ℓ) (st2 : Hop2State Pt ℓ) (hinv' : Hop2FullInv P decT encT (post o st2).2)
    (hidx2 : st2.2.idx = st.2.idx) (hmade2 : st2.2.made = st.2.made)
    (hlazy2 : ∀ t > m + 1, ∀ Q', st2.2.lazy.lookup (t, Q') = none)
    (h_upd : ∀ x ∈ o, x.2 = none ∨ ∃ rc', x.2 = some ⟨none, rc', none⟩) :
    Hop2Phase0Inv P decT encT m (post o st2).2 := by
  obtain ⟨hlazy_post, hcases⟩ := hpost.aux_cases o st2
  have hmade_post : (post o st2).2.2.made = st.2.made := by
    rcases hcases with ⟨_, hm⟩ | ⟨st', t', i', m', u, ho, _, hm⟩
    · exact hm.trans hmade2
    · rw [hm]; rcases h_upd ((st', t', i', m'), u) ho with rfl | ⟨rc', rfl⟩ <;> exact hmade2
  have hidx_cases : ∀ R : Party,
      (post o st2).2.2.idx R = st.2.idx R ∨ (post o st2).2.2.idx R = none := fun R => by
    rcases hcases with ⟨hi, _⟩ | ⟨st', t', i', m', u, ho, hi, _⟩
    · exact .inl (by rw [hi, hidx2])
    · rw [hi]; rcases h_upd ((st', t', i', m'), u) ho with rfl | ⟨rc', rfl⟩
      · exact .inl (by simp [hop2Commit, hidx2])
      · by_cases hR : R = Q
        · subst hR; exact .inr (by simp [hop2Commit])
        · exact .inl (by simp [hop2Commit, Function.update_of_ne hR, hidx2])
  refine ⟨hinv', ?_, ?_, fun t ht Q' => by rw [hmade_post]; exact h0.made_gt t ht Q',
    fun t ht Q' => by rw [hlazy_post]; exact hlazy2 t ht Q'⟩
  · rcases hidx_cases (partyOfParity m) with heq | hnone
    · rw [heq]; exact h0.idx_pm
    · exact .inl hnone
  · rcases hidx_cases (partyOfParity (m + 1)) with heq | hnone
    · rw [heq]; exact h0.idx_pm1
    · exact .inl hnone

omit [Zero Pt] [SampleableType Pt] in
theorem hop2Phase0Inv_of_create_commit {ℓ : ℕ} {P : Params Bytes PQC}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {m : ℕ} {st : Hop2State Pt ℓ} (h0 : Hop2Phase0Inv P decT encT m st)
    (rc : BitVec 256) (Q_out : Pt) (ckS : BitVec 256) (st_next : Hop2State Pt ℓ)
    (hinv' : Hop2FullInv P decT encT st_next) (hlazy_next : st_next.2.lazy = st.2.lazy)
    (hidx_next : st_next.2.idx =
      (hop2Commit st.2 (partyOfParity m) (some ⟨some (m + 2), rc, some ((m + 1, Q_out), ckS)⟩)).idx)
    (hmade_next : st_next.2.made =
      (hop2Commit st.2 (partyOfParity m) (some ⟨some (m + 2), rc, some ((m + 1, Q_out), ckS)⟩)).made) :
    Hop2Phase0Inv P decT encT (m + 1) st_next ∧
      (∀ t > m + 1, ∀ Q', st_next.2.lazy.lookup (t, Q') = none) := by
  have hlazy_gt : ∀ t > m + 1, ∀ Q', st_next.2.lazy.lookup (t, Q') = none := fun t ht Q' => by
    rw [hlazy_next]; exact h0.lazy_gt t ht Q'
  refine ⟨⟨hinv', ?_, ?_, ?_, fun t ht Q' => hlazy_gt t (by omega) Q'⟩, hlazy_gt⟩
  · rw [hidx_next]; simp only [hop2Commit, Function.update_of_ne (partyOfParity_succ_ne m)]
    exact h0.idx_pm1
  · rw [partyOfParity_add_two m, hidx_next]; exact .inr (by simp [hop2Commit])
  · intro t ht Q'; rw [hmade_next]
    have hne : ((t, Q') == (m + 1, Q_out)) = false :=
      beq_eq_false_iff_ne.mpr fun h => by rcases Prod.mk.inj h with ⟨h1, _⟩; omega
    dsimp only [hop2Commit, List.lookup]; rw [hne]; exact h0.made_gt t (by omega) Q'

omit [SampleableType Pt] in
theorem simulateQ_lazyImpl_hop2Recv_of_le_made_none {ℓ : ℕ} (P : Params Bytes PQC)
    (Dh : DHFun (BitVec 256) Pt) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (h : Hop2Hyb Pt) (t : ℕ) (g : GhostState Bytes) (c : Bytes) (rc : BitVec 256)
    (st : Hop2State Pt ℓ) (msg : SignalMessage) (T : Pt) (sc : SenderChain)
    (hidx : st.2.idx g.party = some t) (htle : t ≤ h.k)
    (htry : SignalMessage.tryFrom P.codec c = .ok msg)
    (hfind : (g.session.receiverChains.findIdx? (·.senderRatchetKey == msg.senderRatchetKey)).isNone = true)
    (hdec : decT msg.senderRatchetKey = some T) (hT : ¬ (T = 0 ∨ encT T ≠ msg.senderRatchetKey))
    (hsc : g.session.senderChain = some sc) (hQ0 : Dh.dh (st.2.coins g.party) T ≠ 0)
    (hmade : st.2.made.lookup (t, Dh.dh (st.2.coins g.party) T) = none)
    (tbl : List (Pt × BitVec 256)) :
    (simulateQ (lazyImpl (Pt := Pt)) ((hop2Recv (ℓ := ℓ) P Dh encT decT h g c rc).run st)).run tbl =
      let Q_in := Dh.dh (st.2.coins g.party) T
      match st.2.lazy.lookup (t, Q_in) with
      | some u => pure ((hop2OffChainOut P ℓ g msg sc rc u, st), tbl)
      | none => (fun u => ((hop2OffChainOut P ℓ g msg sc rc u,
          (st.1, { st.2 with lazy := ((t, Q_in), u) :: st.2.lazy })), tbl)) <$>
          ($ᵗ BitVec 256 : ProbComp (BitVec 256)) := by
  rw [hop2Recv_run_of_le_made_none P Dh encT decT h t g c rc st msg T sc hidx htle htry hfind
    hdec hT hsc hQ0 hmade, simulateQ_lazyImpl_map_hop2Lazy]; rfl

theorem simulateQ_lazyImpl_hop2Recv_of_succ_lt_made_some {ℓ : ℕ} (P : Params Bytes PQC)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (hX : X25519RealizesDh P.C Dh encPt encT) (h : Hop2Hyb Pt)
    (t : ℕ) (g : GhostState Bytes) (c : Bytes) (rc : BitVec 256) (st : Hop2State Pt ℓ)
    (msg : SignalMessage) (T : Pt) (sc : SenderChain) (ckR : BitVec 256)
    (hidx : st.2.idx g.party = some t) (htlt : t + 1 < h.k)
    (htry : SignalMessage.tryFrom P.codec c = .ok msg)
    (hfind : (g.session.receiverChains.findIdx? (·.senderRatchetKey == msg.senderRatchetKey)).isNone = true)
    (hdec : decT msg.senderRatchetKey = some T) (hT : ¬ (T = 0 ∨ encT T ≠ msg.senderRatchetKey))
    (hsc : g.session.senderChain = some sc) (hQ0 : Dh.dh (st.2.coins g.party) T ≠ 0)
    (hmade : st.2.made.lookup (t, Dh.dh (st.2.coins g.party) T) = some ckR)
    (tbl : List (Pt × BitVec 256)) :
    (simulateQ (lazyImpl (Pt := Pt)) ((hop2Recv (ℓ := ℓ) P Dh encT decT h g c rc).run st)).run tbl =
      (fun ckS => ((hop2CreateOutChain P ℓ (t + 1) (Dh.dh rc T) g msg sc rc ckR ckS, st), tbl)) <$>
        ($ᵗ BitVec 256 : ProbComp (BitVec 256)) := by
  rw [hop2Recv_run_of_succ_lt_made_some P Dh encPt encT decT hX h t g c rc st msg T sc ckR
    hidx htlt htry hfind hdec hT hsc hQ0 hmade]
  simp [map_eq_bind_pure_comp, Function.comp_apply, simulateQ_bind, simulateQ_lazyImpl_hop2Unif,
    simulateQ_pure, StateT.run_bind, StateT.run_pure, bind_assoc]

section Phase0Steps

variable {Tr : Type} {ℓ : ℕ} {P : Params Bytes PQC}
variable {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
variable {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
variable {qep : ℕ} (cfg : Hop2RunCfg Pt PQC Tr ℓ P decT encT qep)

private theorem evalDist_hop2RecvCfg_create_of_post_const
    (hX : X25519RealizesDh P.C Dh encPt encT) (s : BitVec 256) (h : Hop2Hyb Pt) (m : ℕ)
    (g : GhostState Bytes) (c : Bytes) (rc : BitVec 256) (st : Hop2State Pt ℓ)
    (msg : SignalMessage) (T : Pt) (sc : SenderChain) (ckR : BitVec 256)
    (hidx : st.2.idx g.party = some m) (hmle : m + 1 ≤ h.k)
    (htry : SignalMessage.tryFrom P.codec c = .ok msg)
    (hfind : (g.session.receiverChains.findIdx? (·.senderRatchetKey == msg.senderRatchetKey)).isNone = true)
    (hdec : decT msg.senderRatchetKey = some T) (hT : ¬ (T = 0 ∨ encT T ≠ msg.senderRatchetKey))
    (hsc : g.session.senderChain = some sc) (hQ0 : Dh.dh (st.2.coins g.party) T ≠ 0)
    (hmade : st.2.made.lookup (m, Dh.dh (st.2.coins g.party) T) = some ckR)
    (post : Hop2Out Pt ℓ → Hop2State Pt ℓ → Option (SM.RecvResult (CBC.Plain ℓ)) × Hop2State Pt ℓ)
    (o0 : Hop2Out Pt ℓ)
    (hconst : ∀ ckS, post (hop2CreateOutChain P ℓ (m + 1) (Dh.dh rc T) g msg sc rc ckR ckS) st =
      post o0 st)
    (tr_next : Option (SM.RecvResult (CBC.Plain ℓ)) → Tr)
    (k_oa : Option (SM.RecvResult (CBC.Plain ℓ)) → OracleComp (AdSpec ℓ) Bool) :
    𝒟[(do
      let z ← (simulateQ (lazyImpl (Pt := Pt)) ((hop2Recv P Dh encT decT h g c rc).run st)).run []
      let p := post z.1.1 z.1.2
      runHop2Cfg cfg Dh s h (k_oa p.1) p.2 (tr_next p.1) z.2)] {true} =
    𝒟[runHop2Cfg cfg Dh s h (k_oa (post o0 st).1) (post o0 st).2
        (tr_next (post o0 st).1) []] {true} := by
  rcases Nat.lt_or_eq_of_le hmle with hlt | heq
  · rw [simulateQ_lazyImpl_hop2Recv_of_succ_lt_made_some P Dh encPt encT decT hX h m g c rc st
      msg T sc ckR hidx hlt htry hfind hdec hT hsc hQ0 hmade []]
    simp only [map_eq_bind_pure_comp, Function.comp_apply, bind_assoc, pure_bind, hconst]
    exact evalDist_unif_bind_const _
  · rw [hop2Recv_run_of_succ_eq_made_some P Dh encPt encT decT hX h m g c rc st msg T sc ckR
      hidx heq htry hfind hdec hT hsc hQ0 hmade]
    simp only [simulateQ_pure, StateT.run_pure, pure_bind, hconst]

omit [SampleableType Pt] in
private theorem evalDist_runHop2Cfg_phase0_of_pure_recv
    {s : BitVec 256} {k m : ℕ} (hm : m < k) (r_L : Ratchet.RootKey) {st : Hop2State Pt ℓ}
    (h0 : Hop2Phase0Inv P decT encT m st)
    (tr_next : Option (SM.RecvResult (CBC.Plain ℓ)) → Tr)
    (Q : Party) (c : Bytes) (rc : BitVec 256) (o : Hop2Out Pt ℓ)
    (post : Hop2Out Pt ℓ → Hop2State Pt ℓ → Option (SM.RecvResult (CBC.Plain ℓ)) × Hop2State Pt ℓ)
    (hpost : IsGoodDeliverOrInjectPost (Pt := Pt) P qep s Q c rc st post)
    (hrun_L : ∀ c_chall,
      (hop2Recv (ℓ := ℓ) P Dh encT decT (hop2HybPrf k (r_L, c_chall)) (st.1.st Q) c rc).run st =
        pure (o, st))
    (hrun_R : ∀ u_chall,
      (hop2Recv (ℓ := ℓ) P Dh encT decT (hop2HybPrg P encPt (k + 1) u_chall) (st.1.st Q) c rc).run st =
        pure (o, st))
    (h_upd : ∀ x ∈ o, x.2 = none ∨ ∃ rc', x.2 = some ⟨none, rc', none⟩)
    (k_oa : Option (SM.RecvResult (CBC.Plain ℓ)) → OracleComp (AdSpec ℓ) Bool) (ε : ℝ≥0∞)
    (ih' : ∀ r m' st', m' < k → Hop2Phase0Inv P decT encT m' st' →
      𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun c_chall =>
          runHop2Cfg cfg Dh s (hop2HybPrf k (r_L, c_chall)) (k_oa r) st' (tr_next r) []] {true} ≤
      𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun u_chall =>
          runHop2Cfg cfg Dh s (hop2HybPrg P encPt (k + 1) u_chall)
            (k_oa r) st' (tr_next r) []] {true} + ε) :
    𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun c_chall => (do
      let z ← (simulateQ (lazyImpl (Pt := Pt))
        ((hop2Recv P Dh encT decT (hop2HybPrf k (r_L, c_chall)) (st.1.st Q) c rc).run st)).run []
      let p := post z.1.1 z.1.2
      runHop2Cfg cfg Dh s (hop2HybPrf k (r_L, c_chall)) (k_oa p.1) p.2 (tr_next p.1) z.2)] {true} ≤
    𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun u_chall => (do
      let z ← (simulateQ (lazyImpl (Pt := Pt))
        ((hop2Recv P Dh encT decT (hop2HybPrg P encPt (k + 1) u_chall) (st.1.st Q) c rc).run st)).run []
      let p := post z.1.1 z.1.2
      runHop2Cfg cfg Dh s (hop2HybPrg P encPt (k + 1) u_chall)
        (k_oa p.1) p.2 (tr_next p.1) z.2)] {true} + ε := by
  have hinv' := hpost.preserves_hop2FullInv (tbl := []) h0.inv ((o, st), [])
    (by rw [hrun_R 0, simulateQ_pure, StateT.run_pure]; simp only [support_pure, Set.mem_singleton_iff])
  simp only [hrun_L, hrun_R, simulateQ_pure, StateT.run_pure, pure_bind]
  exact ih' (post o st).1 m (post o st).2 hm
    (hop2Phase0Inv_of_post h0 hpost.toIsDeliverOrInjectPost o st hinv' rfl rfl h0.lazy_gt h_upd)

omit [SampleableType Pt] in
private theorem evalDist_runHop2Cfg_phase0_of_lazy
    {s : BitVec 256} {k m t : ℕ} (hm : m < k) (ht : t ≤ m + 1) (r_L : Ratchet.RootKey)
    {st : Hop2State Pt ℓ} (h0 : Hop2Phase0Inv P decT encT m st)
    (tr_next : Option (SM.RecvResult (CBC.Plain ℓ)) → Tr)
    (Q : Party) (c : Bytes) (rc : BitVec 256) (msg : SignalMessage) (T : Pt) (sc : SenderChain)
    (hidx : st.2.idx (st.1.st Q).party = some t)
    (htry : SignalMessage.tryFrom P.codec c = .ok msg)
    (hfind : ((st.1.st Q).session.receiverChains.findIdx? (·.senderRatchetKey == msg.senderRatchetKey)).isNone = true)
    (hdec : decT msg.senderRatchetKey = some T) (hT : ¬ (T = 0 ∨ encT T ≠ msg.senderRatchetKey))
    (hsc : (st.1.st Q).session.senderChain = some sc) (hQ0 : Dh.dh (st.2.coins (st.1.st Q).party) T ≠ 0)
    (hmade : st.2.made.lookup (t, Dh.dh (st.2.coins (st.1.st Q).party) T) = none)
    (post : Hop2Out Pt ℓ → Hop2State Pt ℓ → Option (SM.RecvResult (CBC.Plain ℓ)) × Hop2State Pt ℓ)
    (hpost : IsGoodDeliverOrInjectPost (Pt := Pt) P qep s Q c rc st post)
    (k_oa : Option (SM.RecvResult (CBC.Plain ℓ)) → OracleComp (AdSpec ℓ) Bool) (ε : ℝ≥0∞)
    (ih' : ∀ r m' st', m' < k → Hop2Phase0Inv P decT encT m' st' →
      𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun c_chall =>
          runHop2Cfg cfg Dh s (hop2HybPrf k (r_L, c_chall)) (k_oa r) st' (tr_next r) []] {true} ≤
      𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun u_chall =>
          runHop2Cfg cfg Dh s (hop2HybPrg P encPt (k + 1) u_chall)
            (k_oa r) st' (tr_next r) []] {true} + ε) :
    𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun c_chall => (do
      let z ← (simulateQ (lazyImpl (Pt := Pt))
        ((hop2Recv P Dh encT decT (hop2HybPrf k (r_L, c_chall)) (st.1.st Q) c rc).run st)).run []
      let p := post z.1.1 z.1.2
      runHop2Cfg cfg Dh s (hop2HybPrf k (r_L, c_chall)) (k_oa p.1) p.2 (tr_next p.1) z.2)] {true} ≤
    𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun u_chall => (do
      let z ← (simulateQ (lazyImpl (Pt := Pt))
        ((hop2Recv P Dh encT decT (hop2HybPrg P encPt (k + 1) u_chall) (st.1.st Q) c rc).run st)).run []
      let p := post z.1.1 z.1.2
      runHop2Cfg cfg Dh s (hop2HybPrg P encPt (k + 1) u_chall)
        (k_oa p.1) p.2 (tr_next p.1) z.2)] {true} + ε := by
  set g := st.1.st Q
  have hrun_L := fun c_chall => simulateQ_lazyImpl_hop2Recv_of_le_made_none P Dh encT decT
    (hop2HybPrf k (r_L, c_chall)) t g c rc st msg T sc hidx (by dsimp [hop2HybPrf]; omega)
    htry hfind hdec hT hsc hQ0 hmade []
  have hrun_R := fun u_chall => simulateQ_lazyImpl_hop2Recv_of_le_made_none P Dh encT decT
    (hop2HybPrg P encPt (k + 1) u_chall) t g c rc st msg T sc hidx
    (by dsimp [hop2HybPrg, pureStepHyb]; omega) htry hfind hdec hT hsc hQ0 hmade []
  have h_upd : ∀ u : BitVec 256, ∀ x ∈ hop2OffChainOut (Pt := Pt) P ℓ g msg sc rc u,
      x.2 = none ∨ ∃ rc', x.2 = some ⟨none, rc', none⟩ := fun u ⟨⟨st', t', i', m'⟩, upd⟩ hx =>
    .inr ⟨rc, (hop2OffChainOut_some_props P g msg sc rc u (h0.inv.sender_inv Q)
      st' t' i' m' upd hx).1⟩
  simp only [hrun_L, hrun_R]
  cases hlook : st.2.lazy.lookup (t, Dh.dh (st.2.coins g.party) T) with
  | some u0 =>
    simp only [pure_bind]; set o := hop2OffChainOut (Pt := Pt) P ℓ g msg sc rc u0
    have hinv' := hpost.preserves_hop2FullInv (tbl := []) h0.inv ((o, st), [])
      (by rw [hrun_R 0]; simp only [hlook, support_pure, Set.mem_singleton_iff]; rfl)
    exact ih' (post o st).1 m (post o st).2 hm
      (hop2Phase0Inv_of_post h0 hpost.toIsDeliverOrInjectPost o st hinv' rfl rfl h0.lazy_gt (h_upd u0))
  | none =>
    simp only [map_eq_bind_pure_comp, Function.comp_apply, bind_assoc, pure_bind]
    refine bind_unif_swap_evalDist_true_le ($ᵗ BitVec 256) _ _ ε fun u _ => ?_
    set o := hop2OffChainOut (Pt := Pt) P ℓ g msg sc rc u
    set st2 : Hop2State Pt ℓ :=
      (st.1, { st.2 with lazy := ((t, Dh.dh (st.2.coins g.party) T), u) :: st.2.lazy })
    have hinv' := hpost.preserves_hop2FullInv (tbl := []) h0.inv ((o, st2), [])
      (by rw [hrun_R 0]
          simp only [hlook, map_eq_bind_pure_comp, Function.comp_apply,
            MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff]
          exact ⟨u, by simp, rfl⟩)
    exact ih' (post o st2).1 m (post o st2).2 hm
      (hop2Phase0Inv_of_post h0 hpost.toIsDeliverOrInjectPost o st2 hinv' rfl rfl
        (fun t' ht' Q' => by
          have hne : ((t', Q') == (t, Dh.dh (st.2.coins g.party) T)) = false :=
            beq_eq_false_iff_ne.mpr fun h => by rcases Prod.mk.inj h with ⟨h1, _⟩; omega
          dsimp only [st2, List.lookup]; rw [hne]; exact h0.lazy_gt t' ht' Q') (h_upd u))

private theorem evalDist_runHop2Cfg_phase0_of_create_pm
    (hX : X25519RealizesDh P.C Dh encPt encT) {s : BitVec 256} {k m : ℕ} (hm : m < k)
    (r_L : Ratchet.RootKey) {st : Hop2State Pt ℓ} (h0 : Hop2Phase0Inv P decT encT m st)
    (tr_next : Option (SM.RecvResult (CBC.Plain ℓ)) → Tr)
    (c : Bytes) (rc : BitVec 256) (msg : SignalMessage) (T : Pt) (sc : SenderChain) (ckR : BitVec 256)
    (hidx : st.2.idx (st.1.st (partyOfParity m)).party = some m)
    (htry : SignalMessage.tryFrom P.codec c = .ok msg)
    (hfind : ((st.1.st (partyOfParity m)).session.receiverChains.findIdx?
      (·.senderRatchetKey == msg.senderRatchetKey)).isNone = true)
    (hdec : decT msg.senderRatchetKey = some T) (hT : ¬ (T = 0 ∨ encT T ≠ msg.senderRatchetKey))
    (hsc : (st.1.st (partyOfParity m)).session.senderChain = some sc)
    (hQ0 : Dh.dh (st.2.coins (st.1.st (partyOfParity m)).party) T ≠ 0)
    (hmade : st.2.made.lookup (m, Dh.dh (st.2.coins (st.1.st (partyOfParity m)).party) T) = some ckR)
    (post : Hop2Out Pt ℓ → Hop2State Pt ℓ → Option (SM.RecvResult (CBC.Plain ℓ)) × Hop2State Pt ℓ)
    (hpost : IsGoodDeliverOrInjectPost (Pt := Pt) P qep s (partyOfParity m) c rc st post)
    (k_oa : Option (SM.RecvResult (CBC.Plain ℓ)) → OracleComp (AdSpec ℓ) Bool) (ε : ℝ≥0∞)
    (hph1 : ∀ c_chall r st', Hop2Phase1Rel P decT encT k st' [] st' →
      𝒟[runHop2Cfg cfg Dh s (hop2HybPrf k (r_L, c_chall)) (k_oa r) st' (tr_next r) []] {true} ≤
      𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun u_chall =>
          runHop2Cfg cfg Dh s (hop2HybPrg P encPt (k + 1) u_chall)
            (k_oa r) st' (tr_next r) []] {true} + ε)
    (ih' : ∀ r m' st', m' < k → Hop2Phase0Inv P decT encT m' st' →
      𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun c_chall =>
          runHop2Cfg cfg Dh s (hop2HybPrf k (r_L, c_chall)) (k_oa r) st' (tr_next r) []] {true} ≤
      𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun u_chall =>
          runHop2Cfg cfg Dh s (hop2HybPrg P encPt (k + 1) u_chall)
            (k_oa r) st' (tr_next r) []] {true} + ε) :
    𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun c_chall => (do
      let z ← (simulateQ (lazyImpl (Pt := Pt))
        ((hop2Recv P Dh encT decT (hop2HybPrf k (r_L, c_chall))
          (st.1.st (partyOfParity m)) c rc).run st)).run []
      let p := post z.1.1 z.1.2
      runHop2Cfg cfg Dh s (hop2HybPrf k (r_L, c_chall)) (k_oa p.1) p.2 (tr_next p.1) z.2)] {true} ≤
    𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun u_chall => (do
      let z ← (simulateQ (lazyImpl (Pt := Pt))
        ((hop2Recv P Dh encT decT (hop2HybPrg P encPt (k + 1) u_chall)
          (st.1.st (partyOfParity m)) c rc).run st)).run []
      let p := post z.1.1 z.1.2
      runHop2Cfg cfg Dh s (hop2HybPrg P encPt (k + 1) u_chall)
        (k_oa p.1) p.2 (tr_next p.1) z.2)] {true} + ε := by
  set Q := partyOfParity m; set g := st.1.st Q
  have hmk : m + 1 ≤ k := by omega
  have hmk1 : m + 1 < k + 1 := by omega
  have hrun_R := fun u_chall => simulateQ_lazyImpl_hop2Recv_of_succ_lt_made_some P Dh encPt encT decT
    hX (hop2HybPrg P encPt (k + 1) u_chall) m g c rc st msg T sc ckR hidx hmk1 htry hfind
    hdec hT hsc hQ0 hmade []
  have hsupp_R : ∀ ckS,
      ((hop2CreateOutChain P ℓ (m + 1) (Dh.dh rc T) g msg sc rc ckR ckS, st), []) ∈
      support ((simulateQ (lazyImpl (Pt := Pt))
        ((hop2Recv P Dh encT decT (hop2HybPrg P encPt (k + 1) 0) g c rc).run st)).run []) :=
    fun ckS => by
      rw [hrun_R 0]
      simp only [map_eq_bind_pure_comp, Function.comp_apply, MonadAttach.mem_support_bind,
        support_pure, Set.mem_singleton_iff]
      exact ⟨ckS, by simp, rfl⟩
  have hout_eq := fun ckS =>
    hop2CreateOutChain_eq_of_tryDecrypt (Pt := Pt) (ℓ := ℓ) P (m + 1) (Dh.dh rc T) g msg sc rc ckR ckS hfind
  have hConstStep :
      ∀ (post' : Hop2Out Pt ℓ → Hop2State Pt ℓ → Option (SM.RecvResult (CBC.Plain ℓ)) × Hop2State Pt ℓ)
        (o0 : Hop2Out Pt ℓ),
      (∀ ckS, post' (hop2CreateOutChain P ℓ (m + 1) (Dh.dh rc T) g msg sc rc ckR ckS) st = post' o0 st) →
      Hop2Phase0Inv P decT encT m (post' o0 st).2 →
      𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun c_chall => (do
        let z ← (simulateQ (lazyImpl (Pt := Pt))
          ((hop2Recv P Dh encT decT (hop2HybPrf k (r_L, c_chall)) g c rc).run st)).run []
        let p := post' z.1.1 z.1.2
        runHop2Cfg cfg Dh s (hop2HybPrf k (r_L, c_chall)) (k_oa p.1) p.2 (tr_next p.1) z.2)] {true} ≤
      𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun u_chall => (do
        let z ← (simulateQ (lazyImpl (Pt := Pt))
          ((hop2Recv P Dh encT decT (hop2HybPrg P encPt (k + 1) u_chall) g c rc).run st)).run []
        let p := post' z.1.1 z.1.2
        runHop2Cfg cfg Dh s (hop2HybPrg P encPt (k + 1) u_chall)
          (k_oa p.1) p.2 (tr_next p.1) z.2)] {true} + ε := fun post' o0 hconst h0' => by
    rw [bind_evalDist_true_eq ($ᵗ BitVec 256) _ _ fun c_chall =>
        evalDist_hop2RecvCfg_create_of_post_const cfg hX s (hop2HybPrf k (r_L, c_chall)) m g c rc
          st msg T sc ckR hidx hmk htry hfind hdec hT hsc hQ0 hmade post' o0 hconst tr_next k_oa,
      bind_evalDist_true_eq ($ᵗ BitVec 256) _ _ fun u_chall =>
        evalDist_hop2RecvCfg_create_of_post_const cfg hX s (hop2HybPrg P encPt (k + 1) u_chall) m g c rc
          st msg T sc ckR hidx (Nat.le_of_lt hmk1) htry hfind hdec hT hsc hQ0 hmade post' o0 hconst tr_next k_oa]
    exact ih' (post' o0 st).1 m (post' o0 st).2 hm h0'
  rcases htr0 : SessionState.tryDecryptFromRecord P.C P.spqr (P.expectedAddrs g.party) msg .whisper 0
    (steppedSessBase g msg (if sc.chainKey.index = 0 then 0 else sc.chainKey.index - 1) ckR) with ⟨r_tr, s_base⟩
  cases r_tr with
  | error _ =>
    have hinv' : Hop2FullInv P decT encT (post none st).2 := by
      have h1 := hpost.preserves_hop2FullInv (tbl := []) h0.inv
        ((hop2CreateOutChain P ℓ (m + 1) (Dh.dh rc T) g msg sc rc ckR 0, st), []) (hsupp_R 0)
      simp only [hout_eq 0, htr0] at h1; exact h1
    exact hConstStep post none (fun ckS => by simp only [hout_eq ckS, htr0])
      (hop2Phase0Inv_of_post h0 hpost.toIsDeliverOrInjectPost none st hinv' rfl rfl h0.lazy_gt (by simp))
  | ok m_plain =>
    have ho_some : ∀ ckS, hop2CreateOutChain P ℓ (m + 1) (Dh.dh rc T) g msg sc rc ckR ckS =
        some ((hop2SteppedGhost P g s_base rc 0 ckS,
          g.epoch + 1, msg.counter.toNat + 1, padOrTruncatePlain ℓ m_plain),
          some ⟨some (m + 2), rc, some ((m + 1, Dh.dh rc T), ckS)⟩) :=
      fun ckS => by simp only [hout_eq ckS, htr0]
    by_cases hcomm : (∃ r_rec, post = hop2DeliverPost P s Q c g r_rec) ∨
        (post = hop2InjectPost P qep s Q c g ∧ ¬ (qep + 1 < g.epoch + 1) ∧
          st.1.trivial 3 ⟨Q.other, g.epoch + 1, msg.counter.toNat + 1⟩ = true)
    · have h0_step : ∀ ckS,
          Hop2Phase0Inv P decT encT (m + 1)
            (post (hop2CreateOutChain P ℓ (m + 1) (Dh.dh rc T) g msg sc rc ckR ckS) st).2 ∧
          (∀ t > m + 1, ∀ Q',
            (post (hop2CreateOutChain P ℓ (m + 1) (Dh.dh rc T) g msg sc rc ckR ckS) st).2.2.lazy.lookup
              (t, Q') = none) := fun ckS => by
        set o := hop2CreateOutChain P ℓ (m + 1) (Dh.dh rc T) g msg sc rc ckR ckS
        have hinv' := hpost.preserves_hop2FullInv (tbl := []) h0.inv ((o, st), []) (hsupp_R ckS)
        rcases hcomm with ⟨r_rec, rfl⟩ | ⟨rfl, hqep_le, htriv⟩
        · have hpost_aux : (hop2DeliverPost P s Q c g r_rec o st).2.2 =
              { hop2Commit st.2 Q (some ⟨some (m + 2), rc, some ((m + 1, Dh.dh rc T), ckS)⟩) with
                bad := st.2.bad || hop2BadAt P s g c } := by dsimp only [o]; rw [ho_some ckS]; rfl
          exact hop2Phase0Inv_of_create_commit h0 rc (Dh.dh rc T) ckS _ hinv'
            (by rw [hpost_aux]; rfl) (by rw [hpost_aux]) (by rw [hpost_aux])
        · have hpost_aux : (hop2InjectPost P qep s Q c g o st).2.2 =
              hop2Commit { st.2 with bad := st.2.bad || hop2BadAt P s g c } Q
                (some ⟨some (m + 2), rc, some ((m + 1, Dh.dh rc T), ckS)⟩) := by
            dsimp only [o]; rw [ho_some ckS]; dsimp only [hop2InjectPost]; simp [hqep_le, htriv]
          exact hop2Phase0Inv_of_create_commit h0 rc (Dh.dh rc T) ckS _ hinv'
            (by rw [hpost_aux]; rfl) (by rw [hpost_aux]; rfl) (by rw [hpost_aux]; rfl)
      rcases Nat.lt_or_eq_of_le hmk with hlt | heq
      · have hrun_L := fun c_chall => simulateQ_lazyImpl_hop2Recv_of_succ_lt_made_some P Dh encPt
          encT decT hX (hop2HybPrf k (r_L, c_chall)) m g c rc st msg T sc ckR hidx hlt htry hfind
          hdec hT hsc hQ0 hmade []
        simp only [hrun_L, hrun_R, map_eq_bind_pure_comp, Function.comp_apply, bind_assoc, pure_bind]
        exact bind_unif_swap_evalDist_true_le ($ᵗ BitVec 256) _ _ ε fun ckS _ =>
          ih' _ (m + 1) _ hlt (h0_step ckS).1
      · have hrun_L := fun c_chall => hop2Recv_run_of_succ_eq_made_some P Dh encPt encT decT hX
          (hop2HybPrf k (r_L, c_chall)) m g c rc st msg T sc ckR hidx heq htry hfind
          hdec hT hsc hQ0 hmade
        simp only [hrun_L, hrun_R, simulateQ_pure, StateT.run_pure, map_eq_bind_pure_comp,
          Function.comp_apply, bind_assoc, pure_bind]
        rw [evalDist_bind_unif_swap ($ᵗ BitVec 256)]
        refine bind_evalDist_true_le_of_support ($ᵗ BitVec 256) _ _ ε fun c_chall _ => ?_
        obtain ⟨h0_next, hlazy_next⟩ := h0_step c_chall; subst heq
        exact hph1 c_chall _ _
          (hop2Phase1Rel_of_phase0_self (m + 1) _ h0_next (fun Q' => hlazy_next (m + 1 + 1) (by omega) Q'))
    · rcases hpost.toIsDeliverOrInjectPost with ⟨r_rec, rfl⟩ | hpost_inj
      · exact absurd (.inl ⟨r_rec, rfl⟩) hcomm
      · have hnc : ¬ (¬ (qep + 1 < g.epoch + 1) ∧
            st.1.trivial 3 ⟨Q.other, g.epoch + 1, msg.counter.toNat + 1⟩ = true) :=
          fun h => hcomm (.inr ⟨hpost_inj, h.1, h.2⟩)
        set o0 := hop2CreateOutChain P ℓ (m + 1) (Dh.dh rc T) g msg sc rc ckR 0
        have hnc_aux : (hop2InjectPost P qep s Q c g o0 st).2.2 =
            { st.2 with bad := st.2.bad || hop2BadAt P s g c } := by
          dsimp only [o0]; rw [ho_some 0]; dsimp only [hop2InjectPost]
          by_cases hqep : qep + 1 < g.epoch + 1
          · simp [hqep]
          · have htrivF : st.1.trivial 3 ⟨Q.other, g.epoch + 1, msg.counter.toNat + 1⟩ = false := by
              cases h : st.1.trivial 3 ⟨Q.other, g.epoch + 1, msg.counter.toNat + 1⟩ with
              | false => rfl
              | true => exact absurd ⟨hqep, h⟩ hnc
            simp [hqep, htrivF]
        have hinv0 : Hop2FullInv P decT encT (hop2InjectPost P qep s Q c g o0 st).2 := by
          simpa only [hpost_inj] using hpost.preserves_hop2FullInv (tbl := []) h0.inv
            ((o0, st), []) (hsupp_R 0)
        simp only [hpost_inj]
        exact hConstStep (hop2InjectPost P qep s Q c g) o0
          (fun ckS => by
            dsimp only [o0]; rw [ho_some ckS, ho_some 0]
            exact hop2InjectPost_eq_of_not_commit P qep s Q c g _ _ _ _ _ _ _ st hnc)
          ⟨hinv0,
           (by rw [congrArg Hop2Aux.idx hnc_aux]; exact h0.idx_pm),
           (by rw [congrArg Hop2Aux.idx hnc_aux]; exact h0.idx_pm1),
           (by rw [congrArg Hop2Aux.made hnc_aux]; exact h0.made_gt),
           (by rw [congrArg Hop2Aux.lazy hnc_aux]; exact h0.lazy_gt)⟩

private theorem evalDist_runHop2Cfg_phase0_recvWithPost_le
    (hX : X25519RealizesDh P.C Dh encPt encT) (hdec : ∀ T, decT (encT T) = some T)
    {s : BitVec 256} {k m : ℕ} (hm : m < k) (r_L : Ratchet.RootKey) {st : Hop2State Pt ℓ}
    (h0 : Hop2Phase0Inv P decT encT m st)
    (tr_next : Option (SM.RecvResult (CBC.Plain ℓ)) → Tr) (Q : Party) (c : Bytes)
    (post : Hop2Out Pt ℓ → Hop2State Pt ℓ → Option (SM.RecvResult (CBC.Plain ℓ)) × Hop2State Pt ℓ)
    (hpost : IsDeliverInTransitOrInjectPost (Pt := Pt) P qep s Q c st.1 post)
    (k_oa : Option (SM.RecvResult (CBC.Plain ℓ)) → OracleComp (AdSpec ℓ) Bool) (d ε : ℝ≥0∞)
    (hd : d + (5 : ℝ≥0∞) * hop2CreateCollUnit Dh ≤ ε)
    (hph1 : ∀ c_chall r st', Hop2Phase1Rel P decT encT k st' [] st' →
      𝒟[runHop2Cfg cfg Dh s (hop2HybPrf k (r_L, c_chall)) (k_oa r) st' (tr_next r) []] {true} ≤
      𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun u_chall =>
          runHop2Cfg cfg Dh s (hop2HybPrg P encPt (k + 1) u_chall)
            (k_oa r) st' (tr_next r) []] {true} + d)
    (ih' : ∀ r m' st', m' < k → Hop2Phase0Inv P decT encT m' st' →
      𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun c_chall =>
          runHop2Cfg cfg Dh s (hop2HybPrf k (r_L, c_chall)) (k_oa r) st' (tr_next r) []] {true} ≤
      𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun u_chall =>
          runHop2Cfg cfg Dh s (hop2HybPrg P encPt (k + 1) u_chall)
            (k_oa r) st' (tr_next r) []] {true} + d) :
    𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun c_chall => (do
      let z ← (simulateQ (lazyImpl (Pt := Pt)) (do
        let rc ← hop2Unif (Pt := Pt)
        let res ← (hop2Recv P Dh encT decT (hop2HybPrf k (r_L, c_chall)) (st.1.st Q) c rc).run st
        return post res.1 res.2)).run []
      runHop2Cfg cfg Dh s (hop2HybPrf k (r_L, c_chall)) (k_oa z.1.1) z.1.2 (tr_next z.1.1) z.2)] {true} ≤
    𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun u_chall => (do
      let z ← (simulateQ (lazyImpl (Pt := Pt)) (do
        let rc ← hop2Unif (Pt := Pt)
        let res ← (hop2Recv P Dh encT decT (hop2HybPrg P encPt (k + 1) u_chall)
          (st.1.st Q) c rc).run st
        return post res.1 res.2)).run []
      runHop2Cfg cfg Dh s (hop2HybPrg P encPt (k + 1) u_chall)
        (k_oa z.1.1) z.1.2 (tr_next z.1.1) z.2)] {true} + ε := by
  simp only [simulateQ_bind, StateT.run_bind, simulateQ_lazyImpl_hop2Unif,
    stateT_lift_probComp_run, bind_assoc, pure_bind, simulateQ_pure, StateT.run_pure]
  refine bind_unif_swap_evalDist_true_le_of_good_rc P Dh encPt decT encT hX hdec st Q _ _ d ε hd
    fun rc hgood_rc => ?_
  have hpost_rc := hpost.withGoodRc hgood_rc
  have hNone := fun (Q' : Party)
      (hpost' : IsGoodDeliverOrInjectPost (Pt := Pt) P qep s Q' c rc st post)
      (hidx : st.2.idx (st.1.st Q').party = none) =>
    evalDist_runHop2Cfg_phase0_of_pure_recv cfg hm r_L h0 tr_next Q' c rc _ post hpost'
      (fun c_chall => hop2Recv_run_of_idx_none P Dh encT decT (hop2HybPrf k (r_L, c_chall)) _ c rc st hidx)
      (fun u_chall => hop2Recv_run_of_idx_none P Dh encT decT (hop2HybPrg P encPt (k + 1) u_chall) _ c rc st hidx)
      (fun x hx => by simp only [Option.mem_def, Option.map_eq_some_iff] at hx; rcases hx with ⟨_, _, rfl⟩; exact .inl rfl)
      k_oa d ih'
  have hNonDh := fun (Q' : Party) (j : ℕ)
      (hpost' : IsGoodDeliverOrInjectPost (Pt := Pt) P qep s Q' c rc st post)
      (hidx : st.2.idx (st.1.st Q').party = some j)
      (hdh : ¬ ∃ msg T sc, SignalMessage.tryFrom P.codec c = .ok msg ∧
        ((st.1.st Q').session.receiverChains.findIdx? (·.senderRatchetKey == msg.senderRatchetKey)).isNone = true ∧
        decT msg.senderRatchetKey = some T ∧ ¬ (T = 0 ∨ encT T ≠ msg.senderRatchetKey) ∧
        (st.1.st Q').session.senderChain = some sc ∧ Dh.dh (st.2.coins (st.1.st Q').party) T ≠ 0) =>
    evalDist_runHop2Cfg_phase0_of_pure_recv cfg hm r_L h0 tr_next Q' c rc
      (hop2NonDhOut P ℓ (st.1.st Q') c rc) post hpost'
      (fun c_chall => hop2Recv_run_of_idx_some_non_dh P Dh encT decT (hop2HybPrf k (r_L, c_chall)) j _ c rc st hidx hdh)
      (fun u_chall => hop2Recv_run_of_idx_some_non_dh P Dh encT decT (hop2HybPrg P encPt (k + 1) u_chall) j _ c rc st hidx hdh)
      (fun x hx => .inl (hop2NonDhOut_snd_none P _ c rc x hx)) k_oa d ih'
  rcases party_eq_partyOfParity_or_succ m Q with rfl | rfl
  · set Q0 := partyOfParity m; set g := st.1.st Q0; have hp : g.party = Q0 := h0.inv.party_eq Q0
    rcases h0.idx_pm with hnone | hsome
    · exact hNone Q0 hpost_rc (by rw [hp]; exact hnone)
    · have hidx : st.2.idx g.party = some m := by rw [hp]; exact hsome
      by_cases hdh : ∃ msg T sc, SignalMessage.tryFrom P.codec c = .ok msg ∧
          (g.session.receiverChains.findIdx? (·.senderRatchetKey == msg.senderRatchetKey)).isNone = true ∧
          decT msg.senderRatchetKey = some T ∧ ¬ (T = 0 ∨ encT T ≠ msg.senderRatchetKey) ∧
          g.session.senderChain = some sc ∧ Dh.dh (st.2.coins g.party) T ≠ 0
      · rcases hdh with ⟨msg, T, sc, htry, hfind, hdec_T, hT, hsc, hQ0⟩
        cases hmade : st.2.made.lookup (m, Dh.dh (st.2.coins g.party) T) with
        | none =>
          exact evalDist_runHop2Cfg_phase0_of_lazy cfg hm (Nat.le_succ m) r_L h0 tr_next Q0 c rc
            msg T sc hidx htry hfind hdec_T hT hsc hQ0 hmade post hpost_rc k_oa d ih'
        | some ckR =>
          exact evalDist_runHop2Cfg_phase0_of_create_pm cfg hX hm r_L h0 tr_next c rc msg T sc ckR
            hidx htry hfind hdec_T hT hsc hQ0 hmade post hpost_rc k_oa d hph1 ih'
      · exact hNonDh Q0 m hpost_rc hidx hdh
  · set Q1 := partyOfParity (m + 1); set g := st.1.st Q1; have hp : g.party = Q1 := h0.inv.party_eq Q1
    rcases h0.idx_pm1 with hnone | hsome
    · exact hNone Q1 hpost_rc (by rw [hp]; exact hnone)
    · have hidx : st.2.idx g.party = some (m + 1) := by rw [hp]; exact hsome
      by_cases hdh : ∃ msg T sc, SignalMessage.tryFrom P.codec c = .ok msg ∧
          (g.session.receiverChains.findIdx? (·.senderRatchetKey == msg.senderRatchetKey)).isNone = true ∧
          decT msg.senderRatchetKey = some T ∧ ¬ (T = 0 ∨ encT T ≠ msg.senderRatchetKey) ∧
          g.session.senderChain = some sc ∧ Dh.dh (st.2.coins g.party) T ≠ 0
      · rcases hdh with ⟨msg, T, sc, htry, hfind, hdec_T, hT, hsc, hQ0⟩
        exact evalDist_runHop2Cfg_phase0_of_lazy cfg hm (le_refl (m + 1)) r_L h0 tr_next Q1 c rc
          msg T sc hidx htry hfind hdec_T hT hsc hQ0 (h0.made_gt (m + 1) (Nat.lt_succ_self m) _)
          post hpost_rc k_oa d ih'
      · exact hNonDh Q1 (m + 1) hpost_rc hidx hdh

end Phase0Steps

theorem evalDist_runHop2Cfg_phase0_le {Tr : Type} {ℓ : ℕ} {P : Params Bytes PQC}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {qep : ℕ}
    (cfg : Hop2RunCfg Pt PQC Tr ℓ P decT encT qep)
    (hcodec : P.codec = protoSignalCodec) (hL : LengthsOk P ℓ)
    (hX : X25519RealizesDh P.C Dh encPt encT) (hdec : ∀ T, decT (encT T) = some T)
    (s : BitVec 256) (k : ℕ) (r_L : Ratchet.RootKey)
    (hph2 : ∀ c_chall, Hop2CfgPhase2Bound cfg Dh encPt s k (r_L, c_chall))
    (oa : OracleComp (AdSpec ℓ) Bool) (rem : ℕ) (hq : SM.MakesAtMostQueries oa rem)
    (m : ℕ) (hm : m < k) (st : Hop2State Pt ℓ) (tr : Tr) (h0 : Hop2Phase0Inv P decT encT m st) :
    𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun c_chall =>
        runHop2Cfg cfg Dh s (hop2HybPrf k (r_L, c_chall)) oa st tr []] {true} ≤
      𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun u_chall =>
        runHop2Cfg cfg Dh s (hop2HybPrg P encPt (k + 1) u_chall) oa st tr []] {true} +
      ((6 * rem : ℕ) : ℝ≥0∞) * hop2CreateCollUnit Dh := by
  induction oa using OracleComp.inductionOn generalizing rem m st tr with
  | pure a => simp only [runHop2Cfg_pure, evalDist_unif_bind_const]; exact le_self_add
  | query_bind t k_oa ih =>
    rw [SM.MakesAtMostQueries, isQueryBoundP_query_bind_iff] at hq
    simp only [runHop2Cfg_bind_query]
    have hrem : 0 < rem → ((6 * (rem - 1) : ℕ) : ℝ≥0∞) * hop2CreateCollUnit Dh +
        (5 : ℝ≥0∞) * hop2CreateCollUnit Dh ≤ ((6 * rem : ℕ) : ℝ≥0∞) * hop2CreateCollUnit Dh := fun _ => by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast (by omega : 6 * (rem - 1) + 5 ≤ 6 * rem)) zero_le
    rcases t with u_q | ((((y_tr | y_ch) | ⟨Q, c⟩) | ⟨Q, c⟩) | y_corr)
    · simp only [runHop2Cfg_unif]
      exact bind_unif_swap_evalDist_true_le _ _ _ _ fun a _ =>
        ih a rem (by simpa [SM.MakesAtMostQueries] using hq.2 a) m hm st tr h0
    · have hq0 : 0 < rem := hq.1.resolve_left (by simp)
      simp only [runHop2Cfg_transmit]
      exact bind_unif_swap_evalDist_true_le _ _ _ _ fun r hr =>
        (ih r.1.1 (rem - 1) (by simpa [SM.MakesAtMostQueries] using hq.2 r.1.1) m hm
          (r.1.2, st.2) r.2 (h0.of_st1_step r.1.2 (cfg.transmitStep_support_hop2FullInv hcodec hL
            Dh encPt hX hdec y_tr st tr h0.inv r hr))).trans (add_le_add le_rfl (le_self_add.trans (hrem hq0)))
    · have hq0 : 0 < rem := hq.1.resolve_left (by simp)
      simp only [runHop2Cfg_chall]
      exact bind_unif_swap_evalDist_true_le _ _ _ _ fun r hr =>
        (ih r.1.1 (rem - 1) (by simpa [SM.MakesAtMostQueries] using hq.2 r.1.1) m hm
          (r.1.2, st.2) r.2 (h0.of_st1_step r.1.2 (cfg.challStep_support_hop2FullInv hcodec hL
            Dh encPt hX hdec y_ch st tr h0.inv r hr))).trans (add_le_add le_rfl (le_self_add.trans (hrem hq0)))
    · have hq0 : 0 < rem := hq.1.resolve_left (by simp)
      have hd := hrem hq0; simp only [runHop2Cfg_deliver]
      by_cases hw : st.1.win = true
      · simp only [hop2Deliver, StateT.run_bind, StateT.run_get, pure_bind, hw, ↓reduceIte,
          StateT.run_pure, simulateQ_pure]
        exact (ih none (rem - 1) (by simpa [SM.MakesAtMostQueries] using hq.2 none) m hm st _ h0).trans
          (add_le_add le_rfl (le_self_add.trans hd))
      · have hwF := Bool.eq_false_iff.mpr hw
        cases hin : st.1.inTransit Q.other c with
        | none =>
          simp only [hop2Deliver, StateT.run_bind, StateT.run_get, pure_bind, hwF, Bool.false_eq_true,
            ↓reduceIte, hin, StateT.run_pure, simulateQ_pure]
          exact (ih none (rem - 1) (by simpa [SM.MakesAtMostQueries] using hq.2 none) m hm st _ h0).trans
            (add_le_add le_rfl (le_self_add.trans hd))
        | some r_rec =>
          simp only [hop2Deliver_run_eq_post P Dh encT decT s _ Q c st r_rec hwF hin]
          exact evalDist_runHop2Cfg_phase0_recvWithPost_le cfg hX hdec hm r_L h0
            (cfg.onDeliver tr (Q, c)) Q c _ (.inl ⟨r_rec, hin, rfl⟩) k_oa
            (((6 * (rem - 1) : ℕ) : ℝ≥0∞) * hop2CreateCollUnit Dh) _ hd
            (fun c_chall r st' hrel1 => by
              simpa only [List.length_nil, add_zero] using evalDist_runHop2Cfg_phase1_le cfg hcodec
                hL hX hdec s k (r_L, c_chall) (hph2 c_chall) (k_oa r) (rem - 1)
                (by simpa [SM.MakesAtMostQueries] using hq.2 r) st' _ [] st' hrel1)
            (fun r m' st' hm' h0' => ih r (rem - 1)
              (by simpa [SM.MakesAtMostQueries] using hq.2 r) m' hm' st' _ h0')
    · have hq0 : 0 < rem := hq.1.resolve_left (by simp)
      have hd := hrem hq0; simp only [runHop2Cfg_inject]
      by_cases hg : (st.1.win || (st.1.inTransit Q.other c).isSome || !(st.1.safeInj 3) ||
          !(ratchetKeyAdmissible protoSignalCodec decT encT c)) = true
      · simp only [hop2Inject, StateT.run_bind, StateT.run_get, pure_bind, hg, ↓reduceIte,
          StateT.run_pure, simulateQ_pure]
        exact (ih none (rem - 1) (by simpa [SM.MakesAtMostQueries] using hq.2 none) m hm st tr h0).trans
          (add_le_add le_rfl (le_self_add.trans hd))
      · simp only [hop2Inject_run_eq_post P Dh encT decT qep s _ Q c st (Bool.eq_false_iff.mpr hg)]
        exact evalDist_runHop2Cfg_phase0_recvWithPost_le cfg hX hdec hm r_L h0
          (fun _ => tr) Q c _ (.inr rfl) k_oa
          (((6 * (rem - 1) : ℕ) : ℝ≥0∞) * hop2CreateCollUnit Dh) _ hd
          (fun c_chall r st' hrel1 => by
            simpa only [List.length_nil, add_zero] using evalDist_runHop2Cfg_phase1_le cfg hcodec
              hL hX hdec s k (r_L, c_chall) (hph2 c_chall) (k_oa r) (rem - 1)
              (by simpa [SM.MakesAtMostQueries] using hq.2 r) st' tr [] st' hrel1)
          (fun r m' st' hm' h0' => ih r (rem - 1)
            (by simpa [SM.MakesAtMostQueries] using hq.2 r) m' hm' st' tr h0')
    · have hq0 : 0 < rem := hq.1.resolve_left (by simp)
      simp only [runHop2Cfg_corr]
      exact bind_unif_swap_evalDist_true_le _ _ _ _ fun r hr =>
        (ih r.1 (rem - 1) (by simpa [SM.MakesAtMostQueries] using hq.2 r.1) m hm
          (r.2, st.2) tr (h0.of_st1_step r.2 (corrR_support_hop2FullInv P decT encT y_corr st h0.inv r hr))).trans
          (add_le_add le_rfl (le_self_add.trans (hrem hq0)))

theorem stateT_run'_lift_bind {S α β : Type} (p : ProbComp α) (f : α → StateT S ProbComp β) (s : S) :
    (do let x ← (StateT.lift p : StateT S ProbComp α); f x).run' s = (do let x ← p; (f x).run' s) := by
  change (Prod.fst <$> (do let x ← (StateT.lift p : StateT S ProbComp α); f x).run s) =
    (do let x ← p; Prod.fst <$> (f x).run s)
  rw [StateT.run_bind, stateT_lift_probComp_run]; simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind]

/-- Shared 6-sample initial prefix `(b, ck0, x, alice, pqr, u1)` for Hop-2 games. -/
@[expose] def sampleHop2Init
    (f : Bool → BitVec 256 → BitVec 256 → BitVec 256 → BitVec 256 → BitVec 256 → ProbComp Bool) :
    ProbComp Bool := do
  let b ← ($ᵗ Bool : ProbComp Bool)
  let ck0 ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))
  let x ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))
  let alice ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))
  let pqr ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))
  let u1 ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))
  f b ck0 x alice pqr u1

theorem sampleHop2Init_congr
    {f g : Bool → BitVec 256 → BitVec 256 → BitVec 256 → BitVec 256 → BitVec 256 → ProbComp Bool}
    (h : ∀ b ck0 x alice pqr u1, f b ck0 x alice pqr u1 = g b ck0 x alice pqr u1) :
    sampleHop2Init f = sampleHop2Init g := by
  unfold sampleHop2Init
  exact bind_congr fun _ => bind_congr fun _ => bind_congr fun _ =>
    bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => h _ _ _ _ _ _

omit [SampleableType Pt] in
theorem simulateQ_lazyImpl_hop2Prefix
    (body : Bool → BitVec 256 → BitVec 256 → BitVec 256 → BitVec 256 → BitVec 256 → Hop2Comp Pt Bool) :
    (simulateQ (lazyImpl (Pt := Pt)) (do
      let b ← (liftM ($ᵗ Bool : ProbComp Bool) : Hop2Comp Pt Bool)
      let ck0 ← hop2Unif (Pt := Pt); let x ← hop2Unif (Pt := Pt)
      let alice ← hop2Unif (Pt := Pt); let pqr ← hop2Unif (Pt := Pt)
      let u1 ← hop2Unif (Pt := Pt); body b ck0 x alice pqr u1)).run' [] =
    sampleHop2Init fun b ck0 x alice pqr u1 =>
      (simulateQ (lazyImpl (Pt := Pt)) (body b ck0 x alice pqr u1)).run' [] := by
  unfold sampleHop2Init
  rw [simulateQ_bind, simulateQ_lazyImpl_liftM, stateT_run'_lift_bind]; refine bind_congr fun _ => ?_
  repeat (rw [simulateQ_bind, simulateQ_lazyImpl_hop2Unif, stateT_run'_lift_bind]; refine bind_congr fun _ => ?_)
  rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem simulateQ_pureStepImpl_hop2Prefix (f : Pt → BitVec 256)
    (body : Bool → BitVec 256 → BitVec 256 → BitVec 256 → BitVec 256 → BitVec 256 → Hop2Comp Pt Bool) :
    simulateQ (pureStepImpl f) (do
      let b ← (liftM ($ᵗ Bool : ProbComp Bool) : Hop2Comp Pt Bool)
      let ck0 ← hop2Unif (Pt := Pt); let x ← hop2Unif (Pt := Pt)
      let alice ← hop2Unif (Pt := Pt); let pqr ← hop2Unif (Pt := Pt)
      let u1 ← hop2Unif (Pt := Pt); body b ck0 x alice pqr u1) =
    sampleHop2Init fun b ck0 x alice pqr u1 => simulateQ (pureStepImpl f) (body b ck0 x alice pqr u1) := by
  unfold sampleHop2Init
  rw [simulateQ_bind, simulateQ_pureStepImpl_liftM]; refine bind_congr fun _ => ?_
  repeat (rw [simulateQ_bind, simulateQ_pureStepImpl_hop2Unif]; refine bind_congr fun _ => ?_)
  rfl

theorem evalDist_unif_bind6_swap
    (f : BitVec 256 → Bool → BitVec 256 → BitVec 256 → BitVec 256 → BitVec 256 → BitVec 256 → ProbComp Bool) :
    𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun u => sampleHop2Init (f u)] {true} =
      𝒟[sampleHop2Init fun b ck0 x alice pqr u1 =>
          ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun u => f u b ck0 x alice pqr u1] {true} := by
  unfold sampleHop2Init
  rw [OracleComp.evalDist_bind_bind_swap ($ᵗ BitVec 256) ($ᵗ Bool)]
  refine bind_evalDist_true_eq ($ᵗ Bool) _ _ fun _ => ?_
  repeat (rw [OracleComp.evalDist_bind_bind_swap ($ᵗ BitVec 256) ($ᵗ BitVec 256)]
          try refine bind_evalDist_true_eq ($ᵗ BitVec 256) _ _ fun _ => ?_)

/-- Generic Hop-2 PRF-to-PRG hybrid step `k → k + 1` for any `Hop2RunCfg`. -/
theorem evalDist_hop2Cfg_prf_le_prg_succ {Tr : Type} {ℓ : ℕ} {P : Params Bytes PQC}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {qep : ℕ}
    (cfg : Hop2RunCfg Pt PQC Tr ℓ P decT encT qep)
    (hcodec : P.codec = protoSignalCodec) (hL : LengthsOk P ℓ)
    (hX : X25519RealizesDh P.C Dh encPt encT) (hdec : ∀ T, decT (encT T) = some T)
    (hz : ∀ x, Dh.dh x 0 = 0) (q : ℕ) (s : BitVec 256) (k : ℕ)
    (tr₀ : BitVec 256 → Tr)
    (A : SM.Adversary (GhostState Bytes) (CBC.Plain ℓ) PQC Bytes) (hq : SM.MakesAtMostQueries A q) :
    𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun r =>
      ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun c_chall =>
      sampleHop2Init fun b ck0 x alice pqr u1 =>
        runHop2Cfg cfg Dh s (hop2HybPrf k (r, c_chall)) A
          (hop2InitState P Dh b ck0 x alice pqr (if k = 0 then c_chall else u1)) (tr₀ pqr) []] {true} ≤
    𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun u_chall =>
      sampleHop2Init fun b ck0 x alice pqr u1 =>
        runHop2Cfg cfg Dh s (hop2HybPrg P encPt (k + 1) u_chall) A
          (hop2InitState P Dh b ck0 x alice pqr u1) (tr₀ pqr) []] {true} +
      ((6 * q : ℕ) : ℝ≥0∞) * hop2CreateCollUnit Dh := by
  have hph2 : ∀ rc_L, Hop2CfgPhase2Bound cfg Dh encPt s k rc_L :=
    fun rc_L u_chall Q_create oa rem hq_oa sL tr' tL sR hrel hwin =>
      evalDist_runHop2Cfg_phase2_le_createColl cfg hcodec hL hX hdec hz s k rc_L
        u_chall Q_create oa rem hq_oa sL tr' tL sR hrel hwin
  refine bind_le_of_support ($ᵗ BitVec 256) _ (measurableSet_singleton _) fun r _ => ?_
  rw [evalDist_unif_bind6_swap, evalDist_unif_bind6_swap]; unfold sampleHop2Init
  refine bind_evalDist_true_le_of_support ($ᵗ Bool) _ _ _ fun b _ =>
    bind_evalDist_true_le_of_support ($ᵗ BitVec 256) _ _ _ fun ck0 _ =>
    bind_evalDist_true_le_of_support ($ᵗ BitVec 256) _ _ _ fun x _ =>
    bind_evalDist_true_le_of_support ($ᵗ BitVec 256) _ _ _ fun alice _ =>
    bind_evalDist_true_le_of_support ($ᵗ BitVec 256) _ _ _ fun pqr _ => ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp only [↓reduceIte, evalDist_unif_bind_const]
    refine bind_evalDist_true_le_of_support ($ᵗ BitVec 256) _ _ _ fun ck1 _ => ?_
    have h0 := hop2Phase0Inv_init (ℓ := ℓ) P Dh decT encT b ck0 x alice pqr ck1
    simpa only [List.length_nil, add_zero] using evalDist_runHop2Cfg_phase1_le cfg hcodec hL hX hdec
      s 0 (r, ck1) (hph2 (r, ck1)) A q hq _ (tr₀ pqr) [] _
      (hop2Phase1Rel_of_phase0_self 0 _ h0 (fun _ => rfl))
  · refine bind_evalDist_true_le_of_support ($ᵗ BitVec 256) _ _ _ fun u1 _ => ?_
    simp only [Nat.ne_of_gt hk_pos, ↓reduceIte]
    exact evalDist_runHop2Cfg_phase0_le cfg hcodec hL hX hdec s k r (fun c_chall => hph2 (r, c_chall))
      A q hq 0 hk_pos _ (tr₀ pqr) (hop2Phase0Inv_init (ℓ := ℓ) P Dh decT encT b ck0 x alice pqr u1)

theorem evalDist_hop2PrfRedK_true_le_hop2PrgRedK_succ {ℓ : ℕ}
    (P : Params Bytes PQC) (hcodec : P.codec = protoSignalCodec) (hL : LengthsOk P ℓ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt)
    (hX : X25519RealizesDh P.C Dh encPt encT) (hdec : ∀ T, decT (encT T) = some T)
    (hz : ∀ x, Dh.dh x 0 = 0) (qep q : ℕ) (s : BitVec 256) (k : ℕ)
    (A : SM.Adversary (GhostState Bytes) (CBC.Plain ℓ) PQC Bytes) (hq : SM.MakesAtMostQueries A q) :
    𝒟[(extractPRF P.C.F encPt).branch true (hop2PrfRedK P ℓ Dh encT decT qep s k A)] {true} ≤
      𝒟[(Ratchet.expandPRG P.C.F).prgRealExperiment
        (hop2PrgRedK P ℓ Dh encPt encT decT qep s (k + 1) A)] {true} +
        ((6 * q : ℕ) : ℝ≥0∞) * hop2CreateCollUnit Dh := by
  have hunf_prf : (simulateQ (lazyImpl (Pt := Pt)) (hop2PrfRedK P ℓ Dh encT decT qep s k A)).run' [] =
      (($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun r =>
        ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun c_chall =>
        sampleHop2Init fun b ck0 x alice pqr u1 =>
          runHop2Cfg (plainRunCfg P decT encT qep) Dh s (hop2HybPrf k (r, c_chall)) A
            (hop2InitState P Dh b ck0 x alice pqr (if k = 0 then c_chall else u1)) () []) := by
    unfold hop2PrfRedK hop2Game
    rw [simulateQ_bind, simulateQ_lazyImpl_hop2Unif, stateT_run'_lift_bind]; refine bind_congr fun _ => ?_
    rw [simulateQ_bind, simulateQ_lazyImpl_hop2Unif, stateT_run'_lift_bind]; refine bind_congr fun _ => ?_
    rw [simulateQ_lazyImpl_hop2Prefix]
    exact sampleHop2Init_congr fun _ _ _ _ _ _ => runHop2_eq_runHop2Cfg Dh s _ A _ []
  have hunf_prg : (Ratchet.expandPRG P.C.F).prgRealExperiment
      (hop2PrgRedK P ℓ Dh encPt encT decT qep s (k + 1) A) =
      (($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun u_chall =>
        sampleHop2Init fun b ck0 x alice pqr u1 =>
          runHop2Cfg (plainRunCfg P decT encT qep) Dh s (hop2HybPrg P encPt (k + 1) u_chall) A
            (hop2InitState P Dh b ck0 x alice pqr u1) () []) := by
    unfold PRGScheme.prgRealExperiment hop2PrgRedK; refine bind_congr fun u_chall => ?_
    change simulateQ (pureStepImpl _) (hop2Game P ℓ Dh encT decT qep s (pureStepHyb (k + 1) _ _) A) = _
    unfold hop2Game; rw [simulateQ_pureStepImpl_hop2Prefix]
    refine sampleHop2Init_congr fun _ _ _ _ _ _ => ?_
    rw [simulateQ_bind]; simp only [simulateQ_pure]
    exact (simulateQ_prfReal_hop2Impl_eq_runHop2 P Dh encT decT qep s (k + 1) _ _ A _).trans
      (runHop2_eq_runHop2Cfg Dh s _ A _ [])
  rw [evalDist_branch_true_eq_lazyImpl, hunf_prf, hunf_prg]
  exact evalDist_hop2Cfg_prf_le_prg_succ (plainRunCfg P decT encT qep) hcodec hL hX hdec hz q s k
    (fun _ => ()) A hq

end Phase0

/-! ## Reference Receive Steps, Parameterized SPK Oracle, and `SpkRefInv` -/

section HInit

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
variable {PQC : Type} [SampleableType PQC]

open CryptoGames.LibsignalSM.Proofs.Refinement

local notation "AdSpec" ℓ:arg =>
  unifSpec + SM.spec (GhostState Bytes) (CBC.Plain ℓ) PQC Bytes
local notation "CfgR" ℓ:arg decT:arg encT:arg =>
  configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg := CBC.Plain ℓ) decT encT

theorem evalDist_apply_eq_beq (mx : ProbComp Bool) (v : Bool) :
    𝒟[mx] {v} = 𝒟[(· == v) <$> mx] {true} := by
  rw [map_eq_bind_pure_comp, evalDist_bind_of_discrete,
    MeasureTheory.Measure.bind_apply (MeasurableSet.singleton true) Measurable.of_discrete.aemeasurable]
  rw [← MeasureTheory.lintegral_indicator_one MeasurableSet.of_discrete]
  exact MeasureTheory.lintegral_congr fun b => by cases b <;> cases v <;> simp

theorem bind_evalDist_true_le_add_two_of_support {α : Type} (mx : ProbComp α)
    (f g h : α → ProbComp Bool) (d : ℝ≥0∞)
    (hle : ∀ a ∈ support mx, 𝒟[f a] {true} ≤ 𝒟[g a] {true} + 𝒟[h a] {true} + d) :
    𝒟[mx >>= f] {true} ≤ 𝒟[mx >>= g] {true} + 𝒟[mx >>= h] {true} + d := by
  induction mx using OracleComp.inductionOn with
  | pure a => simpa only [pure_bind] using hle a (by simp)
  | query_bind t k ih =>
    have h1 : ∀ (m : unifSpec.Range t → ProbComp Bool),
        𝒟[(OracleSpec.query (spec := unifSpec) t : ProbComp _) >>= m] {true} =
          ∫⁻ u, 𝒟[m u] {true} ∂𝒟[(OracleSpec.query (spec := unifSpec) t : ProbComp _)] := fun m => by
      rw [evalDist_bind_of_discrete,
        MeasureTheory.Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable]
    rw [bind_assoc, bind_assoc, bind_assoc, h1, h1, h1,
      show d = ∫⁻ _u, d ∂𝒟[(OracleSpec.query (spec := unifSpec) t : ProbComp _)] by
        rw [MeasureTheory.lintegral_const, evalDist_apply_univ_eq_one, mul_one],
      ← MeasureTheory.lintegral_add_left Measurable.of_discrete,
      ← MeasureTheory.lintegral_add_right _ Measurable.of_discrete]
    exact MeasureTheory.lintegral_mono fun u =>
      ih u fun a ha => hle a (MonadAttach.mem_support_bind.mpr ⟨u, by simp, ha⟩)

theorem isAliceSpkQuery_prob_le_hop2GuessUnit (P : Params Bytes PQC)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (decT : PublicKey → Option Pt)
    (encT : Pt → PublicKey) (hX : X25519RealizesDh P.C Dh encPt encT)
    (hdec : ∀ T, decT (encT T) = some T) (Q : Party) (gA : GhostState Bytes) (c : Bytes) :
    𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun x =>
        pure (isAliceSpkQuery P (KeyPair.generate P.C x).publicKey Q gA c)] {true} ≤
      hop2GuessUnit Dh := by
  unfold isAliceSpkQuery
  by_cases hQA : (Q == .A && decide (0 ∈ gA.chainEpochs)) = true
  · simp only [hQA, Bool.true_and]
    cases SignalMessage.tryFrom P.codec c with
    | error _ => dsimp only []; rw [OracleComp.evalDist_bind_const ($ᵗ BitVec 256)]; simp
    | ok msg =>
      exact generate_publicKey_eq_prob_le_hop2GuessUnit P Dh encPt decT encT hX hdec msg.senderRatchetKey
  · simp only [Bool.not_eq_true] at hQA
    simp only [hQA, Bool.false_and, OracleComp.evalDist_bind_const ($ᵗ BitVec 256)]; simp

/-- Canonical lazy-table version of `receiveSpk` using `s`. -/
@[expose] def stepReceiveSpk (P : Params Bytes PQC) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (s : BitVec 256)
    (g : GhostState Bytes) (c : Bytes) (rc : BitVec 256) (L : List (Pt × BitVec 256)) :
    ProbComp (Option (GhostState Bytes × ℕ × ℕ × CBC.Plain ℓ) × List (Pt × BitVec 256)) :=
  if g.party == .B && g.epoch == 0 then stepReceiveB0 P ℓ Dh encT decT s g c rc L
  else pure ((sessionSchemeU P ℓ).receive g c rc, L)

omit [SampleableType Pt] in
theorem receiveSpk_true_tableFor_bind {Key α : Type} (mac : MACScheme Key Pt (BitVec 256))
    (P : Params Bytes PQC) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (s : BitVec 256)
    (hker : ∀ (x : BitVec 256) (P_pt P' : Pt), Dh.dh x P_pt = Dh.dh x P' ↔ Dh.dh s P_pt = Dh.dh s P')
    (key : Key) (x : BitVec 256) (g : GhostState Bytes) (c : Bytes) (rc : BitVec 256)
    (L : List (Pt × BitVec 256))
    (F : Option (GhostState Bytes × ℕ × ℕ × CBC.Plain ℓ) × PRFState Key Pt (BitVec 256) → ProbComp α) :
    ((simulateQ (prfOracleImpl mac) (receiveSpk P ℓ Dh encT decT x g c rc)).run
        ⟨key, true, tableFor Dh x L⟩ >>= F) =
      (stepReceiveSpk P ℓ Dh encT decT s g c rc L >>= fun r =>
        F (r.1, ⟨key, true, tableFor Dh x r.2⟩)) := by
  unfold receiveSpk stepReceiveSpk
  by_cases hB0 : (g.party == .B && g.epoch == 0) = true
  · simp only [hB0, ↓reduceIte]; rw [receiveB0_eq_bind_receiveB0Post]; unfold stepReceiveB0
    cases SignalMessage.tryFrom P.codec c with
    | error _ => simp [StateT.run_pure]
    | ok msg =>
      dsimp only []; cases decT msg.senderRatchetKey with
      | none => simp [StateT.run_pure]
      | some T =>
        dsimp only []
        by_cases hcond : T = 0 ∨ encT T ≠ msg.senderRatchetKey
        · simp [hcond, StateT.run_pure]
        · simp only [hcond, ↓reduceIte, simulateQ_bind, simulateQ_prfOracleImpl_evalQuery,
            simulateQ_pure, StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind]
          rw [prfEval_true_tableFor_bind mac Dh s hker key x T L]
  · simp [hB0, StateT.run_pure]

theorem receiveB0Post_patchBobSpk (P : Params Bytes PQC) (ℓ : ℕ) (kp : KeyPair) (ck0 : BitVec 256)
    (g : GhostState Bytes) (msg : SignalMessage) (rc prk : BitVec 256) :
    receiveB0Post P ℓ (patchBobSpk kp ck0 g) msg rc prk = receiveB0Post P ℓ g msg rc prk := by
  unfold patchBobSpk setBobSpk receiveB0Post; by_cases h : g.epoch = 0 <;> simp [h]

omit [SampleableType Pt] in
theorem stepReceiveB0_patchBobSpk (P : Params Bytes PQC) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (s : BitVec 256) (kp : KeyPair)
    (ck0 : BitVec 256) (g : GhostState Bytes) (c : Bytes) (rc : BitVec 256)
    (L : List (Pt × BitVec 256)) :
    stepReceiveB0 P ℓ Dh encT decT s (patchBobSpk kp ck0 g) c rc L =
      stepReceiveB0 P ℓ Dh encT decT s g c rc L := by
  unfold stepReceiveB0
  cases SignalMessage.tryFrom P.codec c with
  | error _ => rfl
  | ok msg =>
    dsimp only []
    cases decT msg.senderRatchetKey with
    | none => rfl
    | some T =>
      dsimp only []; split
      · rfl
      · simp only [receiveB0Post_patchBobSpk]

omit [Zero Pt] [SampleableType Pt] in
theorem simulateQ_prfOracleImpl_liftM_bind {Key α β : Type} (mac : MACScheme Key Pt (BitVec 256))
    (oa : ProbComp α) (st_prf : PRFState Key Pt (BitVec 256))
    (F : α × PRFState Key Pt (BitVec 256) → ProbComp β) :
    ((simulateQ (prfOracleImpl mac)
        (liftM oa : OracleComp (unifSpec + prfSpec Pt (BitVec 256)) α)).run st_prf >>= F) =
    (oa >>= fun a => F (a, st_prf)) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp [StateT.run_pure]
  | query_bind t k ih =>
    change ((liftM (OracleSpec.query (spec := unifSpec) t) : ProbComp _) >>= fun u =>
        (simulateQ (prfOracleImpl mac) (liftM (k u))).run st_prf >>= F) =
      ((liftM (OracleSpec.query (spec := unifSpec) t) : ProbComp _) >>= fun u =>
        k u >>= fun a => F (a, st_prf))
    exact bind_congr fun u => ih u

/-- Reference receive step in `runSpkRefCfg`, rejecting queries hitting `spk_s` on Alice's epoch-0 chain. -/
@[expose] def stepReceiveRef (P : Params Bytes PQC) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (s : BitVec 256)
    (sRef : GameSt Bytes ℓ) (Q : Party) (c : Bytes) (rc : BitVec 256)
    (L : List (Pt × BitVec 256)) :
    ProbComp (Option (GhostState Bytes × ℕ × ℕ × CBC.Plain ℓ) × List (Pt × BitVec 256)) :=
  if (sRef.st Q).party == .B && (sRef.st Q).epoch == 0 then stepReceiveB0 P ℓ Dh encT decT s (sRef.st Q) c rc L
  else if isAliceSpkQuery P (KeyPair.generate P.C s).publicKey Q (sRef.st .A) c then pure (none, L)
  else pure ((sessionSchemeU P ℓ).receive (sRef.st Q) c rc, L)

@[simp] theorem stateT_lift_run_any {σ : Type} {m : Type → Type} [Monad m] {α : Type}
    (x : m α) (s : σ) :
    (StateT.lift x : StateT σ m α).run s = (x >>= fun a => pure (a, s)) := rfl

abbrev SpkTabCfgSt (Pt Tr : Type) (ℓ : ℕ) :=
  GameSt Bytes ℓ × List (Pt × BitVec 256) × Tr

/-- Parameterized SPK oracle implementation threading `Tr` inside `OracleComp (unifSpec + prfSpec)`. -/
@[expose] def spkOracleCfgImpl {Tr : Type} {ℓ : ℕ} {P : Params Bytes PQC}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {qep : ℕ}
    (cfg : Hop2RunCfg Pt PQC Tr ℓ P decT encT qep)
    (Dh : DHFun (BitVec 256) Pt) (z : BitVec 256) :
    QueryImpl (AdSpec ℓ)
      (StateT (GameSt Bytes ℓ) (StateT Tr (OracleComp (unifSpec + prfSpec Pt (BitVec 256)))))
  | .inl u =>
    StateT.lift (StateT.lift (OracleSpec.query (spec := unifSpec + prfSpec Pt (BitVec 256)) (.inl u)))
  | .inr (.inl (.inl (.inl (.inl x)))) =>
    StateT.mk fun st => StateT.mk fun tr =>
      (liftM (cfg.transmitStep x st tr) :
        OracleComp (unifSpec + prfSpec Pt (BitVec 256)) ((Option Bytes × GameSt Bytes ℓ) × Tr))
  | .inr (.inl (.inl (.inl (.inr x)))) =>
    StateT.mk fun st => StateT.mk fun tr =>
      (liftM (cfg.challStep x st tr) :
        OracleComp (unifSpec + prfSpec Pt (BitVec 256)) ((Option Bytes × GameSt Bytes ℓ) × Tr))
  | .inr (.inl (.inl (.inr x))) =>
    StateT.mk fun st => StateT.mk fun tr =>
      (fun rs => (rs, cfg.onDeliver tr x rs.1)) <$> (deliverSpk P ℓ Dh encT decT z x).run st
  | .inr (.inl (.inr x)) =>
    StateT.mk fun st => StateT.lift ((injectSpk P ℓ Dh encT decT qep z x).run st)
  | .inr (.inr x) =>
    StateT.mk fun st => StateT.lift ((liftSpkGameM (SM.corrR (CfgR ℓ decT encT) x)).run st)

/-- Parameterized lazy-table SPK step evaluator. -/
@[expose] def spkStepCfgImpl {Tr : Type} {ℓ : ℕ} {P : Params Bytes PQC}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {qep : ℕ}
    (cfg : Hop2RunCfg Pt PQC Tr ℓ P decT encT qep)
    (Dh : DHFun (BitVec 256) Pt) (s : BitVec 256) :
    QueryImpl (AdSpec ℓ) (StateT (SpkTabCfgSt Pt Tr ℓ) ProbComp)
  | .inl u => StateT.lift (OracleSpec.query (spec := unifSpec) u)
  | .inr (.inl (.inl (.inl (.inl x)))) =>
    StateT.mk fun ⟨st, L, tr⟩ => (fun r => (r.1.1, (r.1.2, L, r.2))) <$> cfg.transmitStep x st tr
  | .inr (.inl (.inl (.inl (.inr x)))) =>
    StateT.mk fun ⟨st, L, tr⟩ => (fun r => (r.1.1, (r.1.2, L, r.2))) <$> cfg.challStep x st tr
  | .inr (.inl (.inl (.inr ⟨Q, c⟩))) =>
    StateT.mk fun ⟨st, L, tr⟩ => do
      if st.win then return (none, (st, L, cfg.onDeliver tr (Q, c) none))
      match st.inTransit Q.other c with
      | none => return (none, (st, L, cfg.onDeliver tr (Q, c) none))
      | some r =>
        let rc ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))
        let (res, L') ← stepReceiveSpk P ℓ Dh encT decT s (st.st Q) c rc L
        match res with
        | none => return (some .rejected, (st, L', cfg.onDeliver tr (Q, c) (some .rejected)))
        | some (st', t', i', m') =>
          let o := some (.accepted t' i' (if st.chall.contains r.pos then none else some m'))
          return (o, (st.accept Q st' r.pos, L', cfg.onDeliver tr (Q, c) o))
  | .inr (.inl (.inr ⟨Q, c⟩)) =>
    StateT.mk fun ⟨st, L, tr⟩ => do
      if st.win || (st.inTransit Q.other c).isSome || !(st.safeInj 3) ||
          !(ratchetKeyAdmissible protoSignalCodec decT encT c) then
        return (none, (st, L, tr))
      let rc ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))
      let (res, L') ← stepReceiveSpk P ℓ Dh encT decT s (st.st Q) c rc L
      match res with
      | none => return (some .rejected, (st, L', tr))
      | some (st', t', i', m') =>
        if qep + 1 < t' then return (some .rejected, (st, L', tr))
        let pos : SM.Pos := ⟨Q.other, t', i'⟩
        if st.trivial 3 pos then return (some (.accepted t' i' (some m')), (st.accept Q st' pos, L', tr))
        else return (some .rejected, ({ st with win := true }, L', tr))
  | .inr (.inr Q) =>
    StateT.mk fun ⟨st, L, tr⟩ =>
      (fun r => (r.1, (r.2, L, tr))) <$> (SM.corrR (CfgR ℓ decT encT) Q).run st

omit [SampleableType Pt] in
theorem spkOracleCfgImpl_true_tableFor_step_bind {Key α Tr : Type} {ℓ : ℕ}
    {P : Params Bytes PQC} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {qep : ℕ}
    (cfg : Hop2RunCfg Pt PQC Tr ℓ P decT encT qep)
    (mac : MACScheme Key Pt (BitVec 256)) (Dh : DHFun (BitVec 256) Pt) (s : BitVec 256)
    (hker : ∀ (x : BitVec 256) (P_pt P' : Pt), Dh.dh x P_pt = Dh.dh x P' ↔ Dh.dh s P_pt = Dh.dh s P')
    (key : Key) (z : BitVec 256) (q : (AdSpec ℓ).Domain)
    (st : GameSt Bytes ℓ) (L : List (Pt × BitVec 256)) (tr : Tr)
    (F : (((AdSpec ℓ).Range q × GameSt Bytes ℓ) × Tr) × PRFState Key Pt (BitVec 256) → ProbComp α) :
    ((simulateQ (prfOracleImpl mac)
        (((spkOracleCfgImpl cfg Dh z q).run st).run tr)).run ⟨key, true, tableFor Dh z L⟩ >>= F) =
      ((spkStepCfgImpl cfg Dh s q).run (st, L, tr) >>= fun r =>
        F (((r.1, r.2.1), r.2.2.2), ⟨key, true, tableFor Dh z r.2.2.1⟩)) := by
  rcases q with u | ((((q_tr | q_ch) | ⟨Q, c⟩) | ⟨Q, c⟩) | q_corr)
  · dsimp only [spkOracleCfgImpl, spkStepCfgImpl]
    simp only [StateT.run_lift, StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind,
      simulateQ_bind]
    change ((liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _) >>= fun a =>
        (pure (a, (⟨key, true, tableFor Dh z L⟩ : PRFState Key Pt (BitVec 256))) >>= fun x =>
          (simulateQ (prfOracleImpl mac) (pure ((x.1, st), tr))).run x.2) >>= F) = _
    simp [StateT.run_pure]
  · dsimp only [spkOracleCfgImpl, spkStepCfgImpl, StateT.run_mk]
    rw [simulateQ_prfOracleImpl_liftM_bind]; simp [map_eq_bind_pure_comp, bind_assoc]
  · dsimp only [spkOracleCfgImpl, spkStepCfgImpl, StateT.run_mk]
    rw [simulateQ_prfOracleImpl_liftM_bind]; simp [map_eq_bind_pure_comp, bind_assoc]
  · dsimp only [spkOracleCfgImpl, spkStepCfgImpl, StateT.run_mk]; unfold deliverSpk
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    by_cases hw : st.win = true
    · simp [hw, StateT.run_pure]
    · simp only [hw, Bool.false_eq_true, ↓reduceIte]
      cases st.inTransit Q.other c with
      | none => simp [StateT.run_pure]
      | some r =>
        simp only [stateT_lift_run_any, map_eq_bind_pure_comp, Function.comp_apply, bind_assoc,
          pure_bind, simulateQ_bind, StateT.run_bind]
        rw [simulateQ_prfOracleImpl_liftM_bind]; refine bind_congr fun rc => ?_
        rw [receiveSpk_true_tableFor_bind mac P ℓ Dh encT decT s hker key z (st.st Q) c rc L]
        refine bind_congr fun ⟨o, L'⟩ => ?_
        cases o with
        | none => simp [StateT.run_pure]
        | some val => rcases val with ⟨st', t', i', m'⟩; simp [StateT.run_set, StateT.run_pure]
  · dsimp only [spkOracleCfgImpl, spkStepCfgImpl, StateT.run_mk]; unfold injectSpk
    simp only [StateT.run_lift, StateT.run_bind, StateT.run_get, pure_bind]
    by_cases hg : (st.win || (st.inTransit Q.other c).isSome || !(st.safeInj 3) ||
        !(ratchetKeyAdmissible protoSignalCodec decT encT c)) = true
    · simp [hg, StateT.run_pure]
    · simp only [hg, Bool.false_eq_true, ↓reduceIte, stateT_lift_run_any,
        bind_assoc, pure_bind, simulateQ_bind, StateT.run_bind]
      rw [simulateQ_prfOracleImpl_liftM_bind]; refine bind_congr fun rc => ?_
      rw [receiveSpk_true_tableFor_bind mac P ℓ Dh encT decT s hker key z (st.st Q) c rc L]
      refine bind_congr fun ⟨o, L'⟩ => ?_
      cases o with
      | none => simp [StateT.run_pure]
      | some val =>
        rcases val with ⟨st', t', i', m'⟩; dsimp only []
        by_cases hcap : qep + 1 < t'
        · simp [hcap, StateT.run_pure]
        · simp only [hcap, ↓reduceIte]
          by_cases htriv : st.trivial 3 ⟨Q.other, t', i'⟩ = true <;>
            simp [htriv, StateT.run_set, StateT.run_pure]
  · dsimp only [spkOracleCfgImpl, spkStepCfgImpl, StateT.run_mk, liftSpkGameM]
    simp only [StateT.run_lift, map_eq_bind_pure_comp, Function.comp_apply, bind_assoc,
      simulateQ_bind, StateT.run_bind]
    rw [simulateQ_prfOracleImpl_liftM_bind]; simp [StateT.run_pure]

omit [SampleableType Pt] in
theorem simulateQ_prfOracleImpl_spkOracleCfgImpl_bind {Key α β Tr : Type} {ℓ : ℕ}
    {P : Params Bytes PQC} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {qep : ℕ}
    (cfg : Hop2RunCfg Pt PQC Tr ℓ P decT encT qep)
    (mac : MACScheme Key Pt (BitVec 256)) (Dh : DHFun (BitVec 256) Pt) (s : BitVec 256)
    (hker : ∀ (x : BitVec 256) (P_pt P' : Pt), Dh.dh x P_pt = Dh.dh x P' ↔ Dh.dh s P_pt = Dh.dh s P')
    (key : Key) (z : BitVec 256) (oa : OracleComp (AdSpec ℓ) β)
    (st : GameSt Bytes ℓ) (L : List (Pt × BitVec 256)) (tr : Tr)
    (F : ((β × GameSt Bytes ℓ) × Tr) × PRFState Key Pt (BitVec 256) → ProbComp α) :
    ((simulateQ (prfOracleImpl mac)
        (((simulateQ (spkOracleCfgImpl cfg Dh z) oa).run st).run tr)).run
        ⟨key, true, tableFor Dh z L⟩ >>= F) =
      ((simulateQ (spkStepCfgImpl cfg Dh s) oa).run (st, L, tr) >>= fun r =>
        F (((r.1, r.2.1), r.2.2.2), ⟨key, true, tableFor Dh z r.2.2.1⟩)) := by
  induction oa using OracleComp.inductionOn generalizing st L tr with
  | pure a => simp [StateT.run_pure]
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind, bind_assoc]
    rw [spkOracleCfgImpl_true_tableFor_step_bind cfg mac Dh s hker key z t st L tr]
    exact bind_congr fun r => ih r.1 r.2.1 r.2.2.1 r.2.2.2

omit [SampleableType Pt] in
theorem spkOracleImpl_eq_cfg {ℓ : ℕ} {β : Type} (P : Params Bytes PQC)
    (Dh : DHFun (BitVec 256) Pt) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (qep : ℕ) (z : BitVec 256) (oa : OracleComp (AdSpec ℓ) β) (st : GameSt Bytes ℓ) :
    (fun r => (r, ())) <$> (simulateQ (spkOracleImpl P ℓ Dh encT decT qep z) oa).run st =
      ((simulateQ (spkOracleCfgImpl (plainRunCfg P decT encT qep) Dh z) oa).run st).run () := by
  induction oa using OracleComp.inductionOn generalizing st with
  | pure a => simp [StateT.run_pure]
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind, map_bind]
    rcases t with u | ((((q_tr | q_ch) | q_del) | q_inj) | q_corr)
    · simp only [spkOracleImpl, spkOracleCfgImpl, stateT_lift_run_any, bind_assoc, pure_bind]
      exact bind_congr fun a => ih a st
    · simp only [spkOracleImpl, spkOracleCfgImpl, liftSpkGameM, plainRunCfg_transmitStep,
        StateT.run_mk, map_eq_bind_pure_comp, liftM_bind, liftM_pure, bind_assoc, pure_bind,
        Function.comp_apply]
      exact bind_congr fun r => by simpa [map_eq_bind_pure_comp] using ih r.1 r.2
    · simp only [spkOracleImpl, spkOracleCfgImpl, liftSpkGameM, plainRunCfg_challStep,
        StateT.run_mk, map_eq_bind_pure_comp, liftM_bind, liftM_pure, bind_assoc, pure_bind,
        Function.comp_apply]
      exact bind_congr fun r => by simpa [map_eq_bind_pure_comp] using ih r.1 r.2
    · simp only [spkOracleImpl, spkOracleCfgImpl, StateT.run_mk, plainRunCfg_onDeliver,
        map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
      exact bind_congr fun r => by simpa [map_eq_bind_pure_comp] using ih r.1 r.2
    · simp only [spkOracleImpl, spkOracleCfgImpl, StateT.run_mk, StateT.run_lift, bind_assoc,
        pure_bind]
      exact bind_congr fun r => ih r.1 r.2
    · simp only [spkOracleImpl, spkOracleCfgImpl, StateT.run_mk, StateT.run_lift, bind_assoc,
        pure_bind]
      exact bind_congr fun r => ih r.1 r.2

@[expose] def SpkRefInv {ℓ : ℕ} (P : Params Bytes PQC) (spk : PublicKey) (sRef : GameSt Bytes ℓ) :
    Prop :=
  GameInv P spk { sRef with win := false } ∧ (sRef.st .B).party = .B

theorem spkRefInv_party_eq {ℓ : ℕ} {P : Params Bytes PQC} {spk : PublicKey} {sRef : GameSt Bytes ℓ}
    (hinv : SpkRefInv P spk sRef) (Q : Party) : (sRef.st Q).party = Q := by
  cases Q with | A => exact hinv.1.1.1 | B => exact hinv.2

theorem gameInv_of_spkRefInv_win_false {ℓ : ℕ} {P : Params Bytes PQC} {spk : PublicKey}
    {sRef : GameSt Bytes ℓ} (hinv : SpkRefInv P spk sRef) (hw : sRef.win = false) :
    GameInv P spk sRef := by
  have h1 := hinv.1; rwa [show { sRef with win := false } = sRef by cases sRef; simp only [← hw]] at h1

theorem spkRefInv_of_gameInv {ℓ : ℕ} {P : Params Bytes PQC} {spk : PublicKey}
    {sRef : GameSt Bytes ℓ} (hinv : GameInv P spk sRef) (hB : (sRef.st .B).party = .B) :
    SpkRefInv P spk sRef := by
  unfold SpkRefInv
  rw [show { sRef with win := false } = sRef by have hw := hinv.2.2.2.1; cases sRef; simp only [← hw]]
  exact ⟨hinv, hB⟩

theorem spkRefInv_with_win_true {ℓ : ℕ} {P : Params Bytes PQC} {spk : PublicKey}
    {sRef : GameSt Bytes ℓ} (hinv : SpkRefInv P spk sRef) :
    SpkRefInv P spk { sRef with win := true } := hinv

theorem spkRefInv_initGameSpkRef (P : Params Bytes PQC) (ℓ : ℕ) (b : Bool)
    (s prk alice pqr : BitVec 256) :
    SpkRefInv P (KeyPair.generate P.C s).publicKey (initGameSpkRef P ℓ b s prk alice pqr) :=
  spkRefInv_of_gameInv (gameInv_initGameSpkRef P ℓ b s prk alice pqr) rfl

theorem receiveB0Post_party (P : Params Bytes PQC) (ℓ : ℕ) (g : GhostState Bytes)
    (msg : SignalMessage) (rc prk : BitVec 256) (g' : GhostState Bytes) (t' i' : ℕ)
    (m' : CBC.Plain ℓ) (h : receiveB0Post P ℓ g msg rc prk = some (g', t', i', m')) :
    g'.party = g.party := by
  unfold receiveB0Post at h; dsimp only [] at h; split at h
  · simp at h
  · split at h
    · simp at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _, _, _⟩; rfl

omit [SampleableType Pt] in
theorem stepReceiveB0_support_props {ℓ : ℕ} (P : Params Bytes PQC) (Dh : DHFun (BitVec 256) Pt)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (s : BitVec 256) (spk : PublicKey)
    (sRef : GameSt Bytes ℓ) (c : Bytes) (rc : BitVec 256) (L : List (Pt × BitVec 256))
    (hinv : SpkRefInv P spk sRef) (hw : sRef.win = false) :
    ∀ res ∈ support (stepReceiveB0 P ℓ Dh encT decT s (sRef.st .B) c rc L),
      ∀ g' t' i' m', res.1 = some (g', t', i', m') →
        t' = 1 ∧ g'.epoch = 1 ∧ g'.party = .B ∧
        (∀ kp ck0, patchBobSpk kp ck0 g' = g' ∧ patchBob ck0 g' = g') ∧
        (∀ pos, SpkRefInv P spk (sRef.accept .B g' pos)) := by
  have hginv := gameInv_of_spkRefInv_win_false hinv hw
  intro res hres g' t' i' m' hsome; unfold stepReceiveB0 at hres
  cases htry : SignalMessage.tryFrom P.codec c with
  | error _ =>
    rw [htry] at hres; simp only [support_pure, Set.mem_singleton_iff] at hres
    rw [hres] at hsome; cases hsome
  | ok msg =>
    rw [htry] at hres; dsimp only [] at hres
    cases hdec : decT msg.senderRatchetKey with
    | none =>
      rw [hdec] at hres; simp only [support_pure, Set.mem_singleton_iff] at hres
      rw [hres] at hsome; cases hsome
    | some T =>
      rw [hdec] at hres; dsimp only [] at hres
      by_cases hbad : T = 0 ∨ encT T ≠ msg.senderRatchetKey
      · simp only [hbad, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hres
        rw [hres] at hsome; cases hsome
      · simp only [hbad, ↓reduceIte, support_bind, support_pure, Set.mem_iUnion,
          Set.mem_singleton_iff, exists_prop] at hres
        rcases hres with ⟨r, hr, hres_eq⟩; rw [hres_eq] at hsome
        have hpost := receiveB0Post_preserves_BobInv P ℓ (sRef.epoch .B) (sRef.st .B) msg rc r.1
          g' t' i' m' hginv.2.1 hsome
        have hg_party : g'.party = .B :=
          (receiveB0Post_party P ℓ (sRef.st .B) msg rc r.1 g' t' i' m' hsome).trans hinv.2
        refine ⟨hpost.2.1, hpost.2.2.1, hg_party, hpost.2.2.2,
          fun pos => spkRefInv_of_gameInv ⟨?_, ?_, ?_, hw, ?_⟩ ?_⟩
        · dsimp only [GameState.accept, GameState.delete]
          rw [Function.update_of_ne (by decide)]; exact hginv.1
        · dsimp only [GameState.accept, GameState.delete]; rw [Function.update_self]; exact hpost.1 _
        · dsimp only [GameState.accept, GameState.delete]
          simp only [(show ¬ (Party.A = Party.B ∧ 0 = pos.epoch) by rintro ⟨h, _⟩; cases h),
            ↓reduceIte]; exact hginv.2.2.1
        · intro rec' hrec'; exact hginv.2.2.2.2 rec' (List.mem_of_mem_filter hrec')
        · dsimp only [GameState.accept, GameState.delete]; rw [Function.update_self]; exact hg_party

theorem patchAlice_party (ck0 : BitVec 256) (g : GhostState Bytes) :
    (patchAlice ck0 g).party = g.party := by unfold patchAlice setAliceSpkKey; split <;> rfl
theorem patchAlicePub_party (spk : PublicKey) (g : GhostState Bytes) :
    (patchAlicePub spk g).party = g.party := by unfold patchAlicePub setAliceSpkPub; split <;> rfl
theorem patchBobSpk_party (kp : KeyPair) (ck0 : BitVec 256) (g : GhostState Bytes) :
    (patchBobSpk kp ck0 g).party = g.party := by unfold patchBobSpk setBobSpk; split <;> rfl
theorem patchGameSpk_party_eq {ℓ : ℕ} (C : Crypto) (z ck0 : BitVec 256) (sRef : GameSt Bytes ℓ)
    (Q : Party) : ((patchGameSpk C z ck0 sRef).st Q).party = (sRef.st Q).party := by
  cases Q with
  | A => simp [patchGameSpk_st_A, patchAlice_party, patchAlicePub_party]
  | B => simp [patchGameSpk_st_B, patchBobSpk_party]

theorem patchAlice_epoch (ck0 : BitVec 256) (g : GhostState Bytes) :
    (patchAlice ck0 g).epoch = g.epoch := by unfold patchAlice setAliceSpkKey; split <;> rfl
theorem patchAlicePub_epoch (spk : PublicKey) (g : GhostState Bytes) :
    (patchAlicePub spk g).epoch = g.epoch := by unfold patchAlicePub setAliceSpkPub; split <;> rfl
theorem patchBobSpk_epoch (kp : KeyPair) (ck0 : BitVec 256) (g : GhostState Bytes) :
    (patchBobSpk kp ck0 g).epoch = g.epoch := by unfold patchBobSpk setBobSpk; split <;> rfl
theorem patchGameSpk_epoch_eq {ℓ : ℕ} (C : Crypto) (z ck0 : BitVec 256) (sRef : GameSt Bytes ℓ)
    (Q : Party) : ((patchGameSpk C z ck0 sRef).st Q).epoch = (sRef.st Q).epoch := by
  cases Q with
  | A => simp [patchGameSpk_st_A, patchAlice_epoch, patchAlicePub_epoch]
  | B => simp [patchGameSpk_st_B, patchBobSpk_epoch]

@[expose] def patchRecvParty (C : Crypto) (z ck0 : BitVec 256) (Q : Party) (g : GhostState Bytes) :
    GhostState Bytes :=
  patchParty ck0 Q (patchPartyPub (KeyPair.generate C z).publicKey (KeyPair.generate C z) Q g)

theorem receiveB0Post_map_patchRecvParty (P : Params Bytes PQC) (ℓ : ℕ) (z ck0 : BitVec 256)
    (g : GhostState Bytes) (msg : SignalMessage) (rc prk : BitVec 256) :
    (receiveB0Post P ℓ g msg rc prk).map
        (fun y => (patchRecvParty P.C z ck0 .B y.1, y.2.1, y.2.2.1, y.2.2.2)) =
      receiveB0Post P ℓ g msg rc prk := by
  unfold receiveB0Post; dsimp only []; split
  · rfl
  · split
    · rfl
    · dsimp only [Option.map, patchRecvParty, patchParty, patchPartyPub, patchBob, patchBobSpk]; simp

omit [SampleableType Pt] in
theorem stepReceiveB0_map_patchRecvParty (P : Params Bytes PQC) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (s z ck0 : BitVec 256)
    (g : GhostState Bytes) (c : Bytes) (rc : BitVec 256) (L : List (Pt × BitVec 256)) :
    (fun res => (res.1.map (fun y => (patchRecvParty P.C z ck0 .B y.1, y.2.1, y.2.2.1, y.2.2.2)), res.2)) <$>
        stepReceiveB0 P ℓ Dh encT decT s g c rc L = stepReceiveB0 P ℓ Dh encT decT s g c rc L := by
  unfold stepReceiveB0
  cases SignalMessage.tryFrom P.codec c with
  | error _ => simp
  | ok msg =>
    dsimp only []
    cases decT msg.senderRatchetKey with
    | none => simp
    | some T =>
      dsimp only []; split
      · simp
      · simp only [map_bind, map_pure, receiveB0Post_map_patchRecvParty]

omit [SampleableType Pt] in
theorem stepReceiveSpk_patchGameSpk_of_not_spk {ℓ : ℕ} (P : Params Bytes PQC)
    (Dh : DHFun (BitVec 256) Pt) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (s z ck0 : BitVec 256) (sRef : GameSt Bytes ℓ) (Q : Party) (c : Bytes) (rc : BitVec 256)
    (L : List (Pt × BitVec 256))
    (hinv : SpkRefInv P (KeyPair.generate P.C s).publicKey sRef) (hw : sRef.win = false)
    (hnspk_s : isAliceSpkQuery P (KeyPair.generate P.C s).publicKey Q (sRef.st .A) c = false)
    (hnspk_z : isAliceSpkQuery P (KeyPair.generate P.C z).publicKey Q (sRef.st .A) c = false) :
    stepReceiveSpk P ℓ Dh encT decT s ((patchGameSpk P.C z ck0 sRef).st Q) c rc L =
      (fun res => (res.1.map (fun y => (patchRecvParty P.C z ck0 Q y.1, y.2.1, y.2.2.1, y.2.2.2)), res.2)) <$>
        stepReceiveRef P ℓ Dh encT decT s sRef Q c rc L := by
  unfold stepReceiveSpk stepReceiveRef
  rw [patchGameSpk_party_eq P.C z ck0 sRef Q, patchGameSpk_epoch_eq P.C z ck0 sRef Q]
  have hpQ := spkRefInv_party_eq hinv Q
  by_cases hB0 : ((sRef.st Q).party == .B && (sRef.st Q).epoch == 0) = true
  · simp only [hB0, ↓reduceIte]
    have hQ : Q = .B := by simp only [hpQ, Bool.and_eq_true, beq_iff_eq] at hB0; exact hB0.1
    subst hQ; rw [patchGameSpk_st_B, stepReceiveB0_patchBobSpk, stepReceiveB0_map_patchRecvParty]
  · simp only [hB0, Bool.false_eq_true, ↓reduceIte, hnspk_s, map_pure]
    have hB_ne : Q = .B → (sRef.st .B).epoch ≠ 0 := fun hQ h0 => by subst hQ; simp [hpQ, h0] at hB0
    exact congrArg (fun o => pure (o, L))
      (receive_patchGameSpk_of_not_spk P ℓ z ck0 (KeyPair.generate P.C s).publicKey sRef Q c rc
        (gameInv_of_spkRefInv_win_false hinv hw) hB_ne hnspk_s hnspk_z).1

omit [SampleableType Pt] in
theorem stepReceiveRef_support_spkRefInv {ℓ : ℕ} (P : Params Bytes PQC)
    (Dh : DHFun (BitVec 256) Pt) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (s : BitVec 256) (sRef : GameSt Bytes ℓ) (Q : Party) (c : Bytes) (rc : BitVec 256)
    (L : List (Pt × BitVec 256))
    (hinv : SpkRefInv P (KeyPair.generate P.C s).publicKey sRef) (hw : sRef.win = false) :
    ∀ res ∈ support (stepReceiveRef P ℓ Dh encT decT s sRef Q c rc L),
      ∀ st' t' i' m', res.1 = some (st', t', i', m') →
        0 < t' ∧ (∀ pos : SM.Pos, (Q = .A → 0 < pos.epoch) →
          SpkRefInv P (KeyPair.generate P.C s).publicKey (sRef.accept Q st' pos)) := by
  intro res hres st' t' i' m' hsome; unfold stepReceiveRef at hres
  have hpQ := spkRefInv_party_eq hinv Q
  by_cases hB0 : ((sRef.st Q).party == .B && (sRef.st Q).epoch == 0) = true
  · simp only [hB0, ↓reduceIte] at hres
    have hQ : Q = .B := by simp only [hpQ, Bool.and_eq_true, beq_iff_eq] at hB0; exact hB0.1
    subst hQ
    have hprops := stepReceiveB0_support_props P Dh encT decT s (KeyPair.generate P.C s).publicKey
      sRef c rc L hinv hw res hres st' t' i' m' hsome
    exact ⟨by omega, fun pos _ => hprops.2.2.2.2 pos⟩
  · simp only [hB0, Bool.false_eq_true, ↓reduceIte] at hres
    by_cases hspk : isAliceSpkQuery P (KeyPair.generate P.C s).publicKey Q (sRef.st .A) c = true
    · simp only [hspk, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hres
      rw [hres] at hsome; cases hsome
    · have hnspk := Bool.eq_false_iff.mpr hspk
      simp only [hspk, Bool.false_eq_true, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hres
      rw [hres] at hsome
      have hB_ne : Q = .B → (sRef.st .B).epoch ≠ 0 := fun hQ h0 => by subst hQ; simp [hpQ, h0] at hB0
      have hginv := gameInv_of_spkRefInv_win_false hinv hw
      have hstep := (receive_patchGameSpk_of_not_spk P ℓ s 0 (KeyPair.generate P.C s).publicKey
        sRef Q c rc hginv hB_ne hnspk hnspk).2 st' t' i' m' hsome
      refine ⟨hstep.1, fun pos hpos => spkRefInv_of_gameInv (hstep.2 pos hpos).2 ?_⟩
      dsimp only [GameState.accept, GameState.delete]
      cases Q with
      | A => rw [Function.update_of_ne (by decide)]; exact hinv.2
      | B =>
        rw [Function.update_self]
        change (P.receive (sRef.st .B) c rc).map _ = some (st', t', i', m') at hsome
        simp only [Option.map_eq_some_iff] at hsome
        rcases hsome with ⟨⟨g', t₀, i₀, m_raw⟩, hrecv_raw, htuple⟩
        rcases Prod.mk.inj htuple with ⟨rfl, _⟩
        exact (receive_noZero_props P P.idA (sRef.st .B) c rc hginv.2.1.1 hginv.2.1.2.1
          hginv.2.1.2.2.1 g' t₀ i₀ m_raw hrecv_raw).1.trans hinv.2

end HInit

end CryptoVerification.E2E.SpkHop1
