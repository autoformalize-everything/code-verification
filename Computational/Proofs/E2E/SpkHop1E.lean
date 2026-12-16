/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.SpkHop1D -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.SpkHop2A -- proof-setup: allow-public-import
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Refinement.RecvCoins
import Computational.Proofs.GameHop.Fel
import Computational.Proofs.SpecLemmas.Session.ACD19.SM.CostedTables

/-!
# Hop 2 Game-State Invariant

Defines the game-state invariant `Hop2GameInv` for `hop2Impl`, proves its preservation across
oracle steps, and introduces parity-indexed root-key patching (`partyOfParity`,
`patchGamePartyIdx`).
-/

public section

open OracleComp OracleSpec ENNReal

namespace CryptoVerification.E2E.SpkHop1

open CryptoGames CryptoGames.SM CryptoGames.Ratchet CryptoGames.Ratchet.LibsignalInst
  CryptoGames.LibsignalSession CBC
  CryptoVerification.LibsignalProtoCodec CryptoVerification.LibsignalSession
  CryptoVerification.E2E CryptoVerification.E2E.Relabel CryptoVerification.E2E.Relabel.GameEq

section Hop2Coupling

open CryptoGames.CKA CryptoGames.LibsignalSM.Proofs.Refinement
open HMAC HKDF MACScheme

set_option linter.unusedSectionVars false

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
variable {PQC : Type} [SampleableType PQC]

/-- Union bound for `List.any` over a uniform 256-bit sample. -/
theorem evalDist_unif_any_list_le {α : Type} (xs : List α) (p : BitVec 256 → α → Bool) (u : ℝ≥0∞)
    (hle : ∀ x ∈ xs,
      𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun r => pure (p r x)] {true} ≤ u) :
    𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun r => pure (xs.any (p r))] {true} ≤
      (xs.length : ℝ≥0∞) * u := by
  have hev : ∀ (f : BitVec 256 → Bool),
      𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun r => pure (f r)] {true} =
        Pr{let r ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))}[f r = true] := fun f => by
    rw [prEvent_eq_evalDist_of_discrete,
      show (($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun r => pure (f r)) =
        f <$> ($ᵗ BitVec 256 : ProbComp (BitVec 256)) by simp [map_eq_bind_pure_comp],
      evalDist_map_of_discrete,
      MeasureTheory.Measure.map_apply Measurable.of_discrete (measurableSet_singleton true)]
    rfl
  rw [hev]
  refine (Computational.Proofs.GameHop.Fel.prEvent_any_list_le_sum
    ($ᵗ BitVec 256 : ProbComp (BitVec 256)) xs p).trans ?_
  refine (List.sum_le_length_nsmul _ u fun y hy => ?_).trans
    (by simp only [List.length_map, nsmul_eq_mul, le_rfl])
  rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
  exact hev (fun r => p r x) ▸ hle x hx

omit [SampleableType Pt] in
theorem dh_lookup_isSome_prob_le_hop2CreateCollUnit
    (Dh : DHFun (BitVec 256) Pt) (hnez : ∀ r T, T ≠ 0 → Dh.dh r T ≠ 0)
    (T : Pt) (hT0 : T ≠ 0) (tbl : List (Pt × BitVec 256)) :
    𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>=
        fun r => pure (tbl.lookup (Dh.dh r T)).isSome] {true} ≤
      (tbl.length : ℝ≥0∞) * hop2CreateCollUnit Dh := by
  have hlk : ∀ r : BitVec 256,
      (tbl.lookup (Dh.dh r T)).isSome = tbl.any (fun p => Dh.dh r T == p.1) := fun r => by
    induction tbl with
    | nil => rfl
    | cons hd tl ih => cases h : (Dh.dh r T == hd.1) <;> simp [List.lookup, h, ih]
  simp_rw [hlk]
  refine evalDist_unif_any_list_le tbl (fun r p => Dh.dh r T == p.1) (hop2CreateCollUnit Dh) ?_
  rintro ⟨Q, _⟩ _
  simp only [beq_eq_decide]
  by_cases hQ : Q = 0
  · subst hQ; simp [fun r => decide_eq_false (hnez r T hT0)]
  · exact dh_createColl_prob_le_hop2CreateCollUnit Dh T Q hQ

@[expose] def pureStepHyb (k' : ℕ) (rc : Ratchet.RootKey × BitVec 256) (f : Pt → BitVec 256) : Hop2Hyb Pt :=
  ⟨k', rc, fun I => pure (f I)⟩

@[expose] def pureStepImpl (f : Pt → BitVec 256) : QueryImpl (unifSpec + prfSpec Pt (BitVec 256)) ProbComp :=
  QueryImpl.ofLift unifSpec ProbComp +
    (fun I => (pure (f I) : ProbComp (BitVec 256)) : QueryImpl (prfSpec Pt (BitVec 256)) ProbComp)

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
@[simp] theorem simulateQ_pureStepImpl_liftM {α : Type} (f : Pt → BitVec 256) (oa : ProbComp α) :
    simulateQ (pureStepImpl f) (liftM oa : Hop2Comp Pt α) = oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind t _ ih => exact congrArg (_ >>= ·) (funext ih)

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
@[simp] theorem simulateQ_pureStepImpl_hop2Unif (f : Pt → BitVec 256) :
    simulateQ (pureStepImpl f) (hop2Unif (Pt := Pt)) = ($ᵗ BitVec 256 : ProbComp (BitVec 256)) :=
  simulateQ_pureStepImpl_liftM f ($ᵗ BitVec 256)

omit [SampleableType Pt] in
theorem simulateQ_lazyImpl_hop2RecvHalf_pureStep {ℓ : ℕ}
    (P : Params Bytes PQC) (k' : ℕ) (rc : Ratchet.RootKey × BitVec 256) (f : Pt → BitVec 256)
    (idx : Option ℕ) (rk : Ratchet.RootKey) (their : PublicKey) (our : PrivateKey) (Q : Pt)
    (st : Hop2State Pt ℓ) (tbl : List (Pt × BitVec 256)) :
    (simulateQ (lazyImpl (Pt := Pt))
      ((hop2RecvHalf P (pureStepHyb k' rc f) idx rk their our Q).run st)).run tbl =
      (·, tbl) <$> simulateQ (pureStepImpl f)
        ((hop2RecvHalf P (pureStepHyb k' rc f) idx rk their our Q).run st) := by
  unfold hop2RecvHalf
  cases idx with
  | none => cases rootCreateChain P.C rk their our <;> simp [StateT.run_pure]
  | some t =>
    dsimp only [pureStepHyb]
    by_cases hQ0 : Q = 0
    · simp [hQ0, StateT.run_pure]
    · simp only [hQ0, ↓reduceIte]
      by_cases htle : t ≤ k'
      · simp only [htle, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind]
        cases st.2.made.lookup (t, Q) with
        | some _ => simp [StateT.run_pure]
        | none =>
          unfold hop2Lazy
          simp only [StateT.run_bind, StateT.run_get, pure_bind, bind_assoc]
          cases st.2.lazy.lookup (t, Q) with
          | some _ => simp [StateT.run_pure]
          | none =>
            simp [StateT.run_bind, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind,
              simulateQ_bind, simulateQ_lazyImpl_hop2Unif, simulateQ_pureStepImpl_hop2Unif,
              map_eq_bind_pure_comp, Function.comp_apply]
      · simp [htle, StateT.run_pure]

omit [SampleableType Pt] in
theorem simulateQ_lazyImpl_hop2SendHalf_pureStep
    (P : Params Bytes PQC) (k' : ℕ) (rc : Ratchet.RootKey × BitVec 256) (f : Pt → BitVec 256)
    (idx : Option ℕ) (rk : Ratchet.RootKey) (their : PublicKey) (our' : PrivateKey) (Q' : Pt)
    (tbl : List (Pt × BitVec 256)) :
    (simulateQ (lazyImpl (Pt := Pt))
      (hop2SendHalf P (pureStepHyb k' rc f) idx rk their our' Q')).run tbl =
      (·, tbl) <$> simulateQ (pureStepImpl f)
        (hop2SendHalf P (pureStepHyb k' rc f) idx rk their our' Q') := by
  unfold hop2SendHalf
  cases idx with
  | none => cases rootCreateChain P.C rk their our' <;> simp [StateT.run_pure]
  | some j =>
    dsimp only [pureStepHyb]
    by_cases hQ0 : Q' = 0
    · simp [hQ0, StateT.run_pure]
    · simp only [hQ0, ↓reduceIte]
      by_cases hjlt : j < k'
      · simp [hjlt, simulateQ_bind, simulateQ_lazyImpl_hop2Unif, simulateQ_pureStepImpl_hop2Unif,
          StateT.run_bind, StateT.run_pure, map_eq_bind_pure_comp, Function.comp_apply,
          bind_assoc, pure_bind]
      · simp only [hjlt, ↓reduceIte]
        by_cases hjeq : j = k' <;> simp [hjeq, StateT.run_pure]

omit [SampleableType Pt] in
theorem simulateQ_lazyImpl_hop2DH_pureStep {ℓ : ℕ}
    (P : Params Bytes PQC) (Dh : DHFun (BitVec 256) Pt) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (k' : ℕ) (rc : Ratchet.RootKey × BitVec 256)
    (f : Pt → BitVec 256) (idx : Option ℕ) (coins : BitVec 256)
    (g : GhostState Bytes) (msg : SignalMessage) (rc' : BitVec 256)
    (st : Hop2State Pt ℓ) (tbl : List (Pt × BitVec 256)) :
    (simulateQ (lazyImpl (Pt := Pt))
      ((hop2DH (ℓ := ℓ) P Dh encT decT (pureStepHyb k' rc f) idx coins g msg rc').run st)).run tbl =
      (·, tbl) <$> simulateQ (pureStepImpl f)
        ((hop2DH (ℓ := ℓ) P Dh encT decT (pureStepHyb k' rc f) idx coins g msg rc').run st) := by
  unfold hop2DH
  cases decT msg.senderRatchetKey with
  | none => simp [StateT.run_pure]
  | some T =>
    dsimp only []; split
    · simp [StateT.run_pure]
    · cases g.session.senderChain with
      | none => simp [StateT.run_pure]
      | some sc =>
        dsimp only []
        simp only [StateT.run_bind, simulateQ_bind,
          simulateQ_lazyImpl_hop2RecvHalf_pureStep P k' rc f idx g.session.rootKey
            msg.senderRatchetKey sc.ratchetKey.privateKey (Dh.dh coins T) st tbl,
          map_eq_bind_pure_comp, Function.comp_apply, bind_assoc, pure_bind]
        refine bind_congr fun ⟨opt1, _⟩ => ?_
        rcases opt1 with _ | ⟨idx1, rkM, ckR⟩
        · simp [StateT.run_pure]
        · simp only [stateT_lift_run_hop2, StateT.run_bind, simulateQ_bind,
            simulateQ_lazyImpl_hop2SendHalf_pureStep P k' rc f idx1 rkM
              msg.senderRatchetKey (KeyPair.generate P.C rc').privateKey (Dh.dh rc' T) tbl,
            map_eq_bind_pure_comp, Function.comp_apply, bind_assoc, pure_bind]
          refine bind_congr fun opt2 => ?_
          rcases opt2 with _ | ⟨_, _, _, _⟩
          · simp [StateT.run_pure]
          · dsimp only []
            rcases SessionState.tryDecryptFromRecord P.C P.spqr (P.expectedAddrs g.party)
              msg .whisper rc' _ with ⟨r_tr, _⟩
            cases r_tr <;> simp [StateT.run_pure]

omit [SampleableType Pt] in
theorem simulateQ_lazyImpl_hop2Recv_pureStep {ℓ : ℕ}
    (P : Params Bytes PQC) (Dh : DHFun (BitVec 256) Pt) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (k' : ℕ) (rc : Ratchet.RootKey × BitVec 256)
    (f : Pt → BitVec 256) (g : GhostState Bytes) (c : Bytes) (rc' : BitVec 256)
    (st : Hop2State Pt ℓ) (tbl : List (Pt × BitVec 256)) :
    (simulateQ (lazyImpl (Pt := Pt))
      ((hop2Recv (ℓ := ℓ) P Dh encT decT (pureStepHyb k' rc f) g c rc').run st)).run tbl =
      (·, tbl) <$> simulateQ (pureStepImpl f)
        ((hop2Recv (ℓ := ℓ) P Dh encT decT (pureStepHyb k' rc f) g c rc').run st) := by
  unfold hop2Recv
  cases SignalMessage.tryFrom P.codec c with
  | error _ => simp [StateT.run_pure]
  | ok msg =>
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases st.2.idx g.party with
    | none => simp [StateT.run_pure]
    | some t =>
      dsimp only []; split
      · exact simulateQ_lazyImpl_hop2DH_pureStep P Dh encT decT k' rc f (some t)
          (st.2.coins g.party) g msg rc' st tbl
      · simp [StateT.run_pure]

omit [SampleableType Pt] in
theorem simulateQ_lazyImpl_hop2Impl_pureStep {ℓ : ℕ}
    (P : Params Bytes PQC) (Dh : DHFun (BitVec 256) Pt) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (qep : ℕ) (s : BitVec 256)
    (k' : ℕ) (rc : Ratchet.RootKey × BitVec 256) (f : Pt → BitVec 256)
    (t : (unifSpec + SM.spec (GhostState Bytes) (CBC.Plain ℓ) PQC Bytes).Domain)
    (st : Hop2State Pt ℓ) (tbl : List (Pt × BitVec 256)) :
    (simulateQ (lazyImpl (Pt := Pt))
      ((hop2Impl P Dh encT decT qep s (pureStepHyb k' rc f) t).run st)).run tbl =
      (·, tbl) <$> simulateQ (pureStepImpl f)
        ((hop2Impl P Dh encT decT qep s (pureStepHyb k' rc f) t).run st) := by
  have hlift : ∀ {α : Type} (m : StateT (SM.GameState (GhostState Bytes) (CBC.Plain ℓ) Bytes) ProbComp α),
      (simulateQ (lazyImpl (Pt := Pt)) ((hop2Lift m).run st)).run tbl =
        (·, tbl) <$> simulateQ (pureStepImpl f) ((hop2Lift m).run st) := fun _ => by
    simp [hop2Lift, StateT.run_bind, simulateQ_bind, simulateQ_lazyImpl_liftM,
      simulateQ_pureStepImpl_liftM, StateT.run_pure, map_eq_bind_pure_comp,
      Function.comp_apply, bind_assoc, pure_bind]
  have hrecv : ∀ {α : Type} (Q : Party) (c : Bytes)
      (k : Hop2Out Pt ℓ → StateT (Hop2State Pt ℓ) (Hop2Comp Pt) α)
      (_ : ∀ opt1 st1, (simulateQ (lazyImpl (Pt := Pt)) ((k opt1).run st1)).run tbl =
        (·, tbl) <$> simulateQ (pureStepImpl f) ((k opt1).run st1)),
      (simulateQ (lazyImpl (Pt := Pt))
        ((do let rc' ← (StateT.lift (hop2Unif (Pt := Pt)) : Hop2M Pt ℓ (BitVec 256))
             let opt1 ← hop2Recv P Dh encT decT (pureStepHyb k' rc f) (st.1.st Q) c rc'
             k opt1).run st)).run tbl =
      (·, tbl) <$> simulateQ (pureStepImpl f)
        ((do let rc' ← (StateT.lift (hop2Unif (Pt := Pt)) : Hop2M Pt ℓ (BitVec 256))
             let opt1 ← hop2Recv P Dh encT decT (pureStepHyb k' rc f) (st.1.st Q) c rc'
             k opt1).run st) := fun Q c k hk => by
    simp only [stateT_lift_run_hop2, StateT.run_bind, simulateQ_bind,
      simulateQ_lazyImpl_hop2Unif, stateT_lift_probComp_run, simulateQ_pureStepImpl_hop2Unif,
      map_eq_bind_pure_comp, bind_assoc, pure_bind]
    refine bind_congr fun rc' => ?_
    rw [simulateQ_lazyImpl_hop2Recv_pureStep P Dh encT decT k' rc f (st.1.st Q) c rc' st tbl]
    simp only [map_eq_bind_pure_comp, Function.comp_apply, bind_assoc, pure_bind]
    exact bind_congr fun ⟨opt1, st1⟩ => by simpa [map_eq_bind_pure_comp] using hk opt1 st1
  rcases t with _ | ((((_ | _) | ⟨Q, c⟩) | ⟨Q, c⟩) | _)
  · simp [hop2Impl, lazyImpl, pureStepImpl, StateT.run_bind, StateT.run_monadLift,
      monadLift_self, StateT.run_pure, bind_assoc, pure_bind, map_eq_bind_pure_comp,
      Function.comp_apply]
  · exact hlift _
  · exact hlift _
  · dsimp only [hop2Impl]; unfold hop2Deliver
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    split
    · simp [StateT.run_pure]
    · cases st.1.inTransit Q.other c with
      | none => simp [StateT.run_pure]
      | some _ =>
        exact hrecv Q c _ fun opt1 _ => by
          rcases opt1 with _ | ⟨⟨_, _, _, _⟩, _⟩ <;> simp [StateT.run_bind, StateT.run_set, StateT.run_pure]
  · dsimp only [hop2Impl]; unfold hop2Inject
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    split
    · simp [StateT.run_pure]
    · exact hrecv Q c _ fun opt1 _ => by
        rcases opt1 with _ | ⟨⟨_, _, _, _⟩, _⟩
        · simp [StateT.run_pure]
        · simp only [StateT.run_bind, StateT.run_get, pure_bind]
          split
          · simp [StateT.run_set, StateT.run_pure]
          · split <;> simp [StateT.run_set, StateT.run_pure]
  · exact hlift _

omit [SampleableType Pt] in
theorem simulateQ_prfReal_hop2Impl_run {ℓ : ℕ} {α : Type}
    (P : Params Bytes PQC) (Dh : DHFun (BitVec 256) Pt) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (qep : ℕ) (s : BitVec 256)
    (k' : ℕ) (rc : Ratchet.RootKey × BitVec 256) (f : Pt → BitVec 256)
    (m : OracleComp (unifSpec + SM.spec (GhostState Bytes) (CBC.Plain ℓ) PQC Bytes) α)
    (st : Hop2State Pt ℓ) (tbl : List (Pt × BitVec 256)) :
    (simulateQ (lazyImpl (Pt := Pt))
      ((simulateQ (hop2Impl P Dh encT decT qep s (pureStepHyb k' rc f)) m).run st)).run tbl =
      (·, tbl) <$> simulateQ (pureStepImpl f)
        ((simulateQ (hop2Impl P Dh encT decT qep s (pureStepHyb k' rc f)) m).run st) := by
  induction m using OracleComp.inductionOn generalizing st tbl with
  | pure _ => simp [StateT.run_pure]
  | query_bind t _ ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      StateT.run_bind,
      simulateQ_lazyImpl_hop2Impl_pureStep P Dh encT decT qep s k' rc f t st tbl,
      map_eq_bind_pure_comp, Function.comp_apply, bind_assoc, pure_bind]
    exact bind_congr fun z => by simpa [map_eq_bind_pure_comp] using ih z.1 z.2 tbl

omit [SampleableType Pt] in
theorem simulateQ_prfReal_hop2Impl_eq_runHop2 {ℓ : ℕ} {α : Type}
    (P : Params Bytes PQC) (Dh : DHFun (BitVec 256) Pt) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (qep : ℕ) (s : BitVec 256)
    (k' : ℕ) (rc : Ratchet.RootKey × BitVec 256) (f : Pt → BitVec 256)
    (m : OracleComp (unifSpec + SM.spec (GhostState Bytes) (CBC.Plain ℓ) PQC Bytes) α)
    (st : Hop2State Pt ℓ) :
    ( do
        let (_, fin) ← simulateQ (pureStepImpl f)
          ((simulateQ (hop2Impl P Dh encT decT qep s (pureStepHyb k' rc f)) m).run st)
        return fin.2.bad : ProbComp Bool ) =
      runHop2 P Dh encT decT qep s (pureStepHyb k' rc f) m st [] := by
  unfold runHop2
  rw [StateT.run'_eq, simulateQ_bind, StateT.run_bind,
    simulateQ_prfReal_hop2Impl_run P Dh encT decT qep s k' rc f m st []]
  simp [StateT.run_pure, map_eq_bind_pure_comp, Function.comp_apply, bind_assoc, pure_bind]

/-- Game-state invariant for `hop2Impl` tracking party tags, sender-chain invariants,
ratchet-key admissibility of in-transit records, and sender-key coins. -/
structure Hop2GameInv {ℓ : ℕ} (P : Params Bytes PQC)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (st : Hop2State Pt ℓ) : Prop where
  party_eq : ∀ Q : Party, (st.1.st Q).party = Q
  sender_inv : ∀ Q : Party, SpkHop2.SessionSenderInv P (st.1.st Q).session
  trans_inv : ∀ r ∈ st.1.trans, ratchetKeyAdmissible protoSignalCodec decT encT r.ct = true
  coins_sc : ∀ Q : Party, st.2.idx Q ≠ none →
    ∃ ckS0, (st.1.st Q).session.senderChain =
      some ⟨KeyPair.generate P.C (st.2.coins Q), ckS0⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem hop2GameInv_init {ℓ : ℕ} (P : Params Bytes PQC)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (b : Bool) (ck0 x alice pqr ck1 : BitVec 256) (I0 : Pt) :
    let spk := (KeyPair.generate P.C x).publicKey
    let sessA := ((SessionState.new currentVersion P.idA P.idB 0
      (P.spqr.init .a2b pqr)).addReceiverChain spk ⟨ck0, 0⟩).setSenderChain
      (KeyPair.generate P.C alice) ⟨ck1, 0⟩
    let stA : GhostState Bytes := ⟨.A, sessA.setUnacknowledgedPreKeyMessage, 0, [0]⟩
    let stB := P.initB ⟨0, ck0, x, alice, pqr⟩
    let initSt : SM.GameState (GhostState Bytes) (CBC.Plain ℓ) Bytes :=
      { st := fun Q => match Q with | .A => stA | .B => stB, b := b }
    let aux0 : Hop2Aux Pt :=
      { made := [((0, I0), ck1)]
        idx := fun Q => match Q with | .A => some 1 | .B => some 0
        coins := fun Q => match Q with | .A => alice | .B => x }
    Hop2GameInv P decT encT (initSt, aux0) := by
  intro spk sessA stA stB initSt aux0
  refine ⟨fun Q => (by cases Q <;> rfl), fun Q => ?_, fun _ h => (by cases h),
    fun Q _ => (by cases Q <;> exact ⟨⟨_, 0⟩, rfl⟩)⟩
  cases Q with
  | A =>
    refine ⟨rfl, fun sc hsc => ?_⟩
    dsimp only [initSt, stA, sessA, SessionState.setUnacknowledgedPreKeyMessage,
      SessionState.setSenderChain, SessionState.addReceiverChain, SessionState.new] at hsc
    injection hsc with h; subst h; exact ⟨alice, rfl⟩
  | B => exact SpkHop2.sessionSenderInv_initB P ⟨0, ck0, x, alice, pqr⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem inTransit_hop2GameInv {ℓ : ℕ}
    {P : Params Bytes PQC} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {st : Hop2State Pt ℓ} (hinv : Hop2GameInv P decT encT st)
    {Q : Party} {c : Bytes} {r : SM.Record (CBC.Plain ℓ) Bytes}
    (htr : st.1.inTransit Q c = some r) :
    ratchetKeyAdmissible protoSignalCodec decT encT c = true := by
  have hpred := List.find?_some htr
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpred
  exact hpred.2 ▸ hinv.trans_inv r (List.mem_of_find?_eq_some htr)

theorem record_send_preserves_hop2GameInv {ℓ : ℕ} {P : Params Bytes PQC}
    (hcodec : P.codec = protoSignalCodec) (hL : LengthsOk P ℓ)
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (hX : X25519RealizesDh P.C Dh encPt encT) (hdec : ∀ T, decT (encT T) = some T)
    {qep : ℕ} {Q : Party} {m : CBC.Plain ℓ} {r : PQC} {bad isChall : Bool}
    {st : Hop2State Pt ℓ} (hinv : Hop2GameInv P decT encT st)
    {s₁ : SM.GameState (GhostState Bytes) (CBC.Plain ℓ) Bytes}
    (hep : st.1.epMgmt 3 qep Q bad = some s₁) :
    Hop2GameInv P decT encT
      (s₁.record 3 Q ((sessionSchemeU P ℓ).send (s₁.st Q) m r).1
        ⟨⟨Q, s₁.epoch Q, s₁.idx Q + 1⟩, m, ((sessionSchemeU P ℓ).send (s₁.st Q) m r).2⟩ isChall,
        st.2) := by
  obtain ⟨hst1, htr1⟩ := GameEq.epMgmt_st_trans hep
  rw [hst1]
  have hprops := sessionSchemeU_send_props P (st.1.st Q) m r
  obtain ⟨hsend_inv, _, _⟩ := SpkHop2.sessionSenderInv_send P (st.1.st Q) m r (hinv.sender_inv Q)
  have horc : ratchetKeyAdmissible protoSignalCodec decT encT
      ((sessionSchemeU P ℓ).send (st.1.st Q) m r).2 = true :=
    SpkHop2.ratchetKeyOnCurve_send P hcodec hL Dh encPt encT decT hX hdec (st.1.st Q)
      (hinv.sender_inv Q).1 (hinv.sender_inv Q).2 m r
  refine ⟨fun R => ?_, fun R => ?_, fun rec hrec => ?_, fun R hidxR => ?_⟩
  · unfold SM.GameState.record; dsimp only []; rw [hst1]
    by_cases hR : R = Q <;> simp [hR, Function.update, hprops.1, hinv.party_eq]
  · unfold SM.GameState.record; dsimp only []; rw [hst1]
    by_cases hR : R = Q
    · subst hR; simpa [Function.update_self] using hsend_inv
    · simpa [Function.update_of_ne hR] using hinv.sender_inv R
  · unfold SM.GameState.record at hrec; dsimp only [] at hrec
    rcases List.mem_cons.mp hrec with rfl | hr_old
    · exact horc
    · exact hinv.trans_inv rec (htr1 ▸ hr_old)
  · unfold SM.GameState.record; dsimp only []; rw [hst1]
    by_cases hR : R = Q
    · subst hR; rw [Function.update_self]
      obtain ⟨ckS0, hsc0⟩ := hinv.coins_sc R hidxR
      exact send_preserves_senderChain_ratchetKey P (st.1.st R)
        (KeyPair.generate P.C (st.2.coins R)) ckS0 m.toList r hsc0
    · rw [Function.update_of_ne hR]; exact hinv.coins_sc R hidxR

theorem transmitR_support_hop2GameInv {ℓ : ℕ} (P : Params Bytes PQC)
    (hcodec : P.codec = protoSignalCodec) (hL : LengthsOk P ℓ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (hX : X25519RealizesDh P.C Dh encPt encT) (hdec : ∀ T, decT (encT T) = some T)
    (qep : ℕ) (x : Party × CBC.Plain ℓ × Option PQC)
    (st : Hop2State Pt ℓ) (hinv : Hop2GameInv P decT encT st) :
    ∀ z ∈ support ((SM.transmitR (sessionSchemeU P ℓ) 3 qep (configRefuseEarlyBobCorr decT encT) x).run st.1),
      Hop2GameInv P decT encT (z.2, st.2) :=
  transmitR_support_of_record (fun s => Hop2GameInv P decT encT (s, st.2)) hinv
    fun _ hep => record_send_preserves_hop2GameInv hcodec hL hX hdec hinv hep

theorem challR_support_hop2GameInv {ℓ : ℕ} (P : Params Bytes PQC)
    (hcodec : P.codec = protoSignalCodec) (hL : LengthsOk P ℓ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (hX : X25519RealizesDh P.C Dh encPt encT) (hdec : ∀ T, decT (encT T) = some T)
    (qep : ℕ) (x : Party × CBC.Plain ℓ × CBC.Plain ℓ × Option PQC)
    (st : Hop2State Pt ℓ) (hinv : Hop2GameInv P decT encT st) :
    ∀ z ∈ support ((SM.challR (sessionSchemeU P ℓ) 3 qep (configRefuseEarlyBobCorr decT encT) x).run st.1),
      Hop2GameInv P decT encT (z.2, st.2) :=
  challR_support_of_record (fun s => Hop2GameInv P decT encT (s, st.2)) hinv
    fun _ hep => record_send_preserves_hop2GameInv hcodec hL hX hdec hinv hep

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem corrR_support_hop2GameInv {ℓ : ℕ} (P : Params Bytes PQC)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (x : Party)
    (st : Hop2State Pt ℓ) (hinv : Hop2GameInv P decT encT st) :
    ∀ z ∈ support ((SM.corrR (configRefuseEarlyBobCorr decT encT) x).run st.1),
      Hop2GameInv P decT encT (z.2, st.2) := by
  intro z hz; unfold SM.corrR at hz
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hz
  split at hz <;>
    simp [StateT.run_set, StateT.run_pure] at hz <;>
    exact hz ▸ ⟨hinv.party_eq, hinv.sender_inv, hinv.trans_inv, hinv.coins_sc⟩

omit [SampleableType Pt] in
theorem hop2Recv_support_hop2GameInv {ℓ : ℕ} {P : Params Bytes PQC}
    {Dh : DHFun (BitVec 256) Pt} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt}
    {h : Hop2Hyb Pt} {Q : Party} {c : Bytes} {rc : BitVec 256}
    {st : Hop2State Pt ℓ} {tbl : List (Pt × BitVec 256)}
    (hinv : Hop2GameInv P decT encT st)
    {z : (Hop2Out Pt ℓ × Hop2State Pt ℓ) × List (Pt × BitVec 256)}
    (hz : z ∈ support ((simulateQ (lazyImpl (Pt := Pt))
      ((hop2Recv P Dh encT decT h (st.1.st Q) c rc).run st)).run tbl)) :
    Hop2StatePres st z.1.2 ∧
    ∀ st' t' i' m' u, z.1.1 = some ((st', t', i', m'), u) →
      st'.party = Q ∧
      SpkHop2.SessionSenderInv P st'.session ∧
      ((hop2Commit st.2 Q u).idx Q ≠ none →
        ∃ ckS0, st'.session.senderChain =
          some ⟨KeyPair.generate P.C ((hop2Commit st.2 Q u).coins Q), ckS0⟩) := by
  set g := st.1.st Q
  have hpartyQ : g.party = Q := hinv.party_eq Q
  have he := hop2Recv_support_elim hz
  refine ⟨he.1, fun st' t' i' m' u hs => ?_⟩
  rcases he.2 st' t' i' m' u hs with ⟨msg, htry, ⟨rfl, hrec, hcase⟩ | ⟨hfind, _, _, hdh⟩⟩
  · have hsinv := SpkHop2.sessionSenderInv_receive P g c rc (st', t', i', m') (hinv.sender_inv Q) hrec
    refine ⟨hsinv.2.1.trans hpartyQ, hsinv.1, fun hne => ?_⟩
    rcases hcase with hnone | ⟨i, hfind⟩
    · rw [hpartyQ] at hnone; exact absurd hnone hne
    · simp only [sessionSchemeU, Option.map_eq_some_iff] at hrec
      rcases hrec with ⟨⟨g0, t0, i0, m0⟩, hrec0, htuple⟩
      rcases Prod.mk.inj htuple with ⟨rfl, _⟩
      have hsc_eq := ((receive_setRootKey_of_findIdx_some P g.session.rootKey g c rc msg i
        htry hfind).2 g0 t0 i0 m0 hrec0).1
      obtain ⟨ckS0, hsc0⟩ := hinv.coins_sc Q hne
      exact ⟨ckS0, hsc_eq.trans hsc0⟩
  · obtain ⟨sc, rk2, ckR, ckS, _, _, m_plain, s_out, _, htr, rfl, rfl⟩ :=
      (hop2DH_support_elim hdh).2 st' t' i' m' u hs
    have hstep := tryDecryptFromRecord_steppedSess P g msg rc
      (if sc.chainKey.index = 0 then 0 else sc.chainKey.index - 1)
      rk2 ckR (some ⟨KeyPair.generate P.C rc, ⟨ckS, 0⟩⟩) hfind
    dsimp only [] at hstep
    have hsinv_in : SpkHop2.SessionSenderInv P
        { (steppedSessBase g msg (if sc.chainKey.index = 0 then 0 else sc.chainKey.index - 1) ckR)
          with rootKey := rk2, senderChain := some ⟨KeyPair.generate P.C rc, ⟨ckS, 0⟩⟩ } :=
      ⟨(hinv.sender_inv Q).1, fun sc' hsc' => by
        dsimp only [steppedSessBase] at hsc'; injection hsc' with heq; subst heq; exact ⟨rc, rfl⟩⟩
    have hs_out_sc : s_out.senderChain = some ⟨KeyPair.generate P.C rc, ⟨ckS, 0⟩⟩ := by
      rw [htr] at hstep; injection hstep with _ hseq; rw [hseq]
    refine ⟨hpartyQ,
      SpkHop2.tryDecryptFromRecord_preserve_sender P (P.expectedAddrs g.party)
        msg rc _ s_out m_plain hsinv_in htr,
      fun _ => by dsimp only [hop2Commit]; rw [Function.update_self]; exact ⟨⟨ckS, 0⟩, hs_out_sc⟩⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem hop2GameInv_of_accept {ℓ : ℕ} {P : Params Bytes PQC}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Q : Party} {st' : GhostState Bytes} {pos : SM.Pos} {u : Option (Hop2Upd Pt)}
    {st : Hop2State Pt ℓ} {aux2 : Hop2Aux Pt}
    (hinv : Hop2GameInv P decT encT st)
    (hidx : aux2.idx = st.2.idx) (hcoins : aux2.coins = st.2.coins)
    (hp : st'.party = Q) (hs : SpkHop2.SessionSenderInv P st'.session)
    (hsc : (hop2Commit st.2 Q u).idx Q ≠ none →
      ∃ ckS0, st'.session.senderChain =
        some ⟨KeyPair.generate P.C ((hop2Commit st.2 Q u).coins Q), ckS0⟩)
    (aux' : Hop2Aux Pt)
    (hidx' : aux'.idx = (hop2Commit aux2 Q u).idx)
    (hcoins' : aux'.coins = (hop2Commit aux2 Q u).coins) :
    Hop2GameInv P decT encT (st.1.accept Q st' pos, aux') := by
  refine ⟨fun R => ?_, fun R => ?_, fun r' hr' => ?_, fun R hidxR => ?_⟩
  · unfold SM.GameState.accept; dsimp only []
    by_cases hR : R = Q
    · subst hR; rw [Function.update_self]; exact hp
    · rw [Function.update_of_ne hR]; exact hinv.party_eq R
  · unfold SM.GameState.accept; dsimp only []
    by_cases hR : R = Q
    · subst hR; rw [Function.update_self]; exact hs
    · rw [Function.update_of_ne hR]; exact hinv.sender_inv R
  · unfold SM.GameState.accept SM.GameState.delete at hr'
    exact hinv.trans_inv r' (List.mem_of_mem_filter hr')
  · unfold SM.GameState.accept; dsimp only [] at hidxR ⊢
    have hci : aux'.idx = (hop2Commit st.2 Q u).idx := hidx'.trans (by cases u <;> simp [hop2Commit, hidx])
    have hcc : aux'.coins = (hop2Commit st.2 Q u).coins :=
      hcoins'.trans (by cases u <;> simp [hop2Commit, hcoins])
    rw [hci] at hidxR; rw [hcc]
    by_cases hR : R = Q
    · subst hR; rw [Function.update_self]; exact hsc hidxR
    · rw [Function.update_of_ne hR]
      have hidxR' : st.2.idx R ≠ none := by
        cases u <;> simpa [hop2Commit, Function.update_of_ne hR] using hidxR
      have hcoinsR : (hop2Commit st.2 Q u).coins R = st.2.coins R := by
        cases u <;> simp [hop2Commit, Function.update_of_ne hR]
      exact hcoinsR.symm ▸ hinv.coins_sc R hidxR'

/-- The party whose chain indices have parity `t % 2` (`0 ↦ .B`, `1 ↦ .A`). -/
@[expose] def partyOfParity (t : ℕ) : Party :=
  if t % 2 = 0 then .B else .A

@[simp] theorem partyOfParity_zero : partyOfParity 0 = .B := rfl
@[simp] theorem partyOfParity_one : partyOfParity 1 = .A := rfl

theorem partyOfParity_succ (t : ℕ) : partyOfParity (t + 1) = (partyOfParity t).other := by
  unfold partyOfParity Party.other
  by_cases h : t % 2 = 0
  · simp [h, show (t + 1) % 2 ≠ 0 by omega]
  · simp [h, show (t + 1) % 2 = 0 by omega]

@[simp] theorem partyOfParity_add_two (t : ℕ) : partyOfParity (t + 2) = partyOfParity t := by
  unfold partyOfParity; rw [Nat.add_mod_right]

theorem partyOfParity_succ_ne (t : ℕ) : partyOfParity (t + 1) ≠ partyOfParity t := by
  rw [partyOfParity_succ]; cases partyOfParity t <;> decide

@[expose] def patchGamePartyIdx {ℓ : ℕ} (m : ℕ) (rk : Ratchet.RootKey) (idx : Party → Option ℕ)
    (s : SM.GameState (GhostState Bytes) (CBC.Plain ℓ) Bytes) :
    SM.GameState (GhostState Bytes) (CBC.Plain ℓ) Bytes :=
  { s with st := fun Q => patchPartyIdx m rk (idx Q) (s.st Q) }

@[simp] theorem patchPartyIdx_party (m : ℕ) (rk : Ratchet.RootKey) (idx : Option ℕ)
    (g : GhostState Bytes) : (patchPartyIdx m rk idx g).party = g.party := by
  unfold patchPartyIdx; split <;> rfl

@[simp] theorem patchPartyIdx_chainEpochs (m : ℕ) (rk : Ratchet.RootKey) (idx : Option ℕ)
    (g : GhostState Bytes) : (patchPartyIdx m rk idx g).chainEpochs = g.chainEpochs := by
  unfold patchPartyIdx; split <;> rfl

@[simp] theorem patchPartyIdx_epoch (m : ℕ) (rk : Ratchet.RootKey) (idx : Option ℕ)
    (g : GhostState Bytes) : (patchPartyIdx m rk idx g).epoch = g.epoch := by
  unfold patchPartyIdx; split <;> rfl

@[simp] theorem hop2BadAt_patchPartyIdx (P : Params Bytes PQC) (s : BitVec 256)
    (m : ℕ) (rk : Ratchet.RootKey) (idx : Option ℕ) (g : GhostState Bytes) (c : Bytes) :
    hop2BadAt P s (patchPartyIdx m rk idx g) c = hop2BadAt P s g c := by
  unfold hop2BadAt; simp

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem hop2Absorbed_of_patchGamePartyIdx {ℓ : ℕ} (m : ℕ) (rk : Ratchet.RootKey)
    (st_L st_R : Hop2State Pt ℓ)
    (hst : st_L.1 = patchGamePartyIdx m rk st_R.2.idx st_R.1)
    (hbad : st_L.2.bad = st_R.2.bad) :
    Hop2Absorbed st_L ↔ Hop2Absorbed st_R := by
  unfold Hop2Absorbed
  rw [hst, hbad]; dsimp only [patchGamePartyIdx]
  simp only [patchPartyIdx_party, patchPartyIdx_chainEpochs]

@[simp] theorem patchGamePartyIdx_noBobEpoch0 {ℓ : ℕ} (m : ℕ) (rk : Ratchet.RootKey)
    (idx : Party → Option ℕ) (s : SM.GameState (GhostState Bytes) (CBC.Plain ℓ) Bytes)
    (Q : Party) :
    noBobSendInEpoch0 (patchGamePartyIdx m rk idx s) Q = noBobSendInEpoch0 s Q := rfl

theorem patchGamePartyIdx_epMgmt {ℓ : ℕ} (m : ℕ) (rk : Ratchet.RootKey)
    (idx : Party → Option ℕ) (s : SM.GameState (GhostState Bytes) (CBC.Plain ℓ) Bytes)
    (Δ qep : ℕ) (Q : Party) (bad : Bool) :
    (patchGamePartyIdx m rk idx s).epMgmt Δ qep Q bad =
      (s.epMgmt Δ qep Q bad).map (patchGamePartyIdx m rk idx) := by
  unfold SM.GameState.epMgmt SM.GameState.safeCh SM.GameState.leak patchGamePartyIdx
  dsimp only []; split_ifs <;> simp

theorem patchGamePartyIdx_record {ℓ : ℕ} (m : ℕ) (rk : Ratchet.RootKey)
    (idx : Party → Option ℕ) (s : SM.GameState (GhostState Bytes) (CBC.Plain ℓ) Bytes)
    (Δ : ℕ) (Q : Party) (st' : GhostState Bytes) (r : SM.Record (CBC.Plain ℓ) Bytes) (isChall :
        Bool) :
    (patchGamePartyIdx m rk idx s).record Δ Q (patchPartyIdx m rk (idx Q) st') r isChall =
      patchGamePartyIdx m rk idx (s.record Δ Q st' r isChall) := by
  unfold SM.GameState.record SM.GameState.safeCh patchGamePartyIdx
  congr 1; funext R; by_cases hR : R = Q <;> simp [hR, Function.update]

theorem patchGamePartyIdx_accept {ℓ : ℕ} (m : ℕ) (rk : Ratchet.RootKey)
    (idx idx' : Party → Option ℕ) (s : SM.GameState (GhostState Bytes) (CBC.Plain ℓ) Bytes)
    (Q : Party) (st' : GhostState Bytes) (pos : SM.Pos)
    (hother : ∀ R ≠ Q, idx' R = idx R) :
    (patchGamePartyIdx m rk idx s).accept Q (patchPartyIdx m rk (idx' Q) st') pos =
      patchGamePartyIdx m rk idx' (s.accept Q st' pos) := by
  unfold SM.GameState.accept SM.GameState.delete patchGamePartyIdx
  dsimp only []; congr 1; funext R; by_cases hR : R = Q
  · subst hR; simp [Function.update_self]
  · simp [Function.update_of_ne hR, hother R hR]

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem hop2DeliverPost_patchPartyIdx {ℓ : ℕ} (P : Params Bytes PQC) (s : BitVec 256)
    (Q : Party) (c : Bytes) (m : ℕ) (rk : Ratchet.RootKey) (idx : Option ℕ)
    (g₀ : GhostState Bytes) (r : SM.Record (CBC.Plain ℓ) Bytes) :
    hop2DeliverPost (Pt := Pt) P s Q c (patchPartyIdx m rk idx g₀) r =
      hop2DeliverPost (Pt := Pt) P s Q c g₀ r := by
  funext o _; unfold hop2DeliverPost; cases o <;> simp [hop2BadAt_patchPartyIdx]

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem hop2InjectPost_patchPartyIdx {ℓ : ℕ} (P : Params Bytes PQC) (qep : ℕ) (s : BitVec 256)
    (Q : Party) (c : Bytes) (m : ℕ) (rk : Ratchet.RootKey) (idx : Option ℕ)
    (g₀ : GhostState Bytes) :
    hop2InjectPost (Pt := Pt) (ℓ := ℓ) P qep s Q c (patchPartyIdx m rk idx g₀) =
      hop2InjectPost (Pt := Pt) (ℓ := ℓ) P qep s Q c g₀ := by
  funext o _; unfold hop2InjectPost; cases o <;> simp [hop2BadAt_patchPartyIdx]

@[expose] def hop2HybPrf (k : ℕ) (rc : Ratchet.RootKey × BitVec 256) : Hop2Hyb Pt :=
  ⟨k, rc, fun I => evalQuery (Input := Pt) (Tag := BitVec 256) I⟩

@[expose] def hop2HybPrg (P : Params Bytes PQC) (encPt : Pt → Bytes) (k' : ℕ)
    (u_chall : BitVec 256) : Hop2Hyb Pt :=
  let rc := Ratchet.rootExpand P.C.F (keyToBytes32 u_chall)
  pureStepHyb k' rc ((extractPRF P.C.F encPt).tag rc.1)

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
@[simp] theorem hop2HybPrf_k (k : ℕ) (rc : Ratchet.RootKey × BitVec 256) :
    (hop2HybPrf (Pt := Pt) k rc).k = k := rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
@[simp] theorem hop2HybPrf_chall (k : ℕ) (rc : Ratchet.RootKey × BitVec 256) :
    (hop2HybPrf (Pt := Pt) k rc).chall = rc := rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
@[simp] theorem hop2HybPrf_step (k : ℕ) (rc : Ratchet.RootKey × BitVec 256) (I : Pt) :
    (hop2HybPrf (Pt := Pt) k rc).step I = evalQuery (Input := Pt) (Tag := BitVec 256) I := rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
@[simp] theorem hop2HybPrg_k (P : Params Bytes PQC) (encPt : Pt → Bytes) (k' : ℕ)
    (u_chall : BitVec 256) :
    (hop2HybPrg P encPt k' u_chall).k = k' := rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem hop2OffChainOut_some_props {ℓ : ℕ} (P : Params Bytes PQC)
    (g : GhostState Bytes) (msg : SignalMessage) (sc : SenderChain) (rc u : BitVec 256)
    (hs : SpkHop2.SessionSenderInv P g.session)
    (st' : GhostState Bytes) (t' i' : ℕ) (m' : CBC.Plain ℓ) (upd : Option (Hop2Upd Pt))
    (h : hop2OffChainOut (Pt := Pt) P ℓ g msg sc rc u = some ((st', t', i', m'), upd)) :
    upd = some ⟨none, rc, none⟩ ∧
    st'.party = g.party ∧
    SpkHop2.SessionSenderInv P st'.session := by
  unfold hop2OffChainOut at h; dsimp only [] at h
  cases hcc : rootCreateChain P.C (Ratchet.rootExpand P.C.F (keyToBytes32 u)).1
    msg.senderRatchetKey (KeyPair.generate P.C rc).privateKey with
  | error _ => simp [hcc] at h
  | ok p2 =>
    rcases p2 with ⟨rk2, ck2⟩; rw [hcc] at h; dsimp only [] at h
    rcases htr : SessionState.tryDecryptFromRecord P.C P.spqr (P.expectedAddrs g.party)
      msg .whisper rc _ with ⟨r_tr, s_out⟩
    rw [htr] at h
    cases r_tr with
    | error _ => simp at h
    | ok m_plain =>
      injection h with hpair
      rcases Prod.mk.inj hpair with ⟨h4, rfl⟩
      rcases Prod.mk.inj h4 with ⟨rfl, _⟩
      have hs_step : SpkHop2.SessionSenderInv P
          { g.session with
            previousCounter := if sc.chainKey.index = 0 then 0 else sc.chainKey.index - 1
            rootKey := rk2
            receiverChains := RatchetState.evictReceiverChains
              (g.session.receiverChains ++ [⟨msg.senderRatchetKey,
                some ⟨(Ratchet.rootExpand P.C.F (keyToBytes32 u)).2, 0⟩, []⟩])
            senderChain := some ⟨KeyPair.generate P.C rc, ⟨ck2.key, 0⟩⟩ } :=
        ⟨hs.1, fun sc' hsc' => by cases hsc'; exact ⟨rc, rfl⟩⟩
      exact ⟨rfl, rfl, SpkHop2.tryDecryptFromRecord_preserve_sender P (P.expectedAddrs g.party)
        msg rc _ s_out m_plain hs_step htr⟩

omit [SampleableType Pt] in
theorem hop2Recv_run_at_succ {ℓ : ℕ} (P : Params Bytes PQC)
    (Dh : DHFun (BitVec 256) Pt) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (k : ℕ) (rc_L : Ratchet.RootKey × BitVec 256)
    (g : GhostState Bytes) (c : Bytes) (rc : BitVec 256) (st : Hop2State Pt ℓ)
    (msg : SignalMessage) (T : Pt) (sc : SenderChain)
    (hidx : st.2.idx g.party = some (k + 1))
    (htry : SignalMessage.tryFrom P.codec c = .ok msg)
    (hfind :
        (g.session.receiverChains.findIdx? (·.senderRatchetKey == msg.senderRatchetKey)).isNone =
        true)
    (hdec : decT msg.senderRatchetKey = some T)
    (hT : ¬ (T = 0 ∨ encT T ≠ msg.senderRatchetKey))
    (hsc : g.session.senderChain = some sc)
    (hQ0 : Dh.dh (st.2.coins g.party) T ≠ 0) :
    (hop2Recv (ℓ := ℓ) P Dh encT decT (hop2HybPrf k rc_L) g c rc).run st =
      (fun u => (hop2OffChainOut P ℓ g msg sc rc u, st)) <$>
        evalQuery (Input := Pt) (Tag := BitVec 256) (Dh.dh (st.2.coins g.party) T) :=
  hop2Recv_run_at_gt_k (fun _ => rfl) (by simp) hidx htry hfind hdec hT hsc hQ0

omit [SampleableType Pt] in
theorem hop2Recv_run_at_succ_made_none {ℓ : ℕ} (P : Params Bytes PQC)
    (Dh : DHFun (BitVec 256) Pt) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (h : Hop2Hyb Pt)
    (g : GhostState Bytes) (c : Bytes) (rc : BitVec 256) (st : Hop2State Pt ℓ)
    (msg : SignalMessage) (T : Pt) (sc : SenderChain)
    (hidx : st.2.idx g.party = some h.k)
    (htry : SignalMessage.tryFrom P.codec c = .ok msg)
    (hfind :
        (g.session.receiverChains.findIdx? (·.senderRatchetKey == msg.senderRatchetKey)).isNone =
        true)
    (hdec : decT msg.senderRatchetKey = some T)
    (hT : ¬ (T = 0 ∨ encT T ≠ msg.senderRatchetKey))
    (hsc : g.session.senderChain = some sc)
    (hQ0 : Dh.dh (st.2.coins g.party) T ≠ 0)
    (hmade : st.2.made.lookup (h.k, Dh.dh (st.2.coins g.party) T) = none) :
    (hop2Recv (ℓ := ℓ) P Dh encT decT h g c rc).run st =
      (fun r => (hop2OffChainOut P ℓ g msg sc rc r.1, r.2)) <$>
        (hop2Lazy h.k (Dh.dh (st.2.coins g.party) T)).run st := by
  have hkey : hop2LazyKey P Dh encT decT h g c st =
      some ((h.k, Dh.dh (st.2.coins g.party) T), msg, sc) := by
    simp [hop2LazyKey, htry, hidx, hfind, hdec, hT, hsc, hQ0, hmade]
  simpa only [withLazy_self] using
    hop2Recv_run_of_hop2LazyKey_some P Dh encT decT h g c rc st.2.lazy st
      (h.k, Dh.dh (st.2.coins g.party) T) msg sc hkey

theorem hop2Recv_run_at_succ_made_some {ℓ : ℕ} (P : Params Bytes PQC)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (hX : X25519RealizesDh P.C Dh encPt encT)
    (k : ℕ) (u_chall : BitVec 256)
    (g : GhostState Bytes) (c : Bytes) (rc : BitVec 256) (st : Hop2State Pt ℓ)
    (msg : SignalMessage) (T : Pt) (sc : SenderChain)
    (hidx : st.2.idx g.party = some (k + 1))
    (htry : SignalMessage.tryFrom P.codec c = .ok msg)
    (hfind :
        (g.session.receiverChains.findIdx? (·.senderRatchetKey == msg.senderRatchetKey)).isNone =
        true)
    (hdec : decT msg.senderRatchetKey = some T)
    (hT : ¬ (T = 0 ∨ encT T ≠ msg.senderRatchetKey))
    (hsc : g.session.senderChain = some sc)
    (hQ0 : Dh.dh (st.2.coins g.party) T ≠ 0)
    (hmade : st.2.made.lookup (k + 1, Dh.dh (st.2.coins g.party) T) =
      some (Ratchet.rootExpand P.C.F (keyToBytes32 u_chall)).2) :
    (hop2Recv (ℓ := ℓ) P Dh encT decT (hop2HybPrg P encPt (k + 1) u_chall) g c rc).run st =
      pure (hop2OffChainOut P ℓ g msg sc rc u_chall, st) := by
  have hM := CryptoGames.LibsignalSM.Proofs.Refinement.libX25519Rel_model hX
  have hT0 : T ≠ 0 := fun h0 => hT (Or.inl h0)
  have hencT : encT T = msg.senderRatchetKey := Decidable.of_not_not fun hne => hT (Or.inr hne)
  have hpub : msg.senderRatchetKey.bytes.toList = encPt T :=
    hencT ▸ CryptoGames.LibsignalSM.Proofs.Refinement.encT_bytes_toList hX T
  have hrc0 : Dh.dh rc T ≠ 0 := hM.dh_ne_zero rc T hT0
  have hcc2 := CryptoGames.LibsignalSM.Proofs.Refinement.rootCreateChain_generate_honest
    P.C hM (Ratchet.rootExpand P.C.F (keyToBytes32 u_chall)).1 rc hT0 hpub
  have hnotlt : ¬ (k + 1 + 1 < k + 1) := by omega
  have hne : k + 1 + 1 ≠ k + 1 := by omega
  unfold hop2Recv hop2DH hop2RecvHalf hop2SendHalf hop2OffChainOut hop2HybPrg pureStepHyb
  simp only [htry, StateT.run_bind, StateT.run_get, pure_bind, hidx, hfind, ↓reduceIte,
    hdec, hT, hsc, hQ0, le_refl, hmade, StateT.run_pure, stateT_lift_run_hop2,
    hrc0, hnotlt, hne, rootExpand_extractPRF_eq_rootPRNG_up, hcc2]
  rcases SessionState.tryDecryptFromRecord P.C P.spqr (P.expectedAddrs g.party)
    msg .whisper rc _ with ⟨r_tr, _⟩
  cases r_tr <;> rfl

omit [SampleableType Pt] in
theorem hop2Recv_run_of_idx_none {ℓ : ℕ} (P : Params Bytes PQC)
    (Dh : DHFun (BitVec 256) Pt) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (h : Hop2Hyb Pt) (g : GhostState Bytes) (c : Bytes) (rc : BitVec 256) (st : Hop2State Pt ℓ)
    (hidx : st.2.idx g.party = none) :
    (hop2Recv (ℓ := ℓ) P Dh encT decT h g c rc).run st =
      pure (((sessionSchemeU P ℓ).receive g c rc).map (fun r => (r, none)), st) := by
  unfold hop2Recv
  cases htry : SignalMessage.tryFrom P.codec c with
  | error _ => simp [StateT.run_pure, sessionSchemeU, Params.receive, htry]
  | ok _ => simp [StateT.run_bind, StateT.run_get, hidx, StateT.run_pure]

@[expose] def hop2NonDhOut (P : Params Bytes PQC) (ℓ : ℕ) (g : GhostState Bytes) (c : Bytes)
    (rc : BitVec 256) : Hop2Out Pt ℓ :=
  match SignalMessage.tryFrom P.codec c with
  | .error _ => none
  | .ok msg =>
    if (g.session.receiverChains.findIdx? (·.senderRatchetKey == msg.senderRatchetKey)).isNone then
      none
    else
      ((sessionSchemeU P ℓ).receive g c rc).map (fun r => (r, none))

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem hop2NonDhOut_snd_none {ℓ : ℕ} (P : Params Bytes PQC) (g : GhostState Bytes)
    (c : Bytes) (rc : BitVec 256) (x :
        (GhostState Bytes × ℕ × ℕ × CBC.Plain ℓ) × Option (Hop2Upd Pt))
    (hx : x ∈ hop2NonDhOut (Pt := Pt) P ℓ g c rc) :
    x.2 = none := by
  simp only [Option.mem_def, hop2NonDhOut] at hx
  cases htry : SignalMessage.tryFrom P.codec c with
  | error _ => simp [htry] at hx
  | ok msg =>
    rw [htry] at hx; dsimp only [] at hx
    split_ifs at hx
    simp only [Option.map_eq_some_iff] at hx
    rcases hx with ⟨_, _, rfl⟩; rfl

omit [SampleableType Pt] in
theorem hop2Recv_run_of_idx_some_non_dh {ℓ : ℕ} (P : Params Bytes PQC)
    (Dh : DHFun (BitVec 256) Pt) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (h : Hop2Hyb Pt) (m : ℕ) (g : GhostState Bytes) (c : Bytes) (rc : BitVec 256)
    (st : Hop2State Pt ℓ)
    (hidx : st.2.idx g.party = some m)
    (hnot : ¬ (∃ msg T sc,
      SignalMessage.tryFrom P.codec c = .ok msg ∧
      (g.session.receiverChains.findIdx? (·.senderRatchetKey == msg.senderRatchetKey)).isNone =
          true ∧
      decT msg.senderRatchetKey = some T ∧
      ¬ (T = 0 ∨ encT T ≠ msg.senderRatchetKey) ∧
      g.session.senderChain = some sc ∧
      Dh.dh (st.2.coins g.party) T ≠ 0)) :
    (hop2Recv (ℓ := ℓ) P Dh encT decT h g c rc).run st =
      pure (hop2NonDhOut P ℓ g c rc, st) := by
  unfold hop2Recv hop2NonDhOut
  cases htry : SignalMessage.tryFrom P.codec c with
  | error _ => simp [StateT.run_pure]
  | ok msg =>
    simp only [StateT.run_bind, StateT.run_get, pure_bind, hidx]
    by_cases hfind :
        (g.session.receiverChains.findIdx? (·.senderRatchetKey == msg.senderRatchetKey)).isNone =
        true
    · simp only [hfind, ↓reduceIte, hop2DH]
      cases hdec : decT msg.senderRatchetKey with
      | none => simp [StateT.run_pure]
      | some T =>
        dsimp only []
        by_cases hT : T = 0 ∨ encT T ≠ msg.senderRatchetKey
        · simp [hT, StateT.run_pure]
        · simp only [hT, ↓reduceIte]
          cases hsc : g.session.senderChain with
          | none => simp [StateT.run_pure]
          | some sc =>
            dsimp only []
            by_cases hQ0 : Dh.dh (st.2.coins g.party) T = 0
            · unfold hop2RecvHalf; simp [hQ0, StateT.run_pure, pure_bind]
            · exact absurd ⟨msg, T, sc, htry, hfind, hdec, hT, hsc, hQ0⟩ hnot
    · simp [hfind, StateT.run_pure]

@[expose] def IsDeliverOrInjectPost {ℓ : ℕ} (P : Params Bytes PQC) (qep : ℕ) (s : BitVec 256)
    (Q : Party) (c : Bytes) (g₀ : GhostState Bytes)
    (post : Hop2Out Pt ℓ → Hop2State Pt ℓ →
        Option (SM.RecvResult (CBC.Plain ℓ)) × Hop2State Pt ℓ) : Prop :=
  (∃ r, post = hop2DeliverPost P s Q c g₀ r) ∨ post = hop2InjectPost P qep s Q c g₀

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem IsDeliverOrInjectPost.isHop2Post {ℓ : ℕ} {P : Params Bytes PQC} {qep : ℕ} {s : BitVec 256}
    {Q : Party} {c : Bytes} {g₀ : GhostState Bytes}
    {post : Hop2Out Pt ℓ → Hop2State Pt ℓ → Option (SM.RecvResult (CBC.Plain ℓ)) × Hop2State Pt ℓ}
    (h : IsDeliverOrInjectPost (Pt := Pt) P qep s Q c g₀ post) :
    IsHop2Post P s Q c g₀ post := by
  rcases h with ⟨r, rfl⟩ | rfl
  · exact hop2DeliverPost_isHop2Post P s Q c g₀ r
  · exact hop2InjectPost_isHop2Post P qep s Q c g₀

omit [SampleableType Pt] in
theorem IsDeliverOrInjectPost.preserves_hop2GameInv {ℓ : ℕ} {P : Params Bytes PQC}
    {Dh : DHFun (BitVec 256) Pt} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt}
    {qep : ℕ} {s : BitVec 256} {h : Hop2Hyb Pt}
    {Q : Party} {c : Bytes} {rc : BitVec 256} {st : Hop2State Pt ℓ} {tbl : List (Pt × BitVec 256)}
    {post : Hop2Out Pt ℓ → Hop2State Pt ℓ → Option (SM.RecvResult (CBC.Plain ℓ)) × Hop2State Pt ℓ}
    (hpost : IsDeliverOrInjectPost (Pt := Pt) P qep s Q c (st.1.st Q) post)
    (hinv : Hop2GameInv P decT encT st)
    (z : (Hop2Out Pt ℓ × Hop2State Pt ℓ) × List (Pt × BitVec 256))
    (hz : z ∈ support ((simulateQ (lazyImpl (Pt := Pt))
      ((hop2Recv P Dh encT decT h (st.1.st Q) c rc).run st)).run tbl)) :
    Hop2GameInv P decT encT (post z.1.1 z.1.2).2 := by
  obtain ⟨⟨hst1, _, hidx, hcoins, _⟩, hsome⟩ := hop2Recv_support_hop2GameInv hinv hz
  have hkeep : ∀ {s' : SM.GameState (GhostState Bytes) (CBC.Plain ℓ) Bytes} {a' : Hop2Aux Pt},
      s'.st = st.1.st → s'.trans = st.1.trans → a'.idx = st.2.idx → a'.coins = st.2.coins →
      Hop2GameInv P decT encT (s', a') := fun hs' ht' hi' hc' =>
    ⟨fun R => hs' ▸ hinv.party_eq R, fun R => hs' ▸ hinv.sender_inv R,
      fun r hr => hinv.trans_inv r (ht' ▸ hr),
      fun R hR => hs' ▸ hc' ▸ hinv.coins_sc R (hi' ▸ hR)⟩
  cases ho : z.1.1 with
  | none => rcases hpost with ⟨r, rfl⟩ | rfl <;> exact hkeep (hst1 ▸ rfl) (hst1 ▸ rfl) hidx hcoins
  | some val =>
    rcases val with ⟨⟨st', t', i', m'⟩, u⟩
    obtain ⟨hp, hs, hsc⟩ := hsome st' t' i' m' u ho
    rcases hpost with ⟨r, rfl⟩ | rfl
    · dsimp only [hop2DeliverPost]; rw [hst1]
      exact hop2GameInv_of_accept hinv hidx hcoins hp hs hsc _ rfl rfl
    · dsimp only [hop2InjectPost]; split_ifs
      · exact hkeep (hst1 ▸ rfl) (hst1 ▸ rfl) hidx hcoins
      · rw [hst1]
        exact hop2GameInv_of_accept (aux2 := { z.1.2.2 with bad := z.1.2.2.bad || hop2BadAt P s (st.1.st Q) c })
          hinv hidx hcoins hp hs hsc _ rfl rfl
      · exact hkeep (hst1 ▸ rfl) (hst1 ▸ rfl) hidx hcoins

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem IsDeliverOrInjectPost.patchGamePartyIdx_step {ℓ : ℕ} {P : Params Bytes PQC}
    {qep : ℕ} {s : BitVec 256} {Q : Party} {c : Bytes} {g₀ : GhostState Bytes}
    {post : Hop2Out Pt ℓ → Hop2State Pt ℓ → Option (SM.RecvResult (CBC.Plain ℓ)) × Hop2State Pt ℓ}
    (hpost : IsDeliverOrInjectPost (Pt := Pt) P qep s Q c g₀ post)
    (m : ℕ) (rk : Ratchet.RootKey)
    (st_L st_R : Hop2State Pt ℓ)
    (hst1 : st_L.1 = patchGamePartyIdx m rk st_R.2.idx st_R.1)
    (hbad : st_L.2.bad = st_R.2.bad)
    (o_L o_R : Hop2Out Pt ℓ)
    (ho : o_L.map (·.1) = o_R.map (fun x =>
      (patchPartyIdx m rk ((hop2Commit st_R.2 Q x.2).idx Q) x.1.1, x.1.2)))
    (hother : ∀ x ∈ o_R, ∀ R ≠ Q, (hop2Commit st_R.2 Q x.2).idx R = st_R.2.idx R) :
    (post o_L st_L).1 = (post o_R st_R).1 ∧
    (post o_L st_L).2.1 = patchGamePartyIdx m rk (post o_R st_R).2.2.idx (post o_R st_R).2.1 ∧
    (post o_L st_L).2.2.bad = (post o_R st_R).2.2.bad ∧
    (post o_L st_L).2.2.lazy = st_L.2.lazy ∧
    (post o_R st_R).2.2.lazy = st_R.2.lazy ∧
    ((o_L = none ∧ o_R = none ∧
      (post o_L st_L).2.2 = st_L.2 ∧ (post o_R st_R).2.2 = st_R.2) ∨
     (∃ st_L' st_R' t' i' m' u_L u_R,
      o_L = some ((st_L', t', i', m'), u_L) ∧
      o_R = some ((st_R', t', i', m'), u_R) ∧
      (((post o_L st_L).2.2.idx = st_L.2.idx ∧
        (post o_L st_L).2.2.coins = st_L.2.coins ∧
        (post o_L st_L).2.2.made = st_L.2.made ∧
        (post o_R st_R).2.2.idx = st_R.2.idx ∧
        (post o_R st_R).2.2.coins = st_R.2.coins ∧
        (post o_R st_R).2.2.made = st_R.2.made) ∨
       ((post o_L st_L).2.2.idx = (hop2Commit st_L.2 Q u_L).idx ∧
        (post o_L st_L).2.2.coins = (hop2Commit st_L.2 Q u_L).coins ∧
        (post o_L st_L).2.2.made = (hop2Commit st_L.2 Q u_L).made ∧
        (post o_R st_R).2.2.idx = (hop2Commit st_R.2 Q u_R).idx ∧
        (post o_R st_R).2.2.coins = (hop2Commit st_R.2 Q u_R).coins ∧
        (post o_R st_R).2.2.made = (hop2Commit st_R.2 Q u_R).made)))) := by
  cases o_R with
  | none =>
    simp only [Option.map_none, Option.map_eq_none_iff] at ho; subst ho
    rcases hpost with ⟨r, rfl⟩ | rfl <;>
      exact ⟨rfl, hst1, hbad, rfl, rfl, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
  | some x_R =>
    rcases x_R with ⟨⟨st_R', t', i', m'⟩, u_R⟩
    simp only [Option.map_some, Option.map_eq_some_iff] at ho
    rcases ho with ⟨⟨⟨st_L', t_L, i_L, m_L⟩, u_L⟩, rfl, hpair⟩
    cases hpair
    have hoth : ∀ R ≠ Q, (hop2Commit st_R.2 Q u_R).idx R = st_R.2.idx R :=
      hother ((st_R', t', i', m'), u_R) (by simp)
    rcases hpost with ⟨r, rfl⟩ | rfl
    · dsimp only [hop2DeliverPost]
      refine ⟨hst1 ▸ rfl, ?_, by rw [hbad], by cases u_L <;> rfl, by cases u_R <;> rfl,
        Or.inr ⟨_, st_R', t', i', m', u_L, u_R, rfl, rfl, Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩⟩
      exact hst1 ▸ patchGamePartyIdx_accept m rk st_R.2.idx (hop2Commit st_R.2 Q u_R).idx st_R.1
        Q st_R' r.pos hoth
    · dsimp only [hop2InjectPost]
      rw [show st_L.1.trivial 3 ⟨Q.other, t', i'⟩ = st_R.1.trivial 3 ⟨Q.other, t', i'⟩ from hst1 ▸ rfl]
      split_ifs
      · exact ⟨rfl, hst1, by rw [hbad], rfl, rfl,
          Or.inr ⟨_, st_R', t', i', m', u_L, u_R, rfl, rfl, Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩⟩
      · cases u_L <;> cases u_R <;>
          exact ⟨rfl, hst1 ▸ patchGamePartyIdx_accept m rk st_R.2.idx _ st_R.1 Q st_R'
            ⟨Q.other, t', i'⟩ hoth, by simp [hop2Commit, hbad], rfl, rfl,
            Or.inr ⟨_, st_R', t', i', m', _, _, rfl, rfl, Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩⟩
      · exact ⟨rfl, hst1 ▸ rfl, by rw [hbad], rfl, rfl,
          Or.inr ⟨_, st_R', t', i', m', u_L, u_R, rfl, rfl, Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩⟩

end Hop2Coupling
end CryptoVerification.E2E.SpkHop1
