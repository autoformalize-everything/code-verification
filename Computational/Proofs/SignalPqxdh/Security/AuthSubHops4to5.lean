/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.AuthHopInterface -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionsAuthAead -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.SigHopA -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.FgGapDhA -- shake: keep
import Computational.Proofs.SignalPqxdh.Security.FgGapDhC -- shake: keep

/-!
# Helper lemmas for `pqxdh_auth` post-handshake sub-hops 4–5 (`G3.8 → G4 → G5`)

Defines `PrimBaseSpec` step liftings, `cacheAuthAdvKeys` commutation lemmas, and query-bound
combinators over `AeadIntSimSpec` for the AEAD sub-hops of `pqxdh_auth`.
-/

public section

set_option autoImplicit false

open OracleSpec OracleComp MeasureTheory ENNReal BigOperators

namespace SignalPqxdh.Security

open SignalPqxdh
open _root_.Proofs.SignalPqxdh.Security
open _root_.Proofs.SignalPqxdh.Security.FgGapDh
  (initSessionSlotIdx initSessionSlotIdx_sendOPK_lt initSessionSlotIdx_sendNoOPK_lt
   initSessionSlotIdx_inj_of_lt RelProbUpToBad simulateQ_relProbUpToBad
   evalDist_simulateQ_eq_of_step_or_bad)

@[expose] def cacheAuthAdvKeys {S : Setup} (P : Primitives) (hst : AuthHybridState S) : AuthHybridState S :=
  { hst with
    base := { hst.base with
      advKeys := hst.base.advKeys.map (fun (_, pk) => (P.pow8 pk, pk)) } }

@[simp] theorem eraseAuthEvents_idem {S : Setup} (hst : AuthHybridState S) :
    eraseAuthEvents (eraseAuthEvents hst) = eraseAuthEvents hst := rfl

@[simp] theorem eraseAuthEvents_empty (S : Setup) (secb : Bool) :
    eraseAuthEvents (AuthHybridState.empty S secb) = AuthHybridState.empty S secb := rfl

@[simp] theorem allHonestEcPksAuth_eraseAuthEvents {S : Setup} (P : Primitives)
    (hst : AuthHybridState S) :
    allHonestEcPksAuth P (eraseAuthEvents hst) = allHonestEcPksAuth P hst := rfl

@[simp] theorem hasEcPkCollisionAuth_eraseAuthEvents {S : Setup} (P : Primitives)
    (hst : AuthHybridState S) :
    hasEcPkCollisionAuth P (eraseAuthEvents hst) = hasEcPkCollisionAuth P hst := rfl

@[simp] theorem hasBadSigAuth_eraseAuthEvents {S : Setup} (hst : AuthHybridState S) :
    hasBadSigAuth (eraseAuthEvents hst) = hasBadSigAuth hst := rfl

@[simp] theorem hasKemPkCollisionAuth_eraseAuthEvents {S : Setup} (hst : AuthHybridState S) :
    hasKemPkCollisionAuth (eraseAuthEvents hst) = hasKemPkCollisionAuth hst := rfl

@[simp] theorem hasBadKemShCrAuth_eraseAuthEvents {S : Setup} (P : Primitives)
    (hst : AuthHybridState S) :
    hasBadKemShCrAuth P (eraseAuthEvents hst) = hasBadKemShCrAuth P hst := rfl

@[simp] theorem finalizeAuthGame_false_eraseAuthEvents {S : Setup} (useRo : Bool)
    (P : Primitives) (b' : Bool) (hst : AuthHybridState S) :
    finalizeAuthGame (σ := AuthHybridState S) useRo false S P b' (eraseAuthEvents hst) =
      finalizeAuthGame (σ := AuthHybridState S) useRo false S P b' hst := rfl

@[simp] theorem finalizeAuthGame_cacheAuthAdvKeys {S : Setup} (useRo checkAuth : Bool)
    (P : Primitives) (b' : Bool) (hst : AuthHybridState S) :
    finalizeAuthGame (σ := AuthHybridState S) useRo checkAuth S P b' (cacheAuthAdvKeys P hst) =
      finalizeAuthGame (σ := AuthHybridState S) useRo checkAuth S P b' hst := rfl

@[simp] theorem simulateQ_primQ_spqrInitSend (P : Primitives) (k coins : Bytes) :
    simulateQ (primBaseImpl P) (primQ (.spqrInitSend k coins)) =
      (pure (P.spqrInitSend k coins) : ProbComp (primSpec.Range (.spqrInitSend k coins))) := rfl

@[simp] theorem simulateQ_primQ_spqrInitRecv (P : Primitives) (k msg : Bytes) :
    simulateQ (primBaseImpl P) (primQ (.spqrInitRecv k msg)) =
      (pure (P.spqrInitRecv k msg) : ProbComp (primSpec.Range (.spqrInitRecv k msg))) := rfl

@[simp] theorem simulateQ_primQ_rootCreateChain (P : Primitives) (rk dh : Bytes) :
    simulateQ (primBaseImpl P) (primQ (.rootCreateChain rk dh)) =
      (pure (P.rootCreateChain rk dh) : ProbComp (primSpec.Range (.rootCreateChain rk dh))) := rfl

@[simp] theorem simulateQ_primQ_chainKdfSeed (P : Primitives) (ck : Bytes) :
    simulateQ (primBaseImpl P) (primQ (.chainKdfSeed ck)) =
      (pure (P.chainKdfSeed ck) : ProbComp (primSpec.Range (.chainKdfSeed ck))) := rfl

@[simp] theorem simulateQ_primQ_chainKdfNext (P : Primitives) (ck : Bytes) :
    simulateQ (primBaseImpl P) (primQ (.chainKdfNext ck)) =
      (pure (P.chainKdfNext ck) : ProbComp (primSpec.Range (.chainKdfNext ck))) := rfl

@[simp] theorem simulateQ_primQ_deriveMsgKeys (P : Primitives) (mkSeed : Bytes)
    (salt? : Option Bytes) :
    simulateQ (primBaseImpl P) (primQ (.deriveMsgKeys mkSeed salt?)) =
      (pure (P.deriveMsgKeys mkSeed salt?) :
        ProbComp (primSpec.Range (.deriveMsgKeys mkSeed salt?))) := rfl

@[simp] theorem simulateQ_primQ_aeadEnc (P : Primitives) (mk : MessageKeys) (ad pt : Bytes) :
    simulateQ (primBaseImpl P) (primQ (.aeadEnc mk ad pt)) =
      (pure (P.aeadEnc mk ad pt) : ProbComp (primSpec.Range (.aeadEnc mk ad pt))) := rfl

@[simp] theorem simulateQ_primQ_aeadDec (P : Primitives) (mk : MessageKeys) (ad ct : Bytes) :
    simulateQ (primBaseImpl P) (primQ (.aeadDec mk ad ct)) =
      (pure (P.aeadDec mk ad ct) : ProbComp (primSpec.Range (.aeadDec mk ad ct))) := rfl

@[simp] theorem evalHkdfOrRo_true_eq_pure (P : Primitives)
    (roCache : List (Bytes × DRKey)) (secrets : Bytes) :
    evalHkdfOrRo true P roCache secrets = evalHkdfRoPure roCache secrets := rfl

@[simp] theorem evalRootKdfOrRo_true_eq_pure (P : Primitives)
    (rootRoCache : List ((Bytes × Bytes) × (Bytes × Bytes))) (rk dh : Bytes) :
    evalRootKdfOrRo true P rootRoCache rk dh = evalRootKdfRoPure rootRoCache rk dh := rfl

theorem simulateQ_mapMPrim {α β : Type} (P : Primitives)
    (f : α → OracleComp PrimBaseSpec β) (fPure : α → β)
    (hf : ∀ a, simulateQ (primBaseImpl P) (f a) = pure (fPure a)) :
    ∀ (L : List α), simulateQ (primBaseImpl P) (mapMPrim f L) = pure (L.map fPure)
  | [] => rfl
  | x :: xs => by
    simp only [mapMPrim, simulateQ_bind, hf x, pure_bind, List.map_cons]
    rw [simulateQ_mapMPrim P f fPure hf xs, pure_bind]
    rfl

theorem primBounded_checkBundleProvenanceExactPrim (S : Setup)
    (principals : List (Nat × PrincipalEntry))
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (opkEntries : List ((Nat × Nat × Nat) × OpkEntry))
    (bundle : PreKeyBundleInput) :
    PrimBounded (checkBundleProvenanceExactPrim S principals spkBundles opkEntries bundle)
      (S.N_dh * 4) := by
  unfold checkBundleProvenanceExactPrim
  have h1 : S.N_dh * 2 + S.N_dh * 2 = S.N_dh * 4 := by omega
  rw [← h1]
  refine primBounded_bind_le (S.N_dh * 2)
    (primBounded_findHonestPrincipalPrim S principals bundle.ikB) (fun r => ?_)
  cases r with
  | none => exact primBounded_pure'
  | some kp =>
    rcases kp with ⟨k, _⟩
    dsimp only
    cases bundle.opkB? with
    | none => exact primBounded_pure'
    | some opkPair =>
      rcases opkPair with ⟨_, opkPk⟩
      dsimp only
      have hopk : PrimBounded
          (anyMPrim (fun ((u, _, _), e) => do
            let p1 ← primQ (.pow8 e.opkPk)
            let p2 ← primQ (.pow8 opkPk)
            return (u == k && p1 == p2)) (opkEntries.take S.N_dh))
          (S.N_dh * 2) := by
        refine primBounded_anyMPrim_take _ 2 S.N_dh opkEntries (fun ((u, _, _), e) => ?_)
        refine primBounded_bind_le 1 (primBounded_primQ _) (fun _ => ?_)
        exact primBounded_bind_le 0 (primBounded_primQ _) (fun _ => primBounded_pure')
      exact primBounded_bind_le 0 hopk (fun _ => primBounded_pure')

theorem primBounded_sameOpkPkPrim (o1 o2 : Option Bytes) :
    PrimBounded (sameOpkPkPrim o1 o2) 2 := by
  unfold sameOpkPkPrim
  cases o1 <;> cases o2
  · exact primBounded_pure'
  · exact primBounded_pure'
  · exact primBounded_pure'
  · refine primBounded_bind_le 1 (primBounded_primQ _) (fun _ => ?_)
    exact primBounded_bind_le 0 (primBounded_primQ _) (fun _ => primBounded_pure')
theorem primBounded_matchIdealAuthHandshakePrim {S : Setup}
    (ikBPk spkBPk : Bytes) (opkBPk? : Option Bytes) (pqspkBPk : Bytes)
    (hdr : HandshakeHdr) (s : IdealAuthSession S) :
    PrimBounded (matchIdealAuthHandshakePrim ikBPk spkBPk opkBPk? pqspkBPk hdr s) 10 := by
  unfold matchIdealAuthHandshakePrim
  refine primBounded_bind_le 9 (primBounded_primQ _) (fun _ => ?_)
  refine primBounded_bind_le 8 (primBounded_primQ _) (fun _ => ?_)
  refine primBounded_bind_le 7 (primBounded_primQ _) (fun _ => ?_)
  refine primBounded_bind_le 6 (primBounded_primQ _) (fun _ => ?_)
  refine primBounded_bind_le 5 (primBounded_primQ _) (fun _ => ?_)
  refine primBounded_bind_le 4 (primBounded_primQ _) (fun _ => ?_)
  refine primBounded_bind_le 2 (primBounded_sameOpkPkPrim opkBPk? s.peerOpkPk?) (fun _ => ?_)
  refine primBounded_bind_le 1 (primBounded_primQ _) (fun _ => ?_)
  exact primBounded_bind_le 0 (primBounded_primQ _) (fun _ => primBounded_pure')

theorem primBounded_stepAuthOtherPrim (useRo : Bool) (S : Setup) (q : AuthQuery S)
    (hst : AuthHybridStateFixed S) :
    PrimBounded (stepAuthOtherPrim useRo S q hst) 4 := by
  unfold stepAuthOtherPrim
  cases q with
  | initPrin u =>
    dsimp only
    split
    · exact primBounded_pure'
    · refine primBounded_bind_le 2 (primBounded_embedUnif sampleScalar32 0) (fun _ => ?_)
      refine primBounded_bind_le 1 (primBounded_primQ _) (fun _ => ?_)
      refine primBounded_bind_le 1 (primBounded_embedUnif sampleScalar32 0) (fun _ => ?_)
      exact primBounded_bind_le 0 (primBounded_primQ _) (fun _ => primBounded_pure')
  | corruptIK u =>
    dsimp only
    cases hst.toAuthHybridState.base.principals.find? (fun (idx, _) => idx == u.val) <;>
      exact primBounded_pure'
  | genSPK u j =>
    dsimp only
    split
    · exact primBounded_pure'
    · cases hst.toAuthHybridState.base.principals.find? (fun (idx, _) => idx == u.val) with
      | none => exact primBounded_pure'
      | some p =>
        rcases p with ⟨_, uEntry⟩
        dsimp only
        refine primBounded_bind_le 4 (primBounded_embedUnif sampleScalar32 0) (fun _ => ?_)
        refine primBounded_bind_le 3 (primBounded_primQ _) (fun _ => ?_)
        refine primBounded_bind_le 3 (primBounded_embedUnif sampleRandom64 0) (fun _ => ?_)
        refine primBounded_bind_le 2 (primBounded_primQ _) (fun _ => ?_)
        refine primBounded_bind_le 1 primBounded_sampleKemKeyGenPrim (fun _ => ?_)
        refine primBounded_bind_le 1 (primBounded_embedUnif sampleRandom64 0) (fun _ => ?_)
        exact primBounded_bind_le 0 (primBounded_primQ _) (fun _ => primBounded_pure')
  | genOPK u j o =>
    dsimp only
    split
    · exact primBounded_pure'
    · refine primBounded_bind_le 1 (primBounded_embedUnif sampleScalar32 0) (fun _ => ?_)
      exact primBounded_bind_le 0 (primBounded_primQ _) (fun _ => primBounded_pure')
  | registerKey sk =>
    dsimp only
    split
    · exact primBounded_pure'
    · refine primBounded_bind_le 1 (primBounded_primQ _) (fun _ => ?_)
      exact primBounded_bind_le 0 (primBounded_primQ _) (fun _ => primBounded_pure')
  | roQuery secrets =>
    dsimp only
    split
    · exact primBounded_pure'
    · exact primBounded_bind_le 0
        (primBounded_evalHkdfOrRoPrim true _ secrets) (fun _ => primBounded_pure')
  | roRootQuery rk dh =>
    dsimp only
    split
    · exact primBounded_pure'
    · exact primBounded_bind_le 0
        (primBounded_embedUnif (evalRootKdfRoPure _ rk dh) 0) (fun _ => primBounded_pure')
  | revealDhSecrets =>
    dsimp only
    split <;> exact primBounded_pure'
  | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ =>
    exact primBounded_pure'

theorem primBounded_ite {α : Type} {P : Prop} [Decidable P]
    {t e : OracleComp PrimBaseSpec α} {n : Nat}
    (ht : PrimBounded t n) (he : PrimBounded e n) :
    PrimBounded (if P then t else e) n := by
  by_cases h : P <;> simp [h, ht, he]

theorem primBounded_bind_step {α β : Type}
    {oa : OracleComp PrimBaseSpec α} {f : α → OracleComp PrimBaseSpec β}
    {n : Nat} (m1 m2 : Nat)
    (h1 : PrimBounded oa m1) (h2 : ∀ a, PrimBounded (f a) m2)
    (h : m1 + m2 ≤ n := by omega) :
    PrimBounded (oa >>= f) n :=
  primBounded_mono (primBounded_bind h1 h2) h

@[simp]
theorem runWithPrimStep_query_inl {ιI : Type}
    {GSpec : OracleSpec.{0, 0} ιI} {St α : Type}
    (step : (q : ιI) → St → OracleComp PrimBaseSpec (GSpec.Range q × St))
    (n : Nat) (mx : (unifSpec + GSpec).Range (Sum.inl n) → OracleComp (unifSpec + GSpec) α)
    (st : St) :
    runWithPrimStep step (liftM (OracleSpec.query (Sum.inl n)) >>= mx) st =
      (liftM (OracleSpec.query (spec := PrimBaseSpec) (Sum.inl n)) >>=
        fun u => runWithPrimStep step (mx u) st) := rfl

@[simp]
theorem runWithPrimStep_query_inr {ιI : Type}
    {GSpec : OracleSpec.{0, 0} ιI} {St α : Type}
    (step : (q : ιI) → St → OracleComp PrimBaseSpec (GSpec.Range q × St))
    (gq : ιI) (mx : (unifSpec + GSpec).Range (Sum.inr gq) → OracleComp (unifSpec + GSpec) α)
    (st : St) :
    runWithPrimStep step (liftM (OracleSpec.query (Sum.inr gq)) >>= mx) st =
      (step gq st >>= fun p => runWithPrimStep step (mx p.1) p.2) := rfl

@[simp]
theorem runWithPrimStepFuel_query_inl {ιI : Type}
    {GSpec : OracleSpec.{0, 0} ιI} {St α : Type}
    (defaultVal : α)
    (step : (q : ιI) → St → OracleComp PrimBaseSpec (GSpec.Range q × St))
    (n : Nat) (mx : (unifSpec + GSpec).Range (Sum.inl n) → OracleComp (unifSpec + GSpec) α)
    (fuel : Nat) (st : St) :
    runWithPrimStepFuel defaultVal step (liftM (OracleSpec.query (Sum.inl n)) >>= mx) fuel st =
      (liftM (OracleSpec.query (spec := PrimBaseSpec) (Sum.inl n)) >>=
        fun u => runWithPrimStepFuel defaultVal step (mx u) fuel st) := rfl

@[simp]
theorem runWithPrimStepFuel_query_inr_zero {ιI : Type}
    {GSpec : OracleSpec.{0, 0} ιI} {St α : Type}
    (defaultVal : α)
    (step : (q : ιI) → St → OracleComp PrimBaseSpec (GSpec.Range q × St))
    (gq : ιI) (mx : (unifSpec + GSpec).Range (Sum.inr gq) → OracleComp (unifSpec + GSpec) α)
    (st : St) :
    runWithPrimStepFuel defaultVal step (liftM (OracleSpec.query (Sum.inr gq)) >>= mx) 0 st =
      pure (defaultVal, st) := rfl

@[simp]
theorem runWithPrimStepFuel_query_inr_succ {ιI : Type}
    {GSpec : OracleSpec.{0, 0} ιI} {St α : Type}
    (defaultVal : α)
    (step : (q : ιI) → St → OracleComp PrimBaseSpec (GSpec.Range q × St))
    (gq : ιI) (mx : (unifSpec + GSpec).Range (Sum.inr gq) → OracleComp (unifSpec + GSpec) α)
    (fuel : Nat) (st : St) :
    runWithPrimStepFuel defaultVal step
      (liftM (OracleSpec.query (Sum.inr gq)) >>= mx) (fuel + 1) st =
      (step gq st >>= fun p => runWithPrimStepFuel defaultVal step (mx p.1) fuel p.2) := rfl

theorem primBounded_checkBundleSpkHonIdealPeerPrim (S : Setup)
    (peerPrincipal? : Option (Nat × PrincipalEntry))
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (bundle : PreKeyBundleInput) :
    PrimBounded (checkBundleSpkHonIdealPeerPrim S peerPrincipal? spkBundles bundle)
      (S.N_dh * 2) := by
  unfold checkBundleSpkHonIdealPeerPrim
  cases peerPrincipal? with
  | none => exact primBounded_pure'
  | some kp =>
    rcases kp with ⟨k, pEntry⟩
    dsimp only
    refine primBounded_anyMPrim_take _ 2 S.N_dh spkBundles (fun ((u, _), b) => ?_)
    refine primBounded_bind_le 1 (primBounded_primQ _) (fun _ => ?_)
    exact primBounded_bind_le 0 (primBounded_primQ _) (fun _ => primBounded_pure')

theorem primBounded_prepAuthIntSendPrim (S : Setup) (sid : SessionId S) (u : Fin S.N_id)
    (bundle : PreKeyBundleInput) (m0 m1 : Bytes) (hst : AuthHybridStateFixed S) :
    PrimBounded (prepAuthIntSendPrim S sid u bundle m0 m1 hst) (S.N_dh * 14 + 16) := by
  unfold prepAuthIntSendPrim
  refine primBounded_ite primBounded_pure' (primBounded_ite primBounded_pure' ?_)
  cases hst.toAuthHybridState.base.principals.find? (fun (idx, _) => idx == u.val) with
  | none => exact primBounded_pure'
  | some up =>
    rcases up with ⟨_, uEntry⟩; dsimp only
    refine primBounded_bind_le (S.N_dh * 12 + 16)
        (primBounded_findHonestPrincipalPrim S _ bundle.ikB) (fun _ => ?_)
    refine primBounded_ite primBounded_pure' ?_
    refine primBounded_bind_le (S.N_dh * 6 + 13) (primBounded_koskBundleOkPrim S _ _ _ _ bundle)
        (fun _ => ?_)
    refine primBounded_ite primBounded_pure' ?_
    refine primBounded_bind_le (m := 0) (S.N_dh * 6 + 13) (primBounded_embedUnif sampleScalar32 0)
        (fun _ =>
      primBounded_bind_le (m := 0) (S.N_dh * 6 + 13) (primBounded_embedUnif sampleCoins32 0)
          (fun _ =>
      primBounded_bind_le (m := 0) (S.N_dh * 6 + 13) (primBounded_embedUnif sampleScalar32 0)
          (fun _ =>
      primBounded_bind_le (m := 0) (S.N_dh * 6 + 13) (primBounded_embedUnif sampleCoins32 0)
          (fun _ =>
      primBounded_bind_le (S.N_dh * 6 + 12) (primBounded_primQ _) (fun _ =>
      primBounded_bind_le (S.N_dh * 6 + 11) (primBounded_primQ _) (fun _ =>
      primBounded_ite primBounded_pure'
        (primBounded_bind_le (S.N_dh * 6 + 10) (primBounded_primQ _) (fun kemRes => ?_))))))))
    cases kemRes with
    | none => exact primBounded_pure'
    | some sc =>
      rcases sc with ⟨ss, kemCt⟩
      refine primBounded_bind_le (S.N_dh * 6 + 9) (primBounded_primQ _) (fun _ =>
        primBounded_bind_le (S.N_dh * 2 + 9)
            (primBounded_checkBundleProvenanceExactPrim S _ _ _ bundle) (fun ⟨_, _, _⟩ =>
        primBounded_bind_le 9 (primBounded_checkBundleSpkHonIdealPeerPrim S _ _ bundle) (fun _ =>
        primBounded_bind_le 8 (primBounded_primQ _) (fun _ =>
        primBounded_bind_le 7 (primBounded_primQ _) (fun _ =>
        primBounded_bind_le 6 (primBounded_primQ _) (fun _ =>
        primBounded_bind_le 5 (primBounded_primQ _) (fun _ =>
        primBounded_bind_le 4 (primBounded_primQ _) (fun _ =>
        primBounded_bind_le 3 (primBounded_primQ _) (fun _ => ?_)))))))))
      refine primBounded_bind_step 0 3 ?_ (fun _ => ?_)
      · refine primBounded_ite ?_ (primBounded_embedUnif _ 0)
        exact primBounded_bind_le (m := 0) 0 (primBounded_embedUnif sampleDRKey96 0)
            (fun _ => primBounded_pure')
      refine primBounded_bind_step 0 3 ?_ (fun _ => ?_)
      · refine primBounded_ite ?_ (primBounded_embedUnif _ 0)
        refine primBounded_bind_le (m := 0) 0 (primBounded_embedUnif sampleBytes32 0) (fun _ => ?_)
        exact primBounded_bind_le (m := 0) 0 (primBounded_embedUnif sampleBytes32 0)
            (fun _ => primBounded_pure')
      refine primBounded_bind_step 2 1 ?_ (fun _ => ?_)
      · refine primBounded_ite ?_ ?_
        · refine primBounded_bind_le (m := 0) 0 (primBounded_embedUnif sampleBytes32 0)
            (fun _ => ?_)
          exact primBounded_bind_le (m := 0) 0 (primBounded_embedUnif sampleBytes32 0)
              (fun _ => primBounded_pure')
        · refine primBounded_bind_le 1 (primBounded_primQ _) (fun _ => ?_)
          exact primBounded_bind_le 0 (primBounded_primQ _) (fun _ => primBounded_pure')
      refine primBounded_bind_le 0 (primBounded_primQ _) (fun spqrRes => ?_)
      cases spqrRes with
      | none => exact primBounded_pure'
      | some spqrTriple => rcases spqrTriple with ⟨_, _, _⟩; exact primBounded_pure'

theorem primBounded_finishPrepareAuthRecvPrim (S : Setup) (kVal jVal : Nat)
    (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry)
    (opkSk? opkPk? : Option Bytes)
    (mkFinish : List (Nat × UInt32 × UInt32 × Bytes) → Bool → AuthHybridState S →
      Option (DRKey × Bytes × Bytes × Bytes × List (Bytes × DRKey) ×
        List ((Bytes × Bytes) × (Bytes × Bytes))) → AuthResponse × AuthHybridState S)
    (msg : PreKeyMsg) (hst : AuthHybridState S) :
    PrimBounded (finishPrepareAuthRecvPrim S kVal jVal kEntry bEntry opkSk? opkPk? mkFinish msg hst)
      (S.N_dh * 2 + 7) := by
  unfold finishPrepareAuthRecvPrim
  refine primBounded_bind_le (S.N_dh * 2 + 6) (primBounded_primQ _) (fun _ => ?_)
  refine primBounded_bind_le (S.N_dh * 2 + 5) (primBounded_primQ _) (fun _ => ?_)
  refine primBounded_ite primBounded_pure' ?_
  refine primBounded_bind_le (S.N_dh * 2 + 4) (primBounded_primQ _) (fun ss? => ?_)
  cases ss? with
  | none => exact primBounded_pure'
  | some ss =>
    dsimp only
    have hDh4 : PrimBounded (match opkSk? with
        | some opkSk => do let d ← primQ (.x25519 opkSk msg.hdr.ekAPk); pure (some d)
        | none => pure none) 1 := by
      cases opkSk? <;>
        [exact primBounded_pure'; exact primBounded_bind_le 0 (primBounded_primQ _)
            (fun _ => primBounded_pure')]
    exact primBounded_bind_le (S.N_dh * 2 + 3) (primBounded_primQ _) (fun _ =>
      primBounded_bind_le (S.N_dh * 2 + 2) (primBounded_primQ _) (fun _ =>
      primBounded_bind_le (S.N_dh * 2 + 1) (primBounded_primQ _) (fun _ =>
      primBounded_bind_le (S.N_dh * 2) hDh4 (fun _ =>
      primBounded_bind_le 0 (primBounded_findHonestPrincipalPrim S _ msg.hdr.ikAPk)
          (fun _ => primBounded_pure')))))

theorem primBounded_prepareAuthRecvOPKPrim (S : Setup)
    (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk)
    (msg : PreKeyMsg) (hst : AuthHybridState S) :
    PrimBounded (prepareAuthRecvOPKPrim S k j o msg hst) (S.N_dh * 4 + 8) := by
  unfold prepareAuthRecvOPKPrim
  refine primBounded_ite primBounded_pure' (primBounded_ite primBounded_pure' ?_)
  refine primBounded_bind_le (S.N_dh * 2 + 7) (primBounded_koskSenderOkPrim S _ _ msg.hdr.ikAPk)
      (fun _ => ?_)
  refine primBounded_ite primBounded_pure' ?_
  split
  · exact primBounded_ite primBounded_pure' (primBounded_finishPrepareAuthRecvPrim S k.val j.val _ _
      _ _ _ msg hst)
  · exact primBounded_pure'

theorem primBounded_prepareAuthRecvNoOPKPrim (S : Setup)
    (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk)
    (msg : PreKeyMsg) (hst : AuthHybridState S) :
    PrimBounded (prepareAuthRecvNoOPKPrim S k j l msg hst) (S.N_dh * 4 + 8) := by
  unfold prepareAuthRecvNoOPKPrim
  refine primBounded_ite primBounded_pure' (primBounded_ite primBounded_pure' ?_)
  refine primBounded_bind_le (S.N_dh * 2 + 7) (primBounded_koskSenderOkPrim S _ _ msg.hdr.ikAPk)
      (fun _ => ?_)
  refine primBounded_ite primBounded_pure' ?_
  split
  · exact primBounded_finishPrepareAuthRecvPrim S k.val j.val _ _ _ _ _ msg hst
  · exact primBounded_pure'

theorem primBounded_prepAuthIntRecvSchedPrim (S : Setup) (hstDec : AuthHybridState S)
    (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry) (opkPk? : Option Bytes)
    (secrets : Bytes) (msg : PreKeyMsg) :
    PrimBounded (prepAuthIntRecvSchedPrim S hstDec kEntry bEntry opkPk? secrets msg)
      (S.N_dh * 2 + S.N_sess_tot * 10 + 6) := by
  unfold prepAuthIntRecvSchedPrim
  refine primBounded_bind_le (S.N_sess_tot * 10 + 6)
    (primBounded_findHonestPrincipalPrim S _ msg.hdr.ikAPk) (fun _ => ?_)
  refine primBounded_bind_le 6
    (primBounded_findMPrim_take _ 10 S.N_sess_tot hstDec.idealSessions
      (fun s => primBounded_matchIdealAuthHandshakePrim kEntry.ikAPk bEntry.spkPk opkPk?
          bEntry.pqspkPk msg.hdr s))
    (fun matchedSess? => ?_)
  refine primBounded_bind_step 0 6 ?_ (fun _ => ?_)
  · refine primBounded_ite ?_ (primBounded_embedUnif _ 0)
    cases matchedSess? with
    | some _ => exact primBounded_pure'
    | none =>
      exact primBounded_bind_le (m := 0) 0 (primBounded_embedUnif sampleDRKey96 0)
          (fun _ => primBounded_pure')
  refine primBounded_bind_le 5 (primBounded_primQ _) (fun _ => ?_)
  refine primBounded_bind_step 2 3 ?_ (fun _ => ?_)
  · cases matchedSess? with
    | none => exact primBounded_pure'
    | some _ =>
      refine primBounded_bind_le 1 (primBounded_primQ _) (fun _ => ?_)
      exact primBounded_bind_le 0 (primBounded_primQ _) (fun _ => primBounded_pure')
  refine primBounded_bind_step 0 3 ?_ (fun _ => ?_)
  · refine primBounded_ite ?_ (primBounded_embedUnif _ 0)
    cases matchedSess? with
    | some _ =>
      refine primBounded_ite primBounded_pure' ?_
      refine primBounded_bind_le (m := 0) 0 (primBounded_embedUnif sampleBytes32 0) (fun _ => ?_)
      exact primBounded_bind_le (m := 0) 0 (primBounded_embedUnif sampleBytes32 0)
          (fun _ => primBounded_pure')
    | none =>
      refine primBounded_bind_le (m := 0) 0 (primBounded_embedUnif sampleBytes32 0) (fun _ => ?_)
      exact primBounded_bind_le (m := 0) 0 (primBounded_embedUnif sampleBytes32 0)
          (fun _ => primBounded_pure')
  refine primBounded_bind_step 2 1 ?_ (fun _ => ?_)
  · refine primBounded_ite ?_ ?_
    · cases matchedSess? with
      | some _ =>
        refine primBounded_ite primBounded_pure' ?_
        refine primBounded_bind_le (m := 0) 0 (primBounded_embedUnif sampleBytes32 0) (fun _ => ?_)
        exact primBounded_bind_le (m := 0) 0 (primBounded_embedUnif sampleBytes32 0)
            (fun _ => primBounded_pure')
      | none =>
        refine primBounded_bind_le (m := 0) 0 (primBounded_embedUnif sampleBytes32 0) (fun _ => ?_)
        exact primBounded_bind_le (m := 0) 0 (primBounded_embedUnif sampleBytes32 0)
            (fun _ => primBounded_pure')
    · refine primBounded_bind_le 1 (primBounded_primQ _) (fun _ => ?_)
      exact primBounded_bind_le 0 (primBounded_primQ _) (fun _ => primBounded_pure')
  refine primBounded_bind_le 0 (primBounded_primQ _) (fun spqrRes => ?_)
  cases spqrRes with
  | none => exact primBounded_pure'
  | some spqrPair => rcases spqrPair with ⟨_, _⟩; exact primBounded_pure'

end SignalPqxdh.Security
