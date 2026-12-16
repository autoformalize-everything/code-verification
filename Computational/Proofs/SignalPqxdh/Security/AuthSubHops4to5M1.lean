/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.AuthMuBounded -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.AuthSubHops4to5
import Computational.Proofs.SpecLemmas.SignalPqxdh.Game

/-!
# Multi-Key `INT-CTXT` Reduction Query Bounds

Proves encryption, forgery, and primitive-oracle query bounds (`MuBounded`) for
`aeadMuIntReductionAuth`.
-/

public section

set_option autoImplicit false

open OracleSpec OracleComp MeasureTheory ENNReal BigOperators

namespace SignalPqxdh.Security

open SignalPqxdh
open SignalPqxdh.Security.FgGapDh

theorem muBounded_runAuthSendMuPrim (S : Setup)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (hst : AuthHybridStateFixed S) :
    MuBounded (runAuthSendMuPrim S sid u bundle m0 m1 hst) 1 0 (perQueryAuthPrimBudget S) := by
  unfold runAuthSendMuPrim perQueryAuthPrimBudget
  refine muBounded_bind_le 1 0 2
    (muBounded_embedPrimMu _ 0 0 (S.N_dh * 14 + 16)
        (primBounded_prepAuthIntSendPrim S sid u bundle m0 m1 hst))
    (fun p? => ?_)
  cases p? with
  | none => exact muBounded_pure'
  | some p =>
    dsimp only
    refine muBounded_bind_le (E1 := 1) (D1 := 0) (P1 := 2) 0 0 0 ?_ (fun _ => muBounded_pure')
    refine muBounded_ite ?_ ?_
    · exact muBounded_bind_le 0 0 0 (muBounded_encOnceMuQ _ _ _) (fun _ => muBounded_pure')
    · refine muBounded_bind_le (E1 := 0) (D1 := 0) (P1 := 1) 0 0 1 (muBounded_primMuQ _)
        (fun _ => ?_)
      exact muBounded_bind_le 0 0 0 (muBounded_primMuQ _) (fun _ => muBounded_pure')

theorem muBounded_finishAuthRecvScheduleMuPrim {S : Setup}
    (kEntry : PrincipalEntry) (msg : PreKeyMsg)
    (recvCount : Nat) (mkSaltCache : AuthMkSaltCache S) (sp : AuthIntRecvSchedPrep S) :
    MuBounded (finishAuthRecvScheduleMuPrim kEntry msg recvCount mkSaltCache sp) 0 1 2 := by
  unfold finishAuthRecvScheduleMuPrim
  have hF : ∀ i ad ct (r : Option (DRKey × Bytes × Bytes × Bytes × List (Bytes × DRKey) ×
        List ((Bytes × Bytes) × (Bytes × Bytes))) × AuthMkSaltCache S),
      MuBounded (do let _ ← tryForgeMuQ i ad ct; return r) 0 1 2 := fun i ad ct r =>
    muBounded_bind_le 0 0 0 (muBounded_tryForgeMuQ i ad ct) (fun _ => muBounded_pure')
  dsimp only
  refine muBounded_ite ?_ ?_
  · cases sp.matchedSess? with
    | none => exact hF _ _ _ _
    | some s =>
      dsimp only
      refine muBounded_ite (muBounded_ite muBounded_pure' (hF _ _ _ _)) ?_
      refine muBounded_ite ?_ (hF _ _ _ _)
      cases mkSaltCache.find? (fun (k, _) => mkSaltKeyMatch k s.sid sp.spqrSalt?) with
      | some entry => rcases entry with ⟨_, r0, _⟩; exact hF _ _ _ _
      | none => exact hF _ _ _ _
  · refine muBounded_bind_le 0 0 1 (muBounded_primMuQ _) (fun _ => ?_)
    refine muBounded_bind_le 0 0 0 (muBounded_primMuQ _) (fun pt? => ?_)
    cases pt? <;> exact muBounded_pure'

theorem muBounded_evalAuthRecvScheduleMuPrim (S : Setup)
    (hstDec : AuthHybridState S) (recvCount : Nat) (mkSaltCache : AuthMkSaltCache S)
    (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry) (opkPk? : Option Bytes)
    (secrets : Bytes) (msg : PreKeyMsg) :
    MuBounded
      (evalAuthRecvScheduleMuPrim S hstDec recvCount mkSaltCache kEntry bEntry opkPk? secrets msg)
      0 1 (S.N_dh * 2 + S.N_sess_tot * 10 + 8) := by
  unfold evalAuthRecvScheduleMuPrim
  refine muBounded_bind_le 0 1 2
    (muBounded_embedPrimMu _ 0 0 (S.N_dh * 2 + S.N_sess_tot * 10 + 6)
      (primBounded_prepAuthIntRecvSchedPrim S hstDec kEntry bEntry opkPk? secrets msg))
    (fun sp? => ?_)
  cases sp? with
  | none => exact muBounded_pure'
  | some sp => exact muBounded_finishAuthRecvScheduleMuPrim kEntry msg recvCount mkSaltCache sp

theorem muBounded_stepAuthMuPrim (S : Setup) (q : AuthQuery S) (hst : AuthHybridStateFixed S) :
    MuBounded (stepAuthMuPrim S q hst)
      (if isAuthSendQuery (.inr q) then 1 else 0)
      (if isAuthRecvQuery (.inr q) then 1 else 0)
      (perQueryAuthPrimBudget S) := by
  unfold stepAuthMuPrim
  cases q with
  | sendOPK u i bundle m0 m1 =>
    simp only [isAuthSendQuery, isAuthRecvQuery, ↓reduceIte]
    split <;>
      [exact muBounded_pure'; exact muBounded_runAuthSendMuPrim S (.sendOPK u i) u bundle m0 m1 hst]
  | sendNoOPK u i bundle m0 m1 =>
    simp only [isAuthSendQuery, isAuthRecvQuery, ↓reduceIte]
    split <;>
      [exact muBounded_pure';
       exact muBounded_runAuthSendMuPrim S (.sendNoOPK u i) u bundle m0 m1 hst]
  | recvOPK k j o msg =>
    simp only [isAuthSendQuery, isAuthRecvQuery, ↓reduceIte]
    unfold perQueryAuthPrimBudget
    refine muBounded_bind_le 0 1 (S.N_dh * 2 + S.N_sess_tot * 10 + 8)
      (muBounded_embedPrimMu _ 0 0 (S.N_dh * 4 + 8)
        (primBounded_prepareAuthRecvOPKPrim S k j o msg hst.toAuthHybridState))
      (fun prep? => ?_)
    cases prep? with
    | none => exact muBounded_pure'
    | some prep =>
      exact muBounded_bind_le 0 0 0
        (muBounded_evalAuthRecvScheduleMuPrim S prep.hstDec
          hst.recvCount hst.mkSaltCache prep.kEntry prep.bEntry prep.opkPk? prep.secrets msg)
        (fun _ => muBounded_pure')
  | recvNoOPK k j l msg =>
    simp only [isAuthSendQuery, isAuthRecvQuery, ↓reduceIte]
    unfold perQueryAuthPrimBudget
    refine muBounded_bind_le 0 1 (S.N_dh * 2 + S.N_sess_tot * 10 + 8)
      (muBounded_embedPrimMu _ 0 0 (S.N_dh * 4 + 8)
        (primBounded_prepareAuthRecvNoOPKPrim S k j l msg hst.toAuthHybridState))
      (fun prep? => ?_)
    cases prep? with
    | none => exact muBounded_pure'
    | some prep =>
      exact muBounded_bind_le 0 0 0
        (muBounded_evalAuthRecvScheduleMuPrim S prep.hstDec
          hst.recvCount hst.mkSaltCache prep.kEntry prep.bEntry prep.opkPk? prep.secrets msg)
        (fun _ => muBounded_pure')
  | initPrin u | corruptIK u | genSPK u j | genOPK u j o | registerKey sk | roQuery secrets
  | roRootQuery rk dh | revealDhSecrets =>
    simp only [isAuthSendQuery, isAuthRecvQuery, ↓reduceIte]
    unfold perQueryAuthPrimBudget
    exact muBounded_embedPrimMu _ 0 0 (S.N_dh * 14 + S.N_sess_tot * 10 + 18)
      ((primBounded_stepAuthOtherPrim true S _ hst).mono (by omega))

theorem muBounded_aeadMuIntReductionAuthRun (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    MuBounded (aeadMuIntReductionAuthRun S A.1)
      S.N_send_tot S.N_recv_tot (b.q_total * perQueryAuthPrimBudget S + S.N_dh * 5) := by
  unfold aeadMuIntReductionAuthRun
  refine muBounded_bind_le S.N_send_tot S.N_recv_tot
    (b.q_total * perQueryAuthPrimBudget S + S.N_dh * 5)
    (muBounded_unifMu ($ᵗ Bool) 0 0 0) (fun secb => ?_)
  have hStep : MuBounded
      (runWithMuStep (stepAuthMuPrim S) A.1.run (AuthHybridStateFixed.empty S secb))
      S.N_send_tot S.N_recv_tot (b.q_total * perQueryAuthPrimBudget S) :=
    ⟨isQueryBoundP_runWithMuStep_counted isMuEncQuery (fun _ h => by cases h)
      isAuthSendQuery (fun _ h => by cases h) (stepAuthMuPrim S)
      (fun gq st => (muBounded_stepAuthMuPrim S gq st).1)
      A.1.run S.N_send_tot (QueryBounded.auth_send A.2) (AuthHybridStateFixed.empty S secb),
     isQueryBoundP_runWithMuStep_counted isMuForgeQuery (fun _ h => by cases h)
      isAuthRecvQuery (fun _ h => by cases h) (stepAuthMuPrim S)
      (fun gq st => (muBounded_stepAuthMuPrim S gq st).2.1)
      A.1.run S.N_recv_tot (QueryBounded.auth_recv A.2) (AuthHybridStateFixed.empty S secb),
     isQueryBoundP_runWithMuStep_prim
      (stepAuthMuPrim S) (perQueryAuthPrimBudget S)
      (fun gq st => (muBounded_stepAuthMuPrim S gq st).2.2)
      A.1.run b.q_total (QueryBounded.auth_total A.2) (AuthHybridStateFixed.empty S secb)⟩
  exact muBounded_bind_le 0 0 (S.N_dh * 5) hStep (fun _ => muBounded_pure')

theorem aeadMuIntReductionAuth_bounded (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    (aeadMuIntReductionAuth S b A).Bounded :=
  muBounded_aeadMuIntReductionAuthRun S b A

end SignalPqxdh.Security
