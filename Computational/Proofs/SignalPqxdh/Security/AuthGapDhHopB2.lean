/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHopB1 -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.RoKemHop
import VCVio.EvalDist.Monad.Basic
import VCVio.OracleComp.EvalDist.Measure
import Computational.Proofs.SpecLemmas.SignalPqxdh.Game

public section

set_option autoImplicit false

open scoped ENNReal
open MeasureTheory
open OracleSpec OracleComp
open SignalPqxdh SignalPqxdh.Security

namespace Proofs.SignalPqxdh.Security

export _root_.SignalPqxdh.Security (runAuthShCrGenSPKPrim preCheckAuthSimPrim finishAuthSimBasePrim postKemAuthPrim runAuthShCrSendPrim pqxdhAuthShCrPrimImpl PausedShCrAuthData tryPauseAuthQueryPrim runWithFuelAuthShCrPrim stepUntilShCrFuelAuthPrim resumePausedAuthPrim AuthShCrFinishState choosePkAuthPrimAt findCollisionAuthPrim shcrReductionAuthAt shcrReductionAuthCore shcrReductionAuth)

private theorem ite_elim_false_first₂ {α β : Sort*} (R : α → β → Prop) {c : Prop} [Decidable c]
    {t₁ e₁ : α} {t₂ e₂ : β} (he : R e₁ e₂) (ht : R t₁ t₂) :
    R (if c then t₁ else e₁) (if c then t₂ else e₂) := by
  by_cases h : c <;> simp [h, ht, he]

theorem simulateQ_preCheckAuthSimPrim (S : Setup) (P : Primitives)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (st : AuthState S) (hV : ValidAuthSim S P st) :
    simulateQ (primBaseImpl P) (preCheckAuthSimPrim S sid u bundle m0 m1 st) =
      pure (preCheckAuthSim S P sid u bundle m0 m1 st) := by
  rcases validAuthSim_lengths_le S P st hV with ⟨hPrin, hSpk, hOpk⟩
  unfold preCheckAuthSimPrim preCheckAuthSim
  cases (m0.length != m1.length)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases st.usedSendSessions.contains sid
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases st.principals.find? (fun (idx, _) => idx == u.val) with
      | none => rfl
      | some p =>
        rcases p with ⟨_, uEntry⟩
        dsimp only
        rw [simulateQ_bind, simulateQ_findHonestPrincipalPrim S P st.principals bundle.ikB hPrin,
          pure_bind]
        refine ite_elim_false_first₂ (fun m₁ m₂ => simulateQ (primBaseImpl P) m₁ = pure m₂) ?_ rfl
        rw [simulateQ_bind,
            simulateQ_koskBundleOkPrim S P st.principals st.spkBundles st.opkEntries st.advKeys
              bundle hPrin hSpk hOpk hV.2.2.2,
            pure_bind]
        cases (!koskBundleOk P st.principals st.spkBundles st.opkEntries st.advKeys bundle) <;>
          rfl
    · rfl
  · rfl

theorem simulateQ_finishAuthSimBasePrim (S : Setup) (P : Primitives)
    (sid : SessionId S) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (uInfo : PrincipalEntry × Option (Nat × PrincipalEntry) × Bytes)
    (ekASk ephASk spqrCoins ss kemCt : Bytes) (st : AuthState S) :
    simulateQ (primBaseImpl P) (finishAuthSimBasePrim S sid bundle m0 m1 uInfo ekASk ephASk
      spqrCoins ss kemCt st) =
      finishAuthSimBase S P sid bundle m0 m1 uInfo ekASk ephASk spqrCoins ss kemCt st := by
  unfold finishAuthSimBasePrim finishAuthSimBase
  rcases uInfo with ⟨uEntry, peerPrincipal?, msgPlain⟩
  dsimp only
  simp only [simulateQ_bind]
  rw [simulateQ_primQ_x25519Base, pure_bind,
      simulateQ_primQ_x25519, pure_bind,
      simulateQ_primQ_x25519, pure_bind,
      simulateQ_primQ_x25519, pure_bind,
      simulateQ_primQ_x25519, pure_bind]
  have h_dh4 : (bundle.opkB?.map (fun _ => P.x25519 ekASk (bundle.opkB?.map Prod.snd |>.getD []))) =
      bundle.opkB?.map (fun (_, opkPk) => P.x25519 ekASk opkPk) := by
    cases bundle.opkB? <;> rfl
  rw [h_dh4, simulateQ_evalHkdfOrRoPrim]
  congr 1; ext ⟨drKey, roCache'⟩
  rw [simulateQ_primQ_x25519Base, pure_bind,
      simulateQ_primQ_x25519, pure_bind,
      simulateQ_evalRootKdfOrRoPrim]
  congr 1; ext ⟨⟨rk1, ck1_0⟩, rootRoCache'⟩
  rw [simulateQ_primQ_chainKdfSeed, pure_bind,
      simulateQ_primQ_chainKdfNext, pure_bind,
      simulateQ_primQ_spqrInitSend, pure_bind]
  cases P.spqrInitSend drKey.pqrKey spqrCoins with
  | none => rfl
  | some spqrTriple =>
    rcases spqrTriple with ⟨_pqrStA, spqrSalt?, pqRatchetMsg⟩
    dsimp only
    rw [simulateQ_bind, simulateQ_primQ_deriveMsgKeys, pure_bind,
        simulateQ_bind, simulateQ_primQ_aeadEnc, pure_bind]
    rfl

theorem simulateQ_postKemAuthPrim (S : Setup) (P : Primitives)
    (sid : SessionId S) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (uInfo : PrincipalEntry × Option (Nat × PrincipalEntry) × Bytes)
    (hst : AuthShCrState S) (ss kemCt : Bytes) :
    simulateQ (primBaseImpl P) (postKemAuthPrim S sid bundle m0 m1 uInfo hst ss kemCt) =
      postKem4 sid bundle uInfo (finishAuthSimBase S P sid bundle m0 m1) hst ss kemCt := by
  unfold postKemAuthPrim postKem4
  simp only [simulateQ_bind, simulateQ_pure, simulateQ_embedUnif,
    simulateQ_finishAuthSimBasePrim S P sid bundle m0 m1 uInfo _ _ _ ss kemCt hst.base,
    map_eq_bind_pure_comp]
  rfl

theorem simulateQ_runAuthShCrSendPrim (S : Setup) (P : Primitives)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (hst : AuthShCrState S) (hV : ValidAuthSim S P hst.base) :
    simulateQ (primBaseImpl P) ((runAuthShCrSendPrim S sid u bundle m0 m1).run hst) =
      (runAuthShCrSend true S P sid u bundle m0 m1).run hst := by
  rcases validAuthSim_lengths_le S P hst.base hV with ⟨hPrin, _, _⟩
  dsimp only [runAuthShCrSendPrim, runAuthShCrSend, runShCrInitiate4, StateT.run]
  rw [simulateQ_bind, simulateQ_preCheckAuthSimPrim S P sid u bundle m0 m1 hst.base hV, pure_bind]
  cases preCheckAuthSim S P sid u bundle m0 m1 hst.base with
  | none => rfl
  | some uInfo =>
    dsimp only
    simp only [simulateQ_bind, simulateQ_embedUnif]
    congr 1; ext ekASk
    congr 1; ext kemCoins
    congr 1; ext ephASk
    congr 1; ext spqrCoins
    rw [simulateQ_checkBundleSigsPrim S P hst.base.principals bundle hPrin, pure_bind]
    split_ifs
    · rfl
    · rw [simulateQ_bind, simulateQ_primQ_kemEncaps, pure_bind]
      cases P.kemEncaps bundle.pqspkB kemCoins with
      | none => rfl
      | some sc =>
        rcases sc with ⟨ss, kemCt⟩
        dsimp only
        rw [simulateQ_bind, simulateQ_finishAuthSimBasePrim S P sid bundle m0 m1 uInfo ekASk ephASk
          spqrCoins ss kemCt hst.base,
            map_eq_bind_pure_comp]
        rfl

@[expose] def _root_.SignalPqxdh.Security.PausedShCrAuthData.toPaused
    {S : Setup} (P : Primitives)
    (d : PausedShCrAuthData S) : PausedShCrKem S (AuthState S) where
  bundle := d.bundle
  resume := fun ss kemCt =>
    postKem4 d.sid d.bundle d.uInfo
      (finishAuthSimBase S P d.sid d.bundle d.m0 d.m1) d.hst ss kemCt >>= fun y =>
      (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
        (StateT (AuthShCrState S) ProbComp) + pqxdhAuthShCrSimImpl true S P)
        (d.cont y.1)).run y.2

abbrev PausedShCrAuthData.toPaused {S : Setup} (P : Primitives)
    (d : PausedShCrAuthData S) : PausedShCrKem S (AuthState S) :=
  _root_.SignalPqxdh.Security.PausedShCrAuthData.toPaused P d

@[simp] theorem PausedShCrAuthData.toPaused_bundle {S : Setup} (P : Primitives)
    (d : PausedShCrAuthData S) : (PausedShCrAuthData.toPaused P d).bundle = d.bundle := rfl

@[expose] def tryPauseAuthQueryData (S : Setup) (P : Primitives)
    (sIdx : Nat) (gq : AuthQuery S)
    (cont : (authSpec S).Range gq → OracleComp (unifSpec + authSpec S) Bool)
    (hst : AuthShCrState S) : Option (PausedShCrAuthData S) :=
  match gq, cont with
  | .sendOPK u i bundle m0 m1, cont =>
    if bundle.opkB?.isNone then none
    else
      match preCheckAuthSim S P (.sendOPK u i) u bundle m0 m1 hst.base with
      | none => none
      | some uInfo =>
        if !checkBundleSigs P hst.base.principals bundle then none
        else if hst.sendCount == sIdx then
          some { sid := .sendOPK u i, bundle := bundle, m0 := m0, m1 := m1, uInfo := uInfo, hst :=
            hst, cont := cont }
        else none
  | .sendNoOPK u i bundle m0 m1, cont =>
    if bundle.opkB?.isSome then none
    else
      match preCheckAuthSim S P (.sendNoOPK u i) u bundle m0 m1 hst.base with
      | none => none
      | some uInfo =>
        if !checkBundleSigs P hst.base.principals bundle then none
        else if hst.sendCount == sIdx then
          some { sid := .sendNoOPK u i, bundle := bundle, m0 := m0, m1 := m1, uInfo := uInfo, hst :=
            hst, cont := cont }
        else none
  | _, _ => none

theorem simulateQ_tryPauseAuthQueryPrim (S : Setup) (P : Primitives) (sIdx : Nat) (gq : AuthQuery S)
    (cont : (authSpec S).Range gq → OracleComp (unifSpec + authSpec S) Bool)
    (hst : AuthShCrState S)
    (hV : ValidAuthSim S P hst.base) :
    simulateQ (primBaseImpl P) (tryPauseAuthQueryPrim S sIdx gq cont hst) =
      pure (tryPauseAuthQueryData S P sIdx gq cont hst) := by
  rcases validAuthSim_lengths_le S P hst.base hV with ⟨hPrin, _, _⟩
  cases gq with
  | sendOPK u i bundle m0 m1 =>
    dsimp only [tryPauseAuthQueryPrim, tryPauseAuthQueryData]
    cases bundle.opkB?.isNone
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [simulateQ_bind, simulateQ_preCheckAuthSimPrim S P (.sendOPK u i) u bundle m0 m1 hst.base
        hV, pure_bind]
      cases preCheckAuthSim S P (.sendOPK u i) u bundle m0 m1 hst.base with
      | none => rfl
      | some uInfo =>
        dsimp only
        rw [simulateQ_bind, simulateQ_checkBundleSigsPrim S P hst.base.principals bundle hPrin,
          pure_bind]
        split_ifs <;> rfl
    · rfl
  | sendNoOPK u i bundle m0 m1 =>
    dsimp only [tryPauseAuthQueryPrim, tryPauseAuthQueryData]
    cases bundle.opkB?.isSome
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [simulateQ_bind, simulateQ_preCheckAuthSimPrim S P (.sendNoOPK u i) u bundle m0 m1 hst.base
        hV, pure_bind]
      cases preCheckAuthSim S P (.sendNoOPK u i) u bundle m0 m1 hst.base with
      | none => rfl
      | some uInfo =>
        dsimp only
        rw [simulateQ_bind, simulateQ_checkBundleSigsPrim S P hst.base.principals bundle hPrin,
          pure_bind]
        split_ifs <;> rfl
    · rfl
  | _ => rfl

theorem tryPauseAuthQueryData_some_props (S : Setup) (P : Primitives) (sIdx : Nat) (gq : AuthQuery
  S)
    (cont : (authSpec S).Range gq → OracleComp (unifSpec + authSpec S) Bool)
    (hst : AuthShCrState S) (d : PausedShCrAuthData S)
    (hSome : tryPauseAuthQueryData S P sIdx gq cont hst = some d) :
    d.hst = hst ∧
    (∀ f, (∀ out, IsQueryBoundP (cont out) (fun q => isGameQuery q = true) f) →
      ∀ out, IsQueryBoundP (d.cont out) (fun q => isGameQuery q = true) f) := by
  cases gq with
  | sendOPK u i bundle m0 m1 =>
    dsimp only [tryPauseAuthQueryData] at hSome
    cases h_opk : bundle.opkB?.isNone <;> rw [h_opk] at hSome
    · simp only [Bool.false_eq_true, ↓reduceIte] at hSome
      cases hPre : preCheckAuthSim S P (.sendOPK u i) u bundle m0 m1 hst.base <;> rw [hPre] at hSome
      · cases hSome
      · dsimp only at hSome
        split_ifs at hSome
        injection hSome with hd
        subst hd
        exact ⟨rfl, fun f hf out => hf out⟩
    · simp at hSome
  | sendNoOPK u i bundle m0 m1 =>
    dsimp only [tryPauseAuthQueryData] at hSome
    cases h_opk : bundle.opkB?.isSome <;> rw [h_opk] at hSome
    · simp only [Bool.false_eq_true, ↓reduceIte] at hSome
      cases hPre : preCheckAuthSim S P (.sendNoOPK u i) u bundle m0 m1 hst.base <;>
        rw [hPre] at hSome
      · cases hSome
      · dsimp only at hSome
        split_ifs at hSome
        injection hSome with hd
        subst hd
        exact ⟨rfl, fun f hf out => hf out⟩
    · simp at hSome
  | genSPK _ _ => cases hSome
  | recvOPK _ _ _ _ => cases hSome
  | recvNoOPK _ _ _ _ => cases hSome
  | initPrin _ => cases hSome
  | corruptIK _ => cases hSome
  | genOPK _ _ _ => cases hSome
  | roQuery _ => cases hSome
  | roRootQuery _ _ => cases hSome
  | revealDhSecrets => cases hSome
  | registerKey _ => cases hSome

@[expose] def ValidPausedShCrAuthData (S : Setup) (P : Primitives) (N : ℕ) (d : PausedShCrAuthData S) : Prop
  :=
  ValidAuthSim S P d.hst.base ∧
  ∃ f, d.hst.recvKemRecs.length + f ≤ N ∧
    ∀ out, IsQueryBoundP (d.cont out) (fun q => isGameQuery q = true) f

end Proofs.SignalPqxdh.Security
