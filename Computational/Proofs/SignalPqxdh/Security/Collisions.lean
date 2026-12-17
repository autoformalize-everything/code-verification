/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.CollisionsC -- proof-setup: allow-public-import
import ProofLib.Solvers
import VCVio.EvalDist.Monad.Basic

public section

/-!
# EC and `dh2` Public-Key Collision Steps (`KeyInd` and `Auth`)

Proves per-step preservation and supermartingale bounds for `KeyInd` initiator `dh2` collisions
and `Auth` X25519 EC public-key collisions.
-/

set_option autoImplicit false

open OracleComp OracleSpec ENNReal MeasureTheory BigOperators

namespace SignalPqxdh.Security

open SignalPqxdh

attribute [local supp_simp] StateT.run_bind StateT.run_get StateT.run_set StateT.run_pure
  StateT.run_monadLift monadLift_self MonadAttach.mem_support_bind support_pure
  Set.mem_singleton_iff pure_bind bind_assoc

@[expose] def ValidPrincipalsSk (P : Primitives) (principals : List (Nat × PrincipalEntry)) : Prop :=
  ∀ e ∈ principals, e.2.secIKA0.length = 32 ∧ e.2.ikAPk = P.x25519Base e.2.secIKA0

@[expose] def ValidAdvKeysSk (P : Primitives) (advKeys : List (Bytes × Bytes)) : Prop :=
  ∀ kv ∈ advKeys, kv.1.length = 32 ∧ kv.2 = P.x25519Base kv.1

@[expose] def ValidKeyIndDh2 (S : Setup) (P : Primitives) (st : KeyIndState S) : Prop :=
  ValidKeyIndEc S st ∧ ValidPrincipalsSk P st.principals ∧ ValidAdvKeysSk P st.advKeys

theorem validKeyIndDh2_empty (S : Setup) (P : Primitives) (secb : Bool) :
    ValidKeyIndDh2 S P (KeyIndState.empty S secb) :=
  ⟨validEcLists_nil S, fun _ h => False.elim (List.not_mem_nil h),
   fun _ h => False.elim (List.not_mem_nil h)⟩

theorem exists_skB_of_koskBundleOk (P : Primitives)
    (principals : List (Nat × PrincipalEntry))
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (opkEntries : List ((Nat × Nat × Nat) × OpkEntry))
    (advKeys : List (Bytes × Bytes)) (bundle : PreKeyBundleInput)
    (hVP_sk : ValidPrincipalsSk P principals) (hAdv_sk : ValidAdvKeysSk P advKeys)
    (hKosk : (!koskBundleOk P principals spkBundles opkEntries advKeys bundle) = false) :
    ∃ skB : Bytes, skB.length = 32 ∧ P.pow8 (P.x25519Base skB) = P.pow8 bundle.ikB := by
  have hKosk' : koskBundleOk P principals spkBundles opkEntries advKeys bundle = true := by simpa using hKosk
  unfold koskBundleOk at hKosk'
  rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hKosk').1).1 with hId | hAdv
  · rcases Option.isSome_iff_exists.mp hId with ⟨⟨idx, entry⟩, hFind⟩
    have hPow := beq_iff_eq.mp (List.find?_eq_some_iff_append.mp hFind).1
    rcases hVP_sk (idx, entry) (List.mem_of_find?_eq_some hFind) with ⟨hLen, hPk⟩
    exact ⟨entry.secIKA0, hLen, by rw [← hPk, hPow]⟩
  · rcases List.any_eq_true.mp hAdv with ⟨⟨sk, pk'⟩, hMem, hBeq⟩
    rcases hAdv_sk (sk, pk') hMem with ⟨hLen, hPk⟩
    exact ⟨sk, hLen, by rw [← hPk, beq_iff_eq.mp hBeq]⟩

theorem runKeyIndInitiate_dh2_step (useRo : Bool) (S : Setup) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P)
    (sid : SessionId S) (hSend : IsSendSessionId S sid) (u : Fin S.N_id) (bundle : PreKeyBundleInput)
    (st : KeyIndState S) (s1 s2 : Nat) (hV : ValidKeyIndDh2 S P st) :
    (∀ x ∈ support ((runKeyIndInitiate useRo S P sid u bundle).run st), ValidKeyIndDh2 S P x.2) ∧
    probExpect ((runKeyIndInitiate useRo S P sid u bundle).run st)
      (fun x => dh2UpperPairPotential (dh2TaggedKeyInd S P x.2) s1 s2) ≤
      dh2UpperPairPotential (dh2TaggedKeyInd S P st) s1 s2 := by
  have hEcStep := (runKeyIndInitiate_ec_step useRo S P hP sid hSend u bundle st 0 0 hV.1).1
  have hp_keys : PreservesAt (fun s : KeyIndState S => (s.principals, s.advKeys)) st
      (runKeyIndInitiate useRo S P sid u bundle) :=
    PreservesAt.runKeyIndInitiate _ st useRo P sid u bundle (fun _ _ => rfl)
  refine ⟨fun x hx => ?_, ?_⟩
  · have hp1 : x.2.principals = st.principals := congrArg Prod.fst (hp_keys x hx)
    have hp2 : x.2.advKeys = st.advKeys := congrArg Prod.snd (hp_keys x hx)
    exact ⟨hEcStep x hx, hp1 ▸ hV.2.1, hp2 ▸ hV.2.2⟩
  rcases hV with ⟨⟨hVP, hVS, hVO, hVSess⟩, hVP_sk, hAdv_sk⟩
  unfold runKeyIndInitiate; dsimp only; simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases hFresh : st.sessions.any (fun e => e.sid == sid)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hFresh' : ((sessPksKeyInd S st).map Prod.fst).any (fun s => s == sid) = false := by
      simpa [sessPksKeyInd, List.any_map, Function.comp_def] using hFresh
    have hCons := validSessionIds_cons S sid ((sessPksKeyInd S st).map Prod.fst) hSend hVSess hFresh'
    have hNotInDh2 : ecSessSlotIdx S sid ∉ (dh2TaggedKeyInd S P st).map Prod.fst :=
      (map_fst_dh2TaggedKeyInd S P st).symm ▸ hCons.2
    cases st.principals.find? (fun (idx, _) => idx == u.val) with
    | none => simp [StateT.run_pure, probExpect_pure]
    | some p =>
      rcases p with ⟨_, uEntry⟩; dsimp only
      cases hKosk : !koskBundleOk P st.principals st.spkBundles st.opkEntries st.advKeys bundle
      · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
          monadLift_self, bind_assoc, pure_bind]
        rcases exists_skB_of_koskBundleOk P st.principals st.spkBundles st.opkEntries
          st.advKeys bundle hVP_sk hAdv_sk hKosk with ⟨skB, hSkB, hPowB⟩
        cases !(P.sigVerify (resolveSigPk P st.principals bundle.ikB) (encodeEC bundle.spkB) bundle.spkSig &&
            P.sigVerify (resolveSigPk P st.principals bundle.ikB) (encodeKEM bundle.pqspkB) bundle.pqspkSig)
        · simp only [Bool.false_eq_true, ↓reduceIte, probExpect_bind]
          rw [probExpect_swap sampleScalar32 sampleCoins32]
          apply probExpect_const_le_of_support; intro kemCoins _
          cases P.kemEncaps bundle.pqspkB kemCoins with
          | none => simp [StateT.run_pure, probExpect_pure]
          | some val =>
            rcases val with ⟨ss, kemCt⟩; dsimp only
            refine le_trans (probExpect_mono_of_support sampleScalar32 _
              (fun ekASk => dh2UpperPairPotential
                ((ecSessSlotIdx S sid, P.x25519 ekASk bundle.ikB) :: dh2TaggedKeyInd S P st) s1 s2)
              fun ekASk _ => probExpect_const_le_of_support _ _ _ fun x hx => ?_)
              (probExpect_dh2UpperPairPotential_cons_fresh_le P hP (dh2TaggedKeyInd S P st)
                (ecSessSlotIdx S sid) bundle.ikB skB hSkB hPowB s1 s2 hNotInDh2)
            simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self,
              bind_assoc, pure_bind, MonadAttach.mem_support_bind] at hx
            rcases hx with ⟨⟨drKeyReal, roCache'⟩, _, hx⟩
            split at hx <;>
              simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
                bind_assoc, pure_bind, MonadAttach.mem_support_bind] at hx
            swap; rcases hx with ⟨drKeyRand, _, hx⟩; all_goals
            cases hHon : findHonestPrincipal P st.principals bundle.ikB <;>
              (rw [hHon] at hx; simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hx
               subst hx; simp [dh2TaggedKeyInd, sessDh2sKeyInd])
        · simp only [↓reduceIte, StateT.run_pure, probExpect_bind, probExpect_pure,
            probExpect_const, le_rfl]
      · simp [StateT.run_pure, probExpect_pure]
  · simp [StateT.run_pure, probExpect_pure]

theorem pqxdhKeyIndImpl_dh2_step (useRo : Bool) (S : Setup) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P)
    (q : KeyIndQuery S) (st : KeyIndState S) (s1 s2 : Nat) (hV : ValidKeyIndDh2 S P st) :
    (∀ x ∈ support ((pqxdhKeyIndImpl useRo S P q).run st), ValidKeyIndDh2 S P x.2) ∧
    probExpect ((pqxdhKeyIndImpl useRo S P q).run st)
      (fun x => dh2UpperPairPotential (dh2TaggedKeyInd S P x.2) s1 s2) ≤
      dh2UpperPairPotential (dh2TaggedKeyInd S P st) s1 s2 := by
  have hEcStep := (pqxdhKeyIndImpl_ec_step useRo S P hP q st 0 0 hV.1).1
  let projDh2 := fun s : KeyIndState S => (s.principals, s.advKeys, dh2TaggedKeyInd S P s)
  have h_from_projDh2 : PreservesAt projDh2 st (pqxdhKeyIndImpl useRo S P q) →
      (∀ x ∈ support ((pqxdhKeyIndImpl useRo S P q).run st), ValidKeyIndDh2 S P x.2) ∧
      probExpect ((pqxdhKeyIndImpl useRo S P q).run st)
        (fun x => dh2UpperPairPotential (dh2TaggedKeyInd S P x.2) s1 s2) ≤
        dh2UpperPairPotential (dh2TaggedKeyInd S P st) s1 s2 := fun hp =>
    ⟨fun x hx => by
      have hp1 : x.2.principals = st.principals := congrArg Prod.fst (hp x hx)
      have hp2 : x.2.advKeys = st.advKeys := congrArg (Prod.fst ∘ Prod.snd) (hp x hx)
      exact ⟨hEcStep x hx, hp1 ▸ hV.2.1, hp2 ▸ hV.2.2⟩,
     probExpect_const_le_of_support _ _ _ fun x hx => by
      have hp3 : dh2TaggedKeyInd S P x.2 = dh2TaggedKeyInd S P st :=
        congrArg (Prod.snd ∘ Prod.snd) (hp x hx)
      rw [hp3]⟩
  cases q with
  | initPrin u =>
    refine ⟨fun x hx => ⟨hEcStep x hx, ?_⟩, ?_⟩
    · unfold pqxdhKeyIndImpl at hx; dsimp only at hx
      simp only [StateT.run_bind, StateT.run_get, pure_bind] at hx
      cases hFresh : st.principals.any (fun (idx, _) => idx == u.val)
      · rw [hFresh] at hx; supp_norm
        exact ⟨fun e he => (List.mem_cons.mp he).elim
          (fun h => h ▸ ⟨length_of_mem_support_sampleScalar32_coll ‹_›, rfl⟩) (hV.2.1 e), hV.2.2⟩
      · rw [hFresh] at hx; supp_norm; exact hV.2
    · unfold pqxdhKeyIndImpl; dsimp only; simp only [StateT.run_bind, StateT.run_get, pure_bind]
      cases st.principals.any (fun (idx, _) => idx == u.val)
      · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
          monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind,
          probExpect_bind, probExpect_pure, dh2TaggedKeyInd, sessDh2sKeyInd, probExpect_const, le_rfl]
      · simp [StateT.run_pure, probExpect_pure]
  | corruptIK u =>
    refine ⟨fun x hx => ⟨hEcStep x hx, ?_⟩, ?_⟩
    · unfold pqxdhKeyIndImpl at hx; dsimp only at hx
      simp only [StateT.run_bind, StateT.run_get, pure_bind] at hx
      cases hFind : st.principals.find? (fun (idx, _) => idx == u.val) with
      | none => rw [hFind] at hx; supp_norm; exact hV.2
      | some p =>
        rw [hFind] at hx; dsimp only at hx; supp_norm
        refine ⟨fun e he => ?_, hV.2.2⟩
        rcases List.mem_map.mp he with ⟨⟨idx, e0⟩, he0, heq⟩
        have h0 := hV.2.1 (idx, e0) he0
        dsimp only at heq; split_ifs at heq <;> (subst heq; exact h0)
    · unfold pqxdhKeyIndImpl; dsimp only; simp only [StateT.run_bind, StateT.run_get, pure_bind]
      cases st.principals.find? (fun (idx, _) => idx == u.val) <;>
        simp [StateT.run_set, StateT.run_pure, probExpect_pure, dh2TaggedKeyInd, sessDh2sKeyInd]
  | initiateOPK u i bundle =>
    unfold pqxdhKeyIndImpl; dsimp only; simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases bundle.opkB?.isNone
    · exact runKeyIndInitiate_dh2_step useRo S P hP (.sendOPK u i) trivial u bundle st s1 s2 hV
    · simp [StateT.run_pure, probExpect_pure, hV]
  | initiateNoOPK u i bundle =>
    unfold pqxdhKeyIndImpl; dsimp only; simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases bundle.opkB?.isSome
    · exact runKeyIndInitiate_dh2_step useRo S P hP (.sendNoOPK u i) trivial u bundle st s1 s2 hV
    · simp [StateT.run_pure, probExpect_pure, hV]
  | registerKey sk =>
    refine ⟨fun x hx => ⟨hEcStep x hx, ?_⟩, ?_⟩
    · unfold pqxdhKeyIndImpl registerAdvKey at hx; dsimp only at hx
      simp only [StateT.run_bind, StateT.run_get, pure_bind] at hx
      by_cases hLen : (sk.length != 32) = true
      · rw [hLen] at hx; supp_norm; exact hV.2
      · rw [Bool.eq_false_iff.mpr hLen] at hx; supp_norm
        have hSkLen : sk.length = 32 := by cond_solve
        exact ⟨hV.2.1, fun kv hkv => (List.mem_cons.mp hkv).elim (fun h => h ▸ ⟨hSkLen, rfl⟩) (hV.2.2 kv)⟩
    · unfold pqxdhKeyIndImpl registerAdvKey; dsimp only; simp only [StateT.run_bind, StateT.run_get, pure_bind]
      by_cases hLen : (sk.length != 32) = true
      · simp [hLen, StateT.run_pure, probExpect_pure]
      · simp [Bool.eq_false_iff.mpr hLen, StateT.run_set, probExpect_pure, dh2TaggedKeyInd, sessDh2sKeyInd]
  | testSession sid | revealSessionKey sid =>
    apply h_from_projDh2; unfold pqxdhKeyIndImpl; dsimp only
    repeat (first
      | with_reducible apply PreservesAt.pure
      | with_reducible apply PreservesAt.get_bind
      | ((with_reducible apply PreservesAt.set_bind); rfl)
      | ((with_reducible apply PreservesAt.set_bind);
          exact Prod.ext rfl (Prod.ext rfl (by
            simp only [projDh2, dh2TaggedKeyInd, sessDh2sKeyInd, List.map_map]
            exact List.map_congr_left fun e _ => by simp only [Function.comp_def]; cond_solve!)))
      | (split; try dsimp only))
  | genSPK _ _ | genOPK _ _ _ | acceptOPK _ _ _ _ | acceptNoOPK _ _ _ _
  | roQuery _ | revealDhSecrets | revealSpkSk _ _ =>
    apply h_from_projDh2; unfold pqxdhKeyIndImpl; dsimp only
    repeat (first
      | with_reducible apply PreservesAt.pure
      | with_reducible apply PreservesAt.get_bind
      | (with_reducible apply PreservesAt.liftM_bind; intro _)
      | ((with_reducible apply PreservesAt.recordKeyIndResp_pure); intro _; rfl)
      | ((with_reducible apply PreservesAt.set_bind); rfl)
      | (split; try dsimp only))

/-! ## `Auth` EC collision bound -/

@[expose] def sessPksAuth (S : Setup) (P : Primitives) (st : AuthState S) : List (SessionId S × Bytes) :=
  st.sessions.map (fun s => (s.sid, P.x25519Base s.ekASk))

@[expose] def ecTaggedAuth (S : Setup) (P : Primitives) (st : AuthState S) : List (Nat × Bytes) :=
  ecTaggedFromLists S P st.principals st.spkBundles st.opkEntries (sessPksAuth S P st)

@[expose] def ValidAuthEc (S : Setup) (P : Primitives) (st : AuthState S) : Prop :=
  ValidEcLists S st.principals st.spkBundles st.opkEntries ((sessPksAuth S P st).map Prod.fst) ∧
  st.usedSendSessions = (sessPksAuth S P st).map Prod.fst

theorem map_snd_ecTaggedAuth (S : Setup) (P : Primitives) (st : AuthState S) :
    (ecTaggedAuth S P st).map Prod.snd = allHonestEcPksAuth P st := by
  unfold ecTaggedAuth ecTaggedFromLists sessPksAuth allHonestEcPksAuth
  simp [HasAuthState.toAuthState, List.map_append, List.map_map, Function.comp_def]

theorem runAuthSend_ec_step (useRo : Bool) (S : Setup) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P)
    (sid : SessionId S) (hSend : IsSendSessionId S sid) (u : Fin S.N_id) (bundle : PreKeyBundleInput)
    (m0 m1 : Bytes) (st : AuthState S) (s1 s2 : Nat) (hV : ValidAuthEc S P st) :
    (∀ x ∈ support ((runAuthSend useRo S P sid u bundle m0 m1).run st), ValidAuthEc S P x.2) ∧
    probExpect ((runAuthSend useRo S P sid u bundle m0 m1).run st)
      (fun x => ecPairPotential P (ecTaggedAuth S P x.2) s1 s2) ≤
      ecPairPotential P (ecTaggedAuth S P st) s1 s2 := by
  rcases hV with ⟨⟨hVP, hVS, hVO, hVSess⟩, hUsed⟩
  have hV0 : ValidAuthEc S P st := ⟨⟨hVP, hVS, hVO, hVSess⟩, hUsed⟩
  unfold runAuthSend; dsimp only; simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases (m0.length != m1.length)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hFresh : st.usedSendSessions.contains sid
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hFresh' : ((sessPksAuth S P st).map Prod.fst).any (fun s => s == sid) = false := by
        rw [← hUsed]; revert hFresh; simp; rintro h x hx rfl; exact h hx
      have hCons := validSessionIds_cons S sid ((sessPksAuth S P st).map Prod.fst) hSend hVSess hFresh'
      cases st.principals.find? (fun (idx, _) => idx == u.val) with
      | none => simp [StateT.run_pure, probExpect_pure, hV0]
      | some p =>
        rcases p with ⟨_, uEntry⟩; dsimp only
        refine (let P_goal (m : StateT (AuthState S) ProbComp AuthResponse) :=
          (∀ x ∈ support (m.run st), ValidAuthEc S P x.2) ∧
          probExpect (m.run st) (fun x => ecPairPotential P (ecTaggedAuth S P x.2) s1 s2) ≤
            ecPairPotential P (ecTaggedAuth S P st) s1 s2
          fun {c} [Decidable c] {t e} (he : P_goal e) (ht : P_goal t) =>
            show P_goal (if c then t else e) by split_ifs <;> assumption) ?_ (by simp [StateT.run_pure, probExpect_pure, hV0])
        cases !koskBundleOk P st.principals st.spkBundles st.opkEntries st.advKeys bundle
        · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
            monadLift_self, bind_assoc, pure_bind]
          cases hSig : !(P.sigVerify (resolveSigPk P st.principals bundle.ikB) (encodeEC bundle.spkB) bundle.spkSig &&
              P.sigVerify (resolveSigPk P st.principals bundle.ikB) (encodeKEM bundle.pqspkB) bundle.pqspkSig)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            refine ⟨fun x hx => ?_, ?_⟩
            · simp only [MonadAttach.mem_support_bind] at hx
              rcases hx with ⟨ekASk, _, kemCoins, _, ephASk, _, spqrCoins, _, hx⟩
              cases hEnc : P.kemEncaps bundle.pqspkB kemCoins with
              | none => rw [hEnc] at hx; supp_solve
              | some val =>
                rcases val with ⟨ss, kemCt⟩; rw [hEnc] at hx; dsimp only at hx
                simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
                  bind_assoc, pure_bind, MonadAttach.mem_support_bind] at hx
                rcases hx with ⟨⟨drKey, roCache'⟩, _, ⟨⟨rk1, ck1_0⟩, rootRoCache'⟩, _, hx⟩
                cases hSpqr : P.spqrInitSend drKey.pqrKey spqrCoins with
                | none => rw [hSpqr] at hx; supp_solve
                | some spqrVal =>
                  rcases spqrVal with ⟨_, spqrSalt?, pqRatchetMsg⟩
                  rw [hSpqr] at hx; dsimp only at hx
                  simp only [StateT.run_bind, StateT.run_set, pure_bind] at hx
                  cases hHon : (findHonestPrincipal P st.principals bundle.ikB).isSome <;>
                    (rw [hHon] at hx
                     simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure, support_pure,
                       Set.mem_singleton_iff] at hx
                     subst hx
                     exact ⟨⟨hVP, hVS, hVO, by simpa [sessPksAuth] using hCons.1⟩, by simp [sessPksAuth, hUsed]⟩)
            · simp only [probExpect_bind]
              rw [probExpect_swap sampleScalar32 sampleCoins32]
              apply probExpect_const_le_of_support; intro kemCoins _
              rw [probExpect_swap sampleScalar32 sampleScalar32]
              apply probExpect_const_le_of_support; intro ephASk _
              rw [probExpect_swap sampleScalar32 sampleCoins32]
              apply probExpect_const_le_of_support; intro spqrCoins _
              cases P.kemEncaps bundle.pqspkB kemCoins with
              | none => simp [StateT.run_pure, probExpect_pure]
              | some val =>
                rcases val with ⟨ss, kemCt⟩; dsimp only
                refine le_trans (probExpect_mono_of_support sampleScalar32 _
                  (fun ekASk => ecPairPotential P (ecTaggedFromLists S P st.principals st.spkBundles
                    st.opkEntries ((sid, P.x25519Base ekASk) :: sessPksAuth S P st)) s1 s2)
                  fun ekASk _ => probExpect_const_le_of_support _ _ _ fun x hx => ?_)
                  (probExpect_ecTaggedFromLists_cons_sess_le S P hP sid st.principals st.spkBundles
                    st.opkEntries (sessPksAuth S P st) hVP hVS hVO hCons.2 s1 s2)
                simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
                  bind_assoc, pure_bind, MonadAttach.mem_support_bind] at hx
                rcases hx with ⟨⟨drKey, roCache'⟩, _, ⟨⟨rk1, ck1_0⟩, rootRoCache'⟩, _, hx⟩
                cases hSpqr : P.spqrInitSend drKey.pqrKey spqrCoins with
                | none => have hSome := hP.spqrInitSend_some drKey.pqrKey spqrCoins; rw [hSpqr] at hSome; cases hSome
                | some spqrVal =>
                  rcases spqrVal with ⟨_, _, _⟩; rw [hSpqr] at hx; dsimp only at hx
                  simp only [StateT.run_bind, StateT.run_set, pure_bind] at hx
                  cases hHon : (findHonestPrincipal P st.principals bundle.ikB).isSome <;>
                    (rw [hHon] at hx
                     simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure, support_pure,
                       Set.mem_singleton_iff] at hx
                     subst hx; simp [ecTaggedAuth, sessPksAuth])
          · simp only [↓reduceIte, StateT.run_pure, probExpect_bind, probExpect_pure]
            exact ⟨fun x hx => by supp_solve, by simp⟩
        · simp [StateT.run_pure, probExpect_pure, hV0]
    · simp [StateT.run_pure, probExpect_pure, hV0]
  · simp [StateT.run_pure, probExpect_pure, hV0]

end SignalPqxdh.Security

namespace SignalPqxdh

export Security (boolBias_le_add_two_mul_boolDist abs_sub_boolBias_toReal_le_two_mul_abs_sub
  gapDh_nonneg Pfixed_pk_ec Pfixed_pk_kem pfixed_pk_ec_nonneg pfixed_pk_kem_nonneg
  abs_sub_boolBias_abort_or_le abs_sub_boolBias_abort_le
  toReal_any_range_le_sum runKeyIndSim runAuthSim allInitDh2sKeyInd)

end SignalPqxdh
