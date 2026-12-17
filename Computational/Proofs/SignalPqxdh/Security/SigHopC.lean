/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.SigHopB -- proof-setup: allow-public-import
import ProofLib.Solvers
import VCVio.EvalDist.Monad.Basic

public section

set_option autoImplicit false

namespace SignalPqxdh.Security

open SignalPqxdh
open OracleSpec OracleComp
open MeasureTheory
open scoped ENNReal

attribute [local supp_simp] StateT.run_bind StateT.run_get StateT.run_set StateT.run_pure
  StateT.run_monadLift monadLift_self MonadAttach.mem_support_bind support_pure
  Set.mem_singleton_iff pure_bind bind_assoc

@[expose] def CommutesRel {St R : Type} (proj : St → St) (st : St)
    (m1 m2 : StateT St ProbComp R) : Prop :=
  (m1.run (proj st)) = Prod.map id proj <$> (m2.run st)

theorem CommutesRel.get_bind {St R : Type} (proj : St → St) (st : St)
    {f1 f2 : St → StateT St ProbComp R}
    (hf : CommutesRel proj st (f1 (proj st)) (f2 st)) :
    CommutesRel proj st (get >>= f1) (get >>= f2) := hf

theorem CommutesRel.pure {St R : Type} (proj : St → St) (st : St) (x : R) :
    CommutesRel proj st (Pure.pure x) (Pure.pure x) := by
  simp [CommutesRel]

theorem CommutesRel.liftM_bind {St R1 R2 : Type} (proj : St → St) (st : St)
    (mx : ProbComp R1) {f1 f2 : R1 → StateT St ProbComp R2}
    (hf : ∀ a, CommutesRel proj st (f1 a) (f2 a)) :
    CommutesRel proj st ((liftM mx : StateT St ProbComp R1) >>= f1)
      ((liftM mx : StateT St ProbComp R1) >>= f2) := by
  unfold CommutesRel at *
  simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self,
    bind_assoc, pure_bind, map_bind, hf]

theorem CommutesRel.set_bind {St R : Type} (proj : St → St) (st st1 st2 : St)
    {f1 f2 : PUnit → StateT St ProbComp R}
    (h : st1 = proj st2)
    (hf : CommutesRel proj st2 (f1 PUnit.unit) (f2 PUnit.unit)) :
    CommutesRel proj st (set st1 >>= f1) (set st2 >>= f2) := by
  unfold CommutesRel at *
  simp only [StateT.run_bind, StateT.run_set, pure_bind, h, hf]

theorem CommutesRel.ite {St R : Type} (proj : St → St) (st : St)
    (c : Prop) [Decidable c]
    {t1 t2 e1 e2 : StateT St ProbComp R}
    (ht : CommutesRel proj st t1 t2) (he : CommutesRel proj st e1 e2) :
    CommutesRel proj st (if c then t1 else e1) (if c then t2 else e2) := by
  by_cases hc : c <;> simp [hc, ht, he]

@[expose] def SatisfiesAt {St R : Type} (Q : St → Prop) (st : St) (m : StateT St ProbComp R) : Prop :=
  ∀ x ∈ support (m.run st), Q x.2

theorem SatisfiesAt.pure {St R : Type} (Q : St → Prop) (st : St) (x : R) (h0 : Q st) :
    SatisfiesAt Q st (pure x) := by
  intro y hy; supp_solve

theorem SatisfiesAt.get_bind {St R : Type} (Q : St → Prop) (st : St)
    {f : St → StateT St ProbComp R} (hf : SatisfiesAt Q st (f st)) :
    SatisfiesAt Q st (get >>= f) := hf

theorem SatisfiesAt.liftM_bind {St R1 R2 : Type} (Q : St → Prop) (st : St)
    (mx : ProbComp R1) {f : R1 → StateT St ProbComp R2}
    (hf : ∀ a, SatisfiesAt Q st (f a)) :
    SatisfiesAt Q st ((liftM mx : StateT St ProbComp R1) >>= f) := by
  intro x hx; supp_norm; exact hf _ x ‹_›

theorem SatisfiesAt.ite_return {St R : Type} (Q : St → Prop) (st : St)
    (c : Bool) (x : R) {e : StateT St ProbComp R}
    (h0 : Q st) (he : c = false → SatisfiesAt Q st e) :
    SatisfiesAt Q st (if c = true then Pure.pure x else e) := by
  cases hc : c
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact he hc
  · simp only [↓reduceIte]; exact SatisfiesAt.pure Q st x h0

theorem SatisfiesAt.set_of_pres {St R : Type} (Q : St → Prop) (st st' : St)
    {f : PUnit → StateT St ProbComp R}
    (h_st' : Q st') (hf : ∀ x ∈ support ((f PUnit.unit).run st'), x.2 = st') :
    SatisfiesAt Q st (set st' >>= f) := by
  intro x hx
  simp only [StateT.run_bind, StateT.run_set, pure_bind] at hx
  rw [hf x hx]; exact h_st'

@[expose] def badPeersKeyInd {S : Setup} (st : KeyIndState S) : List Bytes :=
  (st.sessions.filter (fun s => s.fresh && (!s.spkHonest || !s.pqspkHonest))).map (fun s => s.peerIkPk)

@[expose] def InitPostKeyInd {S : Setup} (P : Primitives) (bundle : PreKeyBundleInput)
    (st st' : KeyIndState S) : Prop :=
  st'.principals = st.principals ∧ st'.spkBundles = st.spkBundles ∧
  (badPeersKeyInd st' = badPeersKeyInd st ∨
   (∃ opkEntries, badPeersKeyInd st' = bundle.ikB :: badPeersKeyInd st ∧
     P.sigVerify (resolveSigPk P st.principals bundle.ikB) (encodeEC bundle.spkB) bundle.spkSig = true ∧
     P.sigVerify (resolveSigPk P st.principals bundle.ikB) (encodeKEM bundle.pqspkB) bundle.pqspkSig =
       true ∧
     (isHonestUncorruptedPeer P st.principals bundle.ikB).isSome = true ∧
     !(let (spkHon, _, pqspkHon) :=
       checkBundleProvenance P st.principals st.spkBundles opkEntries bundle;
         spkHon && pqspkHon) = true))

theorem initPostKeyInd_refl {S : Setup} (P : Primitives) (bundle : PreKeyBundleInput)
    (st : KeyIndState S) : InitPostKeyInd P bundle st st :=
  ⟨rfl, rfl, Or.inl rfl⟩

private theorem badPeersKeyInd_map_eq {S : Setup} (f : KeyIndInitiatorEntry S → KeyIndInitiatorEntry S)
    (hf : ∀ s, (f s).fresh = s.fresh ∧ (f s).spkHonest = s.spkHonest ∧
      (f s).pqspkHonest = s.pqspkHonest ∧ (f s).peerIkPk = s.peerIkPk) :
    ∀ sessions : List (KeyIndInitiatorEntry S),
      ((sessions.map f).filter (fun s => s.fresh && (!s.spkHonest || !s.pqspkHonest))).map
        (fun s => s.peerIkPk) =
      (sessions.filter (fun s => s.fresh && (!s.spkHonest || !s.pqspkHonest))).map
        (fun s => s.peerIkPk)
  | [] => rfl
  | s :: tl => by
    have ⟨h1, h2, h3, h4⟩ := hf s
    simp only [List.map_cons, List.filter_cons, h1, h2, h3]
    cases s.fresh && (!s.spkHonest || !s.pqspkHonest) <;>
      simp [h4, badPeersKeyInd_map_eq f hf tl]

theorem badPeersKeyInd_map_tested {S : Setup} (sessions : List (KeyIndInitiatorEntry S))
    (sid : SessionId S) :
    ((sessions.map (fun s => if s.sid == sid then { s with tested := true } else s)).filter
      (fun s => s.fresh && (!s.spkHonest || !s.pqspkHonest))).map (fun s => s.peerIkPk) =
    (sessions.filter (fun s => s.fresh && (!s.spkHonest || !s.pqspkHonest))).map
      (fun s => s.peerIkPk) :=
  badPeersKeyInd_map_eq _ (fun s => by cases s.sid == sid <;> exact ⟨rfl, rfl, rfl, rfl⟩) sessions

theorem badPeersKeyInd_map_revealed {S : Setup} (sessions : List (KeyIndInitiatorEntry S))
    (sid : SessionId S) :
    ((sessions.map (fun s => if s.sid == sid then { s with revealed := true } else s)).filter
      (fun s => s.fresh && (!s.spkHonest || !s.pqspkHonest))).map (fun s => s.peerIkPk) =
    (sessions.filter (fun s => s.fresh && (!s.spkHonest || !s.pqspkHonest))).map
      (fun s => s.peerIkPk) :=
  badPeersKeyInd_map_eq _ (fun s => by cases s.sid == sid <;> exact ⟨rfl, rfl, rfl, rfl⟩) sessions

macro "prove_preserves_at" : tactic =>
  `(tactic| repeat (first
    | with_reducible apply PreservesAt.pure
    | (rw [pure_bind])
    | with_reducible apply PreservesAt.get_bind
    | (with_reducible apply PreservesAt.liftM_bind; intro _)
    | ((with_reducible apply PreservesAt.recordKeyIndResp_pure); intro _; rfl)
    | ((with_reducible apply PreservesAt.set_bind); rfl)
    | (split; try dsimp only)))

theorem pqxdhKeyIndImpl_other_pres (useRo : Bool) (S : Setup) (P : Primitives)
    (q : KeyIndQuery S) (st : KeyIndState S)
    (h_not_init : ∀ u, q ≠ .initPrin u)
    (h_not_corr : ∀ u, q ≠ .corruptIK u)
    (h_not_spk : ∀ u j, q ≠ .genSPK u j)
    (h_not_iopk : ∀ u i b, q ≠ .initiateOPK u i b)
    (h_not_inoopk : ∀ u i b, q ≠ .initiateNoOPK u i b) :
    ∀ x ∈ support ((pqxdhKeyIndCachedImpl useRo S P q).run st),
      x.2.principals = st.principals ∧ SpksPreserved S st.spkBundles x.2.spkBundles ∧
      badPeersKeyInd x.2 = badPeersKeyInd st := by
  let proj := fun s : KeyIndState S => (s.principals, s.spkBundles, s.sessions)
  have h_from_proj : ∀ m : StateT (KeyIndState S) ProbComp KeyIndResponse,
      PreservesAt proj st m → ∀ x ∈ support (m.run st),
        x.2.principals = st.principals ∧ SpksPreserved S st.spkBundles x.2.spkBundles ∧
        badPeersKeyInd x.2 = badPeersKeyInd st := fun m hP x hx => by
    have h := hP x hx
    have hs : x.2.sessions = st.sessions := congrArg (Prod.snd ∘ Prod.snd) h
    exact ⟨congrArg Prod.fst h, spksPreserved_of_eq S (congrArg (Prod.fst ∘ Prod.snd) h),
      by unfold badPeersKeyInd; rw [hs]⟩
  have h_from_bp : ∀ m : StateT (KeyIndState S) ProbComp KeyIndResponse,
      PreservesAt (fun s => (s.principals, s.spkBundles, badPeersKeyInd s)) st m →
      ∀ x ∈ support (m.run st),
        x.2.principals = st.principals ∧ SpksPreserved S st.spkBundles x.2.spkBundles ∧
        badPeersKeyInd x.2 = badPeersKeyInd st := fun m hP x hx => by
    have h := hP x hx
    exact ⟨congrArg Prod.fst h, spksPreserved_of_eq S (congrArg (Prod.fst ∘ Prod.snd) h),
      congrArg (Prod.snd ∘ Prod.snd) h⟩
  cases q with
  | initPrin u => exact False.elim (h_not_init u rfl)
  | corruptIK u => exact False.elim (h_not_corr u rfl)
  | genSPK u j => exact False.elim (h_not_spk u j rfl)
  | initiateOPK u i b => exact False.elim (h_not_iopk u i b rfl)
  | initiateNoOPK u i b => exact False.elim (h_not_inoopk u i b rfl)
  | testSession sid | revealSessionKey sid =>
    apply h_from_bp; unfold pqxdhKeyIndCachedImpl pqxdhKeyIndImpl; dsimp only
    repeat (first
      | with_reducible apply PreservesAt.pure
      | with_reducible apply PreservesAt.get_bind
      | ((with_reducible apply PreservesAt.set_bind); rfl)
      | ((with_reducible apply PreservesAt.set_bind);
          exact Prod.ext rfl (Prod.ext rfl (badPeersKeyInd_map_tested st.sessions sid)))
      | ((with_reducible apply PreservesAt.set_bind);
          exact Prod.ext rfl (Prod.ext rfl (badPeersKeyInd_map_revealed st.sessions sid)))
      | split)
  | genOPK _ _ _ | acceptOPK _ _ _ _ | acceptNoOPK _ _ _ _ | roQuery _ | revealDhSecrets =>
    apply h_from_proj; unfold pqxdhKeyIndCachedImpl pqxdhKeyIndImpl; dsimp only; prove_preserves_at
  | registerKey _ =>
    apply h_from_proj; unfold pqxdhKeyIndCachedImpl; dsimp only; prove_preserves_at
  | revealSpkSk u j =>
    unfold pqxdhKeyIndCachedImpl pqxdhKeyIndImpl; dsimp only
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases st.spkBundles.find? (fun (idx, _) => idx == (u.val, j.val)) with
    | none => intro x hx; supp_norm; exact spksPreserved_of_eq S rfl
    | some bp =>
      rcases bp with ⟨_, _⟩; dsimp only; intro x hx; supp_norm
      exact ⟨by simpa using spksPreserved_map_revealed S P (u.val, j.val) st.spkBundles, rfl⟩

@[expose] def keyIndSigLens (S : Setup) : SigGameLens S (KeyIndState S) KeyIndResponse where
  prins        := fun st => st.principals
  putPrins     := fun st p => { st with principals := p }
  spks         := fun st => st.spkBundles
  putSpks      := fun st s => { st with spkBundles := s }
  badPeers     := badPeersKeyInd
  noneResp     := .noneResp
  initPrinResp := .initPrinResp
  corrResp     := .corrResp
  bundleResp   := .bundleResp
  prins_putPrins    := fun _ _ => rfl
  spks_putPrins     := fun _ _ => rfl
  badPeers_putPrins := fun _ _ => rfl
  putPrins_putPrins := fun _ _ _ => rfl
  prins_putSpks     := fun _ _ => rfl
  spks_putSpks      := fun _ _ => rfl
  badPeers_putSpks  := fun _ _ => rfl
  putPrins_putSpks  := fun _ _ _ => rfl

theorem validTaggedPks_length_le {N : Nat} {tagged : List (Nat × Bytes)}
    (hV : ValidTaggedPks N tagged) : tagged.length ≤ N := by
  have hsub : (tagged.map Prod.fst).Subperm (List.range N) :=
    hV.2.subperm fun y hy => by
      rcases List.mem_map.mp hy with ⟨p, hp, rfl⟩; exact List.mem_range.mpr (hV.1 p hp)
  simpa using hsub.length_le

theorem validKeyIndEc_lengths_le (S : Setup) (P : Primitives) (st : KeyIndState S)
    (hV : ValidKeyIndEc S st) :
    st.principals.length ≤ S.N_dh ∧ st.spkBundles.length ≤ S.N_dh ∧
    st.opkEntries.length ≤ S.N_dh ∧ st.sessions.length ≤ S.N_dh := by
  have hLen := validTaggedPks_length_le
    (validTaggedPks_ecTaggedFromLists S P st.principals st.spkBundles st.opkEntries
      (sessPksKeyInd S st) hV)
  unfold ecTaggedFromLists sessPksKeyInd at hLen
  simp only [List.length_append, List.length_map] at hLen
  exact ⟨by bound_solve, by bound_solve, by bound_solve, by bound_solve⟩

theorem runKeyIndInitiate_validKeyIndEc (useRo : Bool) (S : Setup) (P : Primitives)
    (sid : SessionId S) (hSend : IsSendSessionId S sid) (u : Fin S.N_id) (bundle : PreKeyBundleInput)
    (st : KeyIndState S) (hV : ValidKeyIndEc S st) :
    ∀ x ∈ support ((runKeyIndInitiate useRo S P sid u bundle).run st), ValidKeyIndEc S x.2 := by
  rcases hV with ⟨hVP, hVS, hVO, hVSess⟩
  have hV0 : ValidKeyIndEc S st := ⟨hVP, hVS, hVO, hVSess⟩
  unfold runKeyIndInitiate; dsimp only
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases hFresh : st.sessions.any (fun e => e.sid == sid)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hFresh' : ((sessPksKeyInd S st).map Prod.fst).any (fun s => s == sid) = false := by
      simpa [sessPksKeyInd, List.any_map, Function.comp_def] using hFresh
    have hCons := validSessionIds_cons S sid ((sessPksKeyInd S st).map Prod.fst) hSend hVSess hFresh'
    cases st.principals.find? (fun (idx, _) => idx == u.val) with
    | none => intro x hx; supp_solve
    | some p =>
      rcases p with ⟨_, uEntry⟩; dsimp only
      cases !(koskBundleOk P st.principals st.spkBundles st.opkEntries st.advKeys bundle)
      · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
          monadLift_self, bind_assoc, pure_bind]
        cases hSig :
            !(P.sigVerify (resolveSigPk P st.principals bundle.ikB) (encodeEC bundle.spkB) bundle.spkSig &&
              P.sigVerify (resolveSigPk P st.principals bundle.ikB) (encodeKEM bundle.pqspkB) bundle.pqspkSig)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          intro x hx; simp only [MonadAttach.mem_support_bind] at hx
          rcases hx with ⟨ekASk, _, kemCoins, _, hx⟩
          cases hEnc : P.kemEncaps bundle.pqspkB kemCoins with
          | none => rw [hEnc] at hx; supp_solve
          | some val =>
            rcases val with ⟨ss, kemCt⟩; rw [hEnc] at hx; dsimp only at hx
            simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, bind_assoc,
              pure_bind, MonadAttach.mem_support_bind] at hx
            rcases hx with ⟨⟨drKeyReal, roCache'⟩, _, hx⟩
            split at hx <;>
              simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
                bind_assoc, pure_bind, MonadAttach.mem_support_bind] at hx
            swap; rcases hx with ⟨drKeyRand, _, hx⟩; all_goals
            cases hHon : findHonestPrincipal P st.principals bundle.ikB <;>
              (rw [hHon] at hx
               simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hx
               subst hx
               exact ⟨hVP, hVS, hVO, by simpa [sessPksKeyInd] using hCons.1⟩)
        · simp only [↓reduceIte]; intro x hx; supp_solve
      · intro x hx; supp_solve
  · intro x hx; supp_solve

private theorem sessPksKeyInd_map_eq {S : Setup} (f : KeyIndInitiatorEntry S → KeyIndInitiatorEntry S)
    (hf : ∀ e, (f e).sid = e.sid ∧ (f e).hdr.ekAPk = e.hdr.ekAPk) (st : KeyIndState S) :
    sessPksKeyInd S { st with sessions := st.sessions.map f } = sessPksKeyInd S st := by
  unfold sessPksKeyInd; rw [List.map_map]
  exact List.map_congr_left fun e _ => by simp only [Function.comp_def, (hf e).1, (hf e).2]

theorem pqxdhKeyIndImpl_validKeyIndEc_step (useRo : Bool) (S : Setup) (P : Primitives)
    (q : KeyIndQuery S) (st : KeyIndState S) (hV : ValidKeyIndEc S st) :
    ∀ x ∈ support ((pqxdhKeyIndImpl useRo S P q).run st), ValidKeyIndEc S x.2 := by
  let projT := fun s : KeyIndState S => (s.principals, s.spkBundles, s.opkEntries, sessPksKeyInd S s)
  have h_from_projT : ∀ m : StateT (KeyIndState S) ProbComp KeyIndResponse,
      PreservesAt projT st m → ∀ x ∈ support (m.run st), ValidKeyIndEc S x.2 := fun m hp x hx => by
    have hs := hp x hx
    have hp1 : x.2.principals = st.principals := congrArg Prod.fst hs
    have hp2 : x.2.spkBundles = st.spkBundles := congrArg (Prod.fst ∘ Prod.snd) hs
    have hp3 : x.2.opkEntries = st.opkEntries := congrArg (Prod.fst ∘ Prod.snd ∘ Prod.snd) hs
    have hp4 : sessPksKeyInd S x.2 = sessPksKeyInd S st :=
      congrArg (Prod.snd ∘ Prod.snd ∘ Prod.snd) hs
    exact ⟨hp1 ▸ hV.1, hp2 ▸ hV.2.1, hp3 ▸ hV.2.2.1, hp4 ▸ hV.2.2.2⟩
  rcases hV with ⟨hVP, hVS, hVO, hVSess⟩
  have hV0 : ValidKeyIndEc S st := ⟨hVP, hVS, hVO, hVSess⟩
  cases q with
  | initPrin u =>
    unfold pqxdhKeyIndImpl; dsimp only; simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases hFresh : st.principals.any (fun (idx, _) => idx == u.val)
    · simp only [Bool.false_eq_true, ↓reduceIte]; intro x hx; supp_norm
      exact ⟨(validPrincipals_cons S u _ st.principals hVP hFresh).1, hVS, hVO, hVSess⟩
    · intro x hx; supp_solve
  | corruptIK u =>
    unfold pqxdhKeyIndImpl; dsimp only; simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases st.principals.find? (fun (idx, _) => idx == u.val) with
    | none => intro x hx; supp_solve
    | some p =>
      rcases p with ⟨_, _⟩; dsimp only; intro x hx; supp_norm
      exact ⟨by simpa using (validPrincipals_map_corrupted S P u.val st.principals hVP).1,
        hVS, hVO, hVSess⟩
  | genSPK u j =>
    unfold pqxdhKeyIndImpl; dsimp only; simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases hFresh : st.spkBundles.any (fun (k, _) => k == (u.val, j.val))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases st.principals.find? (fun (idx, _) => idx == u.val) with
      | none => intro x hx; supp_solve
      | some p =>
        rcases p with ⟨_, _⟩; dsimp only; intro x hx; supp_norm
        exact ⟨hVP, (validSpkBundles_cons S u j _ st.spkBundles hVS hFresh).1, hVO, hVSess⟩
    · intro x hx; supp_solve
  | genOPK u j o =>
    unfold pqxdhKeyIndImpl; dsimp only; simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases hFresh : st.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val))
    · simp only [Bool.false_eq_true, ↓reduceIte]; intro x hx; supp_norm
      exact ⟨hVP, hVS, (validOpkEntries_cons S u j o _ st.opkEntries hVO hFresh).1, hVSess⟩
    · intro x hx; supp_solve
  | initiateOPK u i bundle =>
    unfold pqxdhKeyIndImpl; dsimp only; simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases bundle.opkB?.isNone
    · exact runKeyIndInitiate_validKeyIndEc useRo S P (.sendOPK u i) trivial u bundle st hV0
    · intro x hx; supp_solve
  | initiateNoOPK u i bundle =>
    unfold pqxdhKeyIndImpl; dsimp only; simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases bundle.opkB?.isSome
    · exact runKeyIndInitiate_validKeyIndEc useRo S P (.sendNoOPK u i) trivial u bundle st hV0
    · intro x hx; supp_solve
  | acceptOPK k j o hdr =>
    let projOpk := fun s : KeyIndState S =>
      (s.principals, s.spkBundles, s.opkEntries.map Prod.fst, s.sessions)
    have h_step : ∀ (s : KeyIndState S) u t rc,
        projOpk { s with
          opkEntries := s.opkEntries.map (fun (idx, e) =>
            if idx == (k.val, j.val, o.val) then (idx, { e with consumed := true }) else (idx, e))
          usedRecvOPK := u, seenKyberBaseKeys := t, roCache := rc } = projOpk s := fun s _ _ _ =>
      Prod.ext rfl (Prod.ext rfl (Prod.ext (by
        dsimp only [projOpk]; rw [List.map_map]
        exact List.map_congr_left fun ⟨_, _⟩ _ => by simp only [Function.comp_def]; cond_solve!) rfl))
    have hp : PreservesAt projOpk st (pqxdhKeyIndImpl useRo S P (.acceptOPK k j o hdr)) := by
      unfold pqxdhKeyIndImpl; dsimp only
      repeat (first
        | with_reducible apply PreservesAt.pure
        | with_reducible apply PreservesAt.get_bind
        | (with_reducible apply PreservesAt.liftM_bind; intro _)
        | ((with_reducible apply PreservesAt.recordKeyIndResp_pure); intro _; rfl)
        | ((with_reducible apply PreservesAt.set_bind); exact h_step _ _ _ _)
        | split)
    intro x hx
    have h_eq := hp x hx
    have hp1 : x.2.principals = st.principals := congrArg Prod.fst h_eq
    have hp2 : x.2.spkBundles = st.spkBundles := congrArg (Prod.fst ∘ Prod.snd) h_eq
    have hp4 : x.2.opkEntries.map Prod.fst = st.opkEntries.map Prod.fst :=
      congrArg (Prod.fst ∘ Prod.snd ∘ Prod.snd) h_eq
    have hp5 : sessPksKeyInd S x.2 = sessPksKeyInd S st := by
      have hsess : x.2.sessions = st.sessions := congrArg (Prod.snd ∘ Prod.snd ∘ Prod.snd) h_eq
      unfold sessPksKeyInd; rw [hsess]
    refine ⟨hp1 ▸ hVP, hp2 ▸ hVS, ⟨?_, ?_⟩, hp5 ▸ hVSess⟩
    · intro e he
      rcases List.mem_map.mp (hp4 ▸ List.mem_map_of_mem he) with ⟨e', he', heq⟩
      exact heq ▸ hVO.1 e' he'
    · have h_slot : x.2.opkEntries.map (fun e => ecOpkSlotIdx S e.1) =
          st.opkEntries.map (fun e => ecOpkSlotIdx S e.1) := by
        simpa [List.map_map, Function.comp_def] using congrArg (List.map (ecOpkSlotIdx S)) hp4
      exact h_slot ▸ hVO.2
  | testSession sid | revealSessionKey sid =>
    apply h_from_projT; unfold pqxdhKeyIndImpl; dsimp only
    repeat (first
      | with_reducible apply PreservesAt.pure
      | with_reducible apply PreservesAt.get_bind
      | ((with_reducible apply PreservesAt.set_bind); rfl)
      | ((with_reducible apply PreservesAt.set_bind);
          exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl
            (sessPksKeyInd_map_eq _ (fun e => by cases e.sid == sid <;> exact ⟨rfl, rfl⟩) _))))
      | (split; try dsimp only))
  | acceptNoOPK _ _ _ _ | roQuery _ | revealDhSecrets =>
    apply h_from_projT; unfold pqxdhKeyIndImpl; dsimp only; prove_preserves_at
  | registerKey _ =>
    apply h_from_projT; unfold pqxdhKeyIndImpl registerAdvKey; dsimp only; prove_preserves_at
  | revealSpkSk u j =>
    unfold pqxdhKeyIndImpl; dsimp only; simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases st.spkBundles.find? (fun (idx, _) => idx == (u.val, j.val)) with
    | none => intro x hx; supp_solve
    | some bp =>
      rcases bp with ⟨_, _⟩; dsimp only; intro x hx; supp_norm
      exact ⟨hVP, by simpa using (validSpkBundles_map_revealed S P (u.val, j.val) st.spkBundles hVS).1,
        hVO, hVSess⟩

/-! ## B5 wire-length-guarded bundle forgery extraction and `InitPostKeyIndB5` -/

@[expose] def bundleLengthsOk (bundle : PreKeyBundleInput) : Bool :=
  bundle.ikB.length == 32 && bundle.spkB.length == 32 && bundle.pqspkB.length == 1568 &&
    bundle.spkSig.length == 64 && bundle.pqspkSig.length == 64

@[expose] def extractBundleForgeryB5 (P : Primitives)
    (targetParty : Nat) (targetPk : Bytes)
    (principals : List (Nat × PrincipalEntry))
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (bundle : PreKeyBundleInput) (prevForgery : Option (Bytes × Bytes)) : Option (Bytes × Bytes) :=
  if bundleLengthsOk bundle then
    extractBundleForgery P targetParty targetPk principals spkBundles bundle prevForgery
  else prevForgery

@[expose] def extractBundleForgeryPrimB5 (S : Setup)
    (targetParty : Nat) (targetPk : Bytes)
    (principals : List (Nat × PrincipalEntry))
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (bundle : PreKeyBundleInput) (prevForgery : Option (Bytes × Bytes)) :
    OracleComp PrimBaseSpec (Option (Bytes × Bytes)) :=
  if bundleLengthsOk bundle then
    extractBundleForgeryPrim S targetParty targetPk principals spkBundles bundle prevForgery
  else pure prevForgery

theorem simulateQ_extractBundleForgeryPrimB5 (S : Setup) (P : Primitives)
    (targetParty : Nat) (targetPk : Bytes)
    (principals : List (Nat × PrincipalEntry))
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (bundle : PreKeyBundleInput) (prevForgery : Option (Bytes × Bytes))
    (hPrin : principals.length ≤ S.N_dh) :
    simulateQ (primBaseImpl P)
      (extractBundleForgeryPrimB5 S targetParty targetPk principals spkBundles bundle prevForgery) =
      pure (extractBundleForgeryB5 P targetParty targetPk principals spkBundles bundle prevForgery) := by
  unfold extractBundleForgeryPrimB5 extractBundleForgeryB5
  split_ifs
  · exact simulateQ_extractBundleForgeryPrim S P targetParty targetPk principals spkBundles bundle
      prevForgery hPrin
  · rfl

theorem extractBundleForgeryB5_valid_euf_cma
    (P : Primitives) (targetParty : Nat) (targetPk : Bytes)
    (principals : List (Nat × PrincipalEntry))
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (bundle : PreKeyBundleInput) {mStar sigStar : Bytes}
    (h_ext : extractBundleForgeryB5 P targetParty targetPk principals spkBundles bundle none =
      some (mStar, sigStar)) :
    isHonestUncorruptedPeer P principals bundle.ikB = some targetParty ∧
    P.sigVerify targetPk mStar sigStar = true ∧
    mStar ∉ bundleSignedMessages targetParty spkBundles := by
  unfold extractBundleForgeryB5 at h_ext
  split_ifs at h_ext
  exact extractBundleForgery_valid_euf_cma P targetParty targetPk principals spkBundles bundle h_ext

theorem cleanPeers_cons_of_extractBundleForgeryB5_eq_none
    (S : Setup) (P : Primitives) (k : Nat) (sk : Bytes)
    (principals : List (Nat × PrincipalEntry))
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (opkEntries : List ((Nat × Nat × Nat) × OpkEntry))
    (peers : List Bytes) (bundle : PreKeyBundleInput)
    (hLen : bundleLengthsOk bundle = true)
    (hPrin : ValidPrincipals S principals)
    (hk : ∃ e, (k, e) ∈ principals ∧ e.secIKAsign = sk ∧ e.ikSignPk = P.sigPkGen sk ∧
        e.corrupted = false)
    (hClean : CleanPeers S P k principals peers)
    (hfg : extractBundleForgeryB5 P k (P.sigPkGen sk) principals spkBundles bundle none = none)
    (h_sig_ec :
      P.sigVerify (resolveSigPk P principals bundle.ikB) (encodeEC bundle.spkB) bundle.spkSig = true)
    (h_sig_kem :
      P.sigVerify (resolveSigPk P principals bundle.ikB) (encodeKEM bundle.pqspkB) bundle.pqspkSig =
        true)
    (h_fresh : (isHonestUncorruptedPeer P principals bundle.ikB).isSome = true)
    (h_bad : !(let (spkHon, _, pqspkHon) :=
      checkBundleProvenance P principals spkBundles opkEntries bundle; spkHon && pqspkHon) = true) :
    CleanPeers S P k principals (bundle.ikB :: peers) := by
  unfold extractBundleForgeryB5 at hfg; simp only [hLen, ↓reduceIte] at hfg
  exact cleanPeers_cons_of_extractBundleForgery_eq_none S P k sk principals spkBundles opkEntries
    peers bundle hPrin hk hClean hfg h_sig_ec h_sig_kem h_fresh h_bad

theorem sigVerify_length_eq_64_of_cwf {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) {pk msg sig : Bytes}
    (hv : P.sigVerify pk msg sig = true) : sig.length = 64 := by
  rw [hP.sigVerify_eq_xeddsaVerifyRef] at hv
  unfold xeddsaVerifyRef at hv
  simp only [Bool.and_eq_true, beq_iff_eq] at hv
  split_ifs at hv with hif
  exact hif.1.2

theorem bundleLengthsOk_of_kosk_kem_sig {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P)
    (principals : List (Nat × PrincipalEntry))
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (opkEntries : List ((Nat × Nat × Nat) × OpkEntry))
    (advKeys : List (Bytes × Bytes))
    (bundle : PreKeyBundleInput) (kemCoins sigPk : Bytes)
    (hIk : ∀ kv ∈ principals, ∃ sk, kv.2.ikAPk = P.x25519Base sk)
    (hSpk : ∀ kv ∈ spkBundles, ∃ sk, kv.2.spkPk = P.x25519Base sk)
    (hAdv : ∀ kv ∈ advKeys, ∃ sk, kv.2 = P.x25519Base sk)
    (hKosk : koskBundleOk P principals spkBundles opkEntries advKeys bundle = true)
    (hKem : (P.kemEncaps bundle.pqspkB kemCoins).isSome = true)
    (hSigEc : P.sigVerify sigPk (encodeEC bundle.spkB) bundle.spkSig = true)
    (hSigKem : P.sigVerify sigPk (encodeKEM bundle.pqspkB) bundle.pqspkSig = true) :
    bundleLengthsOk bundle = true := by
  have hRegLen : ∀ pk, isAdvRegistered P advKeys pk = true → pk.length = 32 := fun pk hReg => by
    rcases List.any_eq_true.mp hReg with ⟨kv, hkv, hpow⟩
    rcases hAdv kv hkv with ⟨sk, hsk⟩
    exact hP.pow8_base_len pk sk (by rw [← hsk]; exact beq_iff_eq.mp hpow)
  unfold koskBundleOk at hKosk
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hKosk
  have hIkLen : bundle.ikB.length = 32 := hKosk.1.1.elim (fun hGame => by
    rcases Option.isSome_iff_exists.mp hGame with ⟨kv, hfind⟩
    have hpow := List.find?_some (p := fun x : Nat × PrincipalEntry =>
      P.pow8 bundle.ikB == P.pow8 x.2.ikAPk) hfind
    rcases hIk kv (List.mem_of_find?_eq_some hfind) with ⟨sk, hsk⟩
    exact hP.pow8_base_len bundle.ikB sk (by rw [← hsk]; exact beq_iff_eq.mp hpow))
    (hRegLen bundle.ikB)
  have hSpkLen : bundle.spkB.length = 32 := hKosk.1.2.elim (fun hGame => by
    rcases List.any_eq_true.mp hGame with ⟨kv, hkv, hpow⟩
    rcases hSpk kv hkv with ⟨sk, hsk⟩
    exact hP.pow8_base_len bundle.spkB sk (by rw [← hsk]; exact (beq_iff_eq.mp hpow).symm))
    (hRegLen bundle.spkB)
  have hPqLen : bundle.pqspkB.length = 1568 := by
    by_contra hne
    rw [hP.kemEncaps_len_reject bundle.pqspkB kemCoins hne] at hKem; cases hKem
  unfold bundleLengthsOk
  simp [hIkLen, hSpkLen, hPqLen, sigVerify_length_eq_64_of_cwf hP hSigEc,
    sigVerify_length_eq_64_of_cwf hP hSigKem]

@[expose] def InitPostKeyIndB5 {S : Setup} (P : Primitives) (bundle : PreKeyBundleInput)
    (st st' : KeyIndState S) : Prop :=
  st'.principals = st.principals ∧ st'.spkBundles = st.spkBundles ∧
  (badPeersKeyInd st' = badPeersKeyInd st ∨
   (∃ opkEntries kemCoins, badPeersKeyInd st' = bundle.ikB :: badPeersKeyInd st ∧
     koskBundleOk P st.principals st.spkBundles opkEntries st.advKeys bundle = true ∧
     (P.kemEncaps bundle.pqspkB kemCoins).isSome = true ∧
     P.sigVerify (resolveSigPk P st.principals bundle.ikB) (encodeEC bundle.spkB) bundle.spkSig = true ∧
     P.sigVerify (resolveSigPk P st.principals bundle.ikB) (encodeKEM bundle.pqspkB) bundle.pqspkSig =
       true ∧
     (isHonestUncorruptedPeer P st.principals bundle.ikB).isSome = true ∧
     !(let (spkHon, _, pqspkHon) :=
       checkBundleProvenance P st.principals st.spkBundles opkEntries bundle;
         spkHon && pqspkHon) = true))

theorem initPostKeyIndB5_refl {S : Setup} (P : Primitives) (bundle : PreKeyBundleInput)
    (st : KeyIndState S) : InitPostKeyIndB5 P bundle st st :=
  ⟨rfl, rfl, Or.inl rfl⟩

theorem initPostKeyIndB5_cons_session {S : Setup} (P : Primitives) (bundle : PreKeyBundleInput)
    (st : KeyIndState S) (sess : KeyIndInitiatorEntry S) (roCache' : List (Bytes × DRKey))
    (kemCoins : Bytes)
    (h_peer : sess.peerIkPk = bundle.ikB)
    (h_fresh : sess.fresh = (isHonestUncorruptedPeer P st.principals bundle.ikB).isSome)
    (h_spk : sess.spkHonest =
      (checkBundleProvenance P st.principals st.spkBundles st.opkEntries bundle).1)
    (h_pqspk : sess.pqspkHonest =
      (checkBundleProvenance P st.principals st.spkBundles st.opkEntries bundle).2.2)
    (h_kosk : (!koskBundleOk P st.principals st.spkBundles st.opkEntries st.advKeys bundle) = false)
    (h_kem : (P.kemEncaps bundle.pqspkB kemCoins).isSome = true)
    (h_sig :
      (!(P.sigVerify (resolveSigPk P st.principals bundle.ikB) (encodeEC bundle.spkB) bundle.spkSig &&
         P.sigVerify (resolveSigPk P st.principals bundle.ikB) (encodeKEM bundle.pqspkB) bundle.pqspkSig)) =
        false) :
    InitPostKeyIndB5 P bundle st { st with sessions := sess :: st.sessions, roCache := roCache' } := by
  refine ⟨rfl, rfl, ?_⟩
  unfold badPeersKeyInd; dsimp only; rw [List.filter_cons]
  by_cases hbad : (sess.fresh && (!sess.spkHonest || !sess.pqspkHonest)) = true
  · right
    simp only [Bool.not_eq_false'] at h_kosk
    simp only [Bool.not_eq_false', Bool.and_eq_true] at h_sig
    refine ⟨st.opkEntries, kemCoins, by simp [hbad, h_peer], h_kosk, h_kem, h_sig.1, h_sig.2, ?_⟩
    simp only [Bool.and_eq_true, h_fresh, h_spk, h_pqspk, ← Bool.not_and] at hbad
    exact ⟨hbad.1, by simpa using hbad.2⟩
  · left; simp [hbad]

theorem runKeyIndInitiate_pres_b5 (useRo : Bool) (S : Setup) (P : Primitives)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (st : KeyIndState S) :
    SatisfiesAt (InitPostKeyIndB5 P bundle st) st (runKeyIndInitiate useRo S P sid u bundle) := by
  have h0 := initPostKeyIndB5_refl P bundle st
  unfold runKeyIndInitiate
  apply SatisfiesAt.get_bind
  apply SatisfiesAt.ite_return _ _ _ _ h0; intro _
  split
  · apply SatisfiesAt.ite_return _ _ _ _ h0; intro h_kosk
    apply SatisfiesAt.liftM_bind; intro _
    apply SatisfiesAt.liftM_bind; intro kemCoins
    apply SatisfiesAt.ite_return _ _ _ _ h0; intro h_sig
    cases h_kem : P.kemEncaps bundle.pqspkB kemCoins with
    | none => exact SatisfiesAt.pure _ _ _ h0
    | some val =>
      rcases val with ⟨_, _⟩
      have h_kem_some : (P.kemEncaps bundle.pqspkB kemCoins).isSome = true := by simp [h_kem]
      apply SatisfiesAt.liftM_bind; intro _; dsimp only
      split
      on_goal 1 => rw [pure_bind]
      on_goal 2 => apply SatisfiesAt.liftM_bind; intro _
      all_goals
        refine SatisfiesAt.set_of_pres _ _ _ (initPostKeyIndB5_cons_session P bundle st _ _ kemCoins
          rfl rfl rfl rfl h_kosk h_kem_some h_sig)
          (fun x hx => by split at hx <;> simp at hx <;> rw [hx])
  · exact SatisfiesAt.pure _ _ _ h0

theorem runKeyIndInitiate_pres (useRo : Bool) (S : Setup) (P : Primitives)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (st : KeyIndState S) :
    SatisfiesAt (InitPostKeyInd P bundle st) st (runKeyIndInitiate useRo S P sid u bundle) := by
  intro x hx
  rcases runKeyIndInitiate_pres_b5 useRo S P sid u bundle st x hx with
    ⟨hP, hS, hBp | ⟨opk, _, hBp, _, _, h1, h2, h3, h4⟩⟩
  · exact ⟨hP, hS, Or.inl hBp⟩
  · exact ⟨hP, hS, Or.inr ⟨opk, hBp, h1, h2, h3, h4⟩⟩

theorem pqxdhKeyIndImpl_initiateOPK_pres_b5 (useRo : Bool) (S : Setup) (P : Primitives)
    (u : Fin S.N_id) (i : Fin S.N_send_opk) (b : PreKeyBundleInput) (st : KeyIndState S) :
    SatisfiesAt (InitPostKeyIndB5 P b st) st (pqxdhKeyIndImpl useRo S P (.initiateOPK u i b)) :=
  SatisfiesAt.get_bind _ st (SatisfiesAt.ite_return _ st _ _ (initPostKeyIndB5_refl P b st)
    (fun _ => runKeyIndInitiate_pres_b5 useRo S P (.sendOPK u i) u b st))

theorem pqxdhKeyIndImpl_initiateNoOPK_pres_b5 (useRo : Bool) (S : Setup) (P : Primitives)
    (u : Fin S.N_id) (i : Fin S.N_send_no_opk) (b : PreKeyBundleInput) (st : KeyIndState S) :
    SatisfiesAt (InitPostKeyIndB5 P b st) st (pqxdhKeyIndImpl useRo S P (.initiateNoOPK u i b)) :=
  SatisfiesAt.get_bind _ st (SatisfiesAt.ite_return _ st _ _ (initPostKeyIndB5_refl P b st)
    (fun _ => runKeyIndInitiate_pres_b5 useRo S P (.sendNoOPK u i) u b st))

end SignalPqxdh.Security
