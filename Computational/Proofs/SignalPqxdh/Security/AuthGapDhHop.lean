/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHopA -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.SigHop
import VCVio.EvalDist.Monad.Basic

/-!
# `Auth` hop `G0 → G3`: signature reduction and provenance bridges

Instantiates `SigGameLens` (`authSigLens`) to bound the EUF-CMA reduction `sigReductionAuth`,
and establishes the provenance-rewriting bridges `G0 → G0.1 → G1 → G2.1` via `runAuthWithProv`.
-/

public section

set_option autoImplicit false

open scoped ENNReal
open MeasureTheory
open SignalPqxdh
open SignalPqxdh.Security

namespace Proofs.SignalPqxdh.Security

/-! ## `SigGameLens` instantiation -/

@[expose] def badPeersAuth {S : Setup} (st : AuthState S) : List Bytes :=
  (st.sessions.filter (fun s => s.fresh && (!s.spkHonest || !s.pqspkHonest))).map (fun s =>
    s.peerIkPk)

@[expose] def authSigLens (S : Setup) : SigGameLens S (AuthState S) AuthResponse where
  prins        := fun st => st.principals
  putPrins     := fun st p => { st with principals := p }
  spks         := fun st => st.spkBundles
  putSpks      := fun st s => { st with spkBundles := s }
  badPeers     := badPeersAuth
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

@[expose] def InitPostAuth {S : Setup} (P : Primitives) (bundle : PreKeyBundleInput)
    (st st' : AuthState S) : Prop :=
  st'.principals = st.principals ∧
  st'.spkBundles = st.spkBundles ∧
  (badPeersAuth st' = badPeersAuth st ∨
   (badPeersAuth st' = bundle.ikB :: badPeersAuth st ∧
     P.sigVerify (resolveSigPk P st.principals bundle.ikB) (encodeEC bundle.spkB) bundle.spkSig =
       true ∧
     P.sigVerify (resolveSigPk P st.principals bundle.ikB) (encodeKEM bundle.pqspkB) bundle.pqspkSig
       = true ∧
     (isHonestUncorruptedPeer P st.principals bundle.ikB).isSome = true ∧
     !(let (spkHon, _, pqspkHon) :=
       checkBundleProvenanceNoOpk P st.principals st.spkBundles [] bundle; spkHon && pqspkHon) =
         true))

theorem initPostAuth_refl {S : Setup} (P : Primitives) (bundle : PreKeyBundleInput) (st : AuthState
  S) :
    InitPostAuth P bundle st st :=
  ⟨rfl, rfl, Or.inl rfl⟩

theorem isHonestUncorruptedPeer_isSome_eq_match (P : Primitives)
    (principals : List (Nat × PrincipalEntry)) (ikB : Bytes) :
    (match findHonestPrincipal P principals ikB with
     | some (_, pEntry) => !pEntry.corrupted
     | none             => false) =
    (isHonestUncorruptedPeer P principals ikB).isSome := by
  unfold isHonestUncorruptedPeer
  cases findHonestPrincipal P principals ikB with
  | none => rfl
  | some p =>
    rcases p with ⟨k, entry⟩
    dsimp only
    cases entry.corrupted <;> rfl

theorem initPostAuth_cons_session {S : Setup} (P : Primitives) (bundle : PreKeyBundleInput)
    (st : AuthState S) (sess : AuthInitiatorEntry S)
    (usedSendSessions' : List (SessionId S))
    (roCache' : List (Bytes × DRKey))
    (rootRoCache' : List ((Bytes × Bytes) × (Bytes × Bytes)))
    (h_peer : sess.peerIkPk = bundle.ikB)
    (h_fresh : sess.fresh = (match findHonestPrincipal P st.principals bundle.ikB with
     | some (_, pEntry) => !pEntry.corrupted
     | none             => false))
    (h_spk : sess.spkHonest = (match findHonestPrincipal P st.principals bundle.ikB with
     | none => (false, false, false)
     | some (k, _) =>
       (st.spkBundles.any (fun ((u, _), b) => u == k && b.spkPk == bundle.spkB),
        false,
        st.spkBundles.any (fun ((u, _), b) => u == k && b.pqspkPk == bundle.pqspkB))).1)
    (h_pqspk : sess.pqspkHonest = (match findHonestPrincipal P st.principals bundle.ikB with
     | none => (false, false, false)
     | some (k, _) =>
       (st.spkBundles.any (fun ((u, _), b) => u == k && b.spkPk == bundle.spkB),
        false,
        st.spkBundles.any (fun ((u, _), b) => u == k && b.pqspkPk == bundle.pqspkB))).2.2)
    (h_sig : (!(P.sigVerify (resolveSigPk P st.principals bundle.ikB) (encodeEC bundle.spkB)
      bundle.spkSig &&
       P.sigVerify (resolveSigPk P st.principals bundle.ikB) (encodeKEM bundle.pqspkB)
         bundle.pqspkSig)) = false) :
    InitPostAuth P bundle st
      { st with
        sessions         := sess :: st.sessions
        usedSendSessions := usedSendSessions'
        roCache          := roCache'
        rootRoCache      := rootRoCache' } := by
  have h_fresh' : sess.fresh = (isHonestUncorruptedPeer P st.principals bundle.ikB).isSome :=
    h_fresh.trans (isHonestUncorruptedPeer_isSome_eq_match P st.principals bundle.ikB)
  have h_spk' : sess.spkHonest = (checkBundleProvenanceNoOpk P st.principals st.spkBundles []
    bundle).1 := by
    rw [h_spk]; unfold checkBundleProvenanceNoOpk checkBundleProvenanceExact checkBundleProvenance
    cases findHonestPrincipal P st.principals bundle.ikB <;> rfl
  have h_pqspk' : sess.pqspkHonest = (checkBundleProvenanceNoOpk P st.principals st.spkBundles []
    bundle).2.2 := by
    rw [h_pqspk]; unfold checkBundleProvenanceNoOpk checkBundleProvenanceExact checkBundleProvenance
    cases findHonestPrincipal P st.principals bundle.ikB <;> rfl
  refine ⟨rfl, rfl, ?_⟩
  unfold badPeersAuth
  dsimp only
  rw [List.filter_cons]
  by_cases hbad : (sess.fresh && (!sess.spkHonest || !sess.pqspkHonest)) = true
  · right
    have hmap : List.map (fun s => s.peerIkPk)
        (if (sess.fresh && (!sess.spkHonest || !sess.pqspkHonest)) = true then
          sess :: List.filter (fun s => s.fresh && (!s.spkHonest || !s.pqspkHonest)) st.sessions
        else List.filter (fun s => s.fresh && (!s.spkHonest || !s.pqspkHonest)) st.sessions) =
        bundle.ikB :: List.map (fun s => s.peerIkPk)
          (List.filter (fun s => s.fresh && (!s.spkHonest || !s.pqspkHonest)) st.sessions) := by
      simp [hbad, h_peer]
    simp only [Bool.not_eq_false', Bool.and_eq_true] at h_sig
    simp only [Bool.and_eq_true, h_fresh', h_spk', h_pqspk', ← Bool.not_and] at hbad
    exact ⟨hmap, h_sig.1, h_sig.2, hbad.1, by simpa using hbad.2⟩
  · left
    simp [hbad]

theorem runAuthSendSim_pres (S : Setup) (P : Primitives)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (st : AuthState S) :
    SatisfiesAt (InitPostAuth P bundle st) st (runAuthSendSim S P sid u bundle m0 m1) := by
  have h0 := initPostAuth_refl P bundle st
  unfold runAuthSendSim
  apply SatisfiesAt.get_bind
  apply SatisfiesAt.ite_return _ _ _ _ h0; intro _
  apply SatisfiesAt.ite_return _ _ _ _ h0; intro _
  split
  · apply SatisfiesAt.ite_return _ _ _ _ h0; intro _
    apply SatisfiesAt.ite_return _ _ _ _ h0; intro _
    apply SatisfiesAt.liftM_bind; intro _
    apply SatisfiesAt.liftM_bind; intro _
    apply SatisfiesAt.liftM_bind; intro _
    apply SatisfiesAt.liftM_bind; intro _
    apply SatisfiesAt.ite_return _ _ _ _ h0; intro h_sig
    split
    · apply SatisfiesAt.liftM_bind; rintro ⟨drKey, roCache'⟩; dsimp only
      apply SatisfiesAt.liftM_bind; rintro ⟨⟨rk1, ck1_0⟩, rootRoCache'⟩; dsimp only
      unfold SatisfiesAt; simp only [StateT.run_bind, StateT.run_set, pure_bind]
      change SatisfiesAt (InitPostAuth P bundle st)
        { st with roCache := roCache', rootRoCache := rootRoCache' } _
      split
      · refine SatisfiesAt.set_of_pres _ _ _
          (initPostAuth_cons_session P bundle st _ _ _ _ rfl rfl rfl rfl h_sig) ?_
        intro x hx; split at hx <;> simp at hx <;> rw [hx]
      · exact SatisfiesAt.pure _ _ _ h0
    · exact SatisfiesAt.pure _ _ _ h0
  · exact SatisfiesAt.pure _ _ _ h0

theorem extractBundleForgery_complete_of_badSig_noOpk
    (P : Primitives) (targetParty : Nat) (targetPk : Bytes)
    (principals : List (Nat × PrincipalEntry))
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (bundle : PreKeyBundleInput) (prevForgery : Option (Bytes × Bytes))
    (h_peer : isHonestUncorruptedPeer P principals bundle.ikB = some targetParty)
    (h_sig_ec : P.sigVerify targetPk (encodeEC bundle.spkB) bundle.spkSig = true)
    (h_sig_kem : P.sigVerify targetPk (encodeKEM bundle.pqspkB) bundle.pqspkSig = true)
    (h_bad : !(let (spkHon, _, pqspkHon) :=
      checkBundleProvenanceNoOpk P principals spkBundles [] bundle; spkHon && pqspkHon) = true) :
    (extractBundleForgery P targetParty targetPk principals spkBundles bundle prevForgery).isSome =
      true := by
  cases prevForgery with
  | some fg => rfl
  | none =>
    obtain ⟨entry, h_find, _, _, _⟩ :=
      findHonestPrincipal_of_isHonestUncorruptedPeer_eq_some P principals bundle.ikB h_peer
    unfold extractBundleForgery
    simp only [h_peer, beq_self_eq_true, ↓reduceIte, h_sig_ec, h_sig_kem, Bool.true_and]
    unfold checkBundleProvenanceNoOpk checkBundleProvenanceExact checkBundleProvenance at h_bad
    simp only [h_find] at h_bad
    cases h_se : spkBundles.any (fun ((u, _), b) => u == targetParty && b.spkPk == bundle.spkB) with
    | false => simp
    | true =>
      cases h_pe : spkBundles.any (fun ((u, _), b) => u == targetParty && b.pqspkPk ==
        bundle.pqspkB) with
      | false => simp
      | true => simp [h_se, h_pe] at h_bad

theorem cleanPeers_cons_of_extractBundleForgery_eq_none_auth
    (S : Setup) (P : Primitives) (k : Nat) (sk : Bytes)
    (principals : List (Nat × PrincipalEntry))
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (peers : List Bytes) (bundle : PreKeyBundleInput)
    (hPrin : ValidPrincipals S principals)
    (hk : ∃ e, (k, e) ∈ principals ∧ e.secIKAsign = sk ∧ e.ikSignPk = P.sigPkGen sk ∧ e.corrupted =
      false)
    (hClean : CleanPeers S P k principals peers)
    (hfg : extractBundleForgery P k (P.sigPkGen sk) principals spkBundles bundle none = none)
    (h_sig_ec : P.sigVerify (resolveSigPk P principals bundle.ikB) (encodeEC bundle.spkB)
      bundle.spkSig = true)
    (h_sig_kem : P.sigVerify (resolveSigPk P principals bundle.ikB) (encodeKEM bundle.pqspkB)
      bundle.pqspkSig = true)
    (h_fresh : (isHonestUncorruptedPeer P principals bundle.ikB).isSome = true)
    (h_bad : !(let (spkHon, _, pqspkHon) :=
      checkBundleProvenanceNoOpk P principals spkBundles [] bundle; spkHon && pqspkHon) = true) :
    CleanPeers S P k principals (bundle.ikB :: peers) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hmem
  · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp h_fresh
    obtain ⟨e, hfind, hmem_p, hpow, _⟩ := findHonestPrincipal_of_isHonestUncorruptedPeer_eq_some P
      principals bundle.ikB hu
    have hne : u ≠ k := by
      intro rfl
      rcases hk with ⟨ek, hmem_k, _, hpk_k, _⟩
      have he_eq : e = ek := mem_principals_unique hPrin.2 hmem_p hmem_k
      subst he_eq
      have hres : resolveSigPk P principals bundle.ikB = P.sigPkGen sk := by
        unfold resolveSigPk; rw [hfind]; exact hpk_k
      rw [hres] at h_sig_ec h_sig_kem
      have h_some := extractBundleForgery_complete_of_badSig_noOpk P u (P.sigPkGen sk)
        principals spkBundles bundle none hu h_sig_ec h_sig_kem h_bad
      rw [hfg] at h_some
      cases h_some
    exact ⟨u, e, hmem_p, hPrin.1 (u, e) hmem_p, hne, hpow⟩
  · exact hClean x hmem

theorem safe_step_initiate_auth (S : Setup) (P : Primitives) (k : Nat) (bundle : PreKeyBundleInput)
    (realInit : StateT (AuthState S) ProbComp AuthResponse) (st : AuthState S)
    (h_pres : SatisfiesAt (InitPostAuth P bundle st) st realInit)
    (hSafe : (authSigLens S).Safe P k st) :
    ∀ x ∈ support (realInit.run st), (authSigLens S).Safe P k x.2 := by
  rcases hSafe with ⟨hVP, hek, hCorr, hClean⟩
  intro x hx
  rcases h_pres x hx with ⟨hp, _, hbp | ⟨hbp, _, _, hFresh, _⟩⟩
  · unfold SigGameLens.Safe; dsimp only [authSigLens] at *; rw [hp, hbp]; exact ⟨hVP, hek, hCorr,
      hClean⟩
  · unfold SigGameLens.Safe; dsimp only [authSigLens] at *; rw [hp, hbp]
    exact ⟨hVP, hek, hCorr, cleanPeers_cons_of_safe S P k st.principals (badPeersAuth st) bundle.ikB
      hVP.1 hCorr hClean hFresh⟩

@[expose] def ValidAuthSim (S : Setup) (P : Primitives) (st : AuthState S) : Prop :=
  ValidPrincipals S st.principals ∧
  ValidSpkBundles S st.spkBundles ∧
  ValidOpkEntries S st.opkEntries ∧
  ValidAdvKeysPow8 P st.advKeys

theorem validAuthSim_lengths_le (S : Setup) (P : Primitives) (st : AuthState S)
    (hV : ValidAuthSim S P st) :
    st.principals.length ≤ S.N_dh ∧
    st.spkBundles.length ≤ S.N_dh ∧
    st.opkEntries.length ≤ S.N_dh := by
  have hNil := validEcLists_nil S
  have hEc : ValidEcLists S st.principals st.spkBundles st.opkEntries [] :=
    ⟨hV.1, hV.2.1, hV.2.2.1, hNil.2.2.2⟩
  have hTag := validTaggedPks_ecTaggedFromLists S P
    st.principals st.spkBundles st.opkEntries [] hEc
  have hLen := validTaggedPks_length_le hTag
  unfold ecTaggedFromLists at hLen
  simp only [List.length_append, List.length_map] at hLen
  exact ⟨by omega, by omega, by omega⟩

theorem runAuthSendSim_pres_proj (S : Setup) (P : Primitives)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes) (st :
      AuthState S) :
    PreservesAt (fun s : AuthState S => (s.principals, s.spkBundles, s.opkEntries, s.advKeys)) st
      (runAuthSendSim S P sid u bundle m0 m1) := by
  unfold runAuthSendSim; prove_preserves_at

/-! ## Provenance hybrid bridges -/

@[expose] def hasBadSigAuthAt (S : Setup) (P : Primitives) (k : Nat) (st : AuthState S) : Bool :=
  (authSigLens S).badAt P k st

theorem hasBadSigAuth_eq_any_range (S : Setup) (P : Primitives) (st : AuthState S) :
    (hasBadSigAuth st && noPrinPkColl P st.principals) =
      (List.range S.N_id).any (fun k => hasBadSigAuthAt S P k st) := by
  apply Bool.eq_iff_iff.mpr
  simp only [hasBadSigAuth, hasBadSigAuthAt, SigGameLens.badAt, authSigLens, badPeersAuth,
    HasAuthState.toAuthState, List.any_eq_true, List.mem_range, List.mem_map, List.mem_filter,
    Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨s, hs, hfresh, hbad⟩, hnp⟩
    have hN : 0 < S.N_id := sessionId_pos_N_id s.sid
    exact ⟨peerPartyIdx S P st.principals s.peerIkPk,
      peerPartyIdx_lt hN P st.principals s.peerIkPk,
      ⟨s.peerIkPk, ⟨s, ⟨hs, hfresh, hbad⟩, rfl⟩, rfl⟩, hnp⟩
  · rintro ⟨k, _, ⟨_, ⟨s, ⟨hs, hfresh, hbad⟩, rfl⟩, _⟩, hnp⟩
    exact ⟨⟨s, hs, hfresh, hbad⟩, hnp⟩

@[expose] def runAuthWithProv (prov : ProvFnType) (S : Setup) (P : Primitives)
    (A : AuthAdversary S) : ProbComp (Bool × Bool × AuthState S) := do
  let secb ← $ᵗ Bool
  let initSt := AuthState.empty S secb
  let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthState S) ProbComp) +
    pqxdhAuthWithProvImpl S P prov
  let (b', finalSt) ← (simulateQ impl A.run).run initSt
  return (secb, b', finalSt)

@[simp]
theorem runAuthWithProv_checkBundleProvenance (S : Setup) (P : Primitives) (A : AuthAdversary S) :
    runAuthWithProv (checkBundleProvenance P) S P A = runAuthSim true true S P A := by
  unfold runAuthWithProv runAuthSim
  rw [pqxdhAuthWithProvImpl_checkBundleProvenance]

@[expose] def contAuth (S : Setup) (P : Primitives)
    (a : Bool × Bool × AuthState S) : ProbComp Bool :=
  let (secb, b', finalSt) := a
  if finalSt.hasWonAuth then
    pure true
  else if !(finalSt.sessions.all (fun s =>
      !s.challenged || authInitCorruptionClause P true finalSt.principals s)) then
    $ᵗ Bool
  else
    pure (b' == secb)

@[simp]
theorem hasEcPkCollisionAuth_mapAuthSessions {S : Setup} (P : Primitives)
    (f : Bool × Bool × Bool → Bool × Bool × Bool) (st : AuthState S) :
    let mapEntry : AuthInitiatorEntry S → AuthInitiatorEntry S := fun s =>
      let (s', o', p') := f (s.spkHonest, s.opkHonest, s.pqspkHonest)
      { s with spkHonest := s', opkHonest := o', pqspkHonest := p' }
    hasEcPkCollisionAuth P (mapAuthSessions mapEntry st) = hasEcPkCollisionAuth P st := by
  intro mapEntry
  unfold hasEcPkCollisionAuth allHonestEcPksAuth mapAuthSessions
  dsimp only [HasAuthState.toAuthState]
  rw [List.map_map]
  rfl

@[simp]
theorem hasKemPkCollisionAuth_mapAuthSessions {S : Setup}
    (f : AuthInitiatorEntry S → AuthInitiatorEntry S) (st : AuthState S) :
    hasKemPkCollisionAuth (mapAuthSessions f st) = hasKemPkCollisionAuth st :=
  rfl

theorem contAuth_mapAuthSessions_squash (S : Setup) (P : Primitives)
    (secb b' : Bool) (st : AuthState S) :
    let mapEntry : AuthInitiatorEntry S → AuthInitiatorEntry S := fun s =>
      let (s', o', p') := squashTriples (s.spkHonest, s.opkHonest, s.pqspkHonest)
      { s with spkHonest := s', opkHonest := o', pqspkHonest := p' }
    contAuth S P (secb, b', mapAuthSessions mapEntry st) = contAuth S P (secb, b', st) := by
  intro mapEntry
  unfold contAuth mapAuthSessions
  dsimp only
  have hall : (List.map mapEntry st.sessions).all (fun s =>
      !s.challenged || authInitCorruptionClause P true st.principals s) =
      st.sessions.all (fun s =>
        !s.challenged || authInitCorruptionClause P true st.principals s) := by
    rw [List.all_map]
    refine list_all_congr (fun s _ => ?_)
    dsimp only [Function.comp_def, mapEntry, squashTriples, authInitCorruptionClause]
    cases s.spkHonest <;> cases s.opkHonest <;> simp
  rw [hall]

@[simp]
theorem hasBadSigAuth_mapAuthSessions_eraseOpk {S : Setup} (st : AuthState S) :
    let mapEntry : AuthInitiatorEntry S → AuthInitiatorEntry S := fun s =>
      let (s', o', p') := eraseOpkTriples (s.spkHonest, s.opkHonest, s.pqspkHonest)
      { s with spkHonest := s', opkHonest := o', pqspkHonest := p' }
    hasBadSigAuth (mapAuthSessions mapEntry st) = hasBadSigAuth st := by
  intro mapEntry
  unfold hasBadSigAuth mapAuthSessions
  dsimp only [HasAuthState.toAuthState]
  rw [List.any_map]
  rfl

theorem contAuth_mapAuthSessions_eraseOpk_of_not_badSig (S : Setup) (P : Primitives)
    (secb b' : Bool) (st : AuthState S)
    (h_ok : hasBadSigAuth st = false) :
    let mapEntry : AuthInitiatorEntry S → AuthInitiatorEntry S := fun s =>
      let (s', o', p') := eraseOpkTriples (s.spkHonest, s.opkHonest, s.pqspkHonest)
      { s with spkHonest := s', opkHonest := o', pqspkHonest := p' }
    contAuth S P (secb, b', mapAuthSessions mapEntry st) = contAuth S P (secb, b', st) := by
  intro mapEntry
  unfold contAuth mapAuthSessions
  dsimp only
  have hall : (List.map mapEntry st.sessions).all (fun s =>
      !s.challenged || authInitCorruptionClause P true st.principals s) =
      st.sessions.all (fun s =>
        !s.challenged || authInitCorruptionClause P true st.principals s) := by
    rw [List.all_map]
    refine list_all_congr (fun s hs => ?_)
    have h_not_bad : (s.fresh && (!s.spkHonest || !s.pqspkHonest)) = false := by
      unfold hasBadSigAuth at h_ok
      exact Bool.eq_false_iff.mpr (List.any_eq_false.mp h_ok s hs)
    dsimp only [Function.comp_def, mapEntry, eraseOpkTriples, authInitCorruptionClause]
    cases hfr : s.fresh with
    | false => simp
    | true =>
      simp only [hfr, Bool.true_and, Bool.or_eq_false_iff, Bool.not_eq_false'] at h_not_bad
      simp [h_not_bad.1]
  rw [hall]

end Proofs.SignalPqxdh.Security
