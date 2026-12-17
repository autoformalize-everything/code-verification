/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5Base -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5Prim -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5CkSend -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.RoKemHopA
import VCVio.EvalDist.Monad.Basic
import VCVio.OracleComp.EvalDist.Measure

/-!
# Audit M5 one-key `Auth` `G4_fn → G5` (`AeadIndCpa`) and `authM5Adv .g5 = 0`

1. Proves `AuthCleanSessionInvM5` for any `stage` with `stage.forcedNone = true` (`.g4_fn` and
   `.g5`): absent `hasBadSigAuth ∨ hasKemPkCollisionAuth`, every accepted receive on an uncorrupted
   honest sender matches a unique unconsumed `SentOPKEvent` / `SentNoOPKEvent`, keeping
   `hasWonAuth = false`. Consequently `𝒟[authM5ExpWith stage true] = 𝒟[authM5ExpWith stage false]`
   and `authM5Adv .g5 S P A.1 = 0`.
2. Defines the one-key pause-and-resume IND-CPA reduction `aeadCpaReductionAuthM5_1Key` with
   `q_prim := primQueryBudget S b`, proves `aeadCpaReductionAuthM5_1Key_bounded`, and proves
   `authM5_hop_G4_G5_le`.
-/

public section

set_option autoImplicit false

open scoped ENNReal BigOperators
open OracleSpec OracleComp MeasureTheory
open SignalPqxdh SignalPqxdh.Security
open SignalPqxdh.Security.AuthSubHops1to3
open SignalPqxdh.Security.FgGapDh

namespace Proofs.SignalPqxdh.Security

/-! ## Part 1: Clean-session invariant and `checkAuth` elimination at `forcedNone = true` -/

private theorem consumeFirst_props_m5 {α : Type} (p : α → Bool) (mark : α → α) (f : List α → Bool × List α)
    (hNil : f [] = (false, []))
    (hCons : ∀ x rest, f (x :: rest) = if p x then (true, mark x :: rest) else let r := f rest; (r.1, x :: r.2)) :
    ∀ (xs : List α) (ev : α), ev ∈ xs →
      (p ev = true → (f xs).1 = true) ∧ (p ev = true ∨ ev ∈ (f xs).2)
  | [], _, h => nomatch h
  | x :: rest, ev, h => by
    rw [hCons]; by_cases hx : p x = true
    · simp only [hx, ↓reduceIte]
      exact ⟨fun _ => trivial, (List.mem_cons.mp h).elim (fun e => Or.inl (e.symm ▸ hx)) (fun h' => Or.inr (List.mem_cons_of_mem _ h'))⟩
    · simp only [hx, Bool.false_eq_true, ↓reduceIte]
      rcases List.mem_cons.mp h with rfl | h'
      · exact ⟨fun h1 => False.elim (hx h1), Or.inr List.mem_cons_self⟩
      · have ih := consumeFirst_props_m5 p mark f hNil hCons rest ev h'
        exact ⟨ih.1, ih.2.elim Or.inl (fun m => Or.inr (List.mem_cons_of_mem _ m))⟩

private theorem consumeMatchingSentOPK_props_m5 (P : Primitives) (r : RecvdOPKEvent)
    (xs : List SentOPKEvent) (ev : SentOPKEvent) (h : ev ∈ xs) :
    (matchSentOPK P r ev = true → (consumeMatchingSentOPK P r xs).1 = true) ∧
    (matchSentOPK P r ev = true ∨ ev ∈ (consumeMatchingSentOPK P r xs).2) :=
  consumeFirst_props_m5 (matchSentOPK P r) (fun s => { s with matched := true }) (consumeMatchingSentOPK P r) rfl
    (fun _ _ => rfl) xs ev h

private theorem consumeMatchingSentNoOPK_props_m5 (P : Primitives) (r : RecvdNoOPKEvent)
    (xs : List SentNoOPKEvent) (ev : SentNoOPKEvent) (h : ev ∈ xs) :
    (matchSentNoOPK P r ev = true → (consumeMatchingSentNoOPK P r xs).1 = true) ∧
    (matchSentNoOPK P r ev = true ∨ ev ∈ (consumeMatchingSentNoOPK P r xs).2) :=
  consumeFirst_props_m5 (matchSentNoOPK P r) (fun s => { s with matched := true }) (consumeMatchingSentNoOPK P r) rfl
    (fun _ _ => rfl) xs ev h

private theorem spkBundles_fst_eq_of_pqspkPk_eq_m5 :
    ∀ (xs : List ((Nat × Nat) × SpkBundleEntry)),
      (xs.map Prod.fst).Nodup →
      hasDuplicateBytes (xs.map (fun (_, b) => b.pqspkPk)) = false →
      ∀ kj1 b1 kj2 b2,
        (kj1, b1) ∈ xs → (kj2, b2) ∈ xs →
        b1.pqspkPk = b2.pqspkPk → kj1 = kj2
  | [], _, _, _, _, _, _, h1, _, _ => False.elim (List.not_mem_nil h1)
  | (kj0, b0) :: tl, hnodup, hdup, kj1, b1, kj2, b2, h1, h2, hpk => by
    rw [List.map_cons, List.nodup_cons] at hnodup
    simp only [List.map_cons, hasDuplicateBytes, Bool.or_eq_false_iff] at hdup
    have hAbs : ∀ kj b, (kj, b) ∈ tl → b0.pqspkPk = b.pqspkPk → False := fun kj b hm hEq => by
      have hcont : (tl.map (fun (_, b) => b.pqspkPk)).contains b0.pqspkPk = true :=
        List.contains_iff_mem.mpr (hEq ▸ List.mem_map.mpr ⟨(kj, b), hm, rfl⟩)
      rw [hdup.1] at hcont; cases hcont
    rcases List.mem_cons.mp h1 with h10 | h1tl <;> rcases List.mem_cons.mp h2 with h20 | h2tl
    · cases h10; cases h20; rfl
    · cases h10; exact (hAbs kj2 b2 h2tl hpk).elim
    · cases h20; exact (hAbs kj1 b1 h1tl hpk.symm).elim
    · exact spkBundles_fst_eq_of_pqspkPk_eq_m5 tl hnodup.2 hdup.2 kj1 b1 kj2 b2 h1tl h2tl hpk

private theorem snd_eq_of_nodup_fst {α β : Type} :
    ∀ {xs : List (α × β)}, (xs.map Prod.fst).Nodup →
      ∀ {k : α} {v1 v2 : β}, (k, v1) ∈ xs → (k, v2) ∈ xs → v1 = v2
  | [], _, _, _, _, h1, _ => False.elim (List.not_mem_nil h1)
  | (k0, v0) :: tl, hnd, k, v1, v2, h1, h2 => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp h1 with h10 | h1tl <;> rcases List.mem_cons.mp h2 with h20 | h2tl
    · cases h10; cases h20; rfl
    · cases h10
      exact False.elim (hnd.1 (List.mem_map.mpr ⟨(k0, v2), h2tl, rfl⟩))
    · cases h20
      exact False.elim (hnd.1 (List.mem_map.mpr ⟨(k0, v1), h1tl, rfl⟩))
    · exact snd_eq_of_nodup_fst hnd.2 h1tl h2tl

private theorem spkHonest_of_hasBadSigAuth_eq_false_m5 {S : Setup} (hst : AuthHybridState S)
    (hBad : hasBadSigAuth hst = false)
    (e : AuthInitiatorEntry S) (he : e ∈ hst.base.sessions) (hFresh : e.fresh = true) :
    e.spkHonest = true := by
  have h := List.any_eq_false.mp hBad e he; simp [hFresh] at h; exact h.1

private theorem hasBadSigAuth_mono_subset {S : Setup} {hst hst' : AuthHybridState S}
    (hSub : hst.base.sessions ⊆ hst'.base.sessions)
    (hBad : hasBadSigAuth hst = true) : hasBadSigAuth hst' = true :=
  let ⟨e, he, hp⟩ := List.any_eq_true.mp hBad; List.any_eq_true.mpr ⟨e, hSub he, hp⟩

private theorem hasKemPkCollisionAuth_mono_cons {S : Setup} {hst hst' : AuthHybridState S}
    (hEq : hst'.base.spkBundles = hst.base.spkBundles ∨
      ∃ x, hst'.base.spkBundles = x :: hst.base.spkBundles)
    (hCol : hasKemPkCollisionAuth hst = true) : hasKemPkCollisionAuth hst' = true := by
  change hasDuplicateBytes (hst.base.spkBundles.map (fun (_, b) => b.pqspkPk)) = true at hCol
  change hasDuplicateBytes (hst'.base.spkBundles.map (fun (_, b) => b.pqspkPk)) = true
  rcases hEq with hEq | ⟨x, hCons⟩
  · rw [hEq]; exact hCol
  · rw [hCons, List.map_cons]; simp [hasDuplicateBytes, hCol]

private theorem mem_support_evalAuthM5RecvSchedule_forcedNone_honest {S : Setup}
    (stage : AuthM5Stage) (hFn : stage.forcedNone = true) (P : Primitives)
    (mst : AuthM5State S) (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry)
    (opkPk? : Option Bytes) (secrets : Bytes) (msg : PreKeyMsg)
    (drKey : DRKey) (rk1 ck1_1 pt : Bytes)
    (roCache' : List (Bytes × DRKey)) (rootRoCache' : List ((Bytes × Bytes) × (Bytes × Bytes)))
    (irc' : List ((SessionId S × Bytes) × (Bytes × Bytes)))
    (mkc' : List ((SessionId S × List.Vector UInt8 32) × MessageKeys))
    (sIdx : Nat) (sEntry : PrincipalEntry)
    (hFp : findHonestPrincipal P mst.hyb.base.principals msg.hdr.ikAPk = some (sIdx, sEntry))
    (hCorr : sEntry.corrupted = false)
    (hMem : (some (drKey, rk1, ck1_1, pt), roCache', rootRoCache', irc', mkc') ∈
      support (evalAuthM5RecvSchedule stage P mst kEntry bEntry opkPk? secrets msg)) :
    ∃ s ∈ mst.hyb.idealSessions,
      matchIdealAuthHandshake P kEntry.ikAPk bEntry.spkPk opkPk? bEntry.pqspkPk msg.hdr s = true ∧
      pt = s.msgPlain := by
  unfold evalAuthM5RecvSchedule at hMem; dsimp only at hMem; rw [hFn, hFp] at hMem
  cases hM : mst.hyb.idealSessions.find?
      (matchIdealAuthHandshake P kEntry.ikAPk bEntry.spkPk opkPk? bEntry.pqspkPk msg.hdr) with
  | none =>
    rw [hM] at hMem
    simp only [hCorr, Bool.not_false, Bool.true_and, ↓reduceIte, MonadAttach.mem_support_bind,
      support_pure, Set.mem_singleton_iff] at hMem
    rcases hMem with ⟨_, _, _, _, hEq⟩; cases (Prod.mk.inj hEq).1
  | some s =>
    rw [hM] at hMem; dsimp only at hMem
    cases hEph : (P.pow8 msg.ephAPk == P.pow8 s.ephAPk) <;> rw [hEph] at hMem
    · cases hRk : stage.idealRkSend <;> rw [hRk] at hMem <;>
        (simp only [Bool.false_eq_true, ↓reduceIte, MonadAttach.mem_support_bind, support_pure,
           Set.mem_singleton_iff, pure_bind] at hMem
         first
         | (rcases hMem with ⟨_, _, _, _, hEq⟩; cases (Prod.mk.inj hEq).1)
         | (rcases hMem with ⟨_, _, hEq⟩; cases (Prod.mk.inj hEq).1))
    · cases hRk : stage.idealRkSend <;> rw [hRk] at hMem <;> (
        simp only [Bool.false_eq_true, ↓reduceIte, pure_bind] at hMem
        try (simp only [MonadAttach.mem_support_bind] at hMem; rcases hMem with ⟨_, _, hMem⟩)
        cases hSp : P.spqrInitRecv s.drKey.pqrKey msg.pqRatchetMsg with
        | none => rw [hSp] at hMem; simp at hMem
        | some _ =>
          rw [hSp] at hMem; dsimp only at hMem; split at hMem; swap; · simp at hMem
          simp only [support_pure, Set.mem_singleton_iff] at hMem
          exact ⟨s, List.mem_of_find?_eq_some hM, (List.find?_eq_some_iff_append.mp hM).1,
            congrArg (fun t => t.2.2.2) (Option.some.inj (Prod.mk.inj hMem).1)⟩)

@[expose] def IdealSessionHasEvent (P : Primitives) (S : Setup) (st : AuthState S)
    (s : IdealAuthSession S) : Prop :=
  match s.peerOpkPk? with
  | some sOpk =>
    ∃ ev ∈ st.sentOPKEvents,
      ev.matched = false ∧ ev.a0 = s.ikAPk ∧ P.pow8 ev.b0 = P.pow8 s.peerIkPk ∧
      ev.sb = s.peerSpkPk ∧ ev.ob = sOpk ∧ ev.a1 = s.ekAPk ∧
      ev.pk1 = s.peerPqspkPk ∧ ev.ct = s.kemCt ∧ ev.m = s.msgPlain
  | none =>
    ∃ ev ∈ st.sentNoOPKEvents,
      ev.matched = false ∧ ev.a0 = s.ikAPk ∧ P.pow8 ev.b0 = P.pow8 s.peerIkPk ∧
      ev.sb = s.peerSpkPk ∧ ev.a1 = s.ekAPk ∧
      ev.pk1 = s.peerPqspkPk ∧ ev.ct = s.kemCt ∧ ev.m = s.msgPlain

/-- Clean-session correspondence invariant for a recorded ideal session `s ∈ hst.idealSessions`. -/
structure IdealSessionCleanM5 (P : Primitives) (S : Setup)
    (hst : AuthHybridState S) (s : IdealAuthSession S) : Prop where
  canon_ek : P.isCanonical s.ekAPk = true
  has_sess_entry :
    (∃ e ∈ hst.base.sessions,
      (e.fresh = true ∨ e.spkHonest = true) ∧ e.peerSpkPk = s.peerSpkPk ∧
      (e.spkHonest = true → ∃ kj b, (kj, b) ∈ hst.base.spkBundles ∧ b.spkPk = s.peerSpkPk)) ∨
    (∃ kj b pE, (kj, b) ∈ hst.base.spkBundles ∧ b.pqspkPk = s.peerPqspkPk ∧
      (kj.1, pE) ∈ hst.base.principals ∧ pE.corrupted = true)
  event_or_replayed :
    (∃ kj b, (kj, b) ∈ hst.base.spkBundles ∧ b.pqspkPk = s.peerPqspkPk ∧
      (kj.1, UInt32.ofNat kj.2, UInt32.ofNat kj.2, s.ekAPk) ∈ hst.base.seenKyberBaseKeys) ∨
    IdealSessionHasEvent P S hst.base s

private theorem IdealSessionCleanM5.mono {P : Primitives} {S : Setup}
    {hst hst' : AuthHybridState S} {s : IdealAuthSession S}
    (hs : IdealSessionCleanM5 P S hst s)
    (hBundles : hst.base.spkBundles ⊆ hst'.base.spkBundles)
    (hSessions : hst.base.sessions ⊆ hst'.base.sessions)
    (hTriples : hst.base.seenKyberBaseKeys ⊆ hst'.base.seenKyberBaseKeys)
    (hSentOPK : hst.base.sentOPKEvents ⊆ hst'.base.sentOPKEvents)
    (hSentNoOPK : hst.base.sentNoOPKEvents ⊆ hst'.base.sentNoOPKEvents)
    (hPrinc : ∀ k pE, (k, pE) ∈ hst.base.principals → pE.corrupted = true →
      ∃ pE', (k, pE') ∈ hst'.base.principals ∧ pE'.corrupted = true) :
    IdealSessionCleanM5 P S hst' s where
  canon_ek := hs.canon_ek
  has_sess_entry := by
    rcases hs.has_sess_entry with ⟨e, he, hf, hspk, hhon⟩ | ⟨kj, b, pE, hmb, hpq, hmp, hcorr⟩
    · left; refine ⟨e, hSessions he, hf, hspk, fun hh => ?_⟩
      rcases hhon hh with ⟨kj, b, hmem, hpk⟩; exact ⟨kj, b, hBundles hmem, hpk⟩
    · right; rcases hPrinc kj.1 pE hmp hcorr with ⟨pE', hmp', hcorr'⟩
      exact ⟨kj, b, pE', hBundles hmb, hpq, hmp', hcorr'⟩
  event_or_replayed := by
    rcases hs.event_or_replayed with ⟨kj, b, hmem, hpk, htr⟩ | hev
    · exact Or.inl ⟨kj, b, hBundles hmem, hpk, hTriples htr⟩
    · right
      unfold IdealSessionHasEvent at hev ⊢
      cases hopk : s.peerOpkPk? <;> rw [hopk] at hev
      · rcases hev with ⟨ev, hm, hrest⟩; exact ⟨ev, hSentNoOPK hm, hrest⟩
      · rcases hev with ⟨ev, hm, hrest⟩; exact ⟨ev, hSentOPK hm, hrest⟩

/-- Clean-session state invariant for M5 stages with `stage.forcedNone = true`. -/
structure AuthCleanSessionInvM5 (P : Primitives) (S : Setup) (mst : AuthM5State S) : Prop where
  bundles_canon    : ∀ kj b, (kj, b) ∈ mst.hyb.base.spkBundles → P.isCanonical b.spkPk = true
  bundles_nodup    : (mst.hyb.base.spkBundles.map Prod.fst).Nodup
  principals_nodup : (mst.hyb.base.principals.map Prod.fst).Nodup
  sessions_inv     : ∀ s ∈ mst.hyb.idealSessions, IdealSessionCleanM5 P S mst.hyb s
  no_false_win     : hasBadSigAuth mst.hyb = false → hasKemPkCollisionAuth mst.hyb = false →
                       mst.hyb.base.hasWonAuth = false

theorem authCleanSessionInvM5_empty (P : Primitives) (S : Setup) (secb : Bool) :
    AuthCleanSessionInvM5 P S (AuthM5State.empty S secb) where
  bundles_canon    := fun _ _ h => False.elim (List.not_mem_nil h)
  bundles_nodup    := List.nodup_nil
  principals_nodup := List.nodup_nil
  sessions_inv     := fun _ h => False.elim (List.not_mem_nil h)
  no_false_win     := fun _ _ => rfl

private theorem mem_support_authM5SendStep_cases (stage : AuthM5Stage) (S : Setup) (P : Primitives)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (mst : AuthM5State S) (x : AuthResponse × AuthM5State S)
    (hx : x ∈ support (authM5SendStep stage S P sid u bundle m0 m1 mst)) :
    x = (.noneResp, mst) ∨
    (∃ rc rrc, x = (.noneResp, { mst with hyb := { mst.hyb with base :=
      { mst.hyb.base with roCache := rc, rootRoCache := rrc } } })) ∨
    (∃ uIdx uEntry ekASk ss kemCt ephASk drKey rk1 ck1_0 mkSeed ck1_1
        spqrSalt? pqRatchetMsg mk rc rrc,
      mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) = some (uIdx, uEntry) ∧
      let peerPrincipal? := findHonestPrincipal P mst.hyb.base.principals bundle.ikB
      let isFreshPeer := match peerPrincipal? with | some (_, pEntry) => !pEntry.corrupted | none => false
      let (spkHon, opkHon, pqspkHon) :=
        checkBundleProvenanceExact P mst.hyb.base.principals mst.hyb.base.spkBundles
          mst.hyb.base.opkEntries bundle
      let spkHonIdeal := checkBundleSpkHonIdeal P mst.hyb.base.principals mst.hyb.base.spkBundles bundle
      let isIdealSend := isFreshPeer || (peerPrincipal?.isSome && spkHonIdeal && pqspkHon)
      let msgPlain :=
        if isFreshPeer then
          if stage.idealFreshAead then m0 else (if mst.hyb.base.secb then m1 else m0)
        else m0
      let ad := firstMsgAD uEntry.ikAPk bundle.ikB (P.x25519Base ephASk) pqRatchetMsg
      let aeadCt := P.aeadEnc mk ad msgPlain
      x = finishAuthM5Send P sid uEntry peerPrincipal? isFreshPeer isIdealSend bundle m0 m1
        ekASk (P.x25519Base ekASk) ss kemCt ephASk (P.x25519Base ephASk) spkHon opkHon pqspkHon
        drKey rk1 ck1_0 mkSeed ck1_1 spqrSalt? pqRatchetMsg mk ad aeadCt msgPlain rc rrc mst) := by
  have hIf : ∀ {α : Type} (c : Bool) (m1 m2 : ProbComp α) (y : α),
      y ∈ support (if c then m1 else m2) → y ∈ support m1 ∨ y ∈ support m2 := fun c _ _ _ hy => by
    cases c <;> simp only [↓reduceIte, Bool.false_eq_true] at hy <;> [exact Or.inr hy; exact Or.inl hy]
  unfold authM5SendStep at hx; dsimp only at hx
  iterate 2 (rcases hIf _ _ _ _ hx with h1 | hx; · left; simpa using h1)
  cases hU : mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
  | none => rw [hU] at hx; left; simpa using hx
  | some pu =>
    rw [hU] at hx; rcases pu with ⟨uIdx, uEntry⟩; dsimp only at hx
    iterate 2 (rcases hIf _ _ _ _ hx with h1 | hx; · left; simpa using h1)
    simp only [MonadAttach.mem_support_bind] at hx
    rcases hx with ⟨ekASk, _, kemCoins, _, ephASk, _, spqrCoins, _, hx⟩
    rcases hIf _ _ _ _ hx with h1 | hx; · left; simpa using h1
    cases hEnc : P.kemEncaps bundle.pqspkB kemCoins with
    | none => rw [hEnc] at hx; left; simpa using hx
    | some km =>
      rw [hEnc] at hx; rcases km with ⟨ss, kemCt⟩; dsimp only at hx
      rcases hProv : checkBundleProvenanceExact P mst.hyb.base.principals mst.hyb.base.spkBundles
          mst.hyb.base.opkEntries bundle with ⟨spkHon, opkHon, pqspkHon⟩
      rw [hProv] at hx; right
      rcases hIf _ _ _ _ hx with hx | hx <;> (
        try simp only [pure_bind] at hx
        try simp only [MonadAttach.mem_support_bind] at hx
        try rcases hx with ⟨⟨(drKey : DRKey), _⟩, _, hx⟩
        try rcases hx with ⟨(drKey : DRKey), _, hx⟩
        rcases hIf _ _ _ _ hx with hx | hx <;> (
          try simp only [MonadAttach.mem_support_bind] at hx
          try rcases hx with ⟨_, _, _, _, hx⟩
          try rcases hx with ⟨_, _, hx⟩
          rcases hIf _ _ _ _ hx with hx | hx <;> (
            try simp only [pure_bind] at hx
            try simp only [MonadAttach.mem_support_bind] at hx
            try rcases hx with ⟨_, _, _, _, hx⟩
            cases hSp : P.spqrInitSend drKey.pqrKey spqrCoins with
            | none => rw [hSp] at hx; simp at hx; exact Or.inl ⟨_, _, hx⟩
            | some sp =>
              rw [hSp] at hx; rcases sp with ⟨_, s?, pq⟩; dsimp only at hx
              rcases hIf _ _ _ _ hx with hx | hx
              · simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
                rcases hx with ⟨mk, _, hEq⟩
                exact Or.inr ⟨uIdx, uEntry, ekASk, ss, kemCt, ephASk, drKey, _, _, _, _, s?, pq, mk, _, _, rfl, hEq⟩
              · simp only [support_pure, Set.mem_singleton_iff] at hx
                exact Or.inr ⟨uIdx, uEntry, ekASk, ss, kemCt, ephASk, drKey, _, _, _, _, s?, pq, _, _, _, rfl, hx⟩)))

private theorem AuthCleanSessionInvM5.of_mono {S : Setup} {P : Primitives}
    {mst : AuthM5State S} (hInv : AuthCleanSessionInvM5 P S mst) (mst' : AuthM5State S)
    (hSpk : mst'.hyb.base.spkBundles = mst.hyb.base.spkBundles)
    (hPrin : mst'.hyb.base.principals = mst.hyb.base.principals)
    (hWon : mst'.hyb.base.hasWonAuth = mst.hyb.base.hasWonAuth)
    (hSess : mst.hyb.base.sessions ⊆ mst'.hyb.base.sessions)
    (hSeen : mst.hyb.base.seenKyberBaseKeys ⊆ mst'.hyb.base.seenKyberBaseKeys)
    (hOPK : mst.hyb.base.sentOPKEvents ⊆ mst'.hyb.base.sentOPKEvents)
    (hNoOPK : mst.hyb.base.sentNoOPKEvents ⊆ mst'.hyb.base.sentNoOPKEvents)
    (hId : ∀ s ∈ mst'.hyb.idealSessions, s ∈ mst.hyb.idealSessions ∨ IdealSessionCleanM5 P S mst'.hyb s) :
    AuthCleanSessionInvM5 P S mst' := by
  refine ⟨by rw [hSpk]; exact hInv.bundles_canon, by rw [hSpk]; exact hInv.bundles_nodup,
    by rw [hPrin]; exact hInv.principals_nodup, ?_, fun hBad' hCol' => by
      rw [hWon]
      have hBad : hasBadSigAuth mst.hyb = false := by
        cases hB : hasBadSigAuth mst.hyb
        · rfl
        · exact absurd (hasBadSigAuth_mono_subset hSess hB) (by simp [hBad'])
      have hCol : hasKemPkCollisionAuth mst.hyb = false := by
        change hasDuplicateBytes (mst.hyb.base.spkBundles.map (fun (_, b) => b.pqspkPk)) = false
        change hasDuplicateBytes (mst'.hyb.base.spkBundles.map (fun (_, b) => b.pqspkPk)) = false at hCol'
        rw [hSpk] at hCol'; exact hCol'
      exact hInv.no_false_win hBad hCol⟩
  intro s hs
  exact (hId s hs).elim (fun hOld => (hInv.sessions_inv s hOld).mono (by rw [hSpk]) hSess hSeen hOPK hNoOPK
    (fun _ pE hm hc => ⟨pE, by rw [hPrin]; exact hm, hc⟩)) id

private theorem authM5SendStep_preserves_cleanInv (stage : AuthM5Stage) (S : Setup) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (mst : AuthM5State S) (hInv : AuthCleanSessionInvM5 P S mst) :
    ∀ x ∈ support (authM5SendStep stage S P sid u bundle m0 m1 mst),
      AuthCleanSessionInvM5 P S x.2 := by
  intro x hx
  rcases mem_support_authM5SendStep_cases stage S P sid u bundle m0 m1 mst x hx with
    rfl | ⟨rc, rrc, rfl⟩ | ⟨uIdx, uEntry, ekASk, ss, kemCt, ephASk, drKey, rk1, ck1_0, mkSeed, ck1_1,
      spqrSalt?, pqRatchetMsg, mk, rc, rrc, hU, rfl⟩
  · exact hInv
  · exact hInv.of_mono _ rfl rfl rfl (List.Subset.refl _) (List.Subset.refl _)
      (List.Subset.refl _) (List.Subset.refl _) (fun _ h => Or.inl h)
  · unfold finishAuthM5Send; dsimp only
    have hCanonEk : P.isCanonical (P.x25519Base ekASk) = true := hP.toWellFormedPrimitivesδ.canon_base ekASk
    cases hPeer : findHonestPrincipal P mst.hyb.base.principals bundle.ikB with
    | none =>
      simp only [Option.isSome_none, Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      exact hInv.of_mono _ rfl rfl rfl (List.subset_cons_self _ _) (List.Subset.refl _)
        (List.Subset.refl _) (List.Subset.refl _) (fun _ h => Or.inl h)
    | some pe =>
      rcases pe with ⟨kPeer, pEntry⟩
      have hPeerMem : (kPeer, pEntry) ∈ mst.hyb.base.principals := List.mem_of_find?_eq_some hPeer
      have hPeerPow8 : P.pow8 pEntry.ikAPk = P.pow8 bundle.ikB :=
        (beq_iff_eq.mp (List.find?_eq_some_iff_append.mp hPeer).1).symm
      simp only [Option.isSome_some, Bool.true_and, ↓reduceIte]
      refine hInv.of_mono _ rfl rfl rfl (List.subset_cons_self _ _) (List.Subset.refl _)
        (by cases bundle.opkB? <;> [exact List.Subset.refl _; exact List.subset_cons_self _ _])
        (by cases bundle.opkB? <;> [exact List.subset_cons_self _ _; exact List.Subset.refl _]) fun s hs => ?_
      cases hIsId : (!pEntry.corrupted || checkBundleSpkHonIdeal P mst.hyb.base.principals mst.hyb.base.spkBundles bundle &&
          mst.hyb.base.spkBundles.any fun x => x.1.1 == kPeer && x.2.pqspkPk == bundle.pqspkB)
      · simp only [hIsId, Bool.false_eq_true, ↓reduceIte] at hs; exact Or.inl hs
      · simp only [hIsId, ↓reduceIte] at hs
        rcases List.mem_cons.mp hs with rfl | hOld; swap; · exact Or.inl hOld
        right; refine ⟨hCanonEk, ?_, Or.inr ?_⟩
        · by_cases hCorr : pEntry.corrupted = false
          · refine Or.inl ⟨_, List.mem_cons_self, Or.inl (by dsimp only; simp [hCorr]), rfl, fun hSpk => ?_⟩
            simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hSpk
            rcases hSpk with ⟨⟨⟨k0, j0⟩, b0⟩, hmb0, _, hspk0⟩; exact ⟨(k0, j0), b0, hmb0, hspk0⟩
          · have hCorrT : pEntry.corrupted = true := Bool.eq_true_of_not_eq_false hCorr
            simp only [hCorrT, Bool.not_true, Bool.false_or, Bool.and_eq_true,
              List.any_eq_true, beq_iff_eq] at hIsId
            rcases hIsId.2 with ⟨⟨⟨k0, j0⟩, b0⟩, hmb0, hk0, hpq0⟩
            exact Or.inr ⟨(k0, j0), b0, pEntry, hmb0, hpq0, hk0 ▸ hPeerMem, hCorrT⟩
        · unfold IdealSessionHasEvent
          cases bundle.opkB? with
          | none => exact ⟨_, List.mem_cons_self, rfl, rfl, hPeerPow8, rfl, rfl, rfl, rfl, rfl⟩
          | some _ => exact ⟨_, List.mem_cons_self, rfl, rfl, hPeerPow8, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem authCleanInv_of_base_eq {S : Setup} {P : Primitives}
    {mst : AuthM5State S} (hInv : AuthCleanSessionInvM5 P S mst)
    {hstDec : AuthHybridState S} (hHstIdeal : hstDec.idealSessions = mst.hyb.idealSessions)
    (st' : AuthState S) (irc'' : List ((SessionId S × Bytes) × (Bytes × Bytes)))
    (mkc'' : List ((SessionId S × List.Vector UInt8 32) × MessageKeys))
    (hSpk : st'.spkBundles = mst.hyb.base.spkBundles)
    (hPrin : st'.principals = mst.hyb.base.principals)
    (hSess : st'.sessions = mst.hyb.base.sessions)
    (hWon : st'.hasWonAuth = mst.hyb.base.hasWonAuth)
    (hSeen : mst.hyb.base.seenKyberBaseKeys ⊆ st'.seenKyberBaseKeys)
    (hOPK : mst.hyb.base.sentOPKEvents ⊆ st'.sentOPKEvents)
    (hNoOPK : mst.hyb.base.sentNoOPKEvents ⊆ st'.sentNoOPKEvents) :
    AuthCleanSessionInvM5 P S
      { hyb := { hstDec with base := st' }, idealRootCache := irc'', mkSaltCache := mkc'' } :=
  hInv.of_mono _ hSpk hPrin hWon (by rw [hSess]) hSeen hOPK hNoOPK
    (fun s hs => Or.inl (by dsimp only at hs; rw [hHstIdeal] at hs; exact hs))

private theorem authCleanInv_recv_helpers {S : Setup} {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    {k : Fin S.N_id} {j : Fin S.N_recv} {msg : PreKeyMsg} {mst : AuthM5State S}
    (hInv : AuthCleanSessionInvM5 P S mst)
    {kEntry : PrincipalEntry} {bEntry : SpkBundleEntry}
    (hkMem : (k.val, kEntry) ∈ mst.hyb.base.principals)
    (hbMem : ((k.val, j.val), bEntry) ∈ mst.hyb.base.spkBundles)
    (hSpkId : msg.hdr.spkId = UInt32.ofNat j.val) (hPqId : msg.hdr.pqspkId = UInt32.ofNat j.val)
    (hNotSeen : (k.val, msg.hdr.pqspkId, msg.hdr.spkId, msg.hdr.ekAPk) ∉ mst.hyb.base.seenKyberBaseKeys)
    (hCanonEk : P.isCanonical msg.hdr.ekAPk = true)
    {s : IdealAuthSession S} (hsMem : s ∈ mst.hyb.idealSessions)
    (hSpkPow8 : P.pow8 bEntry.spkPk = P.pow8 s.peerSpkPk)
    (hEkPow8 : P.pow8 msg.hdr.ekAPk = P.pow8 s.ekAPk)
    (hPqEq : bEntry.pqspkPk = s.peerPqspkPk)
    (hBad : hasBadSigAuth mst.hyb = false) (hCol : hasKemPkCollisionAuth mst.hyb = false) :
    (¬ ∃ kj b, (kj, b) ∈ mst.hyb.base.spkBundles ∧ b.pqspkPk = s.peerPqspkPk ∧
      (kj.1, UInt32.ofNat kj.2, UInt32.ofNat kj.2, s.ekAPk) ∈ mst.hyb.base.seenKyberBaseKeys) ∧
    (kEntry.corrupted || bEntry.spkPk == s.peerSpkPk) = true := by
  have hCleanS := hInv.sessions_inv s hsMem
  have hEkEq : msg.hdr.ekAPk = s.ekAPk :=
    hP.toWellFormedPrimitivesδ.canon_pow8_inj _ _ hCanonEk hCleanS.canon_ek hEkPow8
  refine ⟨?_, ?_⟩
  · rintro ⟨kj, b, hmb, hpq, htr⟩
    have hkj : kj = (k.val, j.val) :=
      spkBundles_fst_eq_of_pqspkPk_eq_m5 mst.hyb.base.spkBundles
        hInv.bundles_nodup hCol kj b (k.val, j.val) bEntry hmb hbMem (hpq.trans hPqEq.symm)
    subst hkj; rw [hSpkId, hPqId, hEkEq] at hNotSeen; exact hNotSeen htr
  · rcases hCleanS.has_sess_entry with ⟨e, he, hf, _, hhon⟩ | ⟨kj, b, pE, hmb, hpq, hmp, hc⟩
    · have hSpkHon : e.spkHonest = true := hf.elim (spkHonest_of_hasBadSigAuth_eq_false_m5 mst.hyb hBad e he) id
      obtain ⟨kj0, b0, hmb0, hb0pk⟩ := hhon hSpkHon
      have hEqSb : bEntry.spkPk = s.peerSpkPk :=
        hP.toWellFormedPrimitivesδ.canon_pow8_inj _ _ (hInv.bundles_canon _ _ hbMem)
          (hb0pk ▸ hInv.bundles_canon _ _ hmb0) hSpkPow8
      simp [hEqSb]
    · have hkj : kj = (k.val, j.val) :=
        spkBundles_fst_eq_of_pqspkPk_eq_m5 mst.hyb.base.spkBundles
          hInv.bundles_nodup hCol kj b (k.val, j.val) bEntry hmb hbMem (hpq.trans hPqEq.symm)
      rw [congrArg Prod.fst hkj] at hmp
      rw [← snd_eq_of_nodup_fst hInv.principals_nodup hmp hkMem, hc]; rfl

private theorem authCleanInv_recv_honest_build {S : Setup} {P : Primitives}
    (checkAuth : Bool) {mst : AuthM5State S} (hInv : AuthCleanSessionInvM5 P S mst)
    {hstDec : AuthHybridState S} (hHstBase : hstDec.base = mst.hyb.base)
    (hHstIdeal : hstDec.idealSessions = mst.hyb.idealSessions)
    (st' : AuthState S) (irc' mkc') {matched : Bool}
    (hSpk : st'.spkBundles = hstDec.base.spkBundles) (hPrin : st'.principals = hstDec.base.principals)
    (hSess : st'.sessions = hstDec.base.sessions)
    (hWon : st'.hasWonAuth = (hstDec.base.hasWonAuth || (checkAuth && !matched)))
    (hSeen : ∀ x, x ∈ mst.hyb.base.seenKyberBaseKeys → x ∈ st'.seenKyberBaseKeys)
    (hMt : hasBadSigAuth mst.hyb = false → hasKemPkCollisionAuth mst.hyb = false → matched = true)
    (hEvInv : ∀ s' ∈ mst.hyb.idealSessions, IdealSessionHasEvent P S mst.hyb.base s' →
      (∃ kj b, (kj, b) ∈ st'.spkBundles ∧ b.pqspkPk = s'.peerPqspkPk ∧
        (kj.1, UInt32.ofNat kj.2, UInt32.ofNat kj.2, s'.ekAPk) ∈ st'.seenKyberBaseKeys) ∨
      IdealSessionHasEvent P S st' s') :
    AuthCleanSessionInvM5 P S
      { hyb := { hstDec with base := st' }, idealRootCache := irc', mkSaltCache := mkc' } := by
  have hS : st'.spkBundles = mst.hyb.base.spkBundles := hSpk.trans (congrArg AuthState.spkBundles hHstBase)
  have hP' : st'.principals = mst.hyb.base.principals := hPrin.trans (congrArg AuthState.principals hHstBase)
  have hSe : st'.sessions = mst.hyb.base.sessions := hSess.trans (congrArg AuthState.sessions hHstBase)
  refine ⟨hS ▸ hInv.bundles_canon, hS ▸ hInv.bundles_nodup, hP' ▸ hInv.principals_nodup, fun s' hs' => ?_,
    fun hBad' hCol' => by
      have hBad : hasBadSigAuth mst.hyb = false := by
        change mst.hyb.base.sessions.any _ = false; rw [← hSe]; exact hBad'
      have hCol : hasKemPkCollisionAuth mst.hyb = false := by
        change hasDuplicateBytes (mst.hyb.base.spkBundles.map (fun (_, b) => b.pqspkPk)) = false
        rw [← hS]; exact hCol'
      rw [hWon, hHstBase, hInv.no_false_win hBad hCol, hMt hBad hCol]; simp⟩
  rw [hHstIdeal] at hs'; have hCS' := hInv.sessions_inv s' hs'
  exact ⟨hCS'.canon_ek,
    hCS'.has_sess_entry.elim
      (fun ⟨e, he, hf, hspk, hhon⟩ => Or.inl ⟨e, hSe ▸ he, hf, hspk,
        fun hh => let ⟨kj, b, hm, hp⟩ := hhon hh; ⟨kj, b, hS ▸ hm, hp⟩⟩)
      (fun ⟨kj, b, pE, hmb, hpq, hmp, hc⟩ => Or.inr ⟨kj, b, pE, hS ▸ hmb, hpq, hP' ▸ hmp, hc⟩),
    hCS'.event_or_replayed.elim
      (fun ⟨kj, b, hmb, hpq, htr⟩ => Or.inl ⟨kj, b, hS ▸ hmb, hpq, hSeen _ htr⟩) (hEvInv s' hs')⟩

private theorem authM5Recv_preserves_cleanInv_core (stage : AuthM5Stage)
    (hFn : stage.forcedNone = true) (checkAuth : Bool) (S : Setup) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P)
    (k : Fin S.N_id) (j : Fin S.N_recv) (mode : (Fin S.N_opk × OpkEntry) ⊕ Fin S.N_no_opk)
    (msg : PreKeyMsg) (mst : AuthM5State S) (hInv : AuthCleanSessionInvM5 P S mst)
    (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry)
    (hkMem : (k.val, kEntry) ∈ mst.hyb.base.principals)
    (hbMem : ((k.val, j.val), bEntry) ∈ mst.hyb.base.spkBundles)
    (hSpkId : msg.hdr.spkId = UInt32.ofNat j.val)
    (hPqId : msg.hdr.pqspkId = UInt32.ofNat j.val)
    (hNotSeen : (k.val, msg.hdr.pqspkId, msg.hdr.spkId, msg.hdr.ekAPk) ∉ mst.hyb.base.seenKyberBaseKeys)
    (hCanonEk : P.isCanonical msg.hdr.ekAPk = true)
    (hstDec : AuthHybridState S)
    (hHstBase : hstDec.base = mst.hyb.base) (hHstIdeal : hstDec.idealSessions = mst.hyb.idealSessions)
    (secrets : Bytes) :
    let usedTriples' := (k.val, msg.hdr.pqspkId, msg.hdr.spkId, msg.hdr.ekAPk) :: mst.hyb.base.seenKyberBaseKeys
    let opkPk? := match mode with | .inl (_, oE) => some oE.opkPk | .inr _ => none
    let fin c r := match mode with
      | .inl (o, oE) => finishAuthM5RecvOPK c P k j o kEntry bEntry oE usedTriples' msg hstDec r
      | .inr l => finishAuthM5RecvNoOPK c P k j l kEntry bEntry usedTriples' msg hstDec r
    ∀ r ∈ support (evalAuthM5RecvSchedule stage P { mst with hyb := hstDec } kEntry bEntry opkPk? secrets msg),
      AuthCleanSessionInvM5 P S (fin checkAuth r).2 ∧
      (hasBadSigAuth mst.hyb = false → hasKemPkCollisionAuth mst.hyb = false →
        mst.hyb.base.hasWonAuth = false → fin true r = fin false r) := by
  intro usedTriples' opkPk? fin ⟨res?, rc', rrc', irc', mkc'⟩ hr
  have hBaseInv : ∀ (sK : List (Nat × KeyId × KeyId × Bytes)) (opks : List ((Nat × Nat × Nat) × OpkEntry))
      (uO : List (Nat × Nat × Nat)) (uN : List (Nat × Nat × Nat)),
      mst.hyb.base.seenKyberBaseKeys ⊆ sK →
      AuthCleanSessionInvM5 P S {
        hyb := { hstDec with base := { hstDec.base with
          opkEntries := opks, usedRecvOPK := uO, usedRecvNoOPK := uN,
          seenKyberBaseKeys := sK, roCache := rc', rootRoCache := rrc' } }
        idealRootCache := irc', mkSaltCache := mkc' } := fun _ _ _ _ hSub =>
    authCleanInv_of_base_eq hInv hHstIdeal _ _ _ (by rw [hHstBase]) (by rw [hHstBase]) (by rw [hHstBase])
      (by rw [hHstBase]) hSub (by rw [hHstBase]) (by rw [hHstBase])
  cases res? with
  | none =>
    cases mode <;> exact ⟨hBaseInv _ _ _ _ (by rw [hHstBase]), fun _ _ _ => rfl⟩
  | some tup =>
    rcases tup with ⟨drKey, rk1, ck1_1, pt⟩
    have hNotHon : (findHonestPrincipal P hstDec.base.principals msg.hdr.ikAPk = none ∨
        ∃ sIdx sEntry, findHonestPrincipal P hstDec.base.principals msg.hdr.ikAPk = some (sIdx, sEntry) ∧
          sEntry.corrupted = true) →
        AuthCleanSessionInvM5 P S (fin checkAuth (some (drKey, rk1, ck1_1, pt), rc', rrc', irc', mkc')).2 ∧
        (hasBadSigAuth mst.hyb = false → hasKemPkCollisionAuth mst.hyb = false →
          mst.hyb.base.hasWonAuth = false →
          fin true (some (drKey, rk1, ck1_1, pt), rc', rrc', irc', mkc') =
          fin false (some (drKey, rk1, ck1_1, pt), rc', rrc', irc', mkc')) := fun hC => by
      rcases mode with ⟨o, oE⟩ | l <;> (
        dsimp only [fin]
        rcases hC with hN | ⟨_, _, hS, hT⟩
        · simp only [finishAuthM5RecvOPK, finishAuthM5RecvNoOPK, hN]
          exact ⟨hBaseInv _ _ _ _ (List.subset_cons_self _ _), fun _ _ _ => trivial⟩
        · simp only [finishAuthM5RecvOPK, finishAuthM5RecvNoOPK, hS, hT, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact ⟨hBaseInv _ _ _ _ (List.subset_cons_self _ _), fun _ _ _ => trivial⟩)
    cases hFp : findHonestPrincipal P hstDec.base.principals msg.hdr.ikAPk with
    | none => exact hNotHon (Or.inl hFp)
    | some ps =>
      rcases ps with ⟨sIdx, senderEntry⟩
      cases hCorrS : senderEntry.corrupted with
      | true => exact hNotHon (Or.inr ⟨sIdx, senderEntry, hFp, hCorrS⟩)
      | false =>
        obtain ⟨s, hsMem, hsMatch, hsPt⟩ :=
          mem_support_evalAuthM5RecvSchedule_forcedNone_honest stage hFn P
            { mst with hyb := hstDec } kEntry bEntry opkPk? secrets msg
            drKey rk1 ck1_1 pt rc' rrc' irc' mkc' sIdx senderEntry hFp hCorrS hr
        rw [hHstIdeal] at hsMem
        unfold matchIdealAuthHandshake at hsMatch; simp only [Bool.and_eq_true, beq_iff_eq] at hsMatch
        rcases hsMatch with ⟨⟨⟨⟨⟨⟨hIkA, hIkB⟩, hSpkPow8⟩, hOpkMatch⟩, hEkPow8⟩, hPqEq⟩, hCtEq⟩
        have hEvSb : hasBadSigAuth mst.hyb = false → hasKemPkCollisionAuth mst.hyb = false →
            IdealSessionHasEvent P S mst.hyb.base s ∧ (kEntry.corrupted || bEntry.spkPk == s.peerSpkPk) = true :=
          fun hBad hCol =>
            let ⟨hNotRep, hSb⟩ := authCleanInv_recv_helpers hP hInv hkMem hbMem hSpkId hPqId
              hNotSeen hCanonEk hsMem hSpkPow8 hEkPow8 hPqEq hBad hCol
            ⟨(hInv.sessions_inv s hsMem).event_or_replayed.resolve_left hNotRep, hSb⟩
        have hEkRep : ∀ {s' : IdealAuthSession S}, s' ∈ mst.hyb.idealSessions → ∀ {a1' pk1' : Bytes},
            a1' = s'.ekAPk → pk1' = s'.peerPqspkPk → P.pow8 msg.hdr.ekAPk = P.pow8 a1' → bEntry.pqspkPk = pk1' →
            ∃ kj b, (kj, b) ∈ hstDec.base.spkBundles ∧ b.pqspkPk = s'.peerPqspkPk ∧
              (kj.1, UInt32.ofNat kj.2, UInt32.ofNat kj.2, s'.ekAPk) ∈ usedTriples' :=
          fun {s'} hs' {a1' pk1'} ha1' hpk1' hEkPow hPq =>
            have hEk' : msg.hdr.ekAPk = s'.ekAPk := by
              rw [← ha1']; exact hP.toWellFormedPrimitivesδ.canon_pow8_inj _ _ hCanonEk
                (ha1' ▸ (hInv.sessions_inv s' hs').canon_ek) hEkPow
            ⟨(k.val, j.val), bEntry, hHstBase ▸ hbMem, hPq.trans hpk1',
              by dsimp only [usedTriples']; rw [hSpkId, hPqId, hEk']; exact List.mem_cons_self⟩
        cases mode with
        | inl oo =>
          rcases oo with ⟨o, oEntry⟩
          dsimp only [fin, opkPk?] at hOpkMatch ⊢
          unfold finishAuthM5RecvOPK; simp only [hFp, hCorrS, Bool.not_false, ↓reduceIte]
          let recvEv : RecvdOPKEvent := ⟨kEntry.corrupted, msg.hdr.ikAPk, kEntry.ikAPk, bEntry.spkPk,
            oEntry.opkPk, msg.hdr.ekAPk, bEntry.pqspkPk, msg.hdr.kemCt, pt⟩
          have hMt : hasBadSigAuth mst.hyb = false → hasKemPkCollisionAuth mst.hyb = false →
              (consumeMatchingSentOPK P recvEv hstDec.base.sentOPKEvents).1 = true := fun hBad hCol => by
            obtain ⟨hEv, hSb⟩ := hEvSb hBad hCol; unfold IdealSessionHasEvent at hEv
            cases hSo : s.peerOpkPk? with
            | none => simp [hSo] at hOpkMatch
            | some sOpk =>
              rw [hSo] at hEv hOpkMatch
              rcases hEv with ⟨ev, hevMem, hUnm, ha0, hb0, hsb, hob, ha1, hpk1, hct, hm⟩
              exact (consumeMatchingSentOPK_props_m5 P recvEv _ ev (hHstBase ▸ hevMem)).1 (by
                unfold matchSentOPK; dsimp only [recvEv]; rw [hUnm, ha0, hb0, hsb, hob, ha1, hpk1, hct, hm, hsPt]
                simp [hIkA, hIkB, beq_iff_eq.mp hOpkMatch, hEkPow8, hSpkPow8, hSb, hPqEq, hCtEq])
          refine ⟨authCleanInv_recv_honest_build checkAuth hInv hHstBase hHstIdeal _ irc' mkc' rfl rfl rfl rfl
              (fun _ h => List.mem_cons_of_mem _ h) hMt fun s' hs' hEv' => ?_,
            fun hBad hCol _ => by rw [hMt hBad hCol]; simp⟩
          unfold IdealSessionHasEvent at hEv' ⊢
          cases hOpkS' : s'.peerOpkPk? with
          | none => rw [hOpkS'] at hEv'; exact Or.inr (hHstBase ▸ hEv')
          | some _ =>
            rw [hOpkS'] at hEv'; rcases hEv' with ⟨ev', hev', hUnm', ha0', hb0', hsb', hob', ha1', hpk1', hct', hm'⟩
            rcases (consumeMatchingSentOPK_props_m5 P recvEv hstDec.base.sentOPKEvents ev' (hHstBase ▸ hev')).2 with hMatch' | hStill
            · unfold matchSentOPK at hMatch'; dsimp only [recvEv] at hMatch'; simp only [Bool.and_eq_true, beq_iff_eq] at hMatch'
              exact Or.inl (hEkRep hs' ha1' hpk1' hMatch'.1.1.1.1.1.2 hMatch'.1.1.2)
            · exact Or.inr ⟨ev', hStill, hUnm', ha0', hb0', hsb', hob', ha1', hpk1', hct', hm'⟩
        | inr l =>
          dsimp only [fin, opkPk?] at hOpkMatch ⊢
          unfold finishAuthM5RecvNoOPK; simp only [hFp, hCorrS, Bool.not_false, ↓reduceIte]
          let recvEv : RecvdNoOPKEvent := ⟨kEntry.corrupted, msg.hdr.ikAPk, kEntry.ikAPk, bEntry.spkPk,
            msg.hdr.ekAPk, bEntry.pqspkPk, msg.hdr.kemCt, pt⟩
          have hMt : hasBadSigAuth mst.hyb = false → hasKemPkCollisionAuth mst.hyb = false →
              (consumeMatchingSentNoOPK P recvEv hstDec.base.sentNoOPKEvents).1 = true := fun hBad hCol => by
            obtain ⟨hEv, hSb⟩ := hEvSb hBad hCol; unfold IdealSessionHasEvent at hEv
            cases hSo : s.peerOpkPk? with
            | some _ => simp [hSo] at hOpkMatch
            | none =>
              rw [hSo] at hEv; rcases hEv with ⟨ev, hevMem, hUnm, ha0, hb0, hsb, ha1, hpk1, hct, hm⟩
              exact (consumeMatchingSentNoOPK_props_m5 P recvEv _ ev (hHstBase ▸ hevMem)).1 (by
                unfold matchSentNoOPK; dsimp only [recvEv]; rw [hUnm, ha0, hb0, hsb, ha1, hpk1, hct, hm, hsPt]
                simp [hIkA, hIkB, hEkPow8, hSpkPow8, hSb, hPqEq, hCtEq])
          refine ⟨authCleanInv_recv_honest_build checkAuth hInv hHstBase hHstIdeal _ irc' mkc' rfl rfl rfl rfl
              (fun _ h => List.mem_cons_of_mem _ h) hMt fun s' hs' hEv' => ?_,
            fun hBad hCol _ => by rw [hMt hBad hCol]; simp⟩
          unfold IdealSessionHasEvent at hEv' ⊢
          cases hOpkS' : s'.peerOpkPk? with
          | some _ => rw [hOpkS'] at hEv'; exact Or.inr (hHstBase ▸ hEv')
          | none =>
            rw [hOpkS'] at hEv'; rcases hEv' with ⟨ev', hev', hUnm', ha0', hb0', hsb', ha1', hpk1', hct', hm'⟩
            rcases (consumeMatchingSentNoOPK_props_m5 P recvEv hstDec.base.sentNoOPKEvents ev' (hHstBase ▸ hev')).2 with hMatch' | hStill
            · unfold matchSentNoOPK at hMatch'; dsimp only [recvEv] at hMatch'; simp only [Bool.and_eq_true, beq_iff_eq] at hMatch'
              exact Or.inl (hEkRep hs' ha1' hpk1' hMatch'.1.1.1.1.1.2 hMatch'.1.1.2)
            · exact Or.inr ⟨ev', hStill, hUnm', ha0', hb0', hsb', ha1', hpk1', hct', hm'⟩

theorem authM5RecvOPK_preserves_cleanInv (stage : AuthM5Stage)
    (hFn : stage.forcedNone = true) (checkAuth : Bool) (S : Setup) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P)
    (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (msg : PreKeyMsg)
    (mst : AuthM5State S) (hInv : AuthCleanSessionInvM5 P S mst)
    (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry) (oEntry : OpkEntry)
    (hkMem : (k.val, kEntry) ∈ mst.hyb.base.principals)
    (hbMem : ((k.val, j.val), bEntry) ∈ mst.hyb.base.spkBundles)
    (hSpkId : msg.hdr.spkId = UInt32.ofNat j.val)
    (hPqId : msg.hdr.pqspkId = UInt32.ofNat j.val)
    (hNotSeen : (k.val, msg.hdr.pqspkId, msg.hdr.spkId, msg.hdr.ekAPk) ∉ mst.hyb.base.seenKyberBaseKeys)
    (hCanonEk : P.isCanonical msg.hdr.ekAPk = true)
    (hstDec : AuthHybridState S)
    (hHstBase : hstDec.base = mst.hyb.base)
    (hHstIdeal : hstDec.idealSessions = mst.hyb.idealSessions)
    (secrets : Bytes) :
    let usedTriples' := (k.val, msg.hdr.pqspkId, msg.hdr.spkId, msg.hdr.ekAPk) :: mst.hyb.base.seenKyberBaseKeys
    ∀ r ∈ support (evalAuthM5RecvSchedule stage P { mst with hyb := hstDec } kEntry bEntry
      (some oEntry.opkPk) secrets msg),
      let res := finishAuthM5RecvOPK checkAuth P k j o kEntry bEntry oEntry usedTriples' msg hstDec r
      AuthCleanSessionInvM5 P S res.2 ∧
      (hasBadSigAuth mst.hyb = false → hasKemPkCollisionAuth mst.hyb = false →
        mst.hyb.base.hasWonAuth = false →
        finishAuthM5RecvOPK true P k j o kEntry bEntry oEntry usedTriples' msg hstDec r =
        finishAuthM5RecvOPK false P k j o kEntry bEntry oEntry usedTriples' msg hstDec r) :=
  authM5Recv_preserves_cleanInv_core stage hFn checkAuth S P hP k j (.inl (o, oEntry)) msg mst hInv
    kEntry bEntry hkMem hbMem hSpkId hPqId hNotSeen hCanonEk hstDec hHstBase hHstIdeal secrets

theorem authM5RecvNoOPK_preserves_cleanInv (stage : AuthM5Stage)
    (hFn : stage.forcedNone = true) (checkAuth : Bool) (S : Setup) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P)
    (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk) (msg : PreKeyMsg)
    (mst : AuthM5State S) (hInv : AuthCleanSessionInvM5 P S mst)
    (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry)
    (hkMem : (k.val, kEntry) ∈ mst.hyb.base.principals)
    (hbMem : ((k.val, j.val), bEntry) ∈ mst.hyb.base.spkBundles)
    (hSpkId : msg.hdr.spkId = UInt32.ofNat j.val)
    (hPqId : msg.hdr.pqspkId = UInt32.ofNat j.val)
    (hNotSeen : (k.val, msg.hdr.pqspkId, msg.hdr.spkId, msg.hdr.ekAPk) ∉ mst.hyb.base.seenKyberBaseKeys)
    (hCanonEk : P.isCanonical msg.hdr.ekAPk = true)
    (hstDec : AuthHybridState S)
    (hHstBase : hstDec.base = mst.hyb.base)
    (hHstIdeal : hstDec.idealSessions = mst.hyb.idealSessions)
    (secrets : Bytes) :
    let usedTriples' := (k.val, msg.hdr.pqspkId, msg.hdr.spkId, msg.hdr.ekAPk) :: mst.hyb.base.seenKyberBaseKeys
    ∀ r ∈ support (evalAuthM5RecvSchedule stage P { mst with hyb := hstDec } kEntry bEntry
      none secrets msg),
      let res := finishAuthM5RecvNoOPK checkAuth P k j l kEntry bEntry usedTriples' msg hstDec r
      AuthCleanSessionInvM5 P S res.2 ∧
      (hasBadSigAuth mst.hyb = false → hasKemPkCollisionAuth mst.hyb = false →
        mst.hyb.base.hasWonAuth = false →
        finishAuthM5RecvNoOPK true P k j l kEntry bEntry usedTriples' msg hstDec r =
        finishAuthM5RecvNoOPK false P k j l kEntry bEntry usedTriples' msg hstDec r) :=
  authM5Recv_preserves_cleanInv_core stage hFn checkAuth S P hP k j (.inr l) msg mst hInv
    kEntry bEntry hkMem hbMem hSpkId hPqId hNotSeen hCanonEk hstDec hHstBase hHstIdeal secrets

private theorem authM5SendStep_mono_sessions_spk (stage : AuthM5Stage) (S : Setup) (P : Primitives)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (mst : AuthM5State S) :
    ∀ x ∈ support (authM5SendStep stage S P sid u bundle m0 m1 mst),
      mst.hyb.base.sessions ⊆ x.2.hyb.base.sessions ∧
      (x.2.hyb.base.spkBundles = mst.hyb.base.spkBundles ∨
        ∃ e, x.2.hyb.base.spkBundles = e :: mst.hyb.base.spkBundles) := by
  intro x hx
  rcases mem_support_authM5SendStep_cases stage S P sid u bundle m0 m1 mst x hx with
    rfl | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
  · exact ⟨List.Subset.refl _, Or.inl rfl⟩
  · exact ⟨List.Subset.refl _, Or.inl rfl⟩
  · unfold finishAuthM5Send; dsimp only
    cases (findHonestPrincipal P mst.hyb.base.principals bundle.ikB).isSome <;>
      exact ⟨List.subset_cons_self _ _, Or.inl rfl⟩

private theorem authM5Step_forcedNone_mono_abort (stage : AuthM5Stage) (checkAuth : Bool)
    (S : Setup) (P : Primitives) (q : AuthQuery S) (mst : AuthM5State S)
    (hAb : (hasBadSigAuth mst.hyb || hasKemPkCollisionAuth mst.hyb) = true) :
    ∀ x ∈ support (authM5Step stage checkAuth S P q mst),
      (hasBadSigAuth x.2.hyb || hasKemPkCollisionAuth x.2.hyb) = true := by
  have hSub : ∀ x ∈ support (authM5Step stage checkAuth S P q mst),
      mst.hyb.base.sessions ⊆ x.2.hyb.base.sessions ∧
      (x.2.hyb.base.spkBundles = mst.hyb.base.spkBundles ∨
        ∃ e, x.2.hyb.base.spkBundles = e :: mst.hyb.base.spkBundles) := fun x hx => by
    by_cases hR : isAuthRecvQuery (.inr q)
    · obtain ⟨h1, h2, _, _⟩ := authM5Step_recv_support_base stage checkAuth P hR mst hx
      exact ⟨by rw [h1], Or.inl h2⟩
    unfold authM5Step at hx; dsimp only at hx
    split at hx; · simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨List.Subset.refl _, Or.inl rfl⟩
    cases q with
    | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ =>
      dsimp only at hx; split at hx
      · simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨List.Subset.refl _, Or.inl rfl⟩
      · exact authM5SendStep_mono_sessions_spk stage S P _ _ _ _ _ mst x hx
    | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ => exact False.elim (hR trivial)
    | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
    | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
      simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
      rcases hx with ⟨r, hr, rfl⟩
      have hO := pqxdhAuthImpl1KeyG_other_support_m5 checkAuth P ⟨id, id⟩ hr
      exact ⟨by rw [hO.sessions], hO.spkBundles.elim Or.inl (fun ⟨u, j, b, _, hCons, _, _, _⟩ => Or.inr ⟨((u.val, j.val), b), hCons⟩)⟩
  intro x hx; obtain ⟨hS, hB⟩ := hSub x hx; rw [Bool.or_eq_true] at hAb ⊢
  exact hAb.elim (fun h => Or.inl (hasBadSigAuth_mono_subset hS h))
    (fun h => Or.inr (hasKemPkCollisionAuth_mono_cons hB h))

theorem authM5Step_forcedNone_clean_and_eq (stage : AuthM5Stage)
    (hFn : stage.forcedNone = true) (S : Setup) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (q : AuthQuery S) (mst : AuthM5State S)
    (hInv : AuthCleanSessionInvM5 P S mst)
    (hBad : hasBadSigAuth mst.hyb = false)
    (hCol : hasKemPkCollisionAuth mst.hyb = false) :
    authM5Step stage true S P q mst = authM5Step stage false S P q mst ∧
    ∀ x ∈ support (authM5Step stage false S P q mst), AuthCleanSessionInvM5 P S x.2 := by
  have hWon0 : mst.hyb.base.hasWonAuth = false := hInv.no_false_win hBad hCol
  have hNoneRes : (pure (AuthResponse.noneResp, mst) : ProbComp (AuthResponse × AuthM5State S)) = pure (.noneResp, mst) ∧
      ∀ x ∈ support (pure (AuthResponse.noneResp, mst) : ProbComp (AuthResponse × AuthM5State S)), AuthCleanSessionInvM5 P S x.2 :=
    ⟨rfl, fun x hx => by simp only [support_pure, Set.mem_singleton_iff] at hx; rw [hx]; exact hInv⟩
  cases q with
  | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ =>
    unfold authM5Step; simp only [hWon0, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    split; · exact ⟨trivial, hNoneRes.2⟩
    exact ⟨trivial, authM5SendStep_preserves_cleanInv stage S P hP _ _ _ _ _ mst hInv⟩
  | recvOPK k j ol msg | recvNoOPK k j ol msg =>
    unfold authM5Step; simp only [hWon0, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    split; · exact hNoneRes
    next hG1 =>
    have hG1T : _ = false := Bool.eq_false_iff.mpr hG1
    simp only [Bool.not_eq_false', Bool.and_eq_true, beq_iff_eq] at hG1T
    iterate 2 (split; · exact hNoneRes)
    cases hPk : mst.hyb.base.principals.find? (fun (idx, _) => idx == k.val) with | none => exact hNoneRes | some pk =>
    have hkMem : (k.val, pk.2) ∈ mst.hyb.base.principals :=
      (beq_iff_eq.mp (List.find?_eq_some_iff_append.mp hPk).1) ▸ List.mem_of_find?_eq_some hPk
    cases hPb : mst.hyb.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with | none => exact hNoneRes | some pb =>
    have hbMem : ((k.val, j.val), pb.2) ∈ mst.hyb.base.spkBundles :=
      (beq_iff_eq.mp (List.find?_eq_some_iff_append.mp hPb).1) ▸ List.mem_of_find?_eq_some hPb
    try (cases hPo : mst.hyb.base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, ol.val)) with
         | none => exact hNoneRes | some po => ?_)
    dsimp only; repeat (split; · exact hNoneRes)
    rename_i hRep
    have hNotSeen : (k.val, msg.hdr.pqspkId, msg.hdr.spkId, msg.hdr.ekAPk) ∉ mst.hyb.base.seenKyberBaseKeys :=
      fun hm => hRep (by simp [checkAndMarkKyberBaseKeySeen, hm])
    have hCanonEk : P.isCanonical msg.hdr.ekAPk = true := by
      cases hC : P.isCanonical msg.hdr.ekAPk <;> [exact absurd (by simp [hC]) hRep; rfl]
    cases hDec : P.kemDecaps pb.2.pqspkSk msg.hdr.kemCt with | none => exact hNoneRes | some ss =>
    dsimp only; rw [show (checkAndMarkKyberBaseKeySeen mst.hyb.base.seenKyberBaseKeys k.val
      msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk).2 =
        (k.val, msg.hdr.pqspkId, msg.hdr.spkId, msg.hdr.ekAPk) :: mst.hyb.base.seenKyberBaseKeys by
      simp [checkAndMarkKyberBaseKeySeen, hNotSeen]]
    let hstDec : AuthHybridState S := { mst.hyb with recvKemRecs :=
      ⟨k.val, j.val, pb.2.pqspkPk, pb.2.pqspkSk, msg.hdr.kemCt, ss⟩ :: mst.hyb.recvKemRecs }
    refine ⟨bind_congr_of_support _ _ _ (fun r hr => congrArg pure (by
        first
        | exact (authM5RecvOPK_preserves_cleanInv stage hFn false S P hP k j ol msg mst hInv
            pk.2 pb.2 _ hkMem hbMem hG1T.1.1.1.1.1 hG1T.1.1.1.1.2 hNotSeen hCanonEk hstDec rfl rfl _ r hr).2 hBad hCol hWon0
        | exact (authM5RecvNoOPK_preserves_cleanInv stage hFn false S P hP k j ol msg mst hInv
            pk.2 pb.2 hkMem hbMem hG1T.1.1.1.1.1 hG1T.1.1.1.1.2 hNotSeen hCanonEk hstDec rfl rfl _ r hr).2 hBad hCol hWon0)),
      fun x hx => by
        simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
        rcases hx with ⟨r, hr, rfl⟩
        first
        | exact (authM5RecvOPK_preserves_cleanInv stage hFn false S P hP k j ol msg mst hInv
            pk.2 pb.2 _ hkMem hbMem hG1T.1.1.1.1.1 hG1T.1.1.1.1.2 hNotSeen hCanonEk hstDec rfl rfl _ r hr).1
        | exact (authM5RecvNoOPK_preserves_cleanInv stage hFn false S P hP k j ol msg mst hInv
            pk.2 pb.2 hkMem hbMem hG1T.1.1.1.1.1 hG1T.1.1.1.1.2 hNotSeen hCanonEk hstDec rfl rfl _ r hr).1⟩
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
  | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
    unfold authM5Step; simp only [hWon0, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    refine ⟨by unfold pqxdhAuthImpl1KeyG; rfl, fun x hx => ?_⟩
    simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
    rcases hx with ⟨⟨_, st'⟩, hq, rfl⟩
    have hO := pqxdhAuthImpl1KeyG_other_support_m5 false P ⟨id, id⟩ hq
    have hNotMem : ∀ {α β : Type} [BEq α] [LawfulBEq α] (l : List (α × β)) (k : α),
        l.any (fun (idx, _) => idx == k) = false → k ∉ l.map Prod.fst := fun l k hA hm =>
      let ⟨p, hm0, hEq0⟩ := List.mem_map.mp hm
      Bool.false_ne_true (hA.symm.trans (List.any_eq_true.mpr ⟨p, hm0, beq_iff_eq.mpr hEq0⟩))
    have hBundles : mst.hyb.base.spkBundles ⊆ st'.spkBundles :=
      hO.spkBundles.elim (fun h => h ▸ List.Subset.refl _) (fun ⟨_, _, _, _, hC, _, _, _⟩ => hC ▸ List.subset_cons_self _ _)
    have hPrincMono : ∀ k pE, (k, pE) ∈ mst.hyb.base.principals → pE.corrupted = true →
        ∃ pE', (k, pE') ∈ st'.principals ∧ pE'.corrupted = true := fun k pE hm hc =>
      hO.principals.elim (fun hEq => ⟨pE, hEq ▸ hm, hc⟩) fun h => h.elim
        (fun ⟨_, _, _, _, hC, _, _⟩ => ⟨pE, hC ▸ List.mem_cons_of_mem _ hm, hc⟩)
        (fun ⟨u, _, hM⟩ => ⟨if k == u.val then { pE with corrupted := true } else pE,
          hM ▸ List.mem_map.mpr ⟨(k, pE), hm, by dsimp only; split_ifs <;> rfl⟩, by split_ifs <;> simp [hc]⟩)
    refine ⟨hO.spkBundles.elim (fun h => h ▸ hInv.bundles_canon) (fun ⟨_, _, _, _, hC, _, hPk, _⟩ kj b hm =>
        (List.mem_cons.mp (hC ▸ hm)).elim (fun h => by cases h; rw [hPk]; exact hP.toWellFormedPrimitivesδ.canon_base b.spkSk)
          (hInv.bundles_canon kj b)),
      hO.spkBundles.elim (fun h => h ▸ hInv.bundles_nodup) (fun ⟨_, _, _, _, hC, _, _, hA⟩ => hC ▸ List.nodup_cons.mpr ⟨hNotMem _ _ hA, hInv.bundles_nodup⟩),
      hO.principals.elim (fun h => h ▸ hInv.principals_nodup) (fun h => h.elim
        (fun ⟨_, _, _, _, hC, _, hA⟩ => hC ▸ List.nodup_cons.mpr ⟨hNotMem _ _ hA, hInv.principals_nodup⟩)
        (fun ⟨u, _, hM⟩ => by
          rw [hM, List.map_map, show (Prod.fst ∘ fun x : Nat × PrincipalEntry =>
            match x with | (idx, e) => if idx == u.val then (idx, { e with corrupted := true }) else (idx, e)) = Prod.fst from
            funext fun ⟨idx, _⟩ => by dsimp only [Function.comp_apply]; split_ifs <;> rfl]; exact hInv.principals_nodup)),
      fun s hs => (hInv.sessions_inv s hs).mono hBundles (hO.sessions ▸ List.Subset.refl _) (hO.seenKyber ▸ List.Subset.refl _)
        (hO.sentOPK ▸ List.Subset.refl _) (hO.sentNoOPK ▸ List.Subset.refl _) hPrincMono,
      fun _ _ => hO.hasWonAuth.trans hWon0⟩

private theorem evalDist_simulateQ_forcedNone_abort_eq_coin (stage : AuthM5Stage)
    (checkAuth : Bool) (S : Setup) (P : Primitives) (secb : Bool)
    (oa : OracleComp (unifSpec + authSpec S) Bool) :
    let full := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5State S) ProbComp) +
      pqxdhAuthM5Impl1Key stage checkAuth S P
    ∀ mst, (hasBadSigAuth mst.hyb || hasKemPkCollisionAuth mst.hyb) = true →
      𝒟[(simulateQ full oa).run mst >>= fun x => finalizeAuthM5 S P checkAuth secb x.1 x.2] =
        𝒟[$ᵗ Bool] := by
  intro full; induction oa using OracleComp.inductionOn with
  | pure _ =>
    intro mst hAb; simp only [simulateQ_pure, StateT.run_pure, pure_bind]; unfold finalizeAuthM5
    rcases Bool.or_eq_true _ _ |>.mp hAb with h | h <;> simp [h]
  | query_bind q mx ih =>
    intro mst hAb; rcases q with uq | gq
    · simp only [full, simulateQ_bind, StateT.run_bind, bind_assoc, simulateQ_query, QueryImpl.add_apply,
        OracleSpec.query_def, OracleQuery.cont_mk, OracleQuery.input_mk, id_map, QueryImpl.liftTarget_apply,
        StateT.run_monadLift, monadLift_self, QueryImpl.ofLift_apply, pure_bind]
      exact (OracleComp.evalDist_bind_congr_of_support _ _ _ fun u _ => ih u mst hAb).trans
        (OracleComp.evalDist_bind_const _ _)
    · simp only [full, simulateQ_bind, StateT.run_bind, bind_assoc, simulateQ_query, QueryImpl.add_apply,
        OracleSpec.query_def, OracleQuery.cont_mk, OracleQuery.input_mk, id_map]
      exact (OracleComp.evalDist_bind_congr_of_support (authM5Step stage checkAuth S P gq mst) _ _
        fun x hx => ih x.1 x.2 (authM5Step_forcedNone_mono_abort stage checkAuth S P gq mst hAb x hx)).trans
        (OracleComp.evalDist_bind_const _ _)

/-- At any M5 stage with `stage.forcedNone = true` (`.g4_fn` or `.g5`), `checkAuth = true` and
    `checkAuth = false` have identical output distributions. -/
theorem evalDist_authM5ExpWith_forcedNone_checkAuth (stage : AuthM5Stage)
    (hFn : stage.forcedNone = true) (S : Setup) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (A : AuthAdversary S) :
    𝒟[authM5ExpWith stage true S P A] = 𝒟[authM5ExpWith stage false S P A] := by
  unfold authM5ExpWith
  refine OracleComp.evalDist_bind_congr_of_support ($ᵗ Bool) _ _ fun secb _ => ?_
  let fullT := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5State S) ProbComp) +
    pqxdhAuthM5Impl1Key stage true S P
  let fullF := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5State S) ProbComp) +
    pqxdhAuthM5Impl1Key stage false S P
  have hMain : ∀ (oa : OracleComp (unifSpec + authSpec S) Bool) (mst : AuthM5State S),
      AuthCleanSessionInvM5 P S mst →
      𝒟[(simulateQ fullT oa).run mst >>= fun x => finalizeAuthM5 S P true secb x.1 x.2] =
        𝒟[(simulateQ fullF oa).run mst >>= fun x => finalizeAuthM5 S P false secb x.1 x.2] := by
    intro oa; induction oa using OracleComp.inductionOn with
    | pure _ =>
      intro mst hInv; simp only [simulateQ_pure, StateT.run_pure, pure_bind]; unfold finalizeAuthM5
      by_cases hAb : (hasBadSigAuth mst.hyb || hasKemPkCollisionAuth mst.hyb) = true
      · rcases Bool.or_eq_true _ _ |>.mp hAb with h | h <;> simp [h]
      · rw [Bool.not_eq_true, Bool.or_eq_false_iff] at hAb; simp [hInv.no_false_win hAb.1 hAb.2]
    | query_bind q mx ih =>
      intro mst hInv
      by_cases hAb : (hasBadSigAuth mst.hyb || hasKemPkCollisionAuth mst.hyb) = true
      · rw [evalDist_simulateQ_forcedNone_abort_eq_coin stage true S P secb _ mst hAb,
          evalDist_simulateQ_forcedNone_abort_eq_coin stage false S P secb _ mst hAb]
      · rw [Bool.not_eq_true, Bool.or_eq_false_iff] at hAb; rcases q with uq | gq
        · simp only [fullT, fullF, simulateQ_bind, StateT.run_bind, bind_assoc, simulateQ_query, QueryImpl.add_apply,
            OracleSpec.query_def, OracleQuery.cont_mk, OracleQuery.input_mk, id_map, QueryImpl.liftTarget_apply,
            StateT.run_monadLift, monadLift_self, QueryImpl.ofLift_apply, pure_bind]
          exact OracleComp.evalDist_bind_congr_of_support _ _ _ fun u _ => ih u mst hInv
        · obtain ⟨hStepEq, hStepInv⟩ := authM5Step_forcedNone_clean_and_eq stage hFn S P hP gq mst hInv hAb.1 hAb.2
          simp only [fullT, fullF, simulateQ_bind, StateT.run_bind, bind_assoc, simulateQ_query, QueryImpl.add_apply,
            OracleSpec.query_def, OracleQuery.cont_mk, OracleQuery.input_mk, id_map]
          change 𝒟[authM5Step stage true S P gq mst >>= _] = 𝒟[authM5Step stage false S P gq mst >>= _]
          rw [hStepEq]; exact OracleComp.evalDist_bind_congr_of_support _ _ _ fun x hx => ih x.1 x.2 (hStepInv x hx)
  exact hMain A.run (AuthM5State.empty S secb) (authCleanSessionInvM5_empty P S secb)

/-- In M5 stage `.g5`, the adversary has zero `Auth` advantage. -/
theorem authM5Adv_g5_eq_zero (S : Setup) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (A : AuthAdversary S) :
    authM5Adv .g5 S P A = 0 := by
  unfold authM5Adv authM5Exp
  rw [evalDist_authM5ExpWith_forcedNone_checkAuth .g5 rfl S P hP A]
  exact authM5Adv_g5_noAuth_eq_zero S P A

/-! ## Part 2: `G4_fn → G5` (`AeadIndCpa`) reduction and hop bound -/

/-- State for the M5 `G4_fn → G5` IND-CPA hybrid sequence (counts all `send*` queries). -/
structure AuthM5CpaState (S : Setup) where
  mst       : AuthM5State S
  sendCount : Nat := 0

@[expose] def AuthM5CpaState.empty (S : Setup) (secb : Bool) : AuthM5CpaState S :=
  { mst := AuthM5State.empty S secb, sendCount := 0 }

/-- Erases `hasWonAuth`, auth event logs, `msgPlain`, and `deriveMessageKeys` on ideal sessions,
    and normalizes `advKeys` `pow8` caches. -/
@[expose] def eraseCpaStateM5 {S : Setup} (P : Primitives) (mst : AuthM5State S) : AuthM5State S :=
  let c := cacheAuthAdvKeysM5 P mst
  { c with
    hyb := { c.hyb with
      base := { c.hyb.base with
        hasWonAuth       := false
        sentOPKEvents    := []
        sentNoOPKEvents  := []
        recvdOPKEvents   := []
        recvdNoOPKEvents := [] }
      idealSessions := c.hyb.idealSessions.map (fun s =>
        { s with msgPlain := [], deriveMessageKeys := default }) } }

private theorem finalizeAuthM5_false_eraseCpa {S : Setup} (P : Primitives) (secb b' : Bool)
    (mst : AuthM5State S) :
    finalizeAuthM5 S P false secb b' (eraseCpaStateM5 P mst) =
      finalizeAuthM5 S P false secb b' mst := rfl

/-- `PrimBaseSpec` version of `evalAuthM5RecvSchedule` for `stage.forcedNone = true` (`.g4_fn`/`.g5`). -/
@[expose] def evalAuthM5RecvScheduleForcedNonePrim {S : Setup}
    (mst : AuthM5State S) (p : PreparedAuthM5Recv S) :
    OracleComp PrimBaseSpec (AuthM5RecvScheduleRes S) :=
  let st := mst.hyb.base
  match p.matchedSess? with
  | some s =>
    if p.sameEph then
      primQ (.spqrInitRecv s.drKey.pqrKey p.msg.pqRatchetMsg) >>= fun sp? =>
        match sp? with
        | none => pure (none, st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache)
        | some (_, spqrSalt?) =>
          if sameSaltKey spqrSalt? s.spqrSalt? && p.ad == s.ad && p.msg.aeadCt == s.aeadCt then
            pure (some (s.drKey, s.rk1, s.ck1_1, s.msgPlain),
              st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache)
          else
            pure (none, st.roCache, st.rootRoCache, mst.idealRootCache, mst.mkSaltCache)
    else
      embedUnif (evalIdealRootCache mst.idealRootCache s.sid p.dhRatchet) >>= fun rIrc =>
        pure (none, st.roCache, st.rootRoCache, rIrc.2, mst.mkSaltCache)
  | none =>
    embedUnif (AuthSubHops1to3.evalHkdfRoPure st.roCache p.secrets) >>= fun rDr =>
      embedUnif (AuthSubHops1to3.evalRootKdfRoPure st.rootRoCache rDr.1.rootKey p.dhRatchet) >>= fun rRk =>
        if p.isUncorruptedHonestSender then
          pure (none, rDr.2, rRk.2, mst.idealRootCache, mst.mkSaltCache)
        else
          primQ (.chainKdfSeed rRk.1.2) >>= fun mkSeed =>
            primQ (.chainKdfNext rRk.1.2) >>= fun ck1_1 =>
              finishRecvScheduleG3_7TailPrim rDr.1 rRk.1.1 mkSeed ck1_1 p.ad p.msg.pqRatchetMsg
                p.msg.aeadCt rDr.2 rRk.2 mst.idealRootCache mst.mkSaltCache

theorem simulateQ_evalAuthM5RecvScheduleForcedNonePrim {S : Setup} (stage : AuthM5Stage)
    (hRk : stage.idealRkSend = true) (hCk : stage.idealCkSend = true)
    (hFn : stage.forcedNone = true) (P : Primitives)
    (mst : AuthM5State S) (p : PreparedAuthM5Recv S)
    (hUnc : p.isUncorruptedHonestSender = match findHonestPrincipal P mst.hyb.base.principals p.msg.hdr.ikAPk with
      | some (_, sEntry) => !sEntry.corrupted | none => false)
    (hMatch : p.matchedSess? = mst.hyb.idealSessions.find?
      (matchIdealAuthHandshake P p.kEntry.ikAPk p.bEntry.spkPk p.opkPk? p.bEntry.pqspkPk p.msg.hdr))
    (hSameEph : p.sameEph = match p.matchedSess? with
      | some s => P.pow8 p.msg.ephAPk == P.pow8 s.ephAPk | none => false)
    (hDhR : p.dhRatchet = P.x25519 p.bEntry.spkSk p.msg.ephAPk)
    (hAd : p.ad = firstMsgAD p.msg.hdr.ikAPk p.kEntry.ikAPk p.msg.ephAPk p.msg.pqRatchetMsg) :
    simulateQ (primBaseImpl P) (evalAuthM5RecvScheduleForcedNonePrim mst p) =
      evalAuthM5RecvSchedule stage P mst p.kEntry p.bEntry p.opkPk? p.secrets p.msg := by
  unfold evalAuthM5RecvScheduleForcedNonePrim evalAuthM5RecvSchedule; dsimp only
  rw [hRk, hCk, hFn, ← hMatch, ← hDhR, ← hAd]
  cases hm : p.matchedSess? with
  | some s =>
    rw [hm] at hSameEph; dsimp only at hSameEph; rw [hSameEph]
    cases hEph : (P.pow8 p.msg.ephAPk == P.pow8 s.ephAPk)
    · simp only [hEph, Bool.false_eq_true, ↓reduceIte, simulateQ_bind, simulateQ_embedUnif, simulateQ_pure, pure_bind]
    · simp only [hEph, ↓reduceIte, pure_bind]
      rw [simulateQ_bind, simulateQ_primQ_spqrInitRecv_m5, pure_bind]
      cases P.spqrInitRecv s.drKey.pqrKey p.msg.pqRatchetMsg with
      | none => rw [simulateQ_pure]
      | some sp =>
        rcases sp with ⟨_, spqrSalt?⟩; dsimp only
        cases (sameSaltKey spqrSalt? s.spqrSalt? && p.ad == s.ad && p.msg.aeadCt == s.aeadCt) <;>
          simp only [↓reduceIte, Bool.false_eq_true, simulateQ_pure]
  | none =>
    rw [simulateQ_bind, simulateQ_embedUnif, show AuthSubHops1to3.evalHkdfRoPure mst.hyb.base.roCache p.secrets =
        evalHkdfOrRo true P mst.hyb.base.roCache p.secrets by unfold AuthSubHops1to3.evalHkdfRoPure evalHkdfOrRo; rfl]
    refine bind_congr fun rDr => ?_
    rw [simulateQ_bind, simulateQ_embedUnif, show AuthSubHops1to3.evalRootKdfRoPure mst.hyb.base.rootRoCache rDr.1.rootKey p.dhRatchet =
        evalRootKdfOrRo true P mst.hyb.base.rootRoCache rDr.1.rootKey p.dhRatchet by
      unfold AuthSubHops1to3.evalRootKdfRoPure evalRootKdfOrRo; rfl]
    refine bind_congr fun rRk => ?_
    cases hFp : findHonestPrincipal P mst.hyb.base.principals p.msg.hdr.ikAPk <;> rw [hFp] at hUnc
    on_goal 2 => rename_i ps; cases hC : ps.2.corrupted <;> simp only [hC, Bool.not_false, Bool.not_true] at hUnc ⊢
    all_goals simp only [hUnc, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      simulateQ_bind, simulateQ_pure, simulateQ_finishRecvScheduleG3_7TailPrim]; try rfl

@[expose] def sampleCkCpaPrim (isIdeal : Bool) (ck1_0 : Bytes) :
    OracleComp PrimBaseSpec (Bytes × Bytes) :=
  if isIdeal then
    embedUnif sampleBytes32 >>= fun ms => embedUnif sampleBytes32 >>= fun cn => pure (ms, cn)
  else
    primQ (.chainKdfSeed ck1_0) >>= fun ms => primQ (.chainKdfNext ck1_0) >>= fun cn => pure (ms, cn)

@[expose] def sampleCkCpaPure (P : Primitives) (isIdeal : Bool) (ck1_0 : Bytes) :
    ProbComp (Bytes × Bytes) :=
  if isIdeal then
    sampleBytes32 >>= fun ms => sampleBytes32 >>= fun cn => pure (ms, cn)
  else
    pure (P.chainKdfSeed ck1_0, P.chainKdfNext ck1_0)

private theorem simulateQ_sampleCkCpaPrim (P : Primitives) (isIdeal : Bool) (ck1_0 : Bytes) :
    simulateQ (primBaseImpl P) (sampleCkCpaPrim isIdeal ck1_0) =
      sampleCkCpaPure P isIdeal ck1_0 := by
  unfold sampleCkCpaPrim sampleCkCpaPure
  cases isIdeal
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [simulateQ_bind, simulateQ_primQ_chainKdfSeed_m5, pure_bind,
      simulateQ_bind, simulateQ_primQ_chainKdfNext_m5, pure_bind, simulateQ_pure]
  · simp only [↓reduceIte, simulateQ_bind, simulateQ_embedUnif, simulateQ_pure]

@[expose] def authM5WithCaches {S : Setup} (mst : AuthM5State S)
    (rc : List (Bytes × DRKey)) (rrc : List ((Bytes × Bytes) × (Bytes × Bytes))) : AuthM5State S :=
  { mst with hyb := { mst.hyb with base := { mst.hyb.base with roCache := rc, rootRoCache := rrc } } }

@[expose] def authM5EraseEvents {S : Setup} (mst : AuthM5State S) : AuthM5State S :=
  { mst with hyb := { mst.hyb with base :=
      { mst.hyb.base with
        hasWonAuth := false, sentOPKEvents := [], sentNoOPKEvents := [],
        recvdOPKEvents := [], recvdNoOPKEvents := [] } } }

/-- Completes a prepared send at `stage.idealCkSend = true, stage.idealMkSend = true`,
    using `msgPlain := []` and `deriveMessageKeys := default` in `idealSessions` (erased). -/
@[expose] def finishPreparedSendCpaNormalPrim {S : Setup}
    (p : PreparedAuthM5Send S) (s : AuthM5CpaState S) :
    OracleComp PrimBaseSpec (AuthResponse × AuthM5CpaState S) :=
  sampleCkCpaPrim p.isIdealSend p.ck1_0 >>= fun ckPair =>
    primQ (.spqrInitSend p.drKey.pqrKey p.spqrCoins) >>= fun sp? =>
      match sp? with
      | none =>
        pure (.noneResp, { mst := authM5WithCaches s.mst p.roCache' p.rootRoCache', sendCount := s.sendCount + 1 })
      | some (_, spqrSalt?, pqRatchetMsg) =>
        (if p.isIdealSend then embedUnif sampleMessageKeys80
         else primQ (.deriveMsgKeys ckPair.1 spqrSalt?)) >>= fun mk =>
          let ad := firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqRatchetMsg
          primQ (.aeadEnc mk ad p.msgPlain) >>= fun aeadCt =>
            let (resp, mst') :=
              finishAuthM5SendNoP p.sid p.uEntry p.peerPrincipal? p.isFreshPeer p.isIdealSend
                p.bundle p.m0 p.m1 p.ekASk p.ekAPk p.ss p.kemCt p.ephASk p.ephAPk
                p.spkHon p.opkHon p.pqspkHon p.drKey p.rk1 p.ck1_0 ckPair.1 ckPair.2
                spqrSalt? pqRatchetMsg default ad aeadCt [] p.roCache' p.rootRoCache' s.mst
            pure (resp, { mst := authM5EraseEvents mst', sendCount := s.sendCount + 1 })

/-- Normal (non-pausing) step for `aeadCpaReductionAuthM5_1Key` at cutoff `idx`. -/
@[expose] def cpaNormalStepPrim (S : Setup) (idx : Nat) (q : AuthQuery S)
    (s : AuthM5CpaState S) : OracleComp PrimBaseSpec (AuthResponse × AuthM5CpaState S) :=
  match q with
  | .sendOPK u i bundle m0 m1 =>
    if bundle.opkB?.isNone then
      pure (.noneResp, { s with sendCount := s.sendCount + 1 })
    else
      prepareAuthM5SendPrim false (decide (s.sendCount < idx)) S (.sendOPK u i) u bundle m0 m1 s.mst >>= fun p? =>
        match p? with
        | none => pure (.noneResp, { s with sendCount := s.sendCount + 1 })
        | some p => finishPreparedSendCpaNormalPrim p s
  | .sendNoOPK u i bundle m0 m1 =>
    if bundle.opkB?.isSome then
      pure (.noneResp, { s with sendCount := s.sendCount + 1 })
    else
      prepareAuthM5SendPrim false (decide (s.sendCount < idx)) S (.sendNoOPK u i) u bundle m0 m1 s.mst >>= fun p? =>
        match p? with
        | none => pure (.noneResp, { s with sendCount := s.sendCount + 1 })
        | some p => finishPreparedSendCpaNormalPrim p s
  | .recvOPK k j o msg =>
    prepareAuthM5RecvOPKPrim false S k j o msg s.mst >>= fun prep? =>
      match prep? with
      | none => pure (.noneResp, s)
      | some prep =>
        evalAuthM5RecvScheduleForcedNonePrim { s.mst with hyb := prep.hstDec } prep >>= fun schedRes =>
          prep.tag.finishPrim false schedRes >>= fun res =>
            pure (res.1, { s with mst := authM5EraseEvents res.2 })
  | .recvNoOPK k j l msg =>
    prepareAuthM5RecvNoOPKPrim false S k j l msg s.mst >>= fun prep? =>
      match prep? with
      | none => pure (.noneResp, s)
      | some prep =>
        evalAuthM5RecvScheduleForcedNonePrim { s.mst with hyb := prep.hstDec } prep >>= fun schedRes =>
          prep.tag.finishPrim false schedRes >>= fun res =>
            pure (res.1, { s with mst := authM5EraseEvents res.2 })
  | qOther =>
    stepAuthM5OtherPrim false S qOther s.mst >>= fun res =>
      pure (res.1, { s with mst := res.2 })

/-- Paused payload carried across the `AeadIndCpaAdv` two-stage interface. -/
structure AuthM5CpaPauseData (S : Setup) where
  p            : PreparedAuthM5Send S
  mkSeed       : Bytes
  ck1_1        : Bytes
  spqrSalt?    : Option Bytes
  pqRatchetMsg : Bytes
  ad           : Bytes

/-- State passed from `choose` to `dist` in `aeadCpaReductionAuthM5_1Key`. -/
inductive AuthM5CpaAdvState (S : Setup) (qTot : Nat) where
  | done (secb b' : Bool) (mst : AuthM5State S)
  | paused (secb : Bool) (idx : Nat) (pd : AuthM5CpaPauseData S) (s : AuthM5CpaState S)
      (cont : AuthResponse → OracleComp (unifSpec + authSpec S) Bool)
      (hCont : ∀ r, OracleComp.IsQueryBoundP (cont r) (fun q => isGameQuery q = true) qTot)

/-- Attempts to pause on a send query at `s.sendCount == idx` when `isFreshPeer = true` and
    `spqrInitSend` succeeds; otherwise completes the send normally. -/
@[expose] def tryPauseSendCpaPrim (S : Setup) (idx : Nat) (sid : SessionId S) (u : Fin S.N_id)
    (bundle : PreKeyBundleInput) (m0 m1 : Bytes) (s : AuthM5CpaState S) :
    OracleComp PrimBaseSpec
      (Sum (AuthResponse × AuthM5CpaState S) (Bytes × Bytes × Bytes × AuthM5CpaPauseData S)) :=
  prepareAuthM5SendPrim false false S sid u bundle m0 m1 s.mst >>= fun p? =>
    match p? with
    | none => pure (.inl (.noneResp, { s with sendCount := s.sendCount + 1 }))
    | some p =>
      sampleCkCpaPrim p.isIdealSend p.ck1_0 >>= fun ckPair =>
        primQ (.spqrInitSend p.drKey.pqrKey p.spqrCoins) >>= fun sp? =>
          match sp? with
          | none =>
            pure (.inl (.noneResp, { mst := authM5WithCaches s.mst p.roCache' p.rootRoCache', sendCount := s.sendCount + 1 }))
          | some (_, spqrSalt?, pqRatchetMsg) =>
            let ad := firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqRatchetMsg
            if p.isFreshPeer && s.sendCount == idx then
              pure (.inr (ad, p.m0, p.msgPlain,
                { p := p, mkSeed := ckPair.1, ck1_1 := ckPair.2,
                  spqrSalt? := spqrSalt?, pqRatchetMsg := pqRatchetMsg, ad := ad }))
            else
              (if p.isIdealSend then embedUnif sampleMessageKeys80
               else primQ (.deriveMsgKeys ckPair.1 spqrSalt?)) >>= fun mk =>
                primQ (.aeadEnc mk ad p.msgPlain) >>= fun aeadCt =>
                  let (resp, mst') :=
                    finishAuthM5SendNoP p.sid p.uEntry p.peerPrincipal? p.isFreshPeer p.isIdealSend
                      p.bundle p.m0 p.m1 p.ekASk p.ekAPk p.ss p.kemCt p.ephASk p.ephAPk
                      p.spkHon p.opkHon p.pqspkHon p.drKey p.rk1 p.ck1_0 ckPair.1 ckPair.2
                      spqrSalt? pqRatchetMsg default ad aeadCt [] p.roCache' p.rootRoCache' s.mst
                  pure (.inl (resp, { mst := authM5EraseEvents mst', sendCount := s.sendCount + 1 }))

/-- Step for the `choose` stage: pauses on the target fresh send `s.sendCount == idx`. -/
@[expose] def cpaChooseStepPrim (S : Setup) (idx : Nat) (q : AuthQuery S) (s : AuthM5CpaState S) :
    OracleComp PrimBaseSpec
      (Sum (AuthResponse × AuthM5CpaState S) (Bytes × Bytes × Bytes × AuthM5CpaPauseData S)) :=
  match q with
  | .sendOPK u i bundle m0 m1 =>
    if s.sendCount == idx then
      if bundle.opkB?.isNone then pure (.inl (.noneResp, { s with sendCount := s.sendCount + 1 }))
      else tryPauseSendCpaPrim S idx (.sendOPK u i) u bundle m0 m1 s
    else Sum.inl <$> cpaNormalStepPrim S idx (.sendOPK u i bundle m0 m1) s
  | .sendNoOPK u i bundle m0 m1 =>
    if s.sendCount == idx then
      if bundle.opkB?.isSome then pure (.inl (.noneResp, { s with sendCount := s.sendCount + 1 }))
      else tryPauseSendCpaPrim S idx (.sendNoOPK u i) u bundle m0 m1 s
    else Sum.inl <$> cpaNormalStepPrim S idx (.sendNoOPK u i bundle m0 m1) s
  | qOther => Sum.inl <$> cpaNormalStepPrim S idx qOther s

/-- Runs `oa` in the `choose` stage, pausing at the first fresh send with `sendCount == idx`. -/
@[expose] def runCpaChooseM5 (S : Setup) (qTot idx : Nat) (secb : Bool)
    (oa : OracleComp (unifSpec + authSpec S) Bool) :
    ∀ (n : Nat), n ≤ qTot →
      OracleComp.IsQueryBoundP oa (fun q => isGameQuery q = true) n →
      AuthM5CpaState S →
      OracleComp PrimBaseSpec (Bytes × Bytes × Bytes × AuthM5CpaAdvState S qTot) :=
  OracleComp.construct
    (C := fun oa => ∀ n, n ≤ qTot →
      OracleComp.IsQueryBoundP oa (fun q => isGameQuery q = true) n →
      AuthM5CpaState S →
      OracleComp PrimBaseSpec (Bytes × Bytes × Bytes × AuthM5CpaAdvState S qTot))
    (fun b' _ _ _ s => pure ([], [], [], .done secb b' s.mst))
    (fun q oa r n hn hB s =>
      match q with
      | Sum.inl uq => do
        let u ← embedUnif (liftM (OracleSpec.query (spec := unifSpec) uq))
        r u n hn (by
          rw [isQueryBoundP_query_bind_iff] at hB
          have h := hB.2 u
          simp only [isGameQuery, Bool.false_eq_true, ↓reduceIte] at h; exact h) s
      | Sum.inr gq => do
        have hCont : ∀ u, OracleComp.IsQueryBoundP (oa u) (fun q => isGameQuery q = true) (n - 1) := by
          intro u; rw [isQueryBoundP_query_bind_iff] at hB
          have h := hB.2 u
          simp only [isGameQuery, ↓reduceIte] at h; exact h
        match ← cpaChooseStepPrim S idx gq s with
        | .inl (resp, s') => r resp (n - 1) (by omega) (hCont resp) s'
        | .inr (ad, m0, m1, pd) =>
          pure (ad, m0, m1, .paused secb idx pd s oa (fun u => (hCont u).mono (by omega))))
    oa

/-- Completes a paused `aeadCpaReductionAuthM5_1Key` state given the challenge ciphertext `ct?`. -/
@[expose] def cpaDistM5Prim (S : Setup) (qTot : Nat)
    (st : AuthM5CpaAdvState S qTot) (ct? : Option Bytes) : OracleComp PrimBaseSpec Bool :=
  match st with
  | .done secb b' mst => finalizeAuthM5Prim S false secb b' mst
  | .paused secb idx pd s cont _ =>
    let aeadCt := ct?.getD []
    let p := pd.p
    let (resp, mst') :=
      finishAuthM5SendNoP p.sid p.uEntry p.peerPrincipal? p.isFreshPeer p.isIdealSend
        p.bundle p.m0 p.m1 p.ekASk p.ekAPk p.ss p.kemCt p.ephASk p.ephAPk
        p.spkHon p.opkHon p.pqspkHon p.drKey p.rk1 p.ck1_0 pd.mkSeed pd.ck1_1
        pd.spqrSalt? pd.pqRatchetMsg default pd.ad aeadCt [] p.roCache' p.rootRoCache' s.mst
    let s' : AuthM5CpaState S := { mst := authM5EraseEvents mst', sendCount := s.sendCount + 1 }
    runWithPrimStepM5 (cpaNormalStepPrim S idx) (cont resp) s' >>= fun r =>
      finalizeAuthM5Prim S false secb r.1 r.2.mst

/-- One-key M5 `AeadIndCpa` reduction for the `G4_fn → G5` hop. -/
@[expose] def aeadCpaReductionAuthM5_1Key (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) : AeadIndCpaAdv where
  State  := AuthM5CpaAdvState S b.q_total
  choose := do
    let idx ← embedUnif (sampleIndexRange S.N_send_tot)
    let secb ← embedUnif ($ᵗ Bool)
    runCpaChooseM5 S b.q_total idx secb A.1.run b.q_total le_rfl A.2.2.2.2.2.1
      (AuthM5CpaState.empty S secb)
  dist   := cpaDistM5Prim S b.q_total
  q_prim := primQueryBudget S b

/-! ### Single-pass pure CPA hybrid and equivalence -/

/-- Pure `ProbComp` single-pass CPA send step (explicit `>>=` to avoid `do` join points). -/
@[expose] def authM5CpaSendPure (S : Setup) (P : Primitives) (idx : Nat) (bChal : Bool)
    (mkChal? : Option MessageKeys) (sid : SessionId S) (u : Fin S.N_id)
    (bundle : PreKeyBundleInput) (m0 m1 : Bytes) (s : AuthM5CpaState S) :
    ProbComp (AuthResponse × AuthM5CpaState S) :=
  let idealAead : Bool :=
    if s.sendCount < idx then true
    else if s.sendCount == idx then !bChal
    else false
  prepareAuthM5SendPure false idealAead P sid u bundle m0 m1 s.mst >>= fun p? =>
    match p? with
    | none => pure (.noneResp, { s with sendCount := s.sendCount + 1 })
    | some p =>
      sampleCkCpaPure P p.isIdealSend p.ck1_0 >>= fun ckPair =>
        match P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
        | none =>
          pure (.noneResp, { mst := authM5WithCaches s.mst p.roCache' p.rootRoCache', sendCount := s.sendCount + 1 })
        | some (_, spqrSalt?, pqRatchetMsg) =>
          (if p.isFreshPeer && s.sendCount == idx then
             match mkChal? with
             | some mkC => pure mkC
             | none => sampleMessageKeys80
           else if p.isIdealSend then sampleMessageKeys80
           else pure (P.deriveMsgKeys ckPair.1 spqrSalt?)) >>= fun mk =>
            let ad := firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqRatchetMsg
            let aeadCt := P.aeadEnc mk ad p.msgPlain
            let (resp, mst') :=
              finishAuthM5SendNoP p.sid p.uEntry p.peerPrincipal? p.isFreshPeer p.isIdealSend
                p.bundle p.m0 p.m1 p.ekASk p.ekAPk p.ss p.kemCt p.ephASk p.ephAPk
                p.spkHon p.opkHon p.pqspkHon p.drKey p.rk1 p.ck1_0 ckPair.1 ckPair.2
                spqrSalt? pqRatchetMsg default ad aeadCt [] p.roCache' p.rootRoCache' s.mst
            pure (resp, { mst := authM5EraseEvents mst', sendCount := s.sendCount + 1 })

/-- Pure `ProbComp` single-pass CPA cutoff step at `cut : Nat`. -/
@[expose] def authM5CpaStep (S : Setup) (P : Primitives) (idx : Nat) (bChal : Bool)
    (mkChal? : Option MessageKeys) (q : AuthQuery S) (s : AuthM5CpaState S) :
    ProbComp (AuthResponse × AuthM5CpaState S) :=
  match q with
  | .sendOPK u i bundle m0 m1 =>
    if bundle.opkB?.isNone then pure (.noneResp, { s with sendCount := s.sendCount + 1 })
    else authM5CpaSendPure S P idx bChal mkChal? (.sendOPK u i) u bundle m0 m1 s
  | .sendNoOPK u i bundle m0 m1 =>
    if bundle.opkB?.isSome then pure (.noneResp, { s with sendCount := s.sendCount + 1 })
    else authM5CpaSendPure S P idx bChal mkChal? (.sendNoOPK u i) u bundle m0 m1 s
  | .recvOPK k j o msg =>
    match prepareAuthM5RecvOPKPure false P k j o msg s.mst with
    | none => pure (.noneResp, s)
    | some prep =>
      evalAuthM5RecvSchedule .g4_fn P { s.mst with hyb := prep.hstDec }
        prep.kEntry prep.bEntry prep.opkPk? prep.secrets prep.msg >>= fun schedRes =>
        let (resp, mst') := prep.tag.finishPure false P schedRes
        pure (resp, { s with mst := authM5EraseEvents mst' })
  | .recvNoOPK k j l msg =>
    match prepareAuthM5RecvNoOPKPure false P k j l msg s.mst with
    | none => pure (.noneResp, s)
    | some prep =>
      evalAuthM5RecvSchedule .g4_fn P { s.mst with hyb := prep.hstDec }
        prep.kEntry prep.bEntry prep.opkPk? prep.secrets prep.msg >>= fun schedRes =>
        let (resp, mst') := prep.tag.finishPure false P schedRes
        pure (resp, { s with mst := authM5EraseEvents mst' })
  | qOther =>
    (pqxdhAuthImpl1KeyG true false S P qOther).run s.mst.hyb.base >>= fun r =>
      pure (r.1, { s with mst := cacheAuthAdvKeysM5 P { s.mst with hyb := { s.mst.hyb with base := r.2 } } })

/-- Pure cutoff CPA hybrid at `cut : Nat`: uses `.g5` (`m0`) on fresh sends `< cut` and
    `.g4_fn` (`if secb then m1 else m0`) on fresh sends `≥ cut`. -/
@[expose] def authM5CpaCutExp (S : Setup) (P : Primitives) (cut : Nat) (A : AuthAdversary S) :
    ProbComp Bool := do
  let secb ← $ᵗ Bool
  let impl : QueryImpl (authSpec S) (StateT (AuthM5CpaState S) ProbComp) :=
    fun q => StateT.mk (authM5CpaStep S P cut true none q)
  let full := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5CpaState S) ProbComp) + impl
  let (b', sFin) ← (simulateQ full A.run).run (AuthM5CpaState.empty S secb)
  finalizeAuthM5 S P false secb b' sFin.mst

private theorem validAuthM5_eraseCpaFields {S : Setup} {P : Primitives} {mst : AuthM5State S}
    (hV : ValidAuthM5 S P mst) : ValidAuthM5 S P (authM5EraseEvents mst) :=
  ⟨hV.validEc, hV.sess_le, hV.ideal_le, by simp [authM5EraseEvents], by simp [authM5EraseEvents], hV.validKem⟩

private theorem finishAuthM5SendNoP_valid_adv {S : Setup} (P : Primitives)
    {p : PreparedAuthM5Send S} {mst : AuthM5State S}
    (hV : ValidAuthM5 S P mst) (hAdv : ValidAdvKeysPow8 P mst.hyb.base.advKeys)
    (hSid : IsSendSessionId S p.sid) (hNotUsed : mst.hyb.base.usedSendSessions.contains p.sid = false)
    (isFr : Bool) (mkSeed ck1_1 : Bytes) (spqrSalt? : Option Bytes) (pqRatchetMsg ad aeadCt : Bytes) :
    let res := finishAuthM5SendNoP p.sid p.uEntry p.peerPrincipal? isFr p.isIdealSend
      p.bundle p.m0 p.m1 p.ekASk p.ekAPk p.ss p.kemCt p.ephASk p.ephAPk
      p.spkHon p.opkHon p.pqspkHon p.drKey p.rk1 p.ck1_0 mkSeed ck1_1
      spqrSalt? pqRatchetMsg default ad aeadCt [] p.roCache' p.rootRoCache' mst
    ValidAuthM5 S P (authM5EraseEvents res.2) ∧
    ValidAdvKeysPow8 P (authM5EraseEvents res.2).hyb.base.advKeys := by
  refine ⟨validAuthM5_eraseCpaFields ?_, ?_⟩
  · rw [finishAuthM5SendNoP_eq P]; apply ValidAuthM5.finishSend hV p.sid hSid hNotUsed
  · unfold authM5EraseEvents finishAuthM5SendNoP; dsimp only; cases p.peerPrincipal?.isSome <;> exact hAdv

private theorem simulateQ_sampleMkCpa (P : Primitives) (isIdeal : Bool)
    (mkSeed : Bytes) (spqrSalt? : Option Bytes) :
    simulateQ (primBaseImpl P)
      (if isIdeal then embedUnif sampleMessageKeys80 else primQ (.deriveMsgKeys mkSeed spqrSalt?)) =
    (if isIdeal then sampleMessageKeys80 else pure (P.deriveMsgKeys mkSeed spqrSalt?)) := by
  cases isIdeal
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact simulateQ_primQ_deriveMsgKeys_m5 P mkSeed spqrSalt?
  · simp only [↓reduceIte, simulateQ_embedUnif]

private theorem authM5CpaSendPure_preserves_valid (S : Setup) (P : Primitives)
    (idx : Nat) (bChal : Bool) (mkChal? : Option MessageKeys)
    (sid : SessionId S) (hSid : IsSendSessionId S sid) (u : Fin S.N_id)
    (bundle : PreKeyBundleInput) (m0 m1 : Bytes) (s : AuthM5CpaState S)
    (hV : ValidAuthM5 S P s.mst) (hAdv : ValidAdvKeysPow8 P s.mst.hyb.base.advKeys) :
    ∀ x ∈ support (authM5CpaSendPure S P idx bChal mkChal? sid u bundle m0 m1 s),
      ValidAuthM5 S P x.2.mst ∧ ValidAdvKeysPow8 P x.2.mst.hyb.base.advKeys ∧
      x.2.sendCount = s.sendCount + 1 := by
  intro x hx; unfold authM5CpaSendPure at hx; dsimp only at hx
  simp only [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨p?, hp?, hx⟩
  cases p? with
  | none => simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨hV, hAdv, rfl⟩
  | some p =>
    obtain ⟨hPSid, hNotUsed⟩ := prepareAuthM5SendPure_notUsed false _ P sid u bundle m0 m1 s.mst hp?
    simp only [MonadAttach.mem_support_bind] at hx; rcases hx with ⟨ckPair, _, hx⟩
    cases hSp : P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
    | none =>
      rw [hSp] at hx; simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx
      exact ⟨hV.withCaches _ _ _ _, hAdv, rfl⟩
    | some sp =>
      rw [hSp] at hx; rcases sp with ⟨_, spqrSalt?, pqRatchetMsg⟩; dsimp only at hx
      simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
      rcases hx with ⟨mk, _, rfl⟩
      obtain ⟨hVf, hAdv'⟩ := finishAuthM5SendNoP_valid_adv P hV hAdv (hPSid ▸ hSid) (hPSid ▸ hNotUsed)
        p.isFreshPeer ckPair.1 ckPair.2 spqrSalt? pqRatchetMsg _ _
      exact ⟨hVf, hAdv', rfl⟩

private theorem authM5CpaStep_other_eq (S : Setup) (P : Primitives) (idx : Nat) (bChal : Bool)
    (mkChal? : Option MessageKeys) {q : AuthQuery S} (s : AuthM5CpaState S)
    (hOth : ¬ isAuthSendQuery (.inr q) ∧ ¬ isAuthRecvQuery (.inr q)) :
    authM5CpaStep S P idx bChal mkChal? q s =
      (authM5Step .g4_fn false S P q s.mst >>= fun (resp, mst') =>
        pure (resp, { s with mst := cacheAuthAdvKeysM5 P mst' })) ∧
    cpaNormalStepPrim S idx q s =
      (stepAuthM5OtherPrim false S q s.mst >>= fun (resp, mst') => pure (resp, { s with mst := mst' })) := by
  cases q with
  | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ => exact False.elim (hOth.1 trivial)
  | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ => exact False.elim (hOth.2 trivial)
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
  | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
    exact ⟨by unfold authM5CpaStep authM5Step; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind], rfl⟩

private theorem authM5CpaStep_preserves_valid (S : Setup) (P : Primitives)
    (idx : Nat) (bChal : Bool) (mkChal? : Option MessageKeys) (q : AuthQuery S)
    (s : AuthM5CpaState S) (hV : ValidAuthM5 S P s.mst) (hAdv : ValidAdvKeysPow8 P s.mst.hyb.base.advKeys) :
    ∀ x ∈ support (authM5CpaStep S P idx bChal mkChal? q s),
      ValidAuthM5 S P x.2.mst ∧
      ValidAdvKeysPow8 P x.2.mst.hyb.base.advKeys ∧
      x.2.sendCount = s.sendCount + (if isAuthSendQuery (.inr q) then 1 else 0) := by
  by_cases hOth : ¬ isAuthSendQuery (.inr q) ∧ ¬ isAuthRecvQuery (.inr q)
  · intro x hx; rw [(authM5CpaStep_other_eq S P idx bChal mkChal? s hOth).1] at hx
    have hSendF : ¬ isAuthSendQuery (.inr q) := hOth.1
    simp only [hSendF, ↓reduceIte, Nat.add_zero, MonadAttach.mem_support_bind, support_pure,
      Set.mem_singleton_iff] at hx ⊢
    rcases hx with ⟨⟨resp, mst'⟩, hq, rfl⟩
    have hV' := authM5Step_other_preserves_valid .g4_fn false P q s.mst hOth hV (resp, mst') hq
    exact ⟨⟨hV'.1, hV'.2, hV'.3, hV'.4, hV'.5, hV'.6⟩, validAdvKeysPow8_cacheAuthAdvKeysM5 P _, rfl⟩
  unfold authM5CpaStep
  cases q with
  | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
    dsimp only [isAuthSendQuery]; simp only [↓reduceIte]; split
    · intro x hx; simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact ⟨hV, hAdv, rfl⟩
    · refine authM5CpaSendPure_preserves_valid S P idx bChal mkChal? _ ?_ u bundle m0 m1 s hV hAdv; trivial
  | recvOPK k j o msg | recvNoOPK k j l msg =>
    dsimp only [isAuthSendQuery]; simp only [↓reduceIte, Nat.add_zero]
    split
    · intro x hx; simp at hx; subst hx; exact ⟨hV, hAdv, rfl⟩
    · rename_i prep hP'
      have hVP : prep.tag.hstDec = prep.hstDec ∧ ValidAuthM5 S P { hyb := prep.hstDec } ∧
          prep.tag.hstDec.base = s.mst.hyb.base := by
        first
        | exact ⟨(prepareAuthM5RecvOPKPure_valid false P k j o msg s.mst hV hP').1,
            (prepareAuthM5RecvOPKPure_valid false P k j o msg s.mst hV hP').2,
            (prepareAuthM5RecvOPKPure_fields_m5 false P k j o msg s.mst hP').tagBase⟩
        | exact ⟨(prepareAuthM5RecvNoOPKPure_valid false P k j l msg s.mst hV hP').1,
            (prepareAuthM5RecvNoOPKPure_valid false P k j l msg s.mst hV hP').2,
            (prepareAuthM5RecvNoOPKPure_fields_m5 false P k j l msg s.mst hP').tagBase⟩
      intro x hx; simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
      rcases hx with ⟨sr, _, rfl⟩
      exact ⟨validAuthM5_eraseCpaFields (authM5RecvTag_finishPure_preserves_valid false P prep.tag sr (hVP.1 ▸ hVP.2.1)),
        by rw [show (authM5EraseEvents (prep.tag.finishPure false P sr).2).hyb.base.advKeys =
          (prep.tag.finishPure false P sr).2.hyb.base.advKeys from rfl,
          (authM5RecvTag_finishPure_fields_m5 P prep.tag sr).2.1, hVP.2.2]; exact hAdv, rfl⟩
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
  | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
    exact False.elim (hOth ⟨by simp [isAuthSendQuery], by simp [isAuthRecvQuery]⟩)

private theorem simulateQ_cpaNormalStepPrim (S : Setup) (P : Primitives) (idx : Nat)
    (bChal : Bool) (mkChal? : Option MessageKeys) (q : AuthQuery S) (s : AuthM5CpaState S)
    (hV : ValidAuthM5 S P s.mst) (hAdv : ValidAdvKeysPow8 P s.mst.hyb.base.advKeys)
    (hNe : isAuthSendQuery (.inr q) → s.sendCount ≠ idx) :
    simulateQ (primBaseImpl P) (cpaNormalStepPrim S idx q s) =
      authM5CpaStep S P idx bChal mkChal? q s := by
  by_cases hOth : ¬ isAuthSendQuery (.inr q) ∧ ¬ isAuthRecvQuery (.inr q)
  · obtain ⟨hEqP, hEqC⟩ := authM5CpaStep_other_eq S P idx bChal mkChal? s hOth
    have hO := simulateQ_stepAuthM5OtherPrim false P .g4_fn q s.mst hOth
    rw [cacheAuthAdvKeysM5_eq_self P s.mst hAdv] at hO
    rw [hEqC, hEqP, simulateQ_bind, hO, bind_map_left]
    exact bind_congr fun _ => by simp only [Prod.map, id_eq, simulateQ_pure]
  unfold cpaNormalStepPrim authM5CpaStep
  cases q with
  | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
    dsimp only; split; · simp only [simulateQ_pure]
    unfold authM5CpaSendPure; dsimp only
    have hBeqF : (s.sendCount == idx) = false := beq_false_of_ne (hNe trivial)
    have hIdEq : decide (s.sendCount < idx) =
        (if s.sendCount < idx then true else if s.sendCount == idx then !bChal else false) := by
      rw [hBeqF]; by_cases h : s.sendCount < idx <;> simp [h]
    rw [← hIdEq, simulateQ_bind,
      simulateQ_prepareAuthM5SendPrim false (decide (s.sendCount < idx)) S P _ u bundle m0 m1 s.mst hV hAdv]
    refine bind_congr fun p? => ?_
    cases p? with
    | none => simp [simulateQ_pure]
    | some p =>
      unfold finishPreparedSendCpaNormalPrim
      rw [simulateQ_bind, simulateQ_sampleCkCpaPrim]
      refine bind_congr fun _ => ?_
      rw [simulateQ_bind, simulateQ_primQ_spqrInitSend_m5, pure_bind]
      cases P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
      | none => simp [simulateQ_pure]
      | some _ =>
        simp only [hBeqF, Bool.and_false, Bool.false_eq_true, ↓reduceIte, simulateQ_bind, simulateQ_sampleMkCpa]
        exact bind_congr fun _ => by rw [simulateQ_primQ_aeadEnc_m5, pure_bind, simulateQ_pure]
  | recvOPK k j ol msg | recvNoOPK k j ol msg =>
    dsimp only; rw [simulateQ_bind]
    first
    | rw [simulateQ_prepareAuthM5RecvOPKPrim false S P k j ol msg s.mst hV hAdv, pure_bind]
    | rw [simulateQ_prepareAuthM5RecvNoOPKPrim false S P k j ol msg s.mst hV hAdv, pure_bind]
    split; · simp [simulateQ_pure]
    rename_i prep hP'
    have hInfo : ValidAuthM5 S P { hyb := prep.hstDec } ∧ PrepRecvFields P s.mst prep := by
      first
      | exact ⟨(prepareAuthM5RecvOPKPure_valid false P k j ol msg s.mst hV hP').2,
          prepareAuthM5RecvOPKPure_fields_m5 false P k j ol msg s.mst hP'⟩
      | exact ⟨(prepareAuthM5RecvNoOPKPure_valid false P k j ol msg s.mst hV hP').2,
          prepareAuthM5RecvNoOPKPure_fields_m5 false P k j ol msg s.mst hP'⟩
    rcases hInfo with ⟨hVP, hF⟩
    rw [simulateQ_bind, simulateQ_evalAuthM5RecvScheduleForcedNonePrim .g4_fn rfl rfl rfl P
      { s.mst with hyb := prep.hstDec } prep (hF.hstBase.symm ▸ hF.uncEq) (hF.hstIdeal.symm ▸ hF.matched)
      hF.sameEphEq hF.dhEq hF.adEq]
    exact bind_congr fun sr => by
      rw [simulateQ_bind, simulateQ_authM5RecvTag_finishPrim false P prep.tag sr (hF.tagHst ▸ hVP.principals_le)
        (Nat.le_trans (hF.tagHst ▸ hVP.sentOPKEvents_le) (by have := hVP.sum_lengths_le; omega))
        (Nat.le_trans (hF.tagHst ▸ hVP.sentNoOPKEvents_le) (by have := hVP.sum_lengths_le; omega)),
        pure_bind, simulateQ_pure]
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
  | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
    exact False.elim (hOth ⟨by simp [isAuthSendQuery], by simp [isAuthRecvQuery]⟩)

private theorem prepareAuthM5SendPure_support_props {S : Setup} (checkAuth idealFreshAead : Bool)
    (P : Primitives) (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput)
    (m0 m1 : Bytes) (mst : AuthM5State S) {p : PreparedAuthM5Send S}
    (hp : some p ∈ support (prepareAuthM5SendPure checkAuth idealFreshAead P sid u bundle m0 m1 mst)) :
    p.m0.length = p.msgPlain.length ∧ (p.isFreshPeer = true → p.isIdealSend = true) := by
  have hIf : ∀ {α : Type} (c : Bool) (t e : ProbComp α) (y : α),
      y ∈ support (if c = true then t else e) → y ∈ support t ∨ y ∈ support e := fun c _ _ _ hy => by
    cases c <;> simp at hy <;> [exact Or.inr hy; exact Or.inl hy]
  unfold prepareAuthM5SendPure at hp; dsimp only at hp
  rcases hIf _ _ _ _ hp with hp | hp; · simp at hp
  by_cases hL : (m0.length != m1.length) = true; · simp [hL] at hp
  have hEqL : m0.length = m1.length := by revert hL; simp [bne_iff_ne]
  simp only [hL, Bool.false_eq_true, ↓reduceIte] at hp
  rcases hIf _ _ _ _ hp with hp | hp; · simp at hp
  cases hU : mst.hyb.base.principals.find? _ <;> rw [hU] at hp; · simp at hp
  dsimp only at hp; iterate 2 (rcases hIf _ _ _ _ hp with hp | hp; · simp at hp)
  simp only [MonadAttach.mem_support_bind] at hp; rcases hp with ⟨_, _, _, _, _, _, _, _, hp⟩
  rcases hIf _ _ _ _ hp with hp | hp; · simp at hp
  cases hK : P.kemEncaps _ _ <;> rw [hK] at hp; · simp at hp
  simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hp
  rcases hp with ⟨_, _, _, _, hEq⟩; cases Option.some.inj hEq
  exact ⟨by dsimp only; split_ifs <;> simp [hEqL], fun hFr => by dsimp only at hFr ⊢; rw [hFr]; rfl⟩

private theorem prepareAuthM5SendPure_overrideMsgZero (S : Setup) (P : Primitives)
    (bChal : Bool) (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput)
    (m0 m1 : Bytes) (mst : AuthM5State S) :
    prepareAuthM5SendPure false (!bChal) P sid u bundle m0 m1 mst =
      (Option.map (fun p : PreparedAuthM5Send S =>
        { p with msgPlain := if p.isFreshPeer && !bChal then p.m0 else p.msgPlain })) <$>
        prepareAuthM5SendPure false false P sid u bundle m0 m1 mst := by
  unfold prepareAuthM5SendPure
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  iterate 2 (split; · simp [map_pure])
  cases mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
  | none => simp [map_pure]
  | some pu =>
    rcases pu with ⟨_, uEntry⟩; dsimp only
    cases hFP : findHonestPrincipal P mst.hyb.base.principals bundle.ikB
    on_goal 1 => dsimp only
    on_goal 2 => rename_i pe; rcases pe with ⟨_, pE⟩; cases pE.corrupted <;> dsimp only
    all_goals (
      iterate 2 (split; · simp [map_pure])
      simp only [map_bind]
      refine bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => ?_
      split; · simp [map_pure]
      cases P.kemEncaps _ _ with
      | none => simp [map_pure]
      | some _ =>
        simp only [map_bind]; refine bind_congr fun _ => bind_congr fun _ => ?_
        rw [map_pure]; dsimp only [Option.map_some]
        cases bChal <;> simp
        all_goals (intro h1 h2; rw [h1] at h2; cases h2))

private theorem simulateQ_runCpaChoose_then_dist (S : Setup) (P : Primitives)
    (qTot idx : Nat) (secb bChal : Bool) (mkChal : MessageKeys)
    (oa : OracleComp (unifSpec + authSpec S) Bool) :
    let implEager : QueryImpl (authSpec S) (StateT (AuthM5CpaState S) ProbComp) :=
      fun q => StateT.mk (authM5CpaStep S P idx bChal (some mkChal) q)
    let fullEager :=
      (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5CpaState S) ProbComp) + implEager
    ∀ (n : Nat) (hn : n ≤ qTot) (hB : OracleComp.IsQueryBoundP oa (fun q => isGameQuery q = true) n)
      (s : AuthM5CpaState S),
      ValidAuthM5 S P s.mst →
      ValidAdvKeysPow8 P s.mst.hyb.base.advKeys →
      (simulateQ (primBaseImpl P) (runCpaChooseM5 S qTot idx secb oa n hn hB s) >>= fun r =>
        if r.2.1.length != r.2.2.1.length then $ᵗ Bool
        else
          let ct := P.aeadEnc mkChal r.1 (if bChal then r.2.2.1 else r.2.1)
          simulateQ (primBaseImpl P) (cpaDistM5Prim S qTot r.2.2.2 (some ct))) =
      ((simulateQ fullEager oa).run s >>= fun x => finalizeAuthM5 S P false secb x.1 x.2.mst) := by
  intro implEager fullEager
  induction oa using OracleComp.inductionOn with
  | pure b' =>
    intro n hn hB s hV _
    change (simulateQ (primBaseImpl P) (pure ([], [], [], AuthM5CpaAdvState.done secb b' s.mst)) >>= _) = _
    simp only [simulateQ_pure, pure_bind, List.length_nil, bne_self_eq_false, Bool.false_eq_true,
      ↓reduceIte, cpaDistM5Prim, StateT.run_pure]
    exact simulateQ_finalizeAuthM5Prim S P false secb b' s.mst hV
  | query_bind q mx ih =>
    intro n hn hB s hV hAdv
    rcases q with uq | gq
    · change (simulateQ (primBaseImpl P) (embedUnif _ >>= fun u =>
        runCpaChooseM5 S qTot idx secb (mx u) n hn _ s) >>= _) = _
      simp only [fullEager, simulateQ_bind, simulateQ_embedUnif, bind_assoc, StateT.run_bind,
        simulateQ_query, QueryImpl.add_apply, OracleSpec.query_def, OracleQuery.cont_mk,
        OracleQuery.input_mk, id_map, QueryImpl.liftTarget_apply, StateT.run_monadLift,
        monadLift_self, QueryImpl.ofLift_apply, pure_bind]
      exact bind_congr fun u => ih u n hn _ s hV hAdv
    · have hCont : ∀ u, OracleComp.IsQueryBoundP (mx u) (fun q => isGameQuery q = true) (n - 1) := fun u => by
        rw [isQueryBoundP_query_bind_iff] at hB
        have h := hB.2 u; simp only [isGameQuery, ↓reduceIte] at h; exact h
      change (simulateQ (primBaseImpl P) (cpaChooseStepPrim S idx gq s >>= fun res => _) >>= _) = _
      rw [simulateQ_bind, bind_assoc]
      simp only [fullEager, simulateQ_bind, StateT.run_bind, bind_assoc, simulateQ_query,
        QueryImpl.add_apply, OracleSpec.query_def, OracleQuery.cont_mk, OracleQuery.input_mk, id_map]
      change _ = (authM5CpaStep S P idx bChal (some mkChal) gq s >>= _)
      by_cases hHit : isAuthSendQuery (.inr gq) ∧ s.sendCount = idx
      · rcases hHit with ⟨hIsSend, hEqIdx⟩
        cases gq with
        | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
          unfold cpaChooseStepPrim authM5CpaStep; dsimp only
          simp only [hEqIdx, beq_self_eq_true, ↓reduceIte]
          split
          · simp only [simulateQ_pure, pure_bind]
            exact ih .noneResp (n - 1) (by omega) (hCont .noneResp) _ hV hAdv
          · unfold tryPauseSendCpaPrim authM5CpaSendPure; dsimp only
            rw [show (if s.sendCount < idx then true else if s.sendCount == idx then !bChal else false) = !bChal by
                rw [hEqIdx]; simp,
              simulateQ_bind, simulateQ_prepareAuthM5SendPrim false false S P _ u bundle m0 m1 s.mst hV hAdv]
            rw [prepareAuthM5SendPure_overrideMsgZero S P bChal _ u bundle m0 m1 s.mst, bind_map_left]
            simp only [bind_assoc]
            refine bind_congr_of_support _ _ _ (fun p? hp? => ?_)
            cases p? with
            | none =>
              simp only [Option.map_none, simulateQ_pure, pure_bind]
              exact ih .noneResp (n - 1) (by omega) (hCont .noneResp) _ hV hAdv
            | some p =>
              obtain ⟨hPSid, hNotUsed⟩ := prepareAuthM5SendPure_notUsed false false P _ u bundle m0 m1 s.mst hp?
              have hSidP : IsSendSessionId S p.sid := by rw [hPSid]; trivial
              have hLenM := (prepareAuthM5SendPure_support_props false false P _ u bundle m0 m1 s.mst hp?).1
              simp only [Option.map_some, simulateQ_bind, bind_assoc]
              rw [simulateQ_sampleCkCpaPrim]
              refine bind_congr fun ckPair => ?_
              rw [simulateQ_primQ_spqrInitSend_m5, pure_bind]
              cases P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
              | none =>
                simp only [simulateQ_pure, pure_bind]
                exact ih .noneResp (n - 1) (by omega) (hCont .noneResp) _ (hV.withCaches _ _ _ _) hAdv
              | some sp =>
                rcases sp with ⟨_, spqrSalt?, pqRatchetMsg⟩; dsimp only
                rw [hEqIdx, beq_self_eq_true, Bool.and_true]
                cases hFr : p.isFreshPeer
                · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, simulateQ_bind, bind_assoc,
                    simulateQ_sampleMkCpa]
                  refine bind_congr fun mk => ?_
                  rw [simulateQ_primQ_aeadEnc_m5, pure_bind, simulateQ_pure, pure_bind]
                  obtain ⟨hVf, hAdv'⟩ := finishAuthM5SendNoP_valid_adv P hV hAdv hSidP (hPSid ▸ hNotUsed)
                    false ckPair.1 ckPair.2 spqrSalt? pqRatchetMsg _ _
                  exact ih _ (n - 1) (by omega) (hCont _) _ hVf hAdv'
                · simp only [↓reduceIte, Bool.true_and, simulateQ_pure, pure_bind, hLenM,
                    bne_self_eq_false, Bool.false_eq_true, cpaDistM5Prim, Option.getD_some]
                  rw [show (if bChal = true then p.msgPlain else p.m0) =
                      (if (!bChal) = true then p.m0 else p.msgPlain) by cases bChal <;> rfl,
                    simulateQ_bind, simulateQ_runWithPrimStepM5]
                  obtain ⟨hV', hAdv'⟩ := finishAuthM5SendNoP_valid_adv P hV hAdv hSidP (hPSid ▸ hNotUsed)
                    true ckPair.1 ckPair.2 spqrSalt? pqRatchetMsg _
                    (P.aeadEnc mkChal (firstMsgAD p.uEntry.ikAPk p.bundle.ikB p.ephAPk pqRatchetMsg)
                      (if (!bChal) = true then p.m0 else p.msgPlain))
                  rw [hFr, hEqIdx]
                  exact simulateQ_proj_inv_obs_m5 (id : AuthM5CpaState S → AuthM5CpaState S)
                    (fun st => ValidAuthM5 S P st.mst ∧ ValidAdvKeysPow8 P st.mst.hyb.base.advKeys ∧ idx < st.sendCount)
                    implEager (fun gq => StateT.mk (fun st => simulateQ (primBaseImpl P) (cpaNormalStepPrim S idx gq st)))
                    (fun gq st ⟨hVs, hAdvs, hGt⟩ => by
                      dsimp only [StateT.run_mk, implEager, id_eq]
                      rw [simulateQ_cpaNormalStepPrim S P idx bChal (some mkChal) gq st hVs hAdvs (fun _ => by omega)]
                      refine ⟨by simp, fun x hx => ?_⟩
                      obtain ⟨hVx, hAdvx, hScx⟩ := authM5CpaStep_preserves_valid S P idx bChal (some mkChal) gq st hVs hAdvs x hx
                      exact ⟨hVx, hAdvx, by omega⟩)
                    _ _ ⟨hV', hAdv', by simp⟩
                    (fun x => finalizeAuthM5 S P false secb x.1 x.2.mst)
                    (fun x => simulateQ (primBaseImpl P) (finalizeAuthM5Prim S false secb x.1 x.2.mst))
                    (fun x ⟨hVx, _, _⟩ => simulateQ_finalizeAuthM5Prim S P false secb x.1 x.2.mst hVx)
        | _ => exact False.elim hIsSend
      · have hNe : isAuthSendQuery (.inr gq) → s.sendCount ≠ idx := fun h1 h2 => hHit ⟨h1, h2⟩
        have hEq : cpaChooseStepPrim S idx gq s = Sum.inl <$> cpaNormalStepPrim S idx gq s := by
          cases gq with
          | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ =>
            unfold cpaChooseStepPrim; rw [beq_false_of_ne (hNe trivial)]; rfl
          | _ => rfl
        rw [hEq, simulateQ_map, simulateQ_cpaNormalStepPrim S P idx bChal (some mkChal) gq s hV hAdv hNe, bind_map_left]
        refine bind_congr_of_support _ _ _ (fun x hx => ?_)
        obtain ⟨hVx, hAdvx, _⟩ := authM5CpaStep_preserves_valid S P idx bChal (some mkChal) gq s hV hAdv x hx
        exact ih x.1 (n - 1) (by omega) (hCont x.1) x.2 hVx hAdvx

private theorem authM5CpaStep_eq_of_ne (S : Setup) (P : Primitives) (idx : Nat) (bChal : Bool)
    (mk1 mk2 : Option MessageKeys) (gq : AuthQuery S) (st : AuthM5CpaState S)
    (hNe : isAuthSendQuery (.inr gq) → st.sendCount ≠ idx) :
    authM5CpaStep S P idx bChal mk1 gq st = authM5CpaStep S P idx bChal mk2 gq st := by
  cases gq with
  | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ =>
    unfold authM5CpaStep; dsimp only; split; · rfl
    have hB : (st.sendCount == idx) = false := beq_false_of_ne (hNe trivial)
    unfold authM5CpaSendPure; dsimp only
    refine bind_congr fun p? => ?_; cases p? with
    | none => rfl
    | some _ =>
      refine bind_congr fun _ => ?_; cases P.spqrInitSend _ _ with
      | none => rfl | some sp => rcases sp with ⟨_, _, _⟩; dsimp only; simp [hB]
  | _ => rfl

private theorem evalDist_cpaStep_defer (S : Setup) (P : Primitives) (idx : Nat) (bChal : Bool)
    (secb : Bool) (A : AuthAdversary S) :
    let implEager := fun mkChal =>
      (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5CpaState S) ProbComp) +
        (fun q => StateT.mk (authM5CpaStep S P idx bChal (some mkChal) q))
    let implLazy :=
      (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5CpaState S) ProbComp) +
        (fun q => StateT.mk (authM5CpaStep S P idx bChal none q))
    𝒟[sampleMessageKeys80 >>= fun mkChal =>
        (simulateQ (implEager mkChal) A.run).run (AuthM5CpaState.empty S secb) >>=
          fun x => finalizeAuthM5 S P false secb x.1 x.2.mst] =
      𝒟[(simulateQ implLazy A.run).run (AuthM5CpaState.empty S secb) >>=
          fun x => finalizeAuthM5 S P false secb x.1 x.2.mst] := by
  intro implEager implLazy
  have hDef := evalDist_defer_once_m5 sampleMessageKeys80
    (fun s : AuthM5CpaState S => decide (idx < s.sendCount))
    (fun s : AuthM5CpaState S => ValidAuthM5 S P s.mst ∧ ValidAdvKeysPow8 P s.mst.hyb.base.advKeys)
    (fun mkChal q => StateT.mk (authM5CpaStep S P idx bChal (some mkChal) q))
    (fun q => StateT.mk (authM5CpaStep S P idx bChal none q))
    (fun mkChal gq st ⟨hV, hAdv⟩ hUsed => by
      dsimp only [StateT.run_mk]
      have hGt : idx < st.sendCount := by simpa using hUsed
      refine ⟨authM5CpaStep_eq_of_ne S P idx bChal (some mkChal) none gq st (fun _ => by omega), fun x hx => ?_⟩
      obtain ⟨hVx, hAdvx, hSc⟩ := authM5CpaStep_preserves_valid S P idx bChal none gq st hV hAdv x hx
      exact ⟨⟨hVx, hAdvx⟩, by simp [hSc]; omega⟩)
    (fun gq st ⟨hV, hAdv⟩ hUnused => by
      dsimp only [StateT.run_mk]
      have hLe : st.sendCount ≤ idx := by simpa using hUnused
      by_cases hHit : isAuthSendQuery (.inr gq) ∧ st.sendCount = idx
      · right; rcases hHit with ⟨hIsSend, hEqIdx⟩
        cases gq with
        | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
          refine ⟨fun cont => ?_,
            fun mkC x hx => let ⟨hVx, hAdvx, hSc⟩ := authM5CpaStep_preserves_valid S P idx bChal (some mkC) _ st hV hAdv x hx
              ⟨⟨hVx, hAdvx⟩, by simp [hSc, isAuthSendQuery, hEqIdx]⟩,
            fun x hx => let ⟨hVx, hAdvx, hSc⟩ := authM5CpaStep_preserves_valid S P idx bChal none _ st hV hAdv x hx
              ⟨⟨hVx, hAdvx⟩, by simp [hSc, isAuthSendQuery, hEqIdx]⟩⟩
          unfold authM5CpaStep; dsimp only [StateT.run_mk]
          split
          · simp only [pure_bind]; exact OracleComp.evalDist_bind_const _ _
          · unfold authM5CpaSendPure; dsimp only; simp_rw [bind_assoc]
            rw [OracleComp.evalDist_bind_bind_swap sampleMessageKeys80
              (prepareAuthM5SendPure false (if st.sendCount < idx then true else if st.sendCount == idx then !bChal else false)
                P _ u bundle m0 m1 st.mst)]
            refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun p? _ => ?_
            cases p? with
            | none => simp only [pure_bind]; exact OracleComp.evalDist_bind_const _ _
            | some p =>
              simp_rw [bind_assoc]
              rw [OracleComp.evalDist_bind_bind_swap sampleMessageKeys80 (sampleCkCpaPure P p.isIdealSend p.ck1_0)]
              refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun ckPair _ => ?_
              cases P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
              | none => simp only [pure_bind]; exact OracleComp.evalDist_bind_const _ _
              | some sp =>
                rcases sp with ⟨_, spqrSalt?, pqRatchetMsg⟩; dsimp only
                rw [hEqIdx, beq_self_eq_true, Bool.and_true]
                cases p.isFreshPeer
                · simp only [Bool.false_eq_true, ↓reduceIte]; exact OracleComp.evalDist_bind_const _ _
                · simp only [↓reduceIte, pure_bind, bind_assoc]
        | _ => exact False.elim hIsSend
      · left
        have hNe : isAuthSendQuery (.inr gq) → st.sendCount ≠ idx := fun h1 h2 => hHit ⟨h1, h2⟩
        refine ⟨fun mkC => authM5CpaStep_eq_of_ne S P idx bChal (some mkC) none gq st hNe, fun x hx => ?_⟩
        obtain ⟨hVx, hAdvx, hSc⟩ := authM5CpaStep_preserves_valid S P idx bChal none gq st hV hAdv x hx
        refine ⟨⟨hVx, hAdvx⟩, ?_⟩
        by_cases hs : isAuthSendQuery (.inr gq)
        · have hLt : st.sendCount < idx := Nat.lt_of_le_of_ne hLe (hNe hs); simp [hSc, hs]; omega
        · simp [hSc, hs]; omega)
    A.run (fun x => finalizeAuthM5 S P false secb x.1 x.2.mst)
  exact hDef.2 (AuthM5CpaState.empty S secb) ⟨validAuthM5_empty S P secb, fun _ h => by cases h⟩
    (by simp [AuthM5CpaState.empty])

private theorem authM5CpaStep_false_eq_succ (S : Setup) (P : Primitives) (idx : Nat)
    (q : AuthQuery S) (s : AuthM5CpaState S) :
    authM5CpaStep S P idx false none q s = authM5CpaStep S P (idx + 1) true none q s := by
  have hBool : (if s.sendCount < idx then true else if s.sendCount == idx then true else false) =
      (if s.sendCount < idx + 1 then true else if s.sendCount == idx + 1 then false else false) := by
    by_cases h1 : s.sendCount < idx
    · simp [h1, show s.sendCount < idx + 1 by omega]
    · by_cases h2 : s.sendCount = idx
      · subst h2; simp
      · simp [h1, show ¬ s.sendCount < idx + 1 by omega, beq_false_of_ne h2]
  cases q with
  | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
    unfold authM5CpaStep; dsimp only; split; · rfl
    unfold authM5CpaSendPure; dsimp only; simp only [Bool.not_false, Bool.not_true, hBool]
    refine bind_congr_of_support _ _ _ (fun p? hp? => ?_)
    cases p? with
    | none => rfl
    | some p =>
      have hImp := (prepareAuthM5SendPure_support_props false _ P _ u bundle m0 m1 s.mst hp?).2
      refine bind_congr fun ck => ?_
      cases P.spqrInitSend p.drKey.pqrKey p.spqrCoins with
      | none => rfl
      | some sp =>
        rcases sp with ⟨_, spqrSalt?, _⟩; dsimp only
        have hM : (if (p.isFreshPeer && (s.sendCount == idx)) = true then sampleMessageKeys80
            else if p.isIdealSend = true then sampleMessageKeys80
            else pure (P.deriveMsgKeys ck.1 spqrSalt?)) =
            (if (p.isFreshPeer && (s.sendCount == idx + 1)) = true then sampleMessageKeys80
             else if p.isIdealSend = true then sampleMessageKeys80
             else pure (P.deriveMsgKeys ck.1 spqrSalt?)) := by
          cases hFr : p.isFreshPeer
          · simp
          · have hId := hImp hFr; cases (s.sendCount == idx) <;> cases (s.sendCount == idx + 1) <;> simp [hId]
        rw [hM]
  | _ => rfl

private theorem evalAuthM5RecvSchedule_forcedNone_eraseCpa {S : Setup} (stage : AuthM5Stage)
    (hRk : stage.idealRkSend = true) (hCk : stage.idealCkSend = true) (hFn : stage.forcedNone = true)
    (P : Primitives) (mst : AuthM5State S) (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry)
    (opkPk? : Option Bytes) (secrets : Bytes) (msg : PreKeyMsg)
    (hSenderHon : ∀ s ∈ mst.hyb.idealSessions, ∃ p ∈ mst.hyb.base.principals, p.2.ikAPk = s.ikAPk) :
    (fun r =>
      (r.1.map (fun t => (t.1, t.2.1, t.2.2.1,
        if (findHonestPrincipal P mst.hyb.base.principals msg.hdr.ikAPk).isSome then [] else t.2.2.2)),
       r.2)) <$>
      evalAuthM5RecvSchedule .g4_fn P (eraseCpaStateM5 P mst) kEntry bEntry opkPk? secrets msg =
    (fun r =>
      (r.1.map (fun t => (t.1, t.2.1, t.2.2.1,
        if (findHonestPrincipal P mst.hyb.base.principals msg.hdr.ikAPk).isSome then [] else t.2.2.2)),
       r.2)) <$>
      evalAuthM5RecvSchedule stage P mst kEntry bEntry opkPk? secrets msg := by
  have hFind : (mst.hyb.idealSessions.map (fun s => { s with msgPlain := [], deriveMessageKeys := default })).find?
      (matchIdealAuthHandshake P kEntry.ikAPk bEntry.spkPk opkPk? bEntry.pqspkPk msg.hdr) =
      (mst.hyb.idealSessions.find?
        (matchIdealAuthHandshake P kEntry.ikAPk bEntry.spkPk opkPk? bEntry.pqspkPk msg.hdr)).map
        (fun s => { s with msgPlain := [], deriveMessageKeys := default }) := by
    rw [List.find?_map]; congr 2
  unfold evalAuthM5RecvSchedule
  simp only [eraseCpaStateM5, cacheAuthAdvKeysM5, hRk, hCk, hFn, show AuthM5Stage.g4_fn.idealRkSend = true from rfl,
    show AuthM5Stage.g4_fn.idealCkSend = true from rfl, show AuthM5Stage.g4_fn.forcedNone = true from rfl,
    ↓reduceIte, hFind]
  cases hM : mst.hyb.idealSessions.find?
      (matchIdealAuthHandshake P kEntry.ikAPk bEntry.spkPk opkPk? bEntry.pqspkPk msg.hdr) with
  | none => rfl
  | some s =>
    have hsMatch := (List.find?_eq_some_iff_append.mp hM).1
    unfold matchIdealAuthHandshake at hsMatch; simp only [Bool.and_eq_true, beq_iff_eq] at hsMatch
    obtain ⟨⟨pIdx, pEntry⟩, hpMem, hpIk⟩ := hSenderHon s (List.mem_of_find?_eq_some hM)
    have hFpSome : (findHonestPrincipal P mst.hyb.base.principals msg.hdr.ikAPk).isSome = true :=
      List.find?_isSome.mpr ⟨(pIdx, pEntry), hpMem, beq_iff_eq.mpr (by rw [hpIk, hsMatch.1.1.1.1.1.1])⟩
    simp only [Option.map_some, hFpSome, ↓reduceIte]
    cases (P.pow8 msg.ephAPk == P.pow8 s.ephAPk)
    · simp only [Bool.false_eq_true, ↓reduceIte, map_bind, map_pure, Option.map_none]
    · simp only [↓reduceIte, pure_bind]
      cases P.spqrInitRecv s.drKey.pqrKey msg.pqRatchetMsg with
      | none => simp only [map_pure, Option.map_none]
      | some sp =>
        rcases sp with ⟨_, spqrSalt?⟩; dsimp only
        cases (sameSaltKey spqrSalt? s.spqrSalt? &&
            firstMsgAD msg.hdr.ikAPk kEntry.ikAPk msg.ephAPk msg.pqRatchetMsg == s.ad &&
            msg.aeadCt == s.aeadCt) <;>
          simp only [↓reduceIte, Bool.false_eq_true, map_pure, Option.map_some, Option.map_none]

private theorem authM5Step_preserves_senderHon (stage : AuthM5Stage) (checkAuth : Bool)
    (S : Setup) (P : Primitives) (q : AuthQuery S) (mst : AuthM5State S)
    (hSenderHon : ∀ s ∈ mst.hyb.idealSessions, ∃ p ∈ mst.hyb.base.principals, p.2.ikAPk = s.ikAPk) :
    ∀ x ∈ support (authM5Step stage checkAuth S P q mst),
      ∀ s ∈ x.2.hyb.idealSessions, ∃ p ∈ x.2.hyb.base.principals, p.2.ikAPk = s.ikAPk := by
  by_cases hR : isAuthRecvQuery (.inr q)
  · intro x hx; obtain ⟨_, _, hP, hI⟩ := authM5Step_recv_support_base stage checkAuth P hR mst hx
    rw [hP, hI]; exact hSenderHon
  cases hWon : (checkAuth && mst.hyb.base.hasWonAuth)
  swap
  · unfold authM5Step; simp only [hWon, ↓reduceIte, support_pure, Set.mem_singleton_iff]
    intro x hx; subst hx; exact hSenderHon
  cases q with
  | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ =>
    unfold authM5Step; simp only [hWon, Bool.false_eq_true, ↓reduceIte]
    split; · intro x hx; simp at hx; subst hx; exact hSenderHon
    intro x hx
    rcases mem_support_authM5SendStep_cases stage S P _ _ _ _ _ mst x hx with
      rfl | ⟨_, _, rfl⟩ | ⟨uIdx, uEntry, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hU, rfl⟩
    · exact hSenderHon
    · exact hSenderHon
    · have huMem : (uIdx, uEntry) ∈ mst.hyb.base.principals := List.mem_of_find?_eq_some hU
      have hMemIf : ∀ (c : Bool) (a s : IdealAuthSession S) (l : List (IdealAuthSession S)),
          s ∈ (if c = true then a :: l else l) → s = a ∨ s ∈ l := fun c a s l h => by
        cases c <;> simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons] at h <;> tauto
      unfold finishAuthM5Send; dsimp only
      cases (findHonestPrincipal P mst.hyb.base.principals _).isSome <;>
        (intro s hs; dsimp at hs; rcases hMemIf _ _ _ _ hs with rfl | hOld
         · exact ⟨(uIdx, uEntry), huMem, rfl⟩
         · exact hSenderHon s hOld)
  | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ => exact False.elim (hR trivial)
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | registerKey _
  | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
    unfold authM5Step; simp only [hWon, Bool.false_eq_true, ↓reduceIte]
    intro x hx; simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
    rcases hx with ⟨⟨_, st'⟩, hq, rfl⟩
    have hO := pqxdhAuthImpl1KeyG_other_support_m5 checkAuth P ⟨id, id⟩ hq
    intro s hs; obtain ⟨⟨idx0, e0⟩, hp, hik⟩ := hSenderHon s hs
    rcases hO.principals with hEq | ⟨_, _, _, _, hC, _, _⟩ | ⟨u, _, hM⟩
    · exact ⟨(idx0, e0), by rw [hEq]; exact hp, hik⟩
    · exact ⟨(idx0, e0), by rw [hC]; exact List.mem_cons_of_mem _ hp, hik⟩
    · rw [hM]; exact ⟨_, List.mem_map.mpr ⟨(idx0, e0), hp, rfl⟩, by dsimp only; split_ifs <;> exact hik⟩

private theorem authM5CpaStep_proj_stage (stage : AuthM5Stage)
    (hRk : stage.idealRkSend = true) (hCk : stage.idealCkSend = true)
    (hMk : stage.idealMkSend = true) (hFn : stage.forcedNone = true)
    (S : Setup) (P : Primitives) (cut : Nat) (q : AuthQuery S) (mst : AuthM5State S)
    (sc : Nat)
    (hIdEq : isAuthSendQuery (.inr q) →
      (if sc < cut then true else false) = stage.idealFreshAead)
    (hSenderHon : ∀ s ∈ mst.hyb.idealSessions,
      ∃ p ∈ mst.hyb.base.principals, p.2.ikAPk = s.ikAPk) :
    authM5CpaStep S P cut true none q { mst := eraseCpaStateM5 P mst, sendCount := sc } =
      Prod.map id (fun m => { mst := eraseCpaStateM5 P m, sendCount := sc + (if isAuthSendQuery (.inr q) then 1 else 0) }) <$>
        authM5Step stage false S P q mst := by
  have hBindIte : ∀ {α β γ : Type} (c : Bool) (t1 e1 : ProbComp α) (k1 : α → ProbComp γ) (f : β → γ)
      (t2 e2 : ProbComp β), (c = true → (t1 >>= k1) = f <$> t2) → (c = false → (e1 >>= k1) = f <$> e2) →
      ((if c then t1 else e1) >>= k1) = f <$> (if c then t2 else e2) := fun c _ _ _ _ _ _ ht he => by
    cases c <;> simp [ht, he]
  unfold authM5CpaStep authM5Step
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  cases q with
  | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
    dsimp only [isAuthSendQuery]; simp only [↓reduceIte]
    split; · simp [map_pure]
    unfold authM5CpaSendPure; dsimp only
    rw [show (if sc < cut then true else if sc == cut then !true else false) = stage.idealFreshAead by
      rw [← hIdEq trivial]; split_ifs <;> rfl]
    unfold prepareAuthM5SendPure authM5SendStep
    simp only [eraseCpaStateM5, cacheAuthAdvKeysM5, sampleCkCpaPure, authM5WithCaches, authM5EraseEvents,
      hRk, hCk, hMk, Bool.false_and, Bool.false_eq_true, ↓reduceIte, koskBundleOk_cacheM5]
    iterate 2 (refine hBindIte _ _ _ _ _ _ _ (fun _ => by simp [map_pure]) (fun _ => ?_))
    cases mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
    | none => simp [map_pure]
    | some pu =>
      rcases pu with ⟨_, uEntry⟩; dsimp only
      iterate 2 (refine hBindIte _ _ _ _ _ _ _ (fun _ => by simp [map_pure]) (fun _ => ?_))
      simp only [map_bind, bind_assoc]
      refine bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => ?_
      refine hBindIte _ _ _ _ _ _ _ (fun _ => by simp [map_pure]) (fun _ => ?_)
      cases P.kemEncaps _ _ with
      | none => simp [map_pure]
      | some _ =>
        unfold sampleSendDrKeyPure; dsimp only; rw [bind_assoc]
        rcases Option.eq_none_or_eq_some (findHonestPrincipal P mst.hyb.base.principals bundle.ikB) with hFP | ⟨⟨_, pE⟩, hFP⟩
        on_goal 1 => simp only [hFP]
        on_goal 2 => simp only [hFP]; rcases Bool.eq_false_or_eq_true pE.corrupted with hC | hC <;> simp only [hC]
        all_goals
          refine hBindIte _ _ _ _ _ _ _ (fun hIdS => ?_) (fun hIdS => ?_)
          · simp only [hIdS, Bool.and_true, ↓reduceIte, sampleSendRkPure, map_bind, bind_assoc, pure_bind]
            refine bind_congr fun dk => bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => ?_
            cases P.spqrInitSend dk.pqrKey _ with
            | none => simp [map_pure]
            | some _ =>
              simp only [ite_self, map_bind]
              exact bind_congr fun _ => by simp only [map_pure]; unfold finishAuthM5SendNoP finishAuthM5Send; rfl
          · simp only [Option.isSome_none, Option.isSome_some, Bool.not_true, Bool.not_false,
              Bool.false_or, Bool.true_or, Bool.true_and, Bool.false_and] at hIdS ⊢
            first
            | exact absurd hIdS (by decide)
            | (simp only [hIdS, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
                sampleSendRkPure, map_bind, bind_assoc, pure_bind]
               refine bind_congr fun dkp => bind_congr fun _ => ?_
               cases P.spqrInitSend dkp.1.pqrKey _ with
               | none => simp [map_pure]
               | some _ =>
                 simp only [map_pure]
                 unfold finishAuthM5SendNoP finishAuthM5Send; rfl)
  | recvOPK k j ol msg | recvNoOPK k j ol msg =>
    dsimp only [isAuthSendQuery]; simp only [↓reduceIte, Nat.add_zero]
    try unfold prepareAuthM5RecvOPKPure
    try unfold prepareAuthM5RecvNoOPKPure
    dsimp only [eraseCpaStateM5, cacheAuthAdvKeysM5]
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, koskSenderOk_cacheM5]
    split_ifs
    all_goals try (simp only [map_pure, Prod.map, id_eq]; done)
    all_goals (
      cases mst.hyb.base.principals.find? (fun (idx, _) => idx == k.val)
      · simp [map_pure]
      rename_i pk; rcases pk with ⟨_, kE⟩
      cases mst.hyb.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val))
      · simp [map_pure]
      rename_i pb; rcases pb with ⟨_, bE⟩
      try (
        cases mst.hyb.base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, ol.val))
        · simp [map_pure]
        rename_i po; rcases po with ⟨_, oE⟩; dsimp only
        cases oE.consumed
        swap
        · simp [map_pure]
        simp only [Bool.false_eq_true, ↓reduceIte])
      try (simp only [map_pure, Prod.map, id_eq]; done))
    try dsimp only
    cases P.kemDecaps bE.pqspkSk msg.hdr.kemCt with
    | none => simp [map_pure]
    | some ss =>
      dsimp only
      let mstDec : AuthM5State S := { mst with hyb := { mst.hyb with recvKemRecs :=
        (_root_.SignalPqxdh.Security.RecvKemRecord.mk k.val j.val bE.pqspkPk bE.pqspkSk msg.hdr.kemCt ss) :: mst.hyb.recvKemRecs } }
      let srMap (r : AuthM5RecvScheduleRes S) : AuthM5RecvScheduleRes S :=
        (r.1.map fun t => (t.1, t.2.1, t.2.2.1,
          if (findHonestPrincipal P mstDec.hyb.base.principals msg.hdr.ikAPk).isSome then [] else t.2.2.2), r.2)
      have hTrans : ∀ {α β γ : Type} (f : α → α) (g : β → γ) (m1 m2 : ProbComp α) (k1 : α → ProbComp γ) (k2 : α → ProbComp β),
          (∀ x, k1 x = k1 (f x)) → (f <$> m1 = f <$> m2) → (∀ x, k1 (f x) = g <$> k2 x) →
          (m1 >>= k1 = g <$> (m2 >>= k2)) := fun f g m1 m2 k1 k2 hk1 hm hk2 => by
        rw [show m1 >>= k1 = (f <$> m1) >>= k1 by rw [bind_map_left]; exact bind_congr hk1,
          hm, bind_map_left, map_bind]; exact bind_congr hk2
      refine hTrans srMap _ _ _ _ _ (fun ⟨res?, _, _, _, _⟩ => ?_)
        (evalAuthM5RecvSchedule_forcedNone_eraseCpa stage hRk hCk hFn P mstDec kE bE _ _ msg hSenderHon)
        (fun ⟨res?, _, _, _, _⟩ => ?_)
      all_goals (
        try rw [map_pure]
        dsimp only [AuthM5RecvTag.finishPure, srMap, Prod.map, id_eq]
        cases res? with
        | none =>
          first | unfold finishAuthM5RecvOPK | unfold finishAuthM5RecvNoOPK
          dsimp only [eraseCpaStateM5, cacheAuthAdvKeysM5, mstDec]; simp [authM5EraseEvents]
        | some v =>
          rcases v with ⟨_, _, _, _⟩
          first | unfold finishAuthM5RecvOPK | unfold finishAuthM5RecvNoOPK
          dsimp only [eraseCpaStateM5, cacheAuthAdvKeysM5, mstDec]
          cases findHonestPrincipal P mst.hyb.base.principals msg.hdr.ikAPk with
          | none => simp [authM5EraseEvents]
          | some ps => rcases ps with ⟨_, pE⟩; cases hC : pE.corrupted <;> simp [hC, authM5EraseEvents])
  | registerKey sk =>
    dsimp only [isAuthSendQuery]; simp only [↓reduceIte, Nat.add_zero]
    unfold pqxdhAuthImpl1KeyG registerAdvKey eraseCpaStateM5 cacheAuthAdvKeysM5
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases (sk.length != 32) <;>
      simp [StateT.run_set, StateT.run_pure, List.map_map, Function.comp_def]
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _
  | roQuery _ | roRootQuery _ _ | revealDhSecrets =>
    dsimp only [isAuthSendQuery]; simp only [↓reduceIte, Nat.add_zero]
    unfold pqxdhAuthImpl1KeyG eraseCpaStateM5 cacheAuthAdvKeysM5
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
      StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure, map_bind, map_pure,
      bind_assoc, pure_bind, List.map_map, Function.comp_def]
    repeat' (first | split_ifs | split)
    all_goals (
      try simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
        StateT.run_pure, bind_assoc, pure_bind]
      repeat' (refine bind_congr fun _ => ?_)
      simp [List.map_map, Function.comp_def])

private theorem authM5CpaCutExp_eq_stage (stage : AuthM5Stage)
    (hRk : stage.idealRkSend = true) (hCk : stage.idealCkSend = true)
    (hMk : stage.idealMkSend = true) (hFn : stage.forcedNone = true)
    (S : Setup) (P : Primitives) (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b) (cut : Nat)
    (hCut : ∀ sc k, sc + k ≤ S.N_send_tot → 0 < k → (if sc < cut then true else false) = stage.idealFreshAead) :
    authM5CpaCutExp S P cut A.1 = authM5ExpWith stage false S P A.1 := by
  unfold authM5CpaCutExp authM5ExpWith
  refine bind_congr fun secb => ?_
  let implWithCnt : QueryImpl (authSpec S) (StateT (AuthM5State S × Nat) ProbComp) :=
    fun q => StateT.mk fun p =>
      (fun r => (r.1, (r.2, p.2 + (if isAuthSendQuery (.inr q) then 1 else 0)))) <$>
        authM5Step stage false S P q p.1
  have hCnt : ((simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5State S × Nat) ProbComp) +
      implWithCnt) A.1.run).run (AuthM5State.empty S secb, 0) >>= fun x => finalizeAuthM5 S P false secb x.1 x.2.1) =
      ((simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AuthM5State S) ProbComp) +
        pqxdhAuthM5Impl1Key stage false S P) A.1.run).run (AuthM5State.empty S secb) >>=
        fun x => finalizeAuthM5 S P false secb x.1 x.2) :=
    (simulateQ_proj_inv_obs_m5 (Prod.fst : AuthM5State S × Nat → AuthM5State S) (fun _ => True)
      implWithCnt (pqxdhAuthM5Impl1Key stage false S P)
      (fun _ _ _ => ⟨by simp [implWithCnt, pqxdhAuthM5Impl1Key, Functor.map_map, Prod.map], fun _ _ => trivial⟩)
      A.1.run (AuthM5State.empty S secb, 0) trivial
      (fun x => finalizeAuthM5 S P false secb x.1 x.2.1) (fun x => finalizeAuthM5 S P false secb x.1 x.2)
      (fun _ _ => rfl)).symm
  exact (simulateQ_proj_bound_obs_m5 isAuthSendQuery
    (fun p : AuthM5State S × Nat => ({ mst := eraseCpaStateM5 P p.1, sendCount := p.2 } : AuthM5CpaState S))
    (fun k p => (∀ s ∈ p.1.hyb.idealSessions, ∃ pr ∈ p.1.hyb.base.principals, pr.2.ikAPk = s.ikAPk) ∧
      p.2 + k ≤ S.N_send_tot)
    implWithCnt (fun q => StateT.mk (authM5CpaStep S P cut true none q))
    (fun hle ⟨hSH, hSum⟩ => ⟨hSH, by omega⟩)
    (fun gq k p ⟨hSH, hSum⟩ hPos => by
      simp only [implWithCnt, StateT.run_mk, Functor.map_map]
      refine ⟨authM5CpaStep_proj_stage stage hRk hCk hMk hFn S P cut gq p.1 p.2
        (fun hs => hCut p.2 k hSum (hPos hs)) hSH, fun x hx => ?_⟩
      simp only [support_map, Set.mem_image] at hx; rcases hx with ⟨y, hy, rfl⟩
      refine ⟨authM5Step_preserves_senderHon stage false S P gq p.1 hSH y hy, ?_⟩
      by_cases hs : isAuthSendQuery (.inr gq)
      · have := hPos hs; simp only [hs, ↓reduceIte]; omega
      · simp only [hs, ↓reduceIte]; omega)
    A.1.run S.N_send_tot A.2.2.1 (AuthM5State.empty S secb, 0) ⟨(fun _ h => by cases h), by omega⟩
    (fun x => finalizeAuthM5 S P false secb x.1 x.2.1) (fun x => finalizeAuthM5 S P false secb x.1 x.2.mst)
    (fun _ _ _ => finalizeAuthM5_false_eraseCpa P secb _ _)).trans hCnt

private theorem evalDist_aeadIndCpaExp_m5_branch (S : Setup) (P : Primitives) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) (bChal : Bool) :
    𝒟[do
      let mk ← sampleMessageKeys80
      let (ad, m0, m1, st) ← simulateQ (primBaseImpl P) (aeadCpaReductionAuthM5_1Key S b A).choose
      if m0.length != m1.length then $ᵗ Bool
      else
        let ct := P.aeadEnc mk ad (if bChal then m1 else m0)
        simulateQ (primBaseImpl P) ((aeadCpaReductionAuthM5_1Key S b A).dist st (some ct))] =
    𝒟[sampleIndexRange S.N_send_tot >>= fun idx =>
        authM5CpaCutExp S P (if bChal then idx else idx + 1) A.1] := by
  unfold aeadCpaReductionAuthM5_1Key; dsimp only
  simp only [simulateQ_bind, simulateQ_embedUnif, bind_assoc]
  rw [OracleComp.evalDist_bind_bind_swap sampleMessageKeys80 (sampleIndexRange S.N_send_tot)]
  refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun idx _ => ?_
  unfold authM5CpaCutExp
  rw [OracleComp.evalDist_bind_bind_swap sampleMessageKeys80 ($ᵗ Bool)]
  refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun secb _ => ?_
  rw [show (sampleMessageKeys80 >>= fun mk =>
        simulateQ (primBaseImpl P) (runCpaChooseM5 S b.q_total idx secb A.1.run b.q_total le_rfl A.2.2.2.2.2.1
          (AuthM5CpaState.empty S secb)) >>= fun r =>
        if r.2.1.length != r.2.2.1.length then $ᵗ Bool
        else simulateQ (primBaseImpl P)
          (cpaDistM5Prim S b.q_total r.2.2.2 (some (P.aeadEnc mk r.1 (if bChal then r.2.2.1 else r.2.1))))) = _ from
      bind_congr fun mk => simulateQ_runCpaChoose_then_dist S P b.q_total idx secb bChal mk A.1.run
        b.q_total le_rfl A.2.2.2.2.2.1 (AuthM5CpaState.empty S secb)
        (validAuthM5_empty S P secb) (fun _ h => by cases h),
    evalDist_cpaStep_defer S P idx bChal secb A.1]
  cases bChal
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [show (fun q => StateT.mk (authM5CpaStep S P idx false none q)) =
        (fun q => StateT.mk (authM5CpaStep S P (idx + 1) true none q)) from
      funext fun q => congrArg StateT.mk (funext fun s => authM5CpaStep_false_eq_succ S P idx q s)]
  · rfl

/-- Audit M5 `G4_fn → G5` IND-CPA hop bound. -/
theorem authM5_hop_G4_G5_le (S : Setup) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    |authM5Adv .g4_fn S P A.1 - authM5Adv .g5 S P A.1| ≤
      2 * (S.N_send_tot : ℝ) * (AeadIndCpa P (aeadCpaReductionAuthM5_1Key S b A)).toReal := by
  have hStage : ∀ (stage : AuthM5Stage) (cut : Nat),
      stage.idealRkSend = true → stage.idealCkSend = true →
      stage.idealMkSend = true → stage.forcedNone = true →
      (∀ sc k, sc + k ≤ S.N_send_tot → 0 < k → (if sc < cut then true else false) = stage.idealFreshAead) →
      authM5Adv stage S P A.1 = (𝒟[authM5CpaCutExp S P cut A.1].boolBias).toReal := fun st c h1 h2 h3 h4 hC => by
    unfold authM5Adv authM5Exp
    rw [evalDist_authM5ExpWith_forcedNone_checkAuth st h4 S P hP A.1,
      ← authM5CpaCutExp_eq_stage st h1 h2 h3 h4 S P b A c hC]
  rw [hStage .g4_fn 0 rfl rfl rfl rfl (fun _ _ _ _ => by simp [AuthM5Stage.idealFreshAead]),
    hStage .g5 S.N_send_tot rfl rfl rfl rfl (fun sc k hS hP' => by
      have hLt : sc < S.N_send_tot := by omega
      simp [hLt, AuthM5Stage.idealFreshAead])]
  by_cases hN : S.N_send_tot = 0
  · rw [hN]; simp
  · have hPos : 0 < S.N_send_tot := Nat.pos_of_ne_zero hN
    refine abs_sub_boolBias_le_two_mul_of_avg_diff S.N_send_tot
      (fun i => authM5CpaCutExp S P i A.1) (AeadIndCpa P (aeadCpaReductionAuthM5_1Key S b A)).toReal ?_
    let branch : Bool → ProbComp Bool := fun bChal => do
      let mk ← sampleMessageKeys80
      let (ad, m0, m1, st) ← simulateQ (primBaseImpl P) (aeadCpaReductionAuthM5_1Key S b A).choose
      if m0.length != m1.length then $ᵗ Bool
      else
        let ct := P.aeadEnc mk ad (if bChal then m1 else m0)
        simulateQ (primBaseImpl P) ((aeadCpaReductionAuthM5_1Key S b A).dist st (some ct))
    have hExpDist : 𝒟[aeadIndCpaExp P (aeadCpaReductionAuthM5_1Key S b A)] =
        𝒟[do let bChal ← $ᵗ Bool; let b' ← branch bChal; return (b' == bChal)] := by
      unfold aeadIndCpaExp; refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun bChal _ => ?_
      simp only [branch, bind_assoc]
      refine OracleComp.evalDist_bind_congr_of_support _ _ _ fun _ _ =>
        OracleComp.evalDist_bind_congr_of_support _ _ _ fun r _ => ?_
      by_cases hL : (r.2.1.length != r.2.2.1.length) = true
      · simp only [hL, ↓reduceIte]; cases bChal
        · simpa using (ProbComp.evalDist_bind_not_uniformBool (fun z => (pure z : ProbComp Bool))).symm
        · simp
      · simp only [hL, Bool.false_eq_true, ↓reduceIte]
    unfold AeadIndCpa
    rw [hExpDist, evalDist_bool_coin_eq_abs_sub branch,
      congrArg (fun μ => (μ {true}).toReal) (evalDist_aeadIndCpaExp_m5_branch S P b A true),
      congrArg (fun μ => (μ {true}).toReal) (evalDist_aeadIndCpaExp_m5_branch S P b A false)]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [evalDist_sampleIndexRange_bind_true S.N_send_tot hPos (fun i => authM5CpaCutExp S P i A.1),
      evalDist_sampleIndexRange_bind_true S.N_send_tot hPos (fun i => authM5CpaCutExp S P (i + 1) A.1)]

end Proofs.SignalPqxdh.Security
