/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.AuthSigHop1KeyB -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.Auth1KeyGapDhIdPre
import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHop
import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHopB3
import Computational.Proofs.SignalPqxdh.Security.SigHop1KeyA
import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHopC6c
import Computational.Proofs.SignalPqxdh.Security.Collisions
import Computational.Proofs.SignalPqxdh.Security.FgGapDhE
import Computational.Proofs.SignalPqxdh.Security.FgGapDhF
import Computational.Proofs.SignalPqxdh.Security.ReductionsKeyInd1KeySigKem
import Computational.Proofs.SpecLemmas.SignalPqxdh.Game
import VCVio.EvalDist.Monad.Basic
import VCVio.OracleComp.EvalDist.Measure

/-!
# One-key `Auth` bad-signature hop: coupling induction and FG instantiation

**Checked by Lean.** Combines the frozen one-key `Exact` real oracle, scalar pre-sampling,
signing-log lemmas, step preservation, per-principal coupling induction
(`authSig1KeyPerKBound_of_coupling`), and its FG instantiation at `bIdx = S.N_spk_tot`
(`FgAuthSimInvSig1Key`, `fgAuthStepCoupling_sig1Key`).
-/

public section

set_option autoImplicit false

open SignalPqxdh SignalPqxdh.Security
open OracleSpec OracleComp
open scoped ENNReal
open Proofs.SignalPqxdh.Security.FgGapDh
open Proofs.SignalPqxdh.Security.FgGapDh1Key

namespace Proofs.SignalPqxdh.Security

/-! ## Frozen one-key `Exact` oracle, step map, and scalar pre-sampling -/

/-- Frozen one-key `Exact` provenance oracle with principal `k`'s identity scalar pre-sampled. -/
private def pqxdhAuthSigPreImpl1Key (k : ℕ) (optSk : Option Bytes) (S : Setup)
    (P : Primitives) : QueryImpl (authSpec S) (StateT (AuthState S) ProbComp) :=
  freezeImpl AuthState.hasWonAuth (fun _ => .noneResp) (fun q =>
    match q with
    | .initPrin u => fgPreAuthInitPrin1Key true k optSk S P u
    | q => pqxdhAuthWithProvImpl1Key S P (checkBundleProvenanceExact P) q)

/-- Active-phase invariant of the real side of the one-key `Auth` signature coupling. -/
private def authSigGood1Key (S : Setup) (P : Primitives) (k : ℕ) (sk : Bytes) (st : AuthState S) : Prop :=
  ValidPrincipals S st.principals ∧
  (∀ e, (k, e) ∈ st.principals →
    e.secIKAsign = sk ∧ e.ikSignPk = P.sigPkGen sk ∧ e.corrupted = false) ∧
  CleanPeers S P k st.principals (badPeersAuth st)

private theorem hasBadSigAuthAt_eq_false_of_good (S : Setup) (P : Primitives) (k : ℕ) (sk : Bytes)
    (st : AuthState S) (h : authSigGood1Key S P k sk st) : hasBadSigAuthAt S P k st = false := by
  unfold hasBadSigAuthAt SigGameLens.badAt; dsimp only [authSigLens]
  rw [any_peerPartyIdx_eq_false_of_cleanPeers S P k st.principals (badPeersAuth st) h.2.2]

private theorem pqxdhAuthSigPreImpl1Key_run_of_won (k : ℕ) (optSk : Option Bytes) (S : Setup)
    (P : Primitives) (q : AuthQuery S) (st : AuthState S) (hWon : st.hasWonAuth = true) :
    (pqxdhAuthSigPreImpl1Key k optSk S P q).run st = pure (.noneResp, st) := by
  simp [pqxdhAuthSigPreImpl1Key, freezeImpl, StateT.run_bind, StateT.run_get, hWon]

private theorem map_eq_self_of_support {α : Type} (mx : ProbComp α) (f : α → α)
    (hf : ∀ x ∈ support mx, f x = x) : f <$> mx = mx := by
  induction mx using OracleComp.inductionOn with
  | pure a => simp [hf a (by simp)]
  | query_bind i k ih =>
    rw [map_eq_bind_pure_comp, bind_assoc]; simp only [← map_eq_bind_pure_comp]
    congr 1; funext u
    exact ih u (fun x hx => hf x (by rw [MonadAttach.mem_support_bind]; exact ⟨u, by simp, hx⟩))

private theorem map_clearAuthWon_authSigPre1Key_eq_fgPre_opt (S : Setup) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (k : ℕ) (optSk : Option Bytes) (q : AuthQuery S)
    (hst : AuthFgCutoffState S) (hWon : hst.base.hasWonAuth = false) :
    Prod.map id clearAuthWon <$> (pqxdhAuthSigPreImpl1Key k optSk S P q).run hst.base =
    Prod.map id AuthFgCutoffState.base <$>
      (pqxdhAuthFgLatchedPreImpl1Key true k S.N_spk_tot optSk none S P q).run hst := by
  by_cases hq : ∃ u, q = .initPrin u
  · obtain ⟨u, rfl⟩ := hq
    have hL : (pqxdhAuthSigPreImpl1Key k optSk S P (.initPrin u)).run hst.base =
        (fgPreAuthInitPrin1Key true k optSk S P u).run hst.base := by
      simp [pqxdhAuthSigPreImpl1Key, freezeImpl, StateT.run_bind, StateT.run_get, hWon]
    have hPresWon : ∀ x ∈ support ((fgPreAuthInitPrin1Key true k optSk S P u).run hst.base),
        x.2.hasWonAuth = hst.base.hasWonAuth := by
      intro x hx; unfold fgPreAuthInitPrin1Key at hx
      simp only [StateT.run_bind, StateT.run_get, pure_bind] at hx; revert hx
      cases hst.base.principals.any (fun (idx, _) => idx == u.val)
      · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
          monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind,
          MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff]
        rintro ⟨_, _, rfl⟩; rfl
      · simp only [↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff]
        rintro rfl; rfl
    rw [hL, map_eq_self_of_support _ _ (fun ⟨r, s'⟩ hx => by
      simp [Prod.map, clearAuthWon_of_hasWonAuth_false s' ((hPresWon (r, s') hx).trans hWon)])]
    simp [pqxdhAuthFgLatchedPreImpl1Key, liftAuthFgBase, StateT.run_mk, Prod.map]
  · have hne : ∀ u, q ≠ .initPrin u := fun u h => hq ⟨u, h⟩
    have hSig : pqxdhAuthSigPreImpl1Key k optSk S P q =
        pqxdhAuthWithProvFrozenImpl S P (checkBundleProvenanceExact P) q := by
      unfold pqxdhAuthSigPreImpl1Key pqxdhAuthWithProvFrozenImpl freezeImpl
      cases q with
      | initPrin u => exact absurd rfl (hne u)
      | _ => rfl
    have hLat : pqxdhAuthFgLatchedPreImpl true k S.N_spk_tot optSk none S P q =
        pqxdhAuthFgLatchedImpl S P q := by
      cases optSk with
      | none => exact pqxdhAuthFgLatchedPreImpl_none_none true k S.N_spk_tot S P q
      | some sk =>
        have hSend : fgPreAuthSendHybrid .g3 true true k (some sk) S P =
            fgPreAuthSendHybrid .g3 true true k none S P := by
          funext sid u bundle m0 m1; unfold fgPreAuthSendHybrid
          simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        rw [← pqxdhAuthFgLatchedPreImpl_none_none true k S.N_spk_tot S P]
        cases q with
        | initPrin u => exact absurd rfl (hne u)
        | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ =>
          simp only [pqxdhAuthFgLatchedPreImpl, pqxdhAuthFgPreImpl, hSend]
        | _ => rfl
    rw [hSig, pqxdhAuthFgLatchedPreImpl1Key_of_not_initPrin true k S.N_spk_tot optSk none P q hne, hLat]
    have h1 := map_clearAuthWon_pqxdhAuthHybridKoskImpl_g3_mkG3Hybrid S P hP q hst.base hWon
    have hComp : (Prod.map (α₁ := (authSpec S).Range q) id
        (fun h : AuthHybridState S => clearAuthWon h.base)) =
        fun a => Prod.map id clearAuthWon (Prod.map id AuthHybridState.base a) := by
      funext ⟨_, _⟩; rfl
    rw [hComp, ← Functor.map_map, map_base_pqxdhAuthHybridKoskImpl_g3 S P hP q (mkG3Hybrid hst.base)] at h1
    rw [h1]; cases q <;> simp [pqxdhAuthFgLatchedImpl, pqxdhAuthFgImpl, StateT.run_mk] <;> rfl

private theorem evalDist_authSigPerK_lhs_eq_preSample (S : Setup) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (k : ℕ) (A : AuthAdversary S) (obs : AuthState S → Bool) :
    𝒟[runAuthWithProvFrozen1Key (checkBundleProvenanceExact P) S P A >>= fun (_, _, s) =>
      pure (obs s)] =
    𝒟[do
      let sk ← sampleScalar32
      let secb ← $ᵗ Bool
      let (_, s) ← (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
          (StateT (AuthState S) ProbComp) + pqxdhAuthSigPreImpl1Key k (some sk) S P) A.run).run
          (AuthState.empty S secb)
      pure (obs s)] := by
  let fired : AuthState S → Prop := fun st =>
    st.hasWonAuth = true ∨ st.principals.any (fun (idx, _) => idx == k) = true
  rw [OracleComp.evalDist_bind_bind_swap sampleScalar32 ($ᵗ Bool) _]
  unfold runAuthWithProvFrozen1Key; simp only [bind_assoc, pure_bind]
  refine OracleComp.evalDist_bind_congr_of_support ($ᵗ Bool) _ _ (fun secb _ => ?_)
  have hNone : pqxdhAuthSigPreImpl1Key k none S P =
      pqxdhAuthWithProvFrozenImpl1Key S P (checkBundleProvenanceExact P) := by
    funext q; unfold pqxdhAuthSigPreImpl1Key pqxdhAuthWithProvFrozenImpl1Key; cases q <;> rfl
  rw [← hNone]; symm
  refine evalDist_simulateQ_preSample_slot_eq sampleScalar32 fired
    (pqxdhAuthSigPreImpl1Key k none S P) (fun sk => pqxdhAuthSigPreImpl1Key k (some sk) S P)
    (fun q s hFired => ⟨?_, fun x hx => ?_⟩) (fun q s hNF => ?_)
    A.run (AuthState.empty S secb) (fun x => pure (obs x.2))
  · intro sk
    cases hWon : s.hasWonAuth with
    | true => rw [pqxdhAuthSigPreImpl1Key_run_of_won k _ S P q s hWon, pqxdhAuthSigPreImpl1Key_run_of_won k _ S P q s hWon]
    | false =>
      have hPrin : s.principals.any (fun (idx, _) => idx == k) = true :=
        hFired.resolve_left (by simp [hWon])
      cases q with
      | initPrin u =>
        simp only [pqxdhAuthSigPreImpl1Key, freezeImpl, fgPreAuthInitPrin1Key, StateT.run_bind,
          StateT.run_get, pure_bind, hWon, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
        by_cases hSlot : (u.val == k) = true
        · simp [show s.principals.any (fun (idx, _) => idx == u.val) = true by rw [beq_iff_eq.mp hSlot]; exact hPrin]
        · cases s.principals.any (fun (idx, _) => idx == u.val) <;> simp [hSlot]
      | _ => rfl
  · cases hWon : s.hasWonAuth with
    | true =>
      rw [pqxdhAuthSigPreImpl1Key_run_of_won k none S P q s hWon] at hx
      simp only [support_pure, Set.mem_singleton_iff] at hx; rw [hx]; exact hFired
    | false =>
      have hPrin : s.principals.any (fun (idx, _) => idx == k) = true :=
        hFired.resolve_left (by simp [hWon])
      let hst : AuthFgCutoffState S := { base := s }
      have hmem : Prod.map id clearAuthWon x ∈ support
          (Prod.map id clearAuthWon <$> (pqxdhAuthSigPreImpl1Key k none S P q).run hst.base) := by
        rw [support_map]; exact Set.mem_image_of_mem _ hx
      rw [map_clearAuthWon_authSigPre1Key_eq_fgPre_opt S P hP k none q hst hWon, support_map] at hmem
      obtain ⟨y, hy, hyx⟩ := hmem
      have hF2 := (pqxdhAuthFgLatchedPreImpl1Key_preserves_hasFired true k S.N_spk_tot none none P q hst y hy).2.1 k hPrin
      have h2 := congrArg Prod.snd hyx; simp only [Prod.map] at h2
      right; unfold hasFiredAuthPrin at hF2; rw [h2] at hF2; exact hF2
  · have hWon : s.hasWonAuth = false := by cases h : s.hasWonAuth; rfl; exact absurd (Or.inl h) hNF
    have hPrin : s.principals.any (fun (idx, _) => idx == k) = false := by
      cases h : s.principals.any (fun (idx, _) => idx == k); rfl; exact absurd (Or.inr h) hNF
    cases q with
    | initPrin u =>
      by_cases hSlot : (u.val == k) = true
      · have hany : s.principals.any (fun (idx, _) => idx == u.val) = false := by
          rw [beq_iff_eq.mp hSlot]; exact hPrin
        simp only [pqxdhAuthSigPreImpl1Key, freezeImpl, fgPreAuthInitPrin1Key, StateT.run_bind,
          StateT.run_get, pure_bind, hWon, hany, Bool.false_eq_true, ↓reduceIte, Bool.true_and, hSlot]
        refine Or.inr ⟨fun _ => by
            simp only [StateT.run_pure, StateT.run_monadLift, monadLift_self, StateT.run_set, pure_bind, bind_assoc],
          fun sk x hx => by
            simp only [StateT.run_pure, StateT.run_monadLift, monadLift_self, StateT.run_set,
              pure_bind, support_pure, Set.mem_singleton_iff] at hx
            right; rw [(Prod.mk.inj hx).2]; simp [hSlot]⟩
      · refine Or.inl (fun _ => ?_)
        simp only [pqxdhAuthSigPreImpl1Key, freezeImpl, fgPreAuthInitPrin1Key, StateT.run_bind,
          StateT.run_get, pure_bind, hWon, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
        cases s.principals.any (fun (idx, _) => idx == u.val) <;> simp [hSlot]
    | _ => exact Or.inl (fun _ => rfl)

/-! ## Signing-log lemmas for `gapSigEufCmaFullImpl` -/

private theorem simulateQ_gapSigEufCmaFullImpl_run_append {α : Type} (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (sk : Bytes) (oa : OracleComp SigDdhSimSpec α)
    (l : List Bytes) :
    (simulateQ (gapSigEufCmaFullImpl P ddh sk) oa).run l =
      (fun x => (x.1, x.2 ++ l)) <$> (simulateQ (gapSigEufCmaFullImpl P ddh sk) oa).run [] := by
  induction oa using OracleComp.inductionOn generalizing l with
  | pure _ => simp
  | query_bind q _ ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind]
    have hq : (gapSigEufCmaFullImpl P ddh sk q).run l =
        (fun x => (x.1, x.2 ++ l)) <$> (gapSigEufCmaFullImpl P ddh sk q).run [] := by
      rcases q with _ | (⟨_⟩ | _)
      · simp [gapSigEufCmaFullImpl, QueryImpl.liftTarget, StateT.run_monadLift]
      · simp [gapSigEufCmaFullImpl, gapSigEufCmaSigImpl, StateT.run_bind, StateT.run_monadLift,
          StateT.run_modify]
      · simp [gapSigEufCmaFullImpl, gapSigEufCmaDdhImpl]
    rw [hq, bind_map_left, map_bind]; congr 1; funext x
    rw [ih _ (x.2 ++ l), ih _ x.2]; simp [Functor.map_map, List.append_assoc]

private theorem fst_simulateQ_gapSigEufCmaFullImpl_run {α : Type} (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (sk : Bytes) (oa : OracleComp SigDdhSimSpec α)
    (l : List Bytes) :
    Prod.fst <$> (simulateQ (gapSigEufCmaFullImpl P ddh sk) oa).run l =
      simulateQ (gapDhWithSignFullImpl P sk ddh) oa := by
  induction oa using OracleComp.inductionOn generalizing l with
  | pure _ => simp
  | query_bind q _ ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind, map_bind]
    have hq : Prod.fst <$> (gapSigEufCmaFullImpl P ddh sk q).run l = gapDhWithSignFullImpl P sk ddh q := by
      rcases q with _ | (⟨_⟩ | _)
      · simp [gapSigEufCmaFullImpl, gapDhWithSignFullImpl, QueryImpl.liftTarget, StateT.run_monadLift]
      · simp [gapSigEufCmaFullImpl, gapSigEufCmaSigImpl, gapDhWithSignFullImpl, gapDhSigImpl,
          StateT.run_bind, StateT.run_monadLift, StateT.run_modify]
      · simp [gapSigEufCmaFullImpl, gapSigEufCmaDdhImpl, gapDhWithSignFullImpl]; rfl
    rw [← hq, bind_map_left]; congr 1; funext x; exact ih _ x.2

private theorem simulateQ_gapSigEufCmaFullImpl_liftGdhToSign_run {α : Type} (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (sk : Bytes) (mx : OracleComp GdhSimSpec α)
    (l : List Bytes) :
    (simulateQ (gapSigEufCmaFullImpl P ddh sk) (liftGdhToSign mx)).run l =
      (fun a => (a, l)) <$> simulateQ (gapDhFullImpl P ddh) mx := by
  induction mx using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind q k ih =>
    cases q with
    | inl bq =>
      change (simulateQ (gapSigEufCmaFullImpl P ddh sk)
          (liftM (OracleSpec.query (spec := GdhSignSimSpec) (Sum.inl bq)) >>=
            fun u => liftGdhToSign (k u))).run l =
        (fun a => (a, l)) <$> simulateQ (gapDhFullImpl P ddh)
          (liftM (OracleSpec.query (spec := GdhSimSpec) (Sum.inl bq)) >>= k)
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, StateT.run_bind, map_bind]
      simp [gapSigEufCmaFullImpl, gapDhFullImpl, QueryImpl.liftTarget, StateT.run_monadLift]
      exact bind_congr ih
    | inr dq =>
      change (simulateQ (gapSigEufCmaFullImpl P ddh sk)
          (liftM (OracleSpec.query (spec := GdhSignSimSpec) (Sum.inr (Sum.inr dq))) >>=
            fun u => liftGdhToSign (k u))).run l =
        (fun a => (a, l)) <$> simulateQ (gapDhFullImpl P ddh)
          (liftM (OracleSpec.query (spec := GdhSimSpec) (Sum.inr dq)) >>= k)
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, StateT.run_bind, map_bind]
      simp [gapSigEufCmaFullImpl, gapSigEufCmaDdhImpl, gapDhFullImpl, gapDhDdhImpl]
      exact ih _

private theorem log_subset_of_mem_support_fgAuth1KeyStepHalt (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (sk : Bytes) (k targetSpkIdx : ℕ) (S : Setup)
    (maxLen : ℕ) (U V : Bytes) (q : AuthQuery S) (st : FgAuth1KeySimState S) :
    ∀ x ∈ support ((simulateQ (gapSigEufCmaFullImpl P ddh sk)
        (fgAuth1KeyStepHalt true k targetSpkIdx S maxLen U V q st)).run []),
      ∀ m ∈ x.2, m ∈ bundleSignedMessages k x.1.2.sim.base.spkBundles := by
  have hUnif : ∀ {α : Type} (mx : ProbComp α) (l : List Bytes),
      (simulateQ (gapSigEufCmaFullImpl P ddh sk) (unifGdhSign mx)).run l = (fun a => (a, l)) <$> mx :=
    fun mx l => by rw [unifGdhSign_eq_unifSigDdh, simulateQ_unifSigDdh_run]
  have hPrim : ∀ (op : PrimQuery) (l : List Bytes),
      (simulateQ (gapSigEufCmaFullImpl P ddh sk) (primGdhSignQ op)).run l =
        (fun a => (a, l)) <$> primImpl P op := fun op l => by
    unfold primGdhSignQ gapSigEufCmaFullImpl
    simp [QueryImpl.liftTarget, primBaseImpl, StateT.run_monadLift]
  have hSig : ∀ (msg : Bytes) (l : List Bytes),
      (simulateQ (gapSigEufCmaFullImpl P ddh sk) (FgGapDh1Key.sigChalQ msg)).run l =
        (fun r => (P.sigSign sk msg r, msg :: l)) <$> sampleRandom64 := fun msg l => by
    unfold FgGapDh1Key.sigChalQ gapSigEufCmaFullImpl gapSigEufCmaSigImpl
    simp [StateT.run_bind, StateT.run_monadLift, StateT.run_modify, map_eq_bind_pure_comp]
  intro x hx m hm
  have hLiftNil : ∀ (f : FgAuthSimState S → OracleComp GdhSimSpec (AuthResponse × FgAuthSimState S)),
      x ∈ support ((simulateQ (gapSigEufCmaFullImpl P ddh sk) (liftAuthSimStep1Key f st)).run []) → False := by
    intro f hxf; unfold liftAuthSimStep1Key at hxf
    simp only [simulateQ_bind, StateT.run_bind, simulateQ_gapSigEufCmaFullImpl_liftGdhToSign_run,
      bind_map_left, simulateQ_pure, StateT.run_pure, MonadAttach.mem_support_bind, support_pure,
      Set.mem_singleton_iff] at hxf
    rcases hxf with ⟨_, _, rfl⟩; simp at hm
  unfold fgAuth1KeyStepHalt at hx
  by_cases hc : (true && isTargetPrinCorrupted k st.sim) = true
  · simp only [hc, ↓reduceIte, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hx
    subst hx; simp at hm
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hx
    cases q with
    | initPrin u =>
      unfold fgAuth1KeyStep fgAuthInitPrin1KeyGdh at hx
      by_cases hAny : (st.sim.base.principals.any (fun (idx, _) => idx == u.val)) = true
      · simp only [hAny, ↓reduceIte, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hx
        subst hx; simp at hm
      · simp [hAny, simulateQ_bind, StateT.run_bind, hUnif, hPrim] at hx
        rcases hx with ⟨_, _, _, _, rfl⟩; simp at hm
    | genSPK u j =>
      unfold fgAuth1KeyStep fgAuthGenSPK1KeyGdh at hx
      by_cases hu : (u.val == k) = true
      · have huk : u.val = k := beq_iff_eq.mp hu
        by_cases hAny : st.sim.base.spkBundles.any (fun (kk, _) => kk == (u.val, j.val)) = true
        · simp [hu, hAny] at hx; subst hx; simp at hm
        · cases hF : st.sim.base.principals.find? (fun (idx, _) => idx == u.val) with
          | none => simp [hu, hAny, hF] at hx; subst hx; simp at hm
          | some _ =>
            by_cases hB : st.sigBudget = 0
            · simp [hu, hAny, hF, hB] at hx; subst hx; simp at hm
            · simp [hu, hAny, hF, hB, simulateQ_bind, StateT.run_bind, hUnif, hPrim, hSig] at hx
              rcases hx with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩; subst huk
              simp only [bundleSignedMessages_cons_eq, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
              rcases hm with rfl | rfl <;> simp
      · simp only [hu, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hx
        exact (hLiftNil _ hx).elim
    | _ => exact (hLiftNil _ hx).elim

/-! ## Step preservation for `pqxdhAuthSigPreImpl1Key` -/

private def InitPostAuthB5 {S : Setup} (P : Primitives) (bundle : PreKeyBundleInput)
    (st st' : AuthState S) : Prop :=
  InitPostAuth P bundle st st' ∧
  (badPeersAuth st' = badPeersAuth st ∨
    (∃ kemCoins,
      koskBundleOk P st.principals st.spkBundles st.opkEntries st.advKeys bundle = true ∧
      (P.kemEncaps bundle.pqspkB kemCoins).isSome = true ∧
      P.sigVerify (resolveSigPk P st.principals bundle.ikB) (encodeEC bundle.spkB) bundle.spkSig = true ∧
      P.sigVerify (resolveSigPk P st.principals bundle.ikB) (encodeKEM bundle.pqspkB) bundle.pqspkSig = true))

private theorem runAuthSendWithProv_exact_pres_b5 (S : Setup) (P : Primitives)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (st : AuthState S) :
    SatisfiesAt (InitPostAuthB5 P bundle st) st
      (runAuthSendWithProv S P (checkBundleProvenanceExact P) sid u bundle m0 m1) := by
  have h0 : InitPostAuthB5 P bundle st st := ⟨initPostAuth_refl P bundle st, Or.inl rfl⟩
  unfold runAuthSendWithProv
  apply SatisfiesAt.get_bind
  iterate 2 (apply SatisfiesAt.ite_return _ _ _ _ h0; intro _)
  split
  · apply SatisfiesAt.ite_return _ _ _ _ h0; intro _
    apply SatisfiesAt.ite_return _ _ _ _ h0; intro h_kosk
    apply SatisfiesAt.liftM_bind; intro _; apply SatisfiesAt.liftM_bind; intro kemCoins
    iterate 2 (apply SatisfiesAt.liftM_bind; intro _)
    apply SatisfiesAt.ite_return _ _ _ _ h0; intro h_sig
    cases h_kem : P.kemEncaps bundle.pqspkB kemCoins with
    | none => exact SatisfiesAt.pure _ _ _ h0
    | some val =>
      rcases val with ⟨_, _⟩
      have h_kem_some : (P.kemEncaps bundle.pqspkB kemCoins).isSome = true := by simp [h_kem]
      iterate 2 (apply SatisfiesAt.liftM_bind; rintro ⟨_, _⟩; dsimp only)
      split
      · rcases hprov : checkBundleProvenanceExact P st.principals st.spkBundles st.opkEntries bundle with ⟨_, _, _⟩
        have hCons : ∀ (st' : AuthState S) (sess : AuthInitiatorEntry S),
            st'.principals = st.principals → st'.spkBundles = st.spkBundles →
            st'.sessions = sess :: st.sessions → sess.peerIkPk = bundle.ikB →
            sess.fresh = (match findHonestPrincipal P st.principals bundle.ikB with
              | some (_, pEntry) => !pEntry.corrupted | none => false) →
            sess.spkHonest = (checkBundleProvenanceExact P st.principals st.spkBundles st.opkEntries bundle).1 →
            sess.pqspkHonest = (checkBundleProvenanceExact P st.principals st.spkBundles st.opkEntries bundle).2.2 →
            InitPostAuthB5 P bundle st st' := fun st' sess hp hs hss hpeer hfr hsp hpq => by
          have hfr' := hfr.trans (isHonestUncorruptedPeer_isSome_eq_match P st.principals bundle.ikB)
          have hsp' : sess.spkHonest = (checkBundleProvenanceNoOpk P st.principals st.spkBundles [] bundle).1 := by
            rw [hsp]; unfold checkBundleProvenanceNoOpk checkBundleProvenanceExact checkBundleProvenance
            cases findHonestPrincipal P st.principals bundle.ikB <;> rfl
          have hpq' : sess.pqspkHonest = (checkBundleProvenanceNoOpk P st.principals st.spkBundles [] bundle).2.2 := by
            rw [hpq]; unfold checkBundleProvenanceNoOpk checkBundleProvenanceExact checkBundleProvenance
            cases findHonestPrincipal P st.principals bundle.ikB <;> rfl
          simp only [Bool.not_eq_false', Bool.and_eq_true] at h_kosk h_sig
          refine ⟨⟨hp, hs, ?_⟩, Or.inr ⟨kemCoins, h_kosk, h_kem_some, h_sig.1, h_sig.2⟩⟩
          unfold badPeersAuth; rw [hss, List.filter_cons]
          by_cases hbad : (sess.fresh && (!sess.spkHonest || !sess.pqspkHonest)) = true
          · right
            have hmap : List.map (fun s => s.peerIkPk)
                (if (sess.fresh && (!sess.spkHonest || !sess.pqspkHonest)) = true then
                  sess :: List.filter (fun s => s.fresh && (!s.spkHonest || !s.pqspkHonest)) st.sessions
                else List.filter (fun s => s.fresh && (!s.spkHonest || !s.pqspkHonest)) st.sessions) =
                bundle.ikB :: List.map (fun s => s.peerIkPk)
                  (List.filter (fun s => s.fresh && (!s.spkHonest || !s.pqspkHonest)) st.sessions) := by
              simp [hbad, hpeer]
            simp only [Bool.and_eq_true, hfr', hsp', hpq', ← Bool.not_and] at hbad
            exact ⟨hmap, h_sig.1, h_sig.2, hbad.1, by simpa using hbad.2⟩
          · left; simp [hbad]
        intro x hx; simp only [StateT.run_bind, StateT.run_set, pure_bind] at hx
        split at hx <;> (split at hx <;> (
          simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hx; subst hx
          exact hCons _ _ rfl rfl rfl rfl (by first | rfl | simp only [*]) (by rw [hprov]) (by rw [hprov])))
      · exact SatisfiesAt.pure _ _ _ h0
  · exact SatisfiesAt.pure _ _ _ h0

private theorem pqxdhAuthWithProvImpl_send_pres_b5 (S : Setup) (P : Primitives)
    (q : AuthQuery S) (bnd : PreKeyBundleInput) (st : AuthState S)
    (hq : (∃ u i m0 m1, q = .sendOPK u i bnd m0 m1) ∨ (∃ u i m0 m1, q = .sendNoOPK u i bnd m0 m1))
    (x : AuthResponse × AuthState S)
    (hx : x ∈ support ((pqxdhAuthWithProvImpl S P (checkBundleProvenanceExact P) q).run st)) :
    InitPostAuthB5 P bnd st x.2 := by
  rcases hq with ⟨u, i, m0, m1, rfl⟩ | ⟨u, i, m0, m1, rfl⟩ <;> (
    unfold pqxdhAuthWithProvImpl at hx; dsimp only at hx; split_ifs at hx
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hx
      rw [hx]; exact ⟨initPostAuth_refl P bnd st, Or.inl rfl⟩
    · exact runAuthSendWithProv_exact_pres_b5 S P _ u bnd m0 m1 st x hx)

private theorem pqxdhAuthWithProvImpl_other_pres3 (S : Setup) (P : Primitives) (provFn : ProvFnType)
    (q : AuthQuery S) (st : AuthState S)
    (h1 : ∀ u, q ≠ .initPrin u) (h2 : ∀ u, q ≠ .corruptIK u) (h3 : ∀ u j, q ≠ .genSPK u j)
    (h4 : ∀ u i b m0 m1, q ≠ .sendOPK u i b m0 m1) (h5 : ∀ u i b m0 m1, q ≠ .sendNoOPK u i b m0 m1) :
    ∀ x ∈ support ((pqxdhAuthWithProvImpl S P provFn q).run st),
      x.2.principals = st.principals ∧ x.2.spkBundles = st.spkBundles ∧ x.2.sessions = st.sessions := by
  have h_from : ∀ m : StateT (AuthState S) ProbComp AuthResponse,
      PreservesAt (fun s : AuthState S => (s.principals, s.spkBundles, s.sessions)) st m →
      ∀ x ∈ support (m.run st),
        x.2.principals = st.principals ∧ x.2.spkBundles = st.spkBundles ∧ x.2.sessions = st.sessions :=
    fun m hP x hx => let h := hP x hx
      ⟨congrArg Prod.fst h, congrArg (Prod.fst ∘ Prod.snd) h, congrArg (Prod.snd ∘ Prod.snd) h⟩
  cases q with
  | initPrin u => exact absurd rfl (h1 u)
  | corruptIK u => exact absurd rfl (h2 u)
  | genSPK u j => exact absurd rfl (h3 u j)
  | sendOPK u i b m0 m1 => exact absurd rfl (h4 u i b m0 m1)
  | sendNoOPK u i b m0 m1 => exact absurd rfl (h5 u i b m0 m1)
  | genOPK _ _ _ | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ | roQuery _ | roRootQuery _ _
      | revealDhSecrets | registerKey _ =>
    apply h_from; unfold pqxdhAuthWithProvImpl pqxdhAuthImpl; dsimp only; prove_preserves_at

private theorem mem_support_authSigPre1Key (k : ℕ) (optSk : Option Bytes) (S : Setup) (P : Primitives)
    (q : AuthQuery S) (st : AuthState S) (x : AuthResponse × AuthState S)
    (hx : x ∈ support ((pqxdhAuthSigPreImpl1Key k optSk S P q).run st)) :
    x.2 = st ∨
    (∃ u, q = .initPrin u ∧ st.principals.any (fun (idx, _) => idx == u.val) = false ∧
      ∃ s : Bytes, (∀ sk, optSk = some sk → u.val = k → s = sk) ∧
        x.2 = { st with principals := (u.val,
          { secIKA0 := s, ikAPk := P.x25519Base s,
            secIKAsign := s, ikSignPk := P.x25519Base s, corrupted := false }) :: st.principals }) ∨
    ((∀ u, q ≠ .initPrin u) ∧
      x ∈ support ((pqxdhAuthWithProvImpl S P (checkBundleProvenanceExact P) q).run st)) := by
  unfold pqxdhAuthSigPreImpl1Key freezeImpl at hx
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hx
  split_ifs at hx
  · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hx; exact Or.inl (by rw [hx])
  · cases q with
    | initPrin u =>
      unfold fgPreAuthInitPrin1Key at hx; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hx
      cases hFresh : st.principals.any (fun (idx, _) => idx == u.val) <;> rw [hFresh] at hx
      · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
          monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind,
          MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
        rcases hx with ⟨s, hs, h_eq⟩
        refine Or.inr (Or.inl ⟨u, rfl, hFresh, s, fun sk hsk hk => ?_, by rw [h_eq]⟩)
        subst hsk; simpa only [hk, beq_self_eq_true, Bool.and_self, ↓reduceIte, support_pure,
          Set.mem_singleton_iff] using hs
      · simp only [↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hx
        exact Or.inl (by rw [hx])
    | _ => exact Or.inr (Or.inr ⟨(fun _ h => nomatch h), hx⟩)

private theorem authSigPre1Key_safe_step (S : Setup) (P : Primitives) (k : ℕ) (optSk : Option Bytes)
    (q : AuthQuery S) (st : AuthState S) (hSafe : (authSigLens S).Safe P k st) :
    ∀ x ∈ support ((pqxdhAuthSigPreImpl1Key k optSk S P q).run st),
      (authSigLens S).Safe P k x.2 := by
  intro x hx
  rcases mem_support_authSigPre1Key k optSk S P q st x hx with h | ⟨u, rfl, hFresh, s, _, h⟩ | ⟨hq, hx'⟩
  · rw [h]; exact hSafe
  · rcases hSafe with ⟨hVP, ⟨ek, hek⟩, hCorr, hClean⟩
    let entry : PrincipalEntry :=
      { secIKA0 := s, ikAPk := P.x25519Base s, secIKAsign := s, ikSignPk := P.x25519Base s, corrupted := false }
    have hCons := validPrincipals_cons S u entry st.principals hVP hFresh
    have hne : u.val ≠ k := fun hk => hCons.2 (hk ▸ List.mem_map_of_mem hek)
    unfold SigGameLens.Safe; dsimp only [authSigLens]; rw [h]
    refine ⟨hCons.1, ⟨ek, List.mem_cons_of_mem _ hek⟩, fun e he => ?_,
      cleanPeers_cons_principal S P k u.val _ st.principals (badPeersAuth st) hClean⟩
    rcases List.mem_cons.mp he with h_eq | hmem
    · injection h_eq with h1 _; exact absurd h1.symm hne
    · exact hCorr e hmem
  · cases q with
    | initPrin u => exact absurd rfl (hq u)
    | corruptIK u => exact (authSigLens S).safe_step_corruptIK P k u st hSafe x hx'
    | genSPK u j => exact (authSigLens S).safe_step_genSPK P k u j st hSafe x hx'
    | sendOPK u i bnd m0 m1 | sendNoOPK u i bnd m0 m1 =>
      exact safe_step_initiate_auth S P k bnd _ st
        (fun y hy => (pqxdhAuthWithProvImpl_send_pres_b5 S P _ bnd st
          (by first | exact Or.inl ⟨u, i, m0, m1, rfl⟩ | exact Or.inr ⟨u, i, m0, m1, rfl⟩) y hy).1)
        hSafe x hx'
    | _ =>
      obtain ⟨hp, _, hs⟩ := pqxdhAuthWithProvImpl_other_pres3 S P _ _ st
        (fun _ h => by cases h) (fun _ h => by cases h) (fun _ _ h => by cases h)
        (fun _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h) x hx'
      unfold SigGameLens.Safe at hSafe ⊢; dsimp only [authSigLens] at hSafe ⊢
      unfold badPeersAuth at hSafe ⊢; rw [hp, hs]; exact hSafe

private theorem evalDist_authSigPre1Key_safe_eq_zero (S : Setup) (P : Primitives) (k : ℕ)
    (optSk : Option Bytes) {α : Type} (oa : OracleComp (unifSpec + authSpec S) α)
    (st : AuthState S) (hSafe : (authSigLens S).Safe P k st) :
    𝒟[(simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
          (StateT (AuthState S) ProbComp) + pqxdhAuthSigPreImpl1Key k optSk S P) oa).run st >>=
      fun (_, s) => pure (hasBadSigAuthAt S P k s)] {true} = 0 := by
  induction oa using OracleComp.inductionOn generalizing st with
  | pure _ => simp [StateT.run_pure, hasBadSigAuthAt, (authSigLens S).safe_badAt_eq_false P k st hSafe]
  | query_bind q _ ih =>
    cases q with
    | inl _ =>
      simp only [FgGapDh.simulateQ_run_query_inl, bind_assoc]
      exact FgGapDh.evalDist_bind_true_eq_zero_of_support _ _ (fun u _ => ih u st hSafe)
    | inr gq =>
      simp only [FgGapDh.simulateQ_run_query_inr, bind_assoc]
      exact FgGapDh.evalDist_bind_true_eq_zero_of_support _ _ (fun y hy =>
        ih y.1 y.2 (authSigPre1Key_safe_step S P k optSk gq st hSafe y hy))

private theorem authSigGood1Key_step_of_not_send (S : Setup) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (k : ℕ) (sk : Bytes) (q : AuthQuery S)
    (hS1 : ∀ u i b m0 m1, q ≠ .sendOPK u i b m0 m1)
    (hS2 : ∀ u i b m0 m1, q ≠ .sendNoOPK u i b m0 m1)
    (st : AuthState S) (hG : authSigGood1Key S P k sk st) :
    ∀ x ∈ support ((pqxdhAuthSigPreImpl1Key k (some sk) S P q).run st),
      authSigGood1Key S P k sk x.2 ∨ (authSigLens S).Safe P k x.2 := by
  intro x hx
  rcases mem_support_authSigPre1Key k (some sk) S P q st x hx with h | ⟨u, rfl, hFresh, s, hs, h⟩ | ⟨hq, hx'⟩
  · rw [h]; exact Or.inl hG
  · left; rcases hG with ⟨hVP, hK, hClean⟩
    let entry : PrincipalEntry :=
      { secIKA0 := s, ikAPk := P.x25519Base s, secIKAsign := s, ikSignPk := P.x25519Base s, corrupted := false }
    have hCons := validPrincipals_cons S u entry st.principals hVP hFresh
    unfold authSigGood1Key; rw [h]
    refine ⟨hCons.1, fun e he => ?_,
      cleanPeers_cons_principal S P k u.val _ st.principals (badPeersAuth st) hClean⟩
    rcases List.mem_cons.mp he with h_eq | hmem
    · injection h_eq with h1 h2; have hsk := hs sk rfl h1.symm; subst hsk; subst h2
      exact ⟨rfl, (congrFun hP.sigPkGen_eq_x25519Base s).symm, rfl⟩
    · exact hK e hmem
  · cases q with
    | initPrin u => exact absurd rfl (hq u)
    | sendOPK u i b m0 m1 => exact absurd rfl (hS1 u i b m0 m1)
    | sendNoOPK u i b m0 m1 => exact absurd rfl (hS2 u i b m0 m1)
    | genSPK u j =>
      rcases (authSigLens S).mem_support_realGenSPK P u j st x hx' with h | ⟨_, _, _, _, _, _, h⟩ <;>
        exact h ▸ Or.inl hG
    | corruptIK u =>
      rcases hG with ⟨hVP, hK, hClean⟩
      rcases (authSigLens S).mem_support_realCorruptIK u st x hx' with ⟨_, h⟩ | ⟨idx, entry, hf, h⟩
      · exact h ▸ Or.inl ⟨hVP, hK, hClean⟩
      · rw [h]; dsimp only [authSigLens]
        by_cases hu : u.val = k
        · right; subst hu
          have hmem := List.mem_of_find?_eq_some hf
          have hidx : idx = u.val := by simpa using List.find?_some hf
          subst hidx; unfold SigGameLens.Safe; dsimp only [authSigLens]
          refine ⟨validPrincipals_corrupt S u.val st.principals hVP,
            ⟨{ entry with corrupted := true },
              (mem_corrupt_map u.val u.val _ st.principals).mpr ⟨entry, hmem, by simp⟩⟩,
            fun e he => by rcases (mem_corrupt_map u.val u.val e st.principals).mp he with ⟨_, _, rfl⟩; simp,
            cleanPeers_corrupt S P u.val u.val st.principals (badPeersAuth st) hClean⟩
        · left
          refine ⟨validPrincipals_corrupt S u.val st.principals hVP, fun e he => ?_,
            cleanPeers_corrupt S P k u.val st.principals (badPeersAuth st) hClean⟩
          rcases (mem_corrupt_map u.val k e st.principals).mp he with ⟨e0, hmem, rfl⟩
          simp only [beq_eq_false_iff_ne.mpr (Ne.symm hu), Bool.false_eq_true, ↓reduceIte]
          exact hK e0 hmem
    | _ =>
      obtain ⟨hp, _, hs⟩ := pqxdhAuthWithProvImpl_other_pres3 S P _ _ st
        (fun _ h => by cases h) (fun _ h => by cases h) (fun _ _ h => by cases h)
        (fun _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h) x hx'
      left; unfold authSigGood1Key badPeersAuth at hG ⊢; rw [hp, hs]; exact hG

private theorem authSigGood1Key_of_initPostAuthB5 (S : Setup) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (k : ℕ) (sk : Bytes)
    (bundle : PreKeyBundleInput) (st st' : AuthState S) (hG : authSigGood1Key S P k sk st)
    (hEc : (∀ kv ∈ st.principals, ∃ sk0, kv.2.ikAPk = P.x25519Base sk0) ∧
      (∀ kv ∈ st.spkBundles, ∃ sk0, kv.2.spkPk = P.x25519Base sk0) ∧
      (∀ kv ∈ st.advKeys, ∃ sk0, kv.2 = P.x25519Base sk0))
    (hfg : extractBundleForgeryB5 P k (P.sigPkGen sk) st.principals st.spkBundles bundle none = none)
    (hPost : InitPostAuthB5 P bundle st st') : authSigGood1Key S P k sk st' := by
  rcases hPost with ⟨⟨hp, _, hbp⟩, hbpEq | ⟨kemCoins, hKosk, hKem, hSig1, hSig2⟩⟩
  · rcases hG with ⟨hVP, hK, hClean⟩; unfold authSigGood1Key; rw [hp, hbpEq]; exact ⟨hVP, hK, hClean⟩
  · have hLen := bundleLengthsOk_of_kosk_kem_sig hP st.principals st.spkBundles st.opkEntries
      st.advKeys bundle kemCoins (resolveSigPk P st.principals bundle.ikB)
      hEc.1 hEc.2.1 hEc.2.2 hKosk hKem hSig1 hSig2
    unfold extractBundleForgeryB5 at hfg; simp only [hLen, ↓reduceIte] at hfg
    rcases hG with ⟨hVP, hK, hClean⟩
    rcases hbp with hbp0 | ⟨hbp0, h_ec, h_kem, hFresh, hBad⟩
    · unfold authSigGood1Key; rw [hp, hbp0]; exact ⟨hVP, hK, hClean⟩
    · unfold authSigGood1Key; rw [hp, hbp0]; refine ⟨hVP, hK, ?_⟩
      by_cases hk : ∃ e, (k, e) ∈ st.principals
      · obtain ⟨e, he⟩ := hk; obtain ⟨h1, h2, h3⟩ := hK e he
        exact cleanPeers_cons_of_extractBundleForgery_eq_none_auth S P k sk st.principals
          st.spkBundles (badPeersAuth st) bundle hVP ⟨e, he, h1, h2, h3⟩ hClean hfg h_ec h_kem hFresh hBad
      · exact cleanPeers_cons_of_before S P k st.principals (badPeersAuth st) bundle.ikB
          (fun p hp' => ⟨hVP.1 p hp', fun hpk => hk ⟨p.2, hpk ▸ hp'⟩⟩) hClean hFresh

private theorem bundleSignedMessages_mono_authSigPre1Key (S : Setup) (P : Primitives) (k : ℕ)
    (optSk : Option Bytes) (q : AuthQuery S) (st : AuthState S) :
    ∀ x ∈ support ((pqxdhAuthSigPreImpl1Key k optSk S P q).run st),
      ∀ m ∈ bundleSignedMessages k st.spkBundles, m ∈ bundleSignedMessages k x.2.spkBundles := by
  intro x hx m hm
  rcases mem_support_authSigPre1Key k optSk S P q st x hx with h | ⟨_, rfl, _, _, _, h⟩ | ⟨hq, hx'⟩
  · exact h ▸ hm
  · exact h ▸ hm
  · cases q with
    | initPrin u => exact absurd rfl (hq u)
    | corruptIK u =>
      rcases (authSigLens S).mem_support_realCorruptIK u st x hx' with ⟨_, h⟩ | ⟨_, _, _, h⟩ <;> exact h ▸ hm
    | genSPK u j =>
      rcases (authSigLens S).mem_support_realGenSPK P u j st x hx' with h | ⟨_, _, _, bE, _, _, h⟩
      · exact h ▸ hm
      · rw [h]; dsimp only [authSigLens]
        by_cases hu : (u.val == k) = true
        · rw [beq_iff_eq.mp hu, bundleSignedMessages_cons_eq]
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)
        · rw [bundleSignedMessages_cons_of_ne k u.val j.val bE _ (Bool.eq_false_iff.mpr hu)]; exact hm
    | sendOPK u i bnd m0 m1 | sendNoOPK u i bnd m0 m1 =>
      exact (pqxdhAuthWithProvImpl_send_pres_b5 S P _ bnd st
        (by first | exact Or.inl ⟨u, i, m0, m1, rfl⟩ | exact Or.inr ⟨u, i, m0, m1, rfl⟩) x hx').1.2.1 ▸ hm
    | _ =>
      exact (pqxdhAuthWithProvImpl_other_pres3 S P _ _ st
        (fun _ h => by cases h) (fun _ h => by cases h) (fun _ _ h => by cases h)
        (fun _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h) x hx').2.1 ▸ hm

/-! ## FG instantiation at `bIdx = S.N_spk_tot` (`FgAuthSimInvSig1Key`) -/

open AuthDh3

private def PreStepPreservesAuth1KeyAux {S : Setup} (hst hst' : AuthFgCutoffState S) : Prop :=
  ((∀ kv ∈ hst.base.principals, kv.2.secIKAsign = kv.2.secIKA0) →
    ∀ kv ∈ hst'.base.principals, kv.2.secIKAsign = kv.2.secIKA0) ∧
  (∀ k, (bundleSignedMessages k hst.base.spkBundles).length ≤
    (bundleSignedMessages k hst'.base.spkBundles).length) ∧
  (∀ k j, hst.base.spkBundles.any (fun (k', _) => k' == (k, j)) = false →
    hst'.base.spkBundles.any (fun (k', _) => k' == (k, j)) = true →
    (bundleSignedMessages k hst.base.spkBundles).length + 2 ≤
      (bundleSignedMessages k hst'.base.spkBundles).length)

private theorem pqxdhAuthFgLatchedPreImpl1Key_preserves_1KeyAux {S : Setup}
    (P : Primitives) (uIdx bIdx : ℕ) (uSk vSk : Bytes) (q : AuthQuery S)
    (hq : ∀ u, q ≠ .initPrin u) (hst : AuthFgCutoffState S) :
    ∀ x ∈ support ((pqxdhAuthFgLatchedPreImpl1Key true uIdx bIdx (some uSk) (some vSk) S P q).run hst),
      PreStepPreservesAuth1KeyAux hst x.2 := by
  have hUnch : ∀ {st1 st2 : AuthFgCutoffState S},
      st2.base.principals = st1.base.principals → st2.base.spkBundles = st1.base.spkBundles →
      PreStepPreservesAuth1KeyAux st1 st2 := fun hP hS =>
    ⟨fun h kv hkv => h kv (hP ▸ hkv), fun _ => hS ▸ Nat.le_refl _,
      fun _ _ hF hT => by rw [hS, hF] at hT; cases hT⟩
  intro x hx
  rw [pqxdhAuthFgLatchedPreImpl1Key_of_not_initPrin true uIdx bIdx (some uSk) (some vSk) P q hq] at hx
  rcases exists_support_pqxdhAuthFgPreImpl_of_latched true uIdx bIdx (some uSk) (some vSk) P q hst
    x hx with ⟨x0, hx0, _, hBaseEq, _, _⟩
  suffices h0 : PreStepPreservesAuth1KeyAux hst x0.2 by
    unfold PreStepPreservesAuth1KeyAux; rw [← hBaseEq]; exact h0
  cases q with
  | initPrin u => exact absurd rfl (hq u)
  | corruptIK u =>
    change x0 ∈ support ((liftAuthFgHybrid (do
      let h ← get; let _ := h.base; liftAuthBase (pqxdhAuthImpl true true S P (.corruptIK u)))).run hst) at hx0
    rw [liftAuthFgHybrid_liftAuthBase_eq] at hx0
    rcases mem_support_liftAuthFgBase _ hst x0 hx0 with ⟨hb, _⟩; unfold pqxdhAuthImpl at hb
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hb; revert hb
    cases hst.base.principals.find? (fun (idx, _) => idx == u.val) with
    | none =>
      simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff]
      intro hEq; exact hUnch (by rw [(Prod.mk.inj hEq).2]) (by rw [(Prod.mk.inj hEq).2])
    | some _ =>
      simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, support_pure, Set.mem_singleton_iff]
      intro hEq; have hB := (Prod.mk.inj hEq).2
      refine ⟨fun hSec kv hkv => ?_, fun _ => by rw [hB], fun _ _ hF hT => by rw [hB] at hT; dsimp only at hT; rw [hF] at hT; cases hT⟩
      rw [hB] at hkv; rcases List.mem_map.mp hkv with ⟨⟨idx, e⟩, heMem, hMapEq⟩
      by_cases hIdx : (idx == u.val) = true <;>
        simp only [hIdx, ↓reduceIte, Bool.false_eq_true] at hMapEq <;> (subst hMapEq; exact hSec (idx, e) heMem)
  | genSPK u j =>
    unfold pqxdhAuthFgPreImpl at hx0; dsimp only at hx0; rw [liftAuthFgHybrid_liftAuthBase_eq] at hx0
    rcases mem_support_liftAuthFgBase _ hst x0 hx0 with ⟨hb, _⟩; unfold fgPreAuthGenSPK at hb
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hb; revert hb
    cases hst.base.spkBundles.any (fun (k, _) => k == (u.val, j.val))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hst.base.principals.find? (fun (idx, _) => idx == u.val) with
      | none =>
        simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff]
        intro hEq; exact hUnch (by rw [(Prod.mk.inj hEq).2]) (by rw [(Prod.mk.inj hEq).2])
      | some _ =>
        simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
          StateT.run_pure, bind_assoc, pure_bind, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff]
        rintro ⟨_, _, _, _, _, _, _, _, hEq⟩; have hB := (Prod.mk.inj hEq).2
        refine ⟨fun hSec kv hkv => hSec kv (by rw [hB] at hkv; exact hkv), fun k => ?_, fun k j' hF hT => ?_⟩
        · rw [hB]; by_cases hku : u.val = k
          · subst hku; rw [bundleSignedMessages_cons_eq, List.length_cons, List.length_cons]; omega
          · rw [bundleSignedMessages_cons_of_ne k u.val j.val _ _ (beq_eq_false_iff_ne.mpr hku)]
        · rw [hB] at hT ⊢; by_cases hKey : (u.val, j.val) = (k, j')
          · rcases Prod.mk.inj hKey with ⟨rfl, rfl⟩; rw [bundleSignedMessages_cons_eq, List.length_cons, List.length_cons]
          · simp only [List.any_cons] at hT; rw [hF] at hT; simp only [Bool.or_false, beq_iff_eq] at hT
            exact absurd hT hKey
    · simp only [↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff]
      intro hEq; exact hUnch (by rw [(Prod.mk.inj hEq).2]) (by rw [(Prod.mk.inj hEq).2])
  | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
    have hSendUnch : ∀ (cond : Bool) (sid : SessionId S),
        x0 ∈ support ((liftAuthFgHybrid (do
          let hst ← get; let _ := hst.base; if cond then return .noneResp
          fgPreAuthSendHybrid .g3 true true uIdx (some uSk) S P sid u bundle m0 m1)).run hst) →
        PreStepPreservesAuth1KeyAux hst x0.2 := fun cond sid hxs => by
      by_cases hOpt : cond = true
      · unfold liftAuthFgHybrid mkG3Hybrid at hxs
        simp only [StateT_run_mk, StateT.run_bind, StateT.run_get, pure_bind, hOpt, ↓reduceIte,
          StateT.run_pure, support_pure, Set.mem_singleton_iff] at hxs
        exact hUnch (by rw [(Prod.mk.inj hxs).2]) (by rw [(Prod.mk.inj hxs).2])
      · rw [show (liftAuthFgHybrid (do
              let hst ← get; let _ := hst.base; if cond then return .noneResp
              fgPreAuthSendHybrid .g3 true true uIdx (some uSk) S P sid u bundle m0 m1)).run hst =
          (liftAuthFgHybrid (fgPreAuthSendHybrid .g3 true true uIdx (some uSk) S P
            sid u bundle m0 m1)).run hst by unfold liftAuthFgHybrid; simp [hOpt]] at hxs
        obtain ⟨hP, hS, _⟩ := fgPreAuthSendHybrid_support true uIdx (some uSk) P sid u bundle m0 m1 hst x0 hxs
        exact hUnch hP hS
    unfold pqxdhAuthFgPreImpl at hx0; exact hSendUnch _ _ hx0
  | _ =>
    rcases pqxdhAuthFgImpl_preserves_prin_spk_sess P _ (fun _ h => by cases h)
      (fun _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)
      (fun _ _ _ _ _ h => by cases h) hst x0 hx0 with ⟨hP, hS, _, _⟩
    exact hUnch hP hS

/-- Coupling invariant for the one-key bad-signature hop (`bIdx = S.N_spk_tot`, `uSk = vSk = sk`). -/
private def FgAuthSimInvSig1Key (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (k : ℕ) (sk : Bytes) (hsk : sk.length = 32) (rem : ℕ)
    (hst : AuthFgCutoffState S) (st : FgAuth1KeySimState S) : Prop :=
  ∃ stGhost : FgAuthSimState S,
    st.sim = clearAuthSecSign k stGhost ∧
    FgAuthSimInvDh1Latched S b P hP k S.N_spk_tot sk sk hsk hsk rem hst stGhost ∧
    2 * min S.N_spk_tot S.N_recv ≤
      (bundleSignedMessages k hst.base.spkBundles).length + 2 * st.sigBudget ∧
    (∀ kv ∈ hst.base.principals, kv.2.secIKAsign = kv.2.secIKA0)

private theorem fgAuthSimInvSig1Key_empty (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (k : ℕ) (sk : Bytes) (hsk : sk.length = 32)
    (secb : Bool) :
    FgAuthSimInvSig1Key S b P hP k sk hsk b.q_total (AuthFgCutoffState.empty S secb)
      (FgAuth1KeySimState.empty S secb) :=
  ⟨FgAuthSimState.empty S secb, rfl,
    ⟨fgAuthSimInvDh1_empty S b P hP k S.N_spk_tot sk sk hsk hsk secb, rfl⟩,
    by simp [AuthFgCutoffState.empty, FgAuth1KeySimState.empty, bundleSignedMessages],
    fun _ h => False.elim (List.not_mem_nil h)⟩

private theorem fgAuthSimInvSig1Key_bases (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (k : ℕ) (sk : Bytes) (hsk : sk.length = 32) (rem : ℕ)
    (hst : AuthFgCutoffState S) (st : FgAuth1KeySimState S)
    (hInv : FgAuthSimInvSig1Key S b P hP k sk hsk rem hst st) :
    st.sim.base.principals = clearPrincipalsTargetSign k (erasePrincipalsFg k hst.base.principals) ∧
    st.sim.base.spkBundles = hst.base.spkBundles ∧ ValidPrincipals S hst.base.principals := by
  rcases hInv with ⟨stGhost, hSimEq, hInvL, -, -⟩
  have hBR := hInvL.1.1; have hValid := hInvL.1.2.2.2.2.2.2.2.2.1
  refine ⟨?_, ?_, hValid.1⟩
  · rw [hSimEq, clearAuthSecSign_base_principals, hBR.principals_eq]
    unfold erasePrincipalsOptFg clearPrincipalsTargetSign; simp only [↓reduceIte]
    congr 1; funext ⟨idx, e⟩; unfold clearTargetPrinSecSign
    by_cases h : (idx == k) = true <;> simp [h]
  · rw [hSimEq, clearAuthSecSign_base_spkBundles, hBR.spkBundles_eq]
    unfold eraseSpkBundlesFg
    have hV := hValid.2.1.1
    generalize hst.base.spkBundles = L at hV ⊢
    induction L with
    | nil => rfl
    | cons hd tl ih =>
      rcases hd with ⟨⟨k1, k2⟩, bE⟩
      have ⟨h1, h2⟩ := hV _ List.mem_cons_self
      have hLt : k1 * S.N_recv + k2 < S.N_spk_tot := by
        unfold Setup.N_spk_tot; have := Nat.mul_le_mul_right S.N_recv h1; nlinarith
      rw [List.map_cons, ih (fun e he => hV e (List.mem_cons_of_mem _ he))]
      unfold eraseSpkBundleEntryFg FgGapDh.spkBundleFlatIdxVal
      simp only [beq_eq_false_iff_ne.mpr (Nat.ne_of_lt hLt), Bool.false_eq_true, ↓reduceIte]

private theorem fgAuthSimInvSig1Key_prinLen (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (k : ℕ) (sk : Bytes) (hsk : sk.length = 32) (rem : ℕ)
    (hst : AuthFgCutoffState S) (st : FgAuth1KeySimState S)
    (hInv : FgAuthSimInvSig1Key S b P hP k sk hsk rem hst st) :
    st.sim.base.principals.length ≤ S.N_dh := by
  rcases fgAuthSimInvSig1Key_bases S b P hP k sk hsk rem hst st hInv with ⟨hP1, -, hV⟩
  rw [hP1, length_clearPrincipalsTargetSign]; unfold erasePrincipalsFg; rw [List.length_map]
  have hSub : hst.base.principals.map Prod.fst ⊆ List.range S.N_id := fun x hx => by
    rcases List.mem_map.mp hx with ⟨e, he, rfl⟩; exact List.mem_range.mpr (hV.1 e he)
  have hLen := (hV.2.subperm hSub).length_le
  simp only [List.length_map, List.length_range] at hLen; unfold Setup.N_dh; omega

private theorem fgAuthSimInvSig1Key_extB5 (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (k : ℕ) (sk : Bytes) (hsk : sk.length = 32) (rem : ℕ)
    (hst : AuthFgCutoffState S) (st : FgAuth1KeySimState S)
    (hInv : FgAuthSimInvSig1Key S b P hP k sk hsk rem hst st) (bundle : PreKeyBundleInput) :
    extractBundleForgeryB5 P k (P.sigPkGen sk) st.sim.base.principals st.sim.base.spkBundles bundle none =
      extractBundleForgeryB5 P k (P.sigPkGen sk) hst.base.principals hst.base.spkBundles bundle none := by
  rcases fgAuthSimInvSig1Key_bases S b P hP k sk hsk rem hst st hInv with ⟨hP1, hS1, -⟩
  unfold extractBundleForgeryB5; split_ifs
  · rw [hP1, hS1]; unfold extractBundleForgery
    rw [isHonestUncorruptedPeer_clearPrincipalsTargetSign, isHonestUncorruptedPeer_erasePrincipalsFg]
  · rfl

private theorem fgAuthSimInvSig1Key_ecKeys (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (k : ℕ) (sk : Bytes) (hsk : sk.length = 32) (rem : ℕ)
    (hst : AuthFgCutoffState S) (st : FgAuth1KeySimState S)
    (hInv : FgAuthSimInvSig1Key S b P hP k sk hsk rem hst st) :
    (∀ kv ∈ hst.base.principals, ∃ sk0, kv.2.ikAPk = P.x25519Base sk0) ∧
    (∀ kv ∈ hst.base.spkBundles, ∃ sk0, kv.2.spkPk = P.x25519Base sk0) ∧
    (∀ kv ∈ hst.base.advKeys, ∃ sk0, kv.2 = P.x25519Base sk0) := by
  rcases hInv with ⟨_, _, ⟨⟨_, _, hAdvEq, _, _, _, _, _, _, hPrins, hSpks, _, _⟩, _⟩, -, -⟩
  exact ⟨fun kv hkv => ⟨kv.2.secIKA0, (hPrins kv hkv).2.1⟩,
    fun kv hkv => ⟨kv.2.spkSk, (hSpks kv hkv).2.1⟩, fun kv hkv => ⟨kv.1, (hAdvEq.2.2 kv hkv).2⟩⟩

private theorem fgAuthSimInvSig1Key_signed (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (k : ℕ) (sk : Bytes) (hsk : sk.length = 32) (rem : ℕ)
    (hst : AuthFgCutoffState S) (st : FgAuth1KeySimState S)
    (hInv : FgAuthSimInvSig1Key S b P hP k sk hsk rem hst st) :
    ∀ m ∈ bundleSignedMessages k st.sim.base.spkBundles, m ∈ bundleSignedMessages k hst.base.spkBundles := by
  rcases fgAuthSimInvSig1Key_bases S b P hP k sk hsk rem hst st hInv with ⟨-, hS1, -⟩
  rw [hS1]; exact fun _ h => h

private theorem fgAuthStepCoupling_dh1_latched_sig (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (k : ℕ) (sk : Bytes) (hsk : sk.length = 32)
    (q : AuthQuery S) (rem : ℕ) (hst : AuthFgCutoffState S) (st : FgAuthSimState S)
    (hDeadU : deadAndUnlatchedDh1 k S.N_spk_tot hst = false)
    (hInvL : FgAuthSimInvDh1Latched S b P hP k S.N_spk_tot sk sk hsk hsk (rem + 1) hst st)
    (k1 : AuthResponse × AuthFgCutoffState S → ProbComp Bool)
    (k2 : AuthResponse × FgAuthSimState S → ProbComp Bool)
    (hCont : ∀ r hst' st', deadAndUnlatchedDh1 k S.N_spk_tot hst' = false →
      FgAuthSimInvDh1Latched S b P hP k S.N_spk_tot sk sk hsk hsk rem hst' st' →
      𝒟[k1 (r, hst')] {true} ≤ 𝒟[k2 (r, st')] {true})
    (hDeadCont : ∀ r hst', deadAndUnlatchedDh1 k S.N_spk_tot hst' = true → 𝒟[k1 (r, hst')] {true} = 0) :
    𝒟[(pqxdhAuthFgLatchedPreImpl true k S.N_spk_tot (some sk) (some sk) S P q).run hst >>= k1] {true} ≤
      𝒟[(fgAuthSimImpl P P.isValidDhTriple true k S.N_spk_tot S b.q_total
          (P.x25519Base sk) (P.x25519Base sk) q).run st >>= k2] {true} := by
  have hDead : deadAuthDh1 k hst = false := by
    unfold deadAndUnlatchedDh1 at hDeadU; rw [hInvL.2, Bool.not_false, Bool.and_true] at hDeadU; exact hDeadU
  cases q with
  | corruptIK u =>
    let latched' := latchDh1ForPrincipal S P u.val hst.base hst.advRoLog hst.respRecs hst.latchedDh1
    cases hL : latched'.contains (k, S.N_spk_tot) with
    | false =>
      refine fgAuthStepCoupling_dh1_of_bind_unlatched S b P hP k S.N_spk_tot sk sk hsk hsk
        (.corruptIK u) rem hst st latched' hL k1 k2 (le_of_eq (congrArg (fun m => 𝒟[m] {true}) (by
          unfold pqxdhAuthFgLatchedPreImpl pqxdhAuthFgLatchedImpl pqxdhAuthFgPreImpl pqxdhAuthFgImpl; simp; rfl)))
        hDead hInvL.1 hCont hDeadCont
    | true =>
      rcases (mem_latchDh1ForPrincipal_iff P u.val hst.base hst.advRoLog hst.respRecs hst.latchedDh1
          k S.N_spk_tot).mp (List.contains_iff_mem.mp hL) with ⟨_, hLt, _⟩ | hOld
      · exact absurd hLt (Nat.lt_irrefl _)
      · have h := hInvL.2; rw [List.contains_iff_mem.mpr hOld] at h; cases h
  | _ =>
    refine fgAuthStepCoupling_dh1_of_bind_unlatched S b P hP k S.N_spk_tot sk sk hsk hsk _ rem hst
      st hst.latchedDh1 hInvL.2 k1 k2 ?_ hDead hInvL.1 hCont hDeadCont
    refine evalDist_bind_true_mono_of_support _ _ _ (fun x hx => ?_)
    have hL := pqxdhAuthFgPreImpl_preserves_latchedDh1 true k S.N_spk_tot (some sk) (some sk) P _ hst x hx
    rw [show { x.2 with latchedDh1 := hst.latchedDh1 } = x.2 by rw [← hL]]

private theorem isTargetPrinCorrupted_false_of_invL (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (k : ℕ) (sk : Bytes) (hsk : sk.length = 32) (rem : ℕ)
    (hst : AuthFgCutoffState S) (st : FgAuthSimState S)
    (hDF : deadAndUnlatchedDh1 k S.N_spk_tot hst = false)
    (hInvL : FgAuthSimInvDh1Latched S b P hP k S.N_spk_tot sk sk hsk hsk rem hst st) :
    isTargetPrinCorrupted k st = false := by
  have hDead : deadAuthDh1 k hst = false := by
    unfold deadAndUnlatchedDh1 at hDF; rw [hInvL.2, Bool.not_false, Bool.and_true] at hDF; exact hDF
  unfold isTargetPrinCorrupted; unfold deadAuthDh1 at hDead
  rw [hInvL.1.1.principals_eq, show erasePrincipalsOptFg true k hst.base.principals =
    erasePrincipalsFg k hst.base.principals from rfl, find?_idx_erasePrincipalsFg]
  cases hF : hst.base.principals.find? (fun (u0, _) => u0 == k) with
  | none => rfl
  | some p => rcases p with ⟨_, _⟩; rw [hF] at hDead; simpa [erasePrincipalEntryFg_corrupted] using hDead

/-- Per-step coupling for the one-key bad-signature hop with invariant `FgAuthSimInvSig1Key`. -/
private theorem fgAuthStepCoupling_sig1Key (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (k : ℕ) (sk : Bytes) (hsk : sk.length = 32)
    (q : AuthQuery S) (rem : ℕ) (hst : AuthFgCutoffState S) (st : FgAuth1KeySimState S)
    (hDead : deadAuthDh1 k hst = false)
    (hInv : FgAuthSimInvSig1Key S b P hP k sk hsk (rem + 1) hst st)
    (k1 : AuthResponse × AuthFgCutoffState S → ProbComp Bool)
    (k2 : AuthResponse × FgAuth1KeySimState S → ProbComp Bool)
    (hCont : ∀ r hst' st', deadAuthDh1 k hst' = false →
      FgAuthSimInvSig1Key S b P hP k sk hsk rem hst' st' →
      𝒟[k1 (r, hst')] {true} ≤ 𝒟[k2 (r, st')] {true})
    (hDeadCont : ∀ r hst', deadAuthDh1 k hst' = true → 𝒟[k1 (r, hst')] {true} = 0) :
    𝒟[(pqxdhAuthFgLatchedPreImpl1Key true k S.N_spk_tot (some sk) none S P q).run hst >>= k1] {true} ≤
      𝒟[(fgAuth1KeySimImpl P sk P.isValidDhTriple true k S.N_spk_tot S b.q_total
          (P.sigPkGen sk) (P.sigPkGen sk) q).run st >>= k2] {true} := by
  have hOptV : pqxdhAuthFgLatchedPreImpl1Key true k S.N_spk_tot (some sk) none S P q =
      pqxdhAuthFgLatchedPreImpl1Key true k S.N_spk_tot (some sk) (some sk) S P q := by
    cases q with
    | genSPK u j =>
      have hLt : RoKem.spkBundleFlatIdx S u j < S.N_spk_tot := by
        unfold RoKem.spkBundleFlatIdx Setup.N_spk_tot
        have := Nat.mul_le_mul_right S.N_recv u.isLt; have := j.isLt; nlinarith
      unfold pqxdhAuthFgLatchedPreImpl1Key pqxdhAuthFgLatchedPreImpl pqxdhAuthFgPreImpl fgPreAuthGenSPK
      simp only [beq_eq_false_iff_ne.mpr (Nat.ne_of_lt hLt), Bool.false_eq_true, ↓reduceIte]
    | _ => rfl
  rw [hOptV, congrFun hP.toWellFormedPrimitivesδ.sigPkGen_eq_x25519Base sk]
  have hUnl : ∀ hst' st' rem', FgAuthSimInvSig1Key S b P hP k sk hsk rem' hst' st' →
      deadAndUnlatchedDh1 k S.N_spk_tot hst' = deadAuthDh1 k hst' := fun _ _ _ ⟨_, _, hIL, _, _⟩ => by
    unfold deadAndUnlatchedDh1; rw [hIL.2, Bool.not_false, Bool.and_true]
  have hDF : deadAndUnlatchedDh1 k S.N_spk_tot hst = false := by rw [hUnl hst st (rem + 1) hInv]; exact hDead
  have hCont' : ∀ r hst' st', deadAndUnlatchedDh1 k S.N_spk_tot hst' = false →
      FgAuthSimInvSig1Key S b P hP k sk hsk rem hst' st' →
      𝒟[k1 (r, hst')] {true} ≤ 𝒟[k2 (r, st')] {true} :=
    fun r hst' st' hDF' hI' => hCont r hst' st' (by rw [← hUnl hst' st' rem hI']; exact hDF') hI'
  have hDeadCont' : ∀ r hst', deadAndUnlatchedDh1 k S.N_spk_tot hst' = true →
      𝒟[k1 (r, hst')] {true} = 0 :=
    fun r hst' hDT' => hDeadCont r hst' (Bool.and_eq_true_iff.mp hDT').1
  rcases st with ⟨sim, sb⟩
  rcases hInv with ⟨stGhost, hSimEq, hInvL, hBudget, hSecEq⟩
  dsimp only at hSimEq hBudget; subst hSimEq
  have hNC := isTargetPrinCorrupted_false_of_invL S b P hP k sk hsk (rem + 1) hst stGhost hDF hInvL
  have hNC1 : isTargetPrinCorrupted k (clearAuthSecSign k stGhost) = false := by
    rw [isTargetPrinCorrupted_clearAuthSecSign, hNC]
  have hFilter : ∀ (hq : ∀ u, q ≠ .initPrin u),
      𝒟[(pqxdhAuthFgLatchedPreImpl1Key true k S.N_spk_tot (some sk) (some sk) S P q).run hst >>= k1] =
      𝒟[(pqxdhAuthFgLatchedPreImpl true k S.N_spk_tot (some sk) (some sk) S P q).run hst >>=
        open scoped Classical in fun p => if PreStepPreservesAuth1KeyAux hst p.2 then k1 p else pure false] := by
    intro hq
    rw [← pqxdhAuthFgLatchedPreImpl1Key_of_not_initPrin true k S.N_spk_tot (some sk) (some sk) P q hq]
    exact OracleComp.evalDist_bind_congr_of_support _ _ _ fun x hx => by
      simp only [pqxdhAuthFgLatchedPreImpl1Key_preserves_1KeyAux P k S.N_spk_tot sk sk q hq hst x hx, ↓reduceIte]
  have hDeleg : ∀ (hq : ∀ u, q ≠ .initPrin u),
      (fgAuthStepPure P P.isValidDhTriple true k S.N_spk_tot S b.q_total (P.x25519Base sk) (P.x25519Base sk) q
        (clearAuthSecSign k stGhost) =
      (fgAuthStepPure P P.isValidDhTriple true k S.N_spk_tot S b.q_total (P.x25519Base sk) (P.x25519Base sk) q stGhost >>=
        fun p => pure (p.1, clearAuthSecSign k p.2))) →
      ((fgAuth1KeySimImpl P sk P.isValidDhTriple true k S.N_spk_tot S b.q_total (P.x25519Base sk) (P.x25519Base sk) q).run
          ⟨clearAuthSecSign k stGhost, sb⟩ =
        (fgAuthStepPure P P.isValidDhTriple true k S.N_spk_tot S b.q_total (P.x25519Base sk) (P.x25519Base sk) q
          (clearAuthSecSign k stGhost) >>= fun p => pure (p.1, ⟨p.2, sb⟩))) →
      𝒟[(pqxdhAuthFgLatchedPreImpl1Key true k S.N_spk_tot (some sk) (some sk) S P q).run hst >>= k1] {true} ≤
      𝒟[(fgAuth1KeySimImpl P sk P.isValidDhTriple true k S.N_spk_tot S b.q_total
          (P.x25519Base sk) (P.x25519Base sk) q).run ⟨clearAuthSecSign k stGhost, sb⟩ >>= k2] {true} := by
    intro hq hClr hStep1
    have hSimR : (fgAuth1KeySimImpl P sk P.isValidDhTriple true k S.N_spk_tot S b.q_total
        (P.x25519Base sk) (P.x25519Base sk) q).run ⟨clearAuthSecSign k stGhost, sb⟩ =
        ((fgAuthSimImpl P P.isValidDhTriple true k S.N_spk_tot S b.q_total
          (P.x25519Base sk) (P.x25519Base sk) q).run stGhost >>=
          fun p => pure (p.1, ⟨clearAuthSecSign k p.2, sb⟩)) := by
      rw [hStep1, hClr, show (fgAuthSimImpl P P.isValidDhTriple true k S.N_spk_tot S b.q_total
        (P.x25519Base sk) (P.x25519Base sk) q).run stGhost =
        fgAuthStepPure P P.isValidDhTriple true k S.N_spk_tot S b.q_total (P.x25519Base sk)
          (P.x25519Base sk) q stGhost by unfold fgAuthSimImpl fgAuthStepHalt; simp [hNC]]
      simp only [bind_assoc, pure_bind]
    rw [hFilter hq, hSimR]; simp only [bind_assoc, pure_bind]
    refine fgAuthStepCoupling_dh1_latched_sig S b P hP k sk hsk q rem hst stGhost hDF hInvL _
      (fun p => k2 (p.1, ⟨clearAuthSecSign k p.2, sb⟩)) (fun r hst' stGhost' hDF' hGInv' => ?_)
      (fun r hst' hDF' => ?_)
    · dsimp only; split_ifs with hAux
      · exact hCont' r hst' ⟨clearAuthSecSign k stGhost', sb⟩ hDF'
          ⟨stGhost', rfl, hGInv', by dsimp only; have := hAux.2.1 k; omega, hAux.1 hSecEq⟩
      · simp
    · dsimp only; split_ifs with hAux <;> [exact hDeadCont' r hst' hDF'; simp]
  cases q with
  | initPrin u =>
    rcases hInvL with ⟨⟨hBaseRel, hRespEq, hAdvEq, hCache, hRootCache, hFgLen, hRootLen, hAdvLen,
      hValidEc, hPrins, hSpks, hOpks, hSess⟩, hLatch⟩
    have hAnyMap : ∀ (L : List (Nat × PrincipalEntry)),
        (L.map (fun (idx, e) => (idx, clearTargetPrinSecSign k idx e))).any (fun (idx, _) => idx == u.val) =
          L.any (fun (idx, _) => idx == u.val) := fun L => by
      induction L with | nil => rfl | cons hd tl ih => rcases hd with ⟨_, _⟩; simp [ih]
    have hPrinAnyEq : (clearAuthSecSign k stGhost).base.principals.any (fun (idx, _) => idx == u.val) =
        hst.base.principals.any (fun (idx, _) => idx == u.val) := by
      rw [clearAuthSecSign_base_principals, hAnyMap, hBaseRel.principals_eq]
      exact any_idx_erasePrincipalsFg k u.val hst.base.principals
    unfold pqxdhAuthFgLatchedPreImpl1Key liftAuthFgBase fgPreAuthInitPrin1Key
      fgAuth1KeySimImpl fgAuth1KeyStepHaltPure fgAuth1KeyStepPure fgAuthInitPrin1KeyPure
    simp only [StateT_run_mk, StateT.run_bind, StateT.run_get, Bool.true_and, hNC1,
      Bool.false_eq_true, ↓reduceIte, hPrinAnyEq, bind_assoc, pure_bind]
    cases hAny : hst.base.principals.any (fun (idx, _) => idx == u.val)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hConsStep : ∀ (sk0 : Bytes), sk0.length = 32 → ((u.val == k) = true → sk0 = sk) →
          let entry1 : PrincipalEntry :=
            { secIKA0 := sk0, ikAPk := P.x25519Base sk0,
              secIKAsign := sk0, ikSignPk := P.x25519Base sk0, corrupted := false }
          let entrySim : PrincipalEntry := if u.val == k then
            { secIKA0 := [], ikAPk := P.x25519Base sk, secIKAsign := [], ikSignPk := P.x25519Base sk, corrupted := false }
            else entry1
          𝒟[k1 (.initPrinResp (P.x25519Base sk0) (P.x25519Base sk0),
            { hst with base := { hst.base with principals := (u.val, entry1) :: hst.base.principals } })] {true} ≤
          𝒟[k2 (.initPrinResp (P.x25519Base sk0) (P.x25519Base sk0),
            ⟨{ clearAuthSecSign k stGhost with base :=
              { (clearAuthSecSign k stGhost).base with
                principals := (u.val, entrySim) :: (clearAuthSecSign k stGhost).base.principals } }, sb⟩)] {true} := by
        intro sk0 hSkLen hTgtSk entry1 entrySim
        let entryG : PrincipalEntry := if u.val == k then { entry1 with secIKA0 := [] } else entry1
        let stGhost' : FgAuthSimState S :=
          { stGhost with base := { stGhost.base with principals := (u.val, entryG) :: stGhost.base.principals } }
        refine hCont' _ _ _ ?_ ⟨stGhost', ?_, ⟨⟨⟨hBaseRel.secb_eq, ?_, hBaseRel.spkBundles_eq,
          hBaseRel.opkEntries_eq, hBaseRel.sessions_eq, hBaseRel.usedSendSessions_eq,
          hBaseRel.usedRecvOPK_eq, hBaseRel.usedRecvNoOPK_eq, hBaseRel.usedKyberTriples_eq⟩, hRespEq,
          hAdvEq, hCache, hRootCache, by dsimp only [stGhost']; omega, by dsimp only [stGhost']; omega,
          by dsimp only; omega, ⟨(validPrincipals_cons S u entry1 hst.base.principals hValidEc.1 hAny).1,
            hValidEc.2.1, hValidEc.2.2.1, hValidEc.2.2.2⟩,
          fun kv hkv => by rcases List.mem_cons.mp hkv with rfl | hMem; exact ⟨hSkLen, rfl, hTgtSk⟩; exact hPrins kv hMem,
          hSpks, hOpks, hSess⟩, hLatch⟩, hBudget,
          fun kv hkv => by rcases List.mem_cons.mp hkv with rfl | hMem <;> [rfl; exact hSecEq kv hMem]⟩
        · unfold deadAndUnlatchedDh1 deadAuthDh1 at hDF ⊢; dsimp only [List.find?]
          by_cases hT : (u.val == k) = true
          · rw [hT]; rfl
          · rw [Bool.eq_false_iff.mpr hT]; exact hDF
        · dsimp only [stGhost', entrySim, entryG, entry1]
          by_cases hT : (u.val == k) = true
          · simp [clearAuthSecSign, clearAuthSecSignBase, clearTargetPrinSecSign, beq_iff_eq.mp hT, hTgtSk hT]
          · simp [clearAuthSecSign, clearAuthSecSignBase, clearTargetPrinSecSign, beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr hT)]
        · dsimp only [stGhost', entryG, entry1]; rw [hBaseRel.principals_eq]; unfold erasePrincipalsOptFg
          by_cases hT : (u.val == k) = true
          · simp [erasePrincipalsFg, erasePrincipalEntryFg, beq_iff_eq.mp hT]
          · have hF := Bool.eq_false_iff.mpr hT
            simp [erasePrincipalsFg, erasePrincipalEntryFg, hF, beq_eq_false_iff_ne.mp hF]
      by_cases hTgt : (u.val == k) = true
      · simp only [hTgt, ↓reduceIte, StateT.run_bind, StateT.run_monadLift, monadLift_self,
          StateT.run_set, StateT.run_pure, bind_assoc, pure_bind, evalDist_sampleScalar32_const]
        simpa [hTgt] using hConsStep sk hsk (fun _ => rfl)
      · have hTgtF := Bool.eq_false_iff.mpr hTgt
        simp only [hTgtF, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
          monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]
        refine evalDist_bind_true_mono_of_support sampleScalar32 _ _ fun sk0 hSk0 => ?_
        simpa [hTgtF] using hConsStep sk0 (length_of_mem_support_sampleScalar32 hSk0)
          (fun h => by rw [hTgtF] at h; cases h)
    · simp only [↓reduceIte, StateT.run_pure, pure_bind]
      exact hCont' _ hst _ hDF ⟨stGhost, rfl, ⟨⟨hBaseRel, hRespEq, hAdvEq, hCache, hRootCache,
        by omega, by omega, by omega, hValidEc, hPrins, hSpks, hOpks, hSess⟩, hLatch⟩, hBudget, hSecEq⟩
  | corruptIK u =>
    by_cases hT : (u.val == k) = true
    · rw [hFilter (fun _ h => by cases h)]
      have hGe : 𝒟[(fgAuthSimImpl P P.isValidDhTriple true k S.N_spk_tot S b.q_total
              (P.x25519Base sk) (P.x25519Base sk) (.corruptIK u)).run stGhost >>=
            fun p => if isTargetPrinCorrupted k p.2 then (pure false : ProbComp Bool)
              else k2 (p.1, ⟨clearAuthSecSign k p.2, sb⟩)] {true} ≤
          𝒟[(fgAuth1KeySimImpl P sk P.isValidDhTriple true k S.N_spk_tot S b.q_total
              (P.x25519Base sk) (P.x25519Base sk) (.corruptIK u)).run ⟨clearAuthSecSign k stGhost, sb⟩ >>= k2] {true} := by
        rw [show (fgAuth1KeySimImpl P sk P.isValidDhTriple true k S.N_spk_tot S b.q_total
            (P.x25519Base sk) (P.x25519Base sk) (.corruptIK u)).run ⟨clearAuthSecSign k stGhost, sb⟩ =
            (fgAuthStepPure P P.isValidDhTriple true k S.N_spk_tot S b.q_total (P.x25519Base sk)
              (P.x25519Base sk) (.corruptIK u) (clearAuthSecSign k stGhost) >>= fun p => pure (p.1, ⟨p.2, sb⟩)) by
            unfold fgAuth1KeySimImpl fgAuth1KeyStepHaltPure fgAuth1KeyStepPure; simp [hNC1],
          show (fgAuthSimImpl P P.isValidDhTriple true k S.N_spk_tot S b.q_total
            (P.x25519Base sk) (P.x25519Base sk) (.corruptIK u)).run stGhost =
            fgAuthStepPure P P.isValidDhTriple true k S.N_spk_tot S b.q_total (P.x25519Base sk)
              (P.x25519Base sk) (.corruptIK u) stGhost by unfold fgAuthSimImpl fgAuthStepHalt; simp [hNC]]
        cases hF : stGhost.base.principals.find? (fun (idx, _) => idx == u.val) with
        | none =>
          have hFc : (clearAuthSecSign k stGhost).base.principals.find? (fun (idx, _) => idx == u.val) = none := by
            rw [clearAuthSecSign_base_principals, find?_idx_map_clearTargetPrinSecSign, hF]; rfl
          unfold fgAuthStepPure; dsimp only; rw [hFc, hF]; simp [hNC]
        | some p =>
          rcases p with ⟨u0, entry⟩
          have hFc : (clearAuthSecSign k stGhost).base.principals.find? (fun (idx, _) => idx == u.val) =
              some (u0, clearTargetPrinSecSign k u0 entry) := by
            rw [clearAuthSecSign_base_principals, find?_idx_map_clearTargetPrinSecSign, hF]; rfl
          unfold fgAuthStepPure; dsimp only; rw [hFc, hF]; simp only [pure_bind]
          rw [ite_eq_left (isTargetPrinCorrupted_map_corrupted_eq_true_of_eq k u.val hT stGhost u0 entry hF)]; simp
      refine le_trans ?_ hGe
      refine fgAuthStepCoupling_dh1_latched_sig S b P hP k sk hsk _ rem hst stGhost hDF hInvL _ _
        (fun r hst' stGhost' hDF' hGInv' => ?_) (fun r hst' hDF' => ?_)
      · dsimp only
        rw [isTargetPrinCorrupted_false_of_invL S b P hP k sk hsk rem hst' stGhost' hDF' hGInv']
        simp only [Bool.false_eq_true, ↓reduceIte]
        split_ifs with hAux
        · exact hCont' r hst' ⟨clearAuthSecSign k stGhost', sb⟩ hDF'
            ⟨stGhost', rfl, hGInv', by dsimp only; have := hAux.2.1 k; omega, hAux.1 hSecEq⟩
        · simp
      · dsimp only; split_ifs with hAux <;> [exact hDeadCont' r hst' hDF'; simp]
    · have hNe := Bool.eq_false_iff.mpr hT
      refine hDeleg (fun _ h => by cases h) ?_ (by
        unfold fgAuth1KeySimImpl fgAuth1KeyStepHaltPure fgAuth1KeyStepPure; simp [hNC1])
      dsimp only [fgAuthStepPure]
      simp only [clearAuthSecSign_base_principals, find?_idx_map_clearTargetPrinSecSign]
      cases hF : stGhost.base.principals.find? (fun (idx, _) => idx == u.val) with
      | none => dsimp only [Option.map]; simp only [pure_bind]
      | some p =>
        rcases p with ⟨u0, entry⟩; dsimp only [Option.map]; simp only [pure_bind]
        have hu0 : u0 = u.val := beq_iff_eq.mp (List.find?_some (p := fun (x : Nat × PrincipalEntry) => x.1 == u.val) hF)
        rw [show clearTargetPrinSecSign k u0 entry = entry by unfold clearTargetPrinSecSign; simp [hu0, hNe]]
        have hMap :
            (stGhost.base.principals.map (fun (idx, e) => (idx, clearTargetPrinSecSign k idx e))).map
              (fun (idx, e) => if idx == u.val then (idx, { e with corrupted := true }) else (idx, e)) =
            (stGhost.base.principals.map (fun (idx, e) =>
              if idx == u.val then (idx, { e with corrupted := true }) else (idx, e))).map
              (fun (idx, e) => (idx, clearTargetPrinSecSign k idx e)) := by
          rw [List.map_map, List.map_map]; congr 1; funext ⟨idx, e⟩
          dsimp only [Function.comp_def]; unfold clearTargetPrinSecSign
          by_cases h1 : (idx == u.val) = true <;> by_cases h2 : (idx == k) = true <;> simp [h1, h2]
        simp only [clearAuthSecSign, clearAuthSecSignBase, hMap]
  | genSPK u j =>
    by_cases hT : (u.val == k) = true
    · have huEq : u.val = k := beq_iff_eq.mp hT
      rcases hInvL.1 with ⟨hBR, -, -, -, -, -, -, -, hValid, hPrins, -⟩
      have hA0 : stGhost.base.spkBundles.any (fun x => x.1 == (u.val, j.val)) =
          hst.base.spkBundles.any (fun (kk, _) => kk == (u.val, j.val)) := by
        rw [hBR.spkBundles_eq]; exact any_idx_eraseSpkBundlesFg S S.N_spk_tot _ _
      have hGenRun :
          (fgAuth1KeySimImpl P sk P.isValidDhTriple true k S.N_spk_tot S b.q_total
              (P.x25519Base sk) (P.x25519Base sk) (.genSPK u j)).run ⟨clearAuthSecSign k stGhost, sb⟩ =
          ((fgAuthSimImpl P P.isValidDhTriple true k S.N_spk_tot S b.q_total
              (P.x25519Base sk) (P.x25519Base sk) (.genSPK u j)).run stGhost >>= fun p =>
            pure (p.1, FgAuth1KeySimState.mk (clearAuthSecSign k p.2)
              (sb - (if stGhost.base.spkBundles.any (fun x => x.1 == (u.val, j.val)) then 0
                else if p.2.base.spkBundles.any (fun x => x.1 == (u.val, j.val)) then 1 else 0)))) := by
        rw [show (fgAuthSimImpl P P.isValidDhTriple true k S.N_spk_tot S b.q_total
            (P.x25519Base sk) (P.x25519Base sk) (.genSPK u j)).run stGhost =
            fgAuthStepPure P P.isValidDhTriple true k S.N_spk_tot S b.q_total (P.x25519Base sk)
              (P.x25519Base sk) (.genSPK u j) stGhost by unfold fgAuthSimImpl fgAuthStepHalt; simp [hNC]]
        unfold fgAuth1KeySimImpl fgAuth1KeyStepHaltPure fgAuth1KeyStepPure fgAuthGenSPK1KeyPure
        simp only [StateT_run_mk, hNC1, Bool.false_eq_true, ↓reduceIte, Bool.true_and,
          hT, clearAuthSecSign_base_spkBundles, clearAuthSecSign_base_principals,
          find?_idx_map_clearTargetPrinSecSign]
        unfold fgAuthStepPure
        cases hAny : stGhost.base.spkBundles.any (fun (kk, _) => kk == (u.val, j.val))
        · have hLen := bundleSignedMessages_length_add_two_le S u j
            { spkSk := [], spkPk := [], spkSig := [], pqspkSk := [], pqspkPk := [], pqspkSig := [] }
            hst.base.spkBundles hValid.2.1 (hA0 ▸ hAny)
          rw [huEq] at hLen
          have hAny' : (stGhost.base.spkBundles.any fun x => x.1 == (u.val, j.val)) = false := hAny
          simp only [Bool.false_eq_true, ↓reduceIte, hAny']
          cases hF : stGhost.base.principals.find? (fun (idx, _) => idx == u.val) with
          | none => simp [hAny']
          | some p =>
            rcases p with ⟨u0, e⟩
            have hS : e.secIKAsign = sk := by
              rw [hBR.principals_eq] at hF
              simp only [erasePrincipalsOptFg, ↓reduceIte, find?_idx_erasePrincipalsFg] at hF
              cases hFP : hst.base.principals.find? (fun (idx, _) => idx == u.val) with
              | none => rw [hFP] at hF; cases hF
              | some q0 =>
                rcases q0 with ⟨u1, e1⟩; rw [hFP] at hF
                simp only [Option.map, Option.some.injEq, Prod.mk.injEq] at hF; rcases hF with ⟨rfl, rfl⟩
                have hMem := List.mem_of_find?_eq_some hFP
                have hu1 : u1 = u.val := beq_iff_eq.mp (List.find?_some (p := fun x : Nat × PrincipalEntry => x.1 == u.val) hFP)
                rw [erasePrincipalEntryFg_secIKAsign, hSecEq _ hMem]
                exact (hPrins _ hMem).2.2 (by dsimp only; rw [hu1]; exact hT)
            have hsb : (sb == 0) = false := by simp; omega
            dsimp only [Option.map]
            simp only [hsb, Bool.false_eq_true, ↓reduceIte, sampleKemKeyGen, bind_assoc, pure_bind, hS,
              clearTargetPrinSecSign_ikAPk, fgGapDh_spkBundleFlatIdx_eq, hAny', List.any_cons,
              beq_self_eq_true, Bool.true_or]; rfl
        · have hAny' : (stGhost.base.spkBundles.any fun x => x.1 == (u.val, j.val)) = true := hAny
          simp [hAny']
      rw [hFilter (fun _ h => by cases h), hGenRun]; simp only [bind_assoc, pure_bind]
      refine fgAuthStepCoupling_dh1_latched_sig S b P hP k sk hsk _ rem hst stGhost hDF hInvL _ _
        (fun r hst' stGhost' hDF' hGInv' => ?_) (fun r hst' hDF' => ?_)
      · dsimp only; by_cases hAux : PreStepPreservesAuth1KeyAux hst hst'
        · simp only [hAux, ↓reduceIte]
          refine hCont' r hst' _ hDF' ⟨stGhost', rfl, hGInv', ?_, hAux.1 hSecEq⟩
          dsimp only
          have hA1 : stGhost'.base.spkBundles.any (fun x => x.1 == (u.val, j.val)) =
              hst'.base.spkBundles.any (fun (kk, _) => kk == (u.val, j.val)) := by
            rw [hGInv'.1.1.spkBundles_eq]; exact any_idx_eraseSpkBundlesFg S S.N_spk_tot _ _
          have hMono := hAux.2.1 k
          split_ifs with h1 h2
          · omega
          · have h2' := hAux.2.2 u.val j.val (Bool.eq_false_iff.mpr (hA0 ▸ h1)) (hA1 ▸ h2)
            rw [huEq] at h2'; omega
          · omega
        · simp [hAux]
      · dsimp only; split_ifs with hAux <;> [exact hDeadCont' r hst' hDF'; simp]
    · have hNe := Bool.eq_false_iff.mpr hT
      refine hDeleg (fun _ h => by cases h) ?_ (by
        unfold fgAuth1KeySimImpl fgAuth1KeyStepHaltPure fgAuth1KeyStepPure fgAuthGenSPK1KeyPure
        simp [hNe, hNC1])
      dsimp only [fgAuthStepPure]
      simp only [clearAuthSecSign_base_spkBundles, clearAuthSecSign_base_principals,
        find?_idx_map_clearTargetPrinSecSign]
      by_cases hAny : (stGhost.base.spkBundles.any (fun (kk, _) => kk == (u.val, j.val))) = true
      · simp only [hAny, ↓reduceIte, pure_bind]
      · simp only [hAny, Bool.false_eq_true, ↓reduceIte]
        cases hF : stGhost.base.principals.find? (fun (idx, _) => idx == u.val) with
        | none => dsimp only [Option.map]; simp only [pure_bind]
        | some p =>
          rcases p with ⟨u0, uEntry⟩; dsimp only [Option.map]
          have hu0 : u0 = u.val := beq_iff_eq.mp (List.find?_some (p := fun (x : Nat × PrincipalEntry) => x.1 == u.val) hF)
          rw [show clearTargetPrinSecSign k u0 uEntry = uEntry by unfold clearTargetPrinSecSign; simp [hu0, hNe]]
          simp only [bind_assoc, pure_bind]; rfl
  | _ =>
    exact hDeleg (fun _ h => by cases h)
      (fgAuthStepPure_clearAuthSecSign P P.isValidDhTriple true k S.N_spk_tot k S b.q_total
        (P.x25519Base sk) (P.x25519Base sk) _ rfl stGhost)
      (by unfold fgAuth1KeySimImpl fgAuth1KeyStepHaltPure fgAuth1KeyStepPure; simp [hNC1])

/-! ## Per-principal coupling induction (`authSig1KeyPerKBound_holds`) -/

private noncomputable def sigAuth1KeyWinBool {S : Setup} {α : Type} (P : Primitives) (sk : Bytes)
    (res : (α × SigAuth1KeySimState S) × List Bytes) : Bool :=
  let (mStar, sigStar) := res.1.2.forgery.getD ([], [])
  P.sigVerify (P.sigPkGen sk) mStar sigStar && decide (mStar ∉ res.2)

private noncomputable def sigAuth1KeySimVal {S : Setup} {α : Type} (P : Primitives) (sk : Bytes)
    (maxLen : ℕ) (oa : OracleComp (unifSpec + authSpec S) α) (st : SigAuth1KeySimState S)
    (msgs : List Bytes) : ENNReal :=
  𝒟[(simulateQ (gapSigEufCmaFullImpl P P.isValidDhTriple sk)
      (runWithGdhSignStep (sigAuth1KeyStep S maxLen) oa st)).run msgs >>=
    fun res => pure (sigAuth1KeyWinBool P sk res)] {true}

private def SigAuth1KeyRel (S : Setup) (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P)
    (b : QueryBudget) (k : ℕ) (sk : Bytes) (hsk : sk.length = 32) (rem : ℕ)
    (s : AuthState S) (st : SigAuth1KeySimState S)
    (l : List Bytes) : Prop :=
  (authSigLens S).Safe P k s ∨
  (st.forgery = none ∧ st.targetParty = k ∧ st.targetPk = P.sigPkGen sk ∧
    authSigGood1Key S P k sk s ∧ s.hasWonAuth = false ∧
    (∃ hst : AuthFgCutoffState S, hst.base = s ∧ FgAuthSimInvSig1Key S b P hP k sk hsk rem hst st.fg) ∧
    (∀ m ∈ l, m ∈ bundleSignedMessages k s.spkBundles))

private theorem deadAuthDh1_eq_false_of_good (S : Setup) (P : Primitives) (k : ℕ) (sk : Bytes)
    (hst : AuthFgCutoffState S) (hG : authSigGood1Key S P k sk hst.base) :
    deadAuthDh1 k hst = false := by
  unfold deadAuthDh1
  cases hF : hst.base.principals.find? (fun (u, _) => u == k) with
  | none => rfl
  | some ue =>
    rcases ue with ⟨u, e⟩
    have hu : u = k := by simpa using List.find?_some hF
    subst hu; exact (hG.2.1 e (List.mem_of_find?_eq_some hF)).2.2

private theorem sigAuth1Key_step_delegate (S : Setup) (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P)
    (b : QueryBudget) (k : ℕ) (sk : Bytes) (hsk : sk.length = 32)
    (q : AuthQuery S) (rem : ℕ) (hst : AuthFgCutoffState S) (st : SigAuth1KeySimState S)
    (l : List Bytes)
    (hFg : st.forgery = none) (hParty : st.targetParty = k) (hPk : st.targetPk = P.sigPkGen sk)
    (hG : authSigGood1Key S P k sk hst.base) (hWon : hst.base.hasWonAuth = false)
    (hInv : FgAuthSimInvSig1Key S b P hP k sk hsk (rem + 1) hst st.fg)
    (hl : ∀ m ∈ l, m ∈ bundleSignedMessages k hst.base.spkBundles)
    (hStep : ∀ x ∈ support ((pqxdhAuthSigPreImpl1Key k (some sk) S P q).run hst.base),
      authSigGood1Key S P k sk x.2 ∨ (authSigLens S).Safe P k x.2)
    (Kr : AuthResponse × AuthState S → ProbComp Bool)
    (K2 : (AuthResponse × SigAuth1KeySimState S) × List Bytes → ProbComp Bool)
    (hSafe : ∀ r s', (authSigLens S).Safe P k s' → 𝒟[Kr (r, s')] {true} = 0)
    (hWonC : ∀ r s', s'.hasWonAuth = true → authSigGood1Key S P k sk s' → 𝒟[Kr (r, s')] {true} = 0)
    (hAnti : ∀ y l1 l2, (∀ m ∈ l1, m ∈ l2) → 𝒟[K2 (y, l2)] {true} ≤ 𝒟[K2 (y, l1)] {true})
    (hCont : ∀ r s' st' l', SigAuth1KeyRel S P hP b k sk hsk rem s' st' l' →
      𝒟[Kr (r, s')] {true} ≤ 𝒟[K2 ((r, st'), l')] {true}) :
    𝒟[(pqxdhAuthSigPreImpl1Key k (some sk) S P q).run hst.base >>= Kr] {true} ≤
      𝒟[(simulateQ (gapSigEufCmaFullImpl P P.isValidDhTriple sk)
          (sigAuth1KeyDelegate S b.q_total q st)).run l >>= K2] {true} := by
  obtain ⟨fg0, tp, tpk, forg⟩ := st
  dsimp only at hFg hParty hPk hInv ⊢; subst forg tp tpk
  let guardK : AuthResponse × AuthState S → ProbComp Bool :=
    open scoped Classical in fun x =>
      if (authSigGood1Key S P k sk x.2 ∨ (authSigLens S).Safe P k x.2) ∧
          x.2.hasWonAuth = false ∧ (∀ m ∈ l, m ∈ bundleSignedMessages k x.2.spkBundles) then
        Kr x
      else pure false
  have hA : 𝒟[(pqxdhAuthSigPreImpl1Key k (some sk) S P q).run hst.base >>= Kr] {true} ≤
      𝒟[(pqxdhAuthSigPreImpl1Key k (some sk) S P q).run hst.base >>=
        fun x => guardK (x.1, clearAuthWon x.2)] {true} := by
    refine evalDist_bind_true_mono_of_support _ _ _ (fun ⟨r, s'⟩ hx => ?_)
    cases hW : s'.hasWonAuth with
    | true =>
      rcases hStep (r, s') hx with hG' | hS'
      · rw [hWonC r s' hW hG']; exact zero_le
      · rw [hSafe r s' hS']; exact zero_le
    | false =>
      have hMono := bundleSignedMessages_mono_authSigPre1Key S P k (some sk) q hst.base (r, s') hx
      dsimp only [guardK]
      rw [clearAuthWon_of_hasWonAuth_false s' hW,
        ite_eq_left ⟨hStep (r, s') hx, hW, fun m hm => hMono m (hl m hm)⟩]
  have hB : 𝒟[(pqxdhAuthSigPreImpl1Key k (some sk) S P q).run hst.base >>=
        fun x => guardK (x.1, clearAuthWon x.2)] {true} =
      𝒟[(pqxdhAuthFgLatchedPreImpl1Key true k S.N_spk_tot (some sk) none S P q).run hst >>=
        fun y => guardK (y.1, y.2.base)] {true} := by
    have h2 := congrArg (fun m => 𝒟[m >>= guardK] {true})
      (map_clearAuthWon_authSigPre1Key_eq_fgPre_opt S P hP k (some sk) q hst hWon)
    simpa only [bind_map_left, Prod.map, id_eq] using h2
  let K2' : AuthResponse × FgAuth1KeySimState S → ProbComp Bool := fun p =>
    K2 ((p.1, { fg := p.2, targetParty := k, targetPk := P.sigPkGen sk, forgery := none }),
      bundleSignedMessages k p.2.sim.base.spkBundles ++ l)
  have hDelMap : sigAuth1KeyDelegate S b.q_total q
      { fg := fg0, targetParty := k, targetPk := P.sigPkGen sk, forgery := none } =
      (fun p => (p.1, { fg := p.2, targetParty := k, targetPk := P.sigPkGen sk, forgery := none })) <$>
        fgAuth1KeyStepHalt true k S.N_spk_tot S b.q_total (P.sigPkGen sk) (P.sigPkGen sk) q fg0 := by
    unfold sigAuth1KeyDelegate; rw [map_eq_bind_pure_comp]; rfl
  have hR : 𝒟[(fgAuth1KeySimImpl P sk P.isValidDhTriple true k S.N_spk_tot S b.q_total
        (P.sigPkGen sk) (P.sigPkGen sk) q).run fg0 >>= K2'] {true} ≤
      𝒟[(simulateQ (gapSigEufCmaFullImpl P P.isValidDhTriple sk)
          (sigAuth1KeyDelegate S b.q_total q
            { fg := fg0, targetParty := k, targetPk := P.sigPkGen sk, forgery := none })).run l >>= K2] {true} := by
    rw [hDelMap, simulateQ_map, StateT.run_map, simulateQ_gapSigEufCmaFullImpl_run_append,
      bind_map_left, bind_map_left]
    have hE : (fgAuth1KeySimImpl P sk P.isValidDhTriple true k S.N_spk_tot S b.q_total
        (P.sigPkGen sk) (P.sigPkGen sk) q).run fg0 =
        Prod.fst <$> (simulateQ (gapSigEufCmaFullImpl P P.isValidDhTriple sk)
          (fgAuth1KeyStepHalt true k S.N_spk_tot S b.q_total (P.sigPkGen sk) (P.sigPkGen sk) q fg0)).run [] := by
      rw [fst_simulateQ_gapSigEufCmaFullImpl_run, simulateQ_gapDhWithSignFullImpl_fgAuth1KeyStepHalt]; rfl
    rw [hE, bind_map_left]
    refine evalDist_bind_true_mono_of_support _ _ _ (fun x hx => hAnti _ _ _ fun m hm => ?_)
    rcases List.mem_append.mp hm with h | h
    · exact List.mem_append_left _
        (log_subset_of_mem_support_fgAuth1KeyStepHalt P _ sk k S.N_spk_tot S b.q_total _ _ q fg0 x hx m h)
    · exact List.mem_append_right _ h
  refine le_trans hA (hB.symm ▸ le_trans ?_ hR)
  refine fgAuthStepCoupling_sig1Key S b P hP k sk hsk q rem hst fg0
    (deadAuthDh1_eq_false_of_good S P k sk hst hG) hInv
    (fun y => guardK (y.1, y.2.base)) K2' (fun r hst' st' _ hInv' => ?_) (fun r hst' hDead => ?_)
  · dsimp only [guardK]; split_ifs with hg
    · rcases hg with ⟨hG' | hS', hW', hl'⟩
      · refine hCont r hst'.base { fg := st', targetParty := k, targetPk := P.sigPkGen sk, forgery := none } _
          (Or.inr ⟨rfl, rfl, rfl, hG', hW', ⟨hst', rfl, hInv'⟩, fun m hm => ?_⟩)
        rcases List.mem_append.mp hm with h | h
        · exact fgAuthSimInvSig1Key_signed S b P hP k sk hsk rem hst' st' hInv' m h
        · exact hl' m h
      · rw [hSafe r hst'.base hS']; exact zero_le
    · simp
  · dsimp only [guardK]; split_ifs with hg
    · rcases hg with ⟨hG' | hS', _, _⟩
      · rw [deadAuthDh1_eq_false_of_good S P k sk hst' hG'] at hDead; cases hDead
      · exact hSafe r hst'.base hS'
    · simp

/-- Per-principal one-key `Auth` bad-signature bound (`G0.1 → G1`). -/
theorem authSig1KeyPerKBound_holds (S : Setup) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b)
    (k : ℕ) : authSig1KeyPerKBound S P b A k := by
  have hNoOpkEq :
      (runAuthWithProvFrozen1Key (checkBundleProvenanceNoOpk P) S P A.1 >>= fun (_, _, finalSt) =>
        pure (hasBadSigAuthAt S P k finalSt)) =
      (runAuthWithProvFrozen1Key (checkBundleProvenanceExact P) S P A.1 >>= fun (_, _, finalSt) =>
        pure (hasBadSigAuthAt S P k finalSt)) := by
    rw [runAuthWithProvFrozen1Key_eq_map S P eraseOpkTriples
          (checkBundleProvenanceNoOpk P) (checkBundleProvenanceExact P)
          (checkBundleProvenanceNoOpk_eq_eraseOpk_exact P) A.1, bind_map_left]
    refine bind_congr (fun ⟨_, _, st⟩ => ?_)
    dsimp only; unfold hasBadSigAuthAt SigGameLens.badAt; dsimp only [authSigLens]
    have hbp : badPeersAuth (mapAuthSessions (fun s =>
        let (s', o', p') := eraseOpkTriples (s.spkHonest, s.opkHonest, s.pqspkHonest)
        { s with spkHonest := s', opkHonest := o', pqspkHonest := p' }) st) = badPeersAuth st := by
      unfold badPeersAuth mapAuthSessions; dsimp only; rw [List.filter_map, List.map_map]; rfl
    rw [hbp]; rfl
  unfold authSig1KeyPerKBound
  rw [hNoOpkEq, evalDist_authSigPerK_lhs_eq_preSample S P hP k A.1 (hasBadSigAuthAt S P k),
    gapSigEufCmaExp_eq_fullImpl]
  unfold sigReductionAuth1KeyAt sigReductionAuth1KeyRunAt; dsimp only
  refine evalDist_bind_true_mono_of_support sampleScalar32 _ _ (fun sk hSk => ?_)
  have hsk := length_of_mem_support_sampleScalar32 hSk
  have hUnifRun : ∀ {α : Type} (n : ℕ) (kont : Fin (n + 1) → OracleComp GdhSignSimSpec α) (msgs : List Bytes),
      (simulateQ (gapSigEufCmaFullImpl P P.isValidDhTriple sk)
        (liftM (OracleSpec.query (spec := GdhSignSimSpec) (Sum.inl (Sum.inl n))) >>= kont)).run msgs =
      (liftM (unifSpec.query n) >>= fun u =>
        (simulateQ (gapSigEufCmaFullImpl P P.isValidDhTriple sk) (kont u)).run msgs) := fun _ _ _ => by
    simp [gapSigEufCmaFullImpl, primBaseImpl, QueryImpl.liftTarget, simulateQ_bind, StateT.run_bind,
      StateT.run_monadLift]
  have hWonGe : ∀ {α : Type} (oa : OracleComp (unifSpec + authSpec S) α) (st : SigAuth1KeySimState S)
      (msgs : List Bytes) (mStar sigStar : Bytes),
      st.forgery = some (mStar, sigStar) → P.sigVerify (P.sigPkGen sk) mStar sigStar = true →
      mStar ∉ msgs → 1 ≤ sigAuth1KeySimVal P sk b.q_total oa st msgs := by
    intro α oa st msgs mStar sigStar hfg hver hnm
    unfold sigAuth1KeySimVal
    induction oa using OracleComp.inductionOn generalizing st msgs with
    | pure _ => simp [StateT.run_pure, sigAuth1KeyWinBool, hfg, hver, hnm]
    | query_bind q kont ih =>
      cases q with
      | inl n =>
        rw [runWithGdhSignStep_query_inl, hUnifRun, bind_assoc]
        calc (1 : ENNReal) = 𝒟[liftM (unifSpec.query n) >>= fun _ => pure true] {true} := by
                rw [OracleComp.evalDist_bind_const]; simp
          _ ≤ _ := evalDist_bind_true_mono_of_support _ _ _ fun u _ => by simpa using ih u st msgs hfg hnm
      | inr gq =>
        rw [runWithGdhSignStep_query_inr, show sigAuth1KeyStep S b.q_total gq st = pure (.noneResp, st) by
          unfold sigAuth1KeyStep; simp [hfg], pure_bind]
        exact ih .noneResp st msgs hfg hnm
  have hAnti : ∀ {α : Type} (oa : OracleComp (unifSpec + authSpec S) α) (st : SigAuth1KeySimState S)
      (l1 l2 : List Bytes), (∀ m ∈ l1, m ∈ l2) →
      sigAuth1KeySimVal P sk b.q_total oa st l2 ≤ sigAuth1KeySimVal P sk b.q_total oa st l1 := by
    intro α oa st l1 l2 hsub; unfold sigAuth1KeySimVal
    rw [simulateQ_gapSigEufCmaFullImpl_run_append P _ sk _ l1,
      simulateQ_gapSigEufCmaFullImpl_run_append P _ sk _ l2, bind_map_left, bind_map_left]
    refine evalDist_bind_true_mono_of_support _ _ _ (fun x _ => ?_)
    cases hb : sigAuth1KeyWinBool P sk (x.1, x.2 ++ l2)
    · simp
    · unfold sigAuth1KeyWinBool at hb ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.mem_append, not_or] at hb ⊢
      simp [hb.1, hb.2.1, show (x.1.2.forgery.getD ([], [])).1 ∉ l1 from fun h => hb.2.2 (hsub _ h)]
  have hWonZero : ∀ {α : Type} (oa : OracleComp (unifSpec + authSpec S) α) (st : AuthState S),
      st.hasWonAuth = true → authSigGood1Key S P k sk st →
      𝒟[(simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
            (StateT (AuthState S) ProbComp) + pqxdhAuthSigPreImpl1Key k (some sk) S P) oa).run st >>=
        fun (_, s) => pure (hasBadSigAuthAt S P k s)] {true} = 0 := by
    intro α oa st hWon hG
    induction oa using OracleComp.inductionOn with
    | pure _ => simp [StateT.run_pure, hasBadSigAuthAt_eq_false_of_good S P k sk st hG]
    | query_bind q kont ih =>
      cases q with
      | inl _ =>
        simp only [FgGapDh.simulateQ_run_query_inl, bind_assoc]
        exact FgGapDh.evalDist_bind_true_eq_zero_of_support _ _ (fun u _ => ih u)
      | inr gq =>
        simp only [FgGapDh.simulateQ_run_query_inr, bind_assoc]
        refine FgGapDh.evalDist_bind_true_eq_zero_of_support _ _ (fun y hy => ?_)
        have hy' : y ∈ support ((pqxdhAuthSigPreImpl1Key k (some sk) S P gq).run st) := hy
        rw [pqxdhAuthSigPreImpl1Key_run_of_won k (some sk) S P gq st hWon] at hy'
        simp only [support_pure, Set.mem_singleton_iff] at hy'; subst hy'; exact ih _
  have hUnifS : ∀ {α : Type} (mx : ProbComp α) (l : List Bytes),
      (simulateQ (gapSigEufCmaFullImpl P P.isValidDhTriple sk) (unifGdhSign mx)).run l = (fun a => (a, l)) <$> mx :=
    fun mx l => by rw [unifGdhSign_eq_unifSigDdh, simulateQ_unifSigDdh_run]
  simp only [simulateQ_bind, StateT.run_bind, hUnifS, simulateQ_pure, StateT.run_pure,
    map_eq_bind_pure_comp, bind_assoc, pure_bind]
  refine evalDist_bind_true_mono_of_support ($ᵗ Bool) _ _ (fun secb _ => ?_)
  have hInd : ∀ {α : Type} (oa : OracleComp (unifSpec + authSpec S) α) (rem : ℕ)
      (hQb : IsQueryBoundP oa (fun q : ℕ ⊕ AuthQuery S => isGameQuery q = true) rem)
      (s : AuthState S) (st : SigAuth1KeySimState S) (l : List Bytes)
      (hRel : SigAuth1KeyRel S P hP b k sk hsk rem s st l),
      𝒟[(simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
            (StateT (AuthState S) ProbComp) + pqxdhAuthSigPreImpl1Key k (some sk) S P) oa).run s >>=
        fun (_, s') => pure (hasBadSigAuthAt S P k s')] {true} ≤
        sigAuth1KeySimVal P sk b.q_total oa st l := by
    intro α oa rem hQb s st l hRel
    unfold sigAuth1KeySimVal
    induction oa using OracleComp.inductionOn generalizing rem s st l with
    | pure _ =>
      rcases hRel with hS | ⟨_, _, _, hG, _⟩
      · simp [StateT.run_pure, hasBadSigAuthAt, (authSigLens S).safe_badAt_eq_false P k s hS]
      · simp [StateT.run_pure, hasBadSigAuthAt_eq_false_of_good S P k sk s hG]
    | query_bind q kont ih =>
      rw [isQueryBoundP_query_bind_iff] at hQb
      cases q with
      | inl _ =>
        rcases hQb with ⟨_, h_cont⟩
        simp only [isGameQuery, Bool.false_eq_true, ↓reduceIte] at h_cont
        rw [runWithGdhSignStep_query_inl, hUnifRun]
        simp only [FgGapDh.simulateQ_run_query_inl, bind_assoc]
        exact evalDist_bind_true_mono_of_support _ _ _ fun u _ => ih u rem (h_cont u) s st l hRel
      | inr gq =>
        rcases hRel with hS | ⟨hFg, hParty, hPk, hG, hWon, ⟨hst, hBase, hInv⟩, hl⟩
        · rw [evalDist_authSigPre1Key_safe_eq_zero S P k (some sk) _ s hS]; exact zero_le
        rcases hQb with ⟨h_abs | h_pos, h_cont⟩
        · exact absurd rfl h_abs
        cases rem with
        | zero => omega
        | succ rem' =>
          simp only [isGameQuery, ↓reduceIte, Nat.add_sub_cancel] at h_cont; subst hBase
          rw [FgGapDh.simulateQ_run_query_inr, runWithGdhSignStep_query_inr]
          simp only [simulateQ_bind, StateT.run_bind, bind_assoc]
          have hSendCase : ∀ (bundle : PreKeyBundleInput)
              (hq : sigAuth1KeyStep S b.q_total gq st = sigAuth1KeySend S b.q_total gq bundle st)
              (hGoodN : extractBundleForgeryB5 P k (P.sigPkGen sk) hst.base.principals hst.base.spkBundles
                  bundle none = none →
                ∀ x ∈ support ((pqxdhAuthSigPreImpl1Key k (some sk) S P gq).run hst.base),
                  authSigGood1Key S P k sk x.2),
              𝒟[(pqxdhAuthSigPreImpl1Key k (some sk) S P gq).run hst.base >>= fun y =>
                (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
                  (StateT (AuthState S) ProbComp) + pqxdhAuthSigPreImpl1Key k (some sk) S P)
                  (kont y.1)).run y.2 >>= fun (_, s') => pure (hasBadSigAuthAt S P k s')] {true} ≤
              𝒟[(simulateQ (gapSigEufCmaFullImpl P P.isValidDhTriple sk)
                  (sigAuth1KeyStep S b.q_total gq st)).run l >>= fun z =>
                (simulateQ (gapSigEufCmaFullImpl P P.isValidDhTriple sk)
                  (runWithGdhSignStep (sigAuth1KeyStep S b.q_total) (kont z.1.1) z.1.2)).run z.2 >>=
                fun res => pure (sigAuth1KeyWinBool P sk res)] {true} := by
            intro bundle hq hGoodN; rw [hq]
            have hPrin := fgAuthSimInvSig1Key_prinLen S b P hP k sk hsk _ _ _ hInv
            have hExt := fgAuthSimInvSig1Key_extB5 S b P hP k sk hsk _ _ _ hInv bundle
            obtain ⟨fg0, tp, tpk, forg⟩ := st
            dsimp only at hFg hParty hPk hInv hPrin hExt ⊢; subst forg tp tpk
            unfold sigAuth1KeySend
            simp only [simulateQ_bind, StateT.run_bind, simulateQ_embedPrim_sigDdh_run,
              simulateQ_extractBundleForgeryPrimB5 S P k (P.sigPkGen sk) _ _ bundle none hPrin,
              hExt, map_pure, pure_bind]
            cases hE : extractBundleForgeryB5 P k (P.sigPkGen sk) hst.base.principals hst.base.spkBundles bundle none with
            | some ms =>
              rcases ms with ⟨mStar, sigStar⟩
              simp only [Option.isSome_some, ↓reduceIte, simulateQ_pure, StateT.run_pure, pure_bind]
              have hValid := extractBundleForgeryB5_valid_euf_cma P k (P.sigPkGen sk)
                hst.base.principals hst.base.spkBundles bundle hE
              exact le_trans MeasureTheory.prob_le_one
                (hWonGe (kont .noneResp) _ l mStar sigStar rfl hValid.2.1 (fun hm => hValid.2.2 (hl mStar hm)))
            | none =>
              simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
              exact sigAuth1Key_step_delegate S P hP b k sk hsk gq rem' hst
                { fg := fg0, targetParty := k, targetPk := P.sigPkGen sk, forgery := none } l rfl rfl rfl
                hG hWon hInv hl (fun x hx => Or.inl (hGoodN hE x hx)) _ _
                (fun r s' hS => evalDist_authSigPre1Key_safe_eq_zero S P k (some sk) (kont r) s' hS)
                (fun r s' hW hG' => hWonZero (kont r) s' hW hG')
                (fun y l1 l2 h => hAnti (kont y.1) y.2 l1 l2 h)
                (fun r s' st' l' hR => ih r rem' (h_cont r) s' st' l' hR)
          cases gq with
          | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
            exact hSendCase bundle (by unfold sigAuth1KeyStep; simp [hFg]) (fun hE x hx => by
              rcases mem_support_authSigPre1Key k (some sk) S P _ hst.base x hx with h | ⟨_, h, _⟩ | ⟨_, hx'⟩
              · exact h ▸ hG
              · cases h
              · exact authSigGood1Key_of_initPostAuthB5 S P hP k sk bundle hst.base x.2 hG
                  (fgAuthSimInvSig1Key_ecKeys S b P hP k sk hsk _ _ _ hInv) hE
                  (pqxdhAuthWithProvImpl_send_pres_b5 S P _ bundle hst.base
                    (by first | exact Or.inl ⟨u, i, m0, m1, rfl⟩ | exact Or.inr ⟨u, i, m0, m1, rfl⟩) x hx'))
          | _ =>
            have hStepD : ∀ q' : AuthQuery S, (∀ u i b m0 m1, q' ≠ .sendOPK u i b m0 m1) →
                (∀ u i b m0 m1, q' ≠ .sendNoOPK u i b m0 m1) →
                sigAuth1KeyStep S b.q_total q' st = sigAuth1KeyDelegate S b.q_total q' st := fun q' h1 h2 => by
              cases q' with
              | sendOPK u i b m0 m1 => exact absurd rfl (h1 u i b m0 m1)
              | sendNoOPK u i b m0 m1 => exact absurd rfl (h2 u i b m0 m1)
              | _ => unfold sigAuth1KeyStep; simp only [hFg, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
            rw [hStepD _ (fun _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)]
            exact sigAuth1Key_step_delegate S P hP b k sk hsk _ rem' hst st l hFg hParty hPk hG hWon
              hInv hl (authSigGood1Key_step_of_not_send S P hP k sk _ (fun _ _ _ _ _ h => by cases h)
                (fun _ _ _ _ _ h => by cases h) hst.base hG) _ _
              (fun r s' hS => evalDist_authSigPre1Key_safe_eq_zero S P k (some sk) (kont r) s' hS)
              (fun r s' hW hG' => hWonZero (kont r) s' hW hG')
              (fun y l1 l2 h => hAnti (kont y.1) y.2 l1 l2 h)
              (fun r s' st' l' hR => ih r rem' (h_cont r) s' st' l' hR)
  exact hInd A.1.run b.q_total (QueryBounded.auth_total A.2) (AuthState.empty S secb)
    (SigAuth1KeySimState.empty S secb k (P.sigPkGen sk)) []
    (Or.inr ⟨rfl, rfl, rfl,
      ⟨⟨fun _ h => False.elim (List.not_mem_nil h), List.nodup_nil⟩,
        fun _ h => False.elim (List.not_mem_nil h), fun _ h => False.elim (List.not_mem_nil h)⟩,
      rfl, ⟨AuthFgCutoffState.empty S secb, rfl, fgAuthSimInvSig1Key_empty S b P hP k sk hsk secb⟩,
      fun _ h => False.elim (List.not_mem_nil h)⟩)

end Proofs.SignalPqxdh.Security
