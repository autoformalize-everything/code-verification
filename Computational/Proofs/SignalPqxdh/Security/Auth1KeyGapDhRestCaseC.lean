/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyGapDhIdPre -- proof-setup: allow-public-import
import VCVio.EvalDist.Monad.Basic
import VCVio.OracleComp.EvalDist.Measure
import Computational.Proofs.SignalPqxdh.Security.Collisions
import Computational.Proofs.SignalPqxdh.Security.FgGapDhE
import Computational.Proofs.SpecLemmas.SignalPqxdh.Game

/-!
# One-key `Auth` Case C (`DH3`) `GapDhWithSign` bound

**Checked by Lean.** Unlatches `runAuthFgLatchedSim1Key` to `runAuthFgSim1Key`, pre-samples the
target SPK and initiator ephemeral scalars, and bounds the per-index Case C (`DH3`) bad event by
`GapDhWithSignReal` against `fgAuth1KeyGapDhAdvAt false sIdx bIdx`.
-/

public section

set_option autoImplicit false

open SignalPqxdh SignalPqxdh.Security
open OracleSpec OracleComp
open scoped ENNReal
open MeasureTheory
open Proofs.SignalPqxdh.Security.FgGapDh

namespace Proofs.SignalPqxdh.Security

/-! ## Unlatching, pre-sampling, and dead-flag preservation for Case C (`DH3`) -/

private def runAuthFgSim1Key (S : Setup) (P : Primitives) (A : AuthAdversary S) :
    ProbComp (Bool × Bool × AuthFgCutoffState S) := do
  let secb ← $ᵗ Bool
  let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (StateT (AuthFgCutoffState S) ProbComp) + pqxdhAuthFgImpl1Key S P
  let (b', finalHst) ← (simulateQ impl A.run).run (AuthFgCutoffState.empty S secb)
  return (secb, b', finalHst)

private def pqxdhAuthFgPreImpl1KeyDh3 (targetIdx targetSpkIdx : ℕ)
    (optUsk optVsk : Option Bytes) (S : Setup) (P : Primitives) :
    QueryImpl (authSpec S) (StateT (AuthFgCutoffState S) ProbComp)
  | .initPrin u => liftAuthFgBase (pqxdhAuthImpl1Key S P (.initPrin u))
  | q => pqxdhAuthFgPreImpl false targetIdx targetSpkIdx optUsk optVsk S P q

private theorem pqxdhAuthFgPreImpl1KeyDh3_preserves_hasFired {S : Setup}
    (targetIdx targetSpkIdx : ℕ) (optUsk optVsk : Option Bytes) (P : Primitives)
    (q : AuthQuery S) (hst : AuthFgCutoffState S) (x : AuthResponse × AuthFgCutoffState S)
    (hx : x ∈ support ((pqxdhAuthFgPreImpl1KeyDh3 targetIdx targetSpkIdx optUsk optVsk S P q).run hst)) :
    (∀ bIdx, hasFiredAuthSpk S bIdx hst → hasFiredAuthSpk S bIdx x.2) ∧
    (∀ uIdx, hasFiredAuthPrin S uIdx hst → hasFiredAuthPrin S uIdx x.2) ∧
    (∀ sIdx, hasFiredAuthSess S sIdx hst → hasFiredAuthSess S sIdx x.2) := by
  cases q with
  | initPrin u => exact fgPreAuthInitPrin1Key_preserves_hasFired false 0 none P u hst x hx
  | _ => exact pqxdhAuthFgPreImpl_preserves_hasFired false targetIdx targetSpkIdx optUsk optVsk P _ hst x hx

private theorem evalDist_runAuthFgSim1Key_eq_preSample_dh3 {S : Setup}
    (sIdx bIdx : ℕ) (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P) (A : AuthAdversary S)
    (obs : Bool × Bool × AuthFgCutoffState S → ProbComp Bool) :
    let fullPre (uSk vSk : Bytes) := (QueryImpl.ofLift unifSpec ProbComp).liftTarget
        (StateT (AuthFgCutoffState S) ProbComp) +
      pqxdhAuthFgPreImpl1KeyDh3 sIdx bIdx (some uSk) (some vSk) S P
    𝒟[do
        let uSk ← sampleScalar32
        let vSk ← sampleScalar32
        let secb ← $ᵗ Bool
        let (b', finalHst) ← (simulateQ (fullPre uSk vSk) A.run).run (AuthFgCutoffState.empty S secb)
        obs (secb, b', finalHst)] =
    𝒟[runAuthFgSim1Key S P A >>= obs] := by
  intro fullPre
  unfold runAuthFgSim1Key; simp only [bind_assoc]
  rw [OracleComp.evalDist_bind_congr_of_support sampleScalar32 _ _ (fun _ _ =>
      OracleComp.evalDist_bind_bind_swap sampleScalar32 ($ᵗ Bool) _),
    OracleComp.evalDist_bind_bind_swap sampleScalar32 ($ᵗ Bool) _]
  refine OracleComp.evalDist_bind_congr_of_support ($ᵗ Bool) _ _ (fun secb _ => ?_)
  have hV : ∀ uSk,
      𝒟[sampleScalar32 >>= fun vSk =>
        (simulateQ (fullPre uSk vSk) A.run).run (AuthFgCutoffState.empty S secb) >>= fun x =>
          obs (secb, x.1, x.2)] =
      𝒟[(simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
          (StateT (AuthFgCutoffState S) ProbComp) +
        pqxdhAuthFgPreImpl1KeyDh3 sIdx bIdx (some uSk) none S P) A.run).run
          (AuthFgCutoffState.empty S secb) >>= fun x => obs (secb, x.1, x.2)] := fun uSk => by
    have hGenNoSlot : ∀ (u : Fin S.N_id) (j : Fin S.N_recv) (s : AuthFgCutoffState S) (vSk : Bytes),
        (RoKem.spkBundleFlatIdx S u j == bIdx) = false →
        (pqxdhAuthFgPreImpl1KeyDh3 sIdx bIdx (some uSk) (some vSk) S P (.genSPK u j)).run s =
        (pqxdhAuthFgPreImpl1KeyDh3 sIdx bIdx (some uSk) none S P (.genSPK u j)).run s :=
      fun u j s vSk hSlot => by
        unfold pqxdhAuthFgPreImpl1KeyDh3 pqxdhAuthFgPreImpl
        simp only [liftAuthFgHybrid_liftAuthBase_eq]
        unfold fgPreAuthGenSPK liftAuthFgBase
        simp only [StateT_run_mk, StateT.run_bind, StateT.run_get, pure_bind]
        cases s.base.spkBundles.any (fun (k, _) => k == (u.val, j.val))
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases s.base.principals.find? (fun (idx, _) => idx == u.val) with
          | none => rfl | some p => rcases p with ⟨_, _⟩; simp [hSlot]
        · rfl
    refine evalDist_simulateQ_preSample_slot_eq sampleScalar32 (hasFiredAuthSpk S bIdx)
      (pqxdhAuthFgPreImpl1KeyDh3 sIdx bIdx (some uSk) none S P)
      (fun vSk => pqxdhAuthFgPreImpl1KeyDh3 sIdx bIdx (some uSk) (some vSk) S P)
      (fun q s hFired => ⟨?_, fun x hx =>
        (pqxdhAuthFgPreImpl1KeyDh3_preserves_hasFired sIdx bIdx (some uSk) none P q s x hx).1 bIdx hFired⟩)
      (fun q s _ => ?_) A.run (AuthFgCutoffState.empty S secb) (fun x => obs (secb, x.1, x.2))
    · intro vSk; cases q with
      | genSPK u j =>
        by_cases hSlot : (RoKem.spkBundleFlatIdx S u j == bIdx) = true
        · unfold pqxdhAuthFgPreImpl1KeyDh3 pqxdhAuthFgPreImpl
          simp only [liftAuthFgHybrid_liftAuthBase_eq]
          unfold fgPreAuthGenSPK liftAuthFgBase
          simp [StateT.run_bind, StateT.run_get, pure_bind,
            spkBundles_any_of_hasFiredAuthSpk S bIdx s hFired u j hSlot]
        · exact hGenNoSlot u j s vSk (Bool.eq_false_iff.mpr hSlot)
      | _ => rfl
    · cases q with
      | genSPK u j =>
        by_cases hSlot : (RoKem.spkBundleFlatIdx S u j == bIdx) = true
        · unfold pqxdhAuthFgPreImpl1KeyDh3 pqxdhAuthFgPreImpl
          simp only [liftAuthFgHybrid_liftAuthBase_eq]
          unfold fgPreAuthGenSPK liftAuthFgBase
          simp only [StateT_run_mk, StateT.run_bind, StateT.run_get, pure_bind]
          cases s.base.spkBundles.any (fun (k, _) => k == (u.val, j.val))
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases s.base.principals.find? (fun (idx, _) => idx == u.val) with
            | none => exact Or.inl (fun _ => rfl)
            | some p =>
              rcases p with ⟨_, _⟩; dsimp only
              refine Or.inr ⟨fun obs' => by
                simp only [hSlot, ↓reduceIte, StateT.run_bind, StateT.run_pure, StateT.run_monadLift,
                  monadLift_self, StateT.run_set, pure_bind, bind_assoc],
                fun vSk x hx => by
                  simp only [hSlot, ↓reduceIte, StateT.run_bind, StateT.run_pure, StateT.run_monadLift,
                    monadLift_self, StateT.run_set, pure_bind, bind_assoc, MonadAttach.mem_support_bind,
                    support_pure, Set.mem_singleton_iff] at hx
                  rcases hx with ⟨_, _, _, _, _, _, hEq⟩
                  exact ⟨u, j, beq_iff_eq.mp hSlot, by rw [(Prod.mk.inj hEq).2]; simp⟩⟩
          · exact Or.inl (fun _ => rfl)
        · exact Or.inl (fun vSk => hGenNoSlot u j s vSk (Bool.eq_false_iff.mpr hSlot))
      | _ => exact Or.inl (fun _ => rfl)
  rw [OracleComp.evalDist_bind_congr_of_support sampleScalar32 _ _ (fun uSk _ => hV uSk)]
  have hU :
      𝒟[sampleScalar32 >>= fun uSk =>
        (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
          (StateT (AuthFgCutoffState S) ProbComp) +
        pqxdhAuthFgPreImpl1KeyDh3 sIdx bIdx (some uSk) none S P) A.run).run
          (AuthFgCutoffState.empty S secb) >>= fun x => obs (secb, x.1, x.2)] =
      𝒟[(simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
          (StateT (AuthFgCutoffState S) ProbComp) +
        pqxdhAuthFgPreImpl1KeyDh3 sIdx bIdx none none S P) A.run).run
          (AuthFgCutoffState.empty S secb) >>= fun x => obs (secb, x.1, x.2)] := by
    refine evalDist_simulateQ_preSample_slot_eq_c0 sampleScalar32 sampleAuthSendCoins
      (hasFiredAuthSess S sIdx)
      (pqxdhAuthFgPreImpl1KeyDh3 sIdx bIdx none none S P)
      (fun uSk => pqxdhAuthFgPreImpl1KeyDh3 sIdx bIdx (some uSk) none S P)
      (fun q s hFired => ⟨?_, fun x hx =>
        (pqxdhAuthFgPreImpl1KeyDh3_preserves_hasFired sIdx bIdx none none P q s x hx).2.2 sIdx hFired⟩)
      (fun q s _ => ?_) A.run (AuthFgCutoffState.empty S secb) (fun x => obs (secb, x.1, x.2))
    · intro uSk; cases q with
      | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
        unfold pqxdhAuthFgPreImpl1KeyDh3 pqxdhAuthFgPreImpl liftAuthFgHybrid
        simp only [StateT_run_mk, StateT.run_bind, StateT.run_get, pure_bind]
        split_ifs
        · rfl
        · rw [fgPreAuthSendHybrid_eq_of_hasFiredAuthSess sIdx uSk P _
            (by first | exact Nat.lt_of_lt_of_le (initSessionSlotIdx_sendOPK_lt u i) (Nat.le_add_right _ _)
                      | exact initSessionSlotIdx_sendNoOPK_lt u i) u bundle m0 m1 s hFired]
      | _ => rfl
    · have hSendC0 : ∀ (cond : Bool) (sid : SessionId S) (u : Fin S.N_id)
          (bundle : PreKeyBundleInput) (m0 m1 : Bytes),
          let run (optU : Option Bytes) := (liftAuthFgHybrid (do
            let hst ← get; let _ := hst.base; if cond then return .noneResp
            fgPreAuthSendHybrid .g3 true false sIdx optU S P sid u bundle m0 m1)).run s
          (∀ uSk, run (some uSk) = run none) ∨
          ∃ fPre : Bytes → Bytes × Bytes × Bytes → ProbComp (AuthResponse × AuthFgCutoffState S),
            (∀ uSk, run (some uSk) = sampleAuthSendCoins >>= fPre uSk) ∧
            (∀ obs' : AuthResponse × AuthFgCutoffState S → ProbComp Bool, 𝒟[run none >>= obs'] =
              𝒟[sampleAuthSendCoins >>= fun coins => sampleScalar32 >>= fun uSk => fPre uSk coins >>= obs']) ∧
            ∀ coins, (∃ x0, ∀ uSk, fPre uSk coins = pure x0) ∨
              ∀ uSk, ∀ x ∈ support (fPre uSk coins), hasFiredAuthSess S sIdx x.2 :=
        fun cond sid u bundle m0 m1 => by
          by_cases hOpt : cond = true
          · exact Or.inl (fun _ => by unfold liftAuthFgHybrid; simp [hOpt])
          · dsimp only
            simp_rw [show ∀ optU, (liftAuthFgHybrid (do
                let hst ← get; let _ := hst.base; if cond then return .noneResp
                fgPreAuthSendHybrid .g3 true false sIdx optU S P sid u bundle m0 m1)).run s =
              (liftAuthFgHybrid (fgPreAuthSendHybrid .g3 true false sIdx optU S P
                sid u bundle m0 m1)).run s from fun _ => by unfold liftAuthFgHybrid; simp [hOpt]]
            exact fgPreAuthSend_before_c0 sIdx P hP sid u bundle m0 m1 s
      cases q with
      | sendOPK u i bundle m0 m1 => exact hSendC0 bundle.opkB?.isNone (.sendOPK u i) u bundle m0 m1
      | sendNoOPK u i bundle m0 m1 => exact hSendC0 bundle.opkB?.isSome (.sendNoOPK u i) u bundle m0 m1
      | _ => exact Or.inl (fun _ => rfl)
  rw [hU]
  have hNone : pqxdhAuthFgPreImpl1KeyDh3 sIdx bIdx none none S P = pqxdhAuthFgImpl1Key S P := by
    funext q; cases q with
    | initPrin _ => rfl
    | _ => simpa [pqxdhAuthFgPreImpl1KeyDh3, pqxdhAuthFgImpl1Key] using
        congrFun (pqxdhAuthFgPreImpl_none_none_eq (S := S) false sIdx bIdx P) _
  rw [hNone]; simp only [pure_bind]

private theorem pqxdhAuthFgPreImpl1KeyDh3_preserves_deadAuthDh3 {S : Setup} (P : Primitives)
    (sIdx bIdx : ℕ) (hsIdx : sIdx < S.N_send_tot) (uSk vSk : Bytes)
    (q : AuthQuery S) (hst : AuthFgCutoffState S)
    (hDead : deadAuthDh3 P sIdx bIdx (P.x25519Base vSk) hst = true) :
    ∀ x ∈ support ((pqxdhAuthFgPreImpl1KeyDh3 sIdx bIdx (some uSk) (some vSk) S P q).run hst),
      deadAuthDh3 P sIdx bIdx (P.x25519Base vSk) x.2 = true := by
  cases q with
  | initPrin u =>
    intro x hx
    rcases mem_support_liftAuthFgBase _ hst x hx with ⟨hb, _⟩
    unfold pqxdhAuthImpl1Key at hb; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hb
    revert hb
    cases hst.base.principals.any (fun (idx, _) => idx == u.val)
    · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
        monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind,
        MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff]
      rintro ⟨_, _, hEq⟩; have hB := (Prod.mk.inj hEq).2
      rw [AuthDh3.deadAuthDh3_eq_of_spk_sess P sIdx bIdx _ (hst1 := hst) (hst2 := x.2)
        (by rw [hB]) (by rw [hB]) (by rw [hB])]; exact hDead
    · simp only [↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff]
      intro hEq; have hB := (Prod.mk.inj hEq).2
      rw [AuthDh3.deadAuthDh3_eq_of_spk_sess P sIdx bIdx _ (hst1 := hst) (hst2 := x.2)
        (by rw [hB]) (by rw [hB]) (by rw [hB])]; exact hDead
  | _ => exact pqxdhAuthFgPreImpl_preserves_deadAuthDh3 P sIdx bIdx hsIdx uSk vSk _ hst hDead

/-! ## Case C step coupling and `GapDhWithSign` bound -/

private theorem fgAuth1KeyStepCoupling_dh3 (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (sIdx bIdx : ℕ)
    (uSk vSk : Bytes) (huSk : uSk.length = 32) (hvSk : vSk.length = 32)
    (q : AuthQuery S) (rem : ℕ) (hst : AuthFgCutoffState S) (st : FgAuth1KeySimState S)
    (hDead : deadAuthDh3 P sIdx bIdx (P.x25519Base vSk) hst = false)
    (hInv : AuthDh3.FgAuthSimInvDh3 S b P hP sIdx bIdx uSk vSk huSk hvSk (rem + 1) hst st.sim)
    (k1 : AuthResponse × AuthFgCutoffState S → ProbComp Bool)
    (k2 : AuthResponse × FgAuth1KeySimState S → ProbComp Bool)
    (hCont : ∀ r hst' st', deadAuthDh3 P sIdx bIdx (P.x25519Base vSk) hst' = false →
      AuthDh3.FgAuthSimInvDh3 S b P hP sIdx bIdx uSk vSk huSk hvSk rem hst' st'.sim →
      𝒟[k1 (r, hst')] {true} ≤ 𝒟[k2 (r, st')] {true})
    (hDeadCont : ∀ r hst', deadAuthDh3 P sIdx bIdx (P.x25519Base vSk) hst' = true →
      𝒟[k1 (r, hst')] {true} = 0) :
    𝒟[(pqxdhAuthFgPreImpl1KeyDh3 sIdx bIdx (some uSk) (some vSk) S P q).run hst >>= k1] {true} ≤
      𝒟[(fgAuth1KeySimImpl P uSk P.isValidDhTriple false sIdx bIdx S b.q_total
          (P.x25519Base uSk) (P.x25519Base vSk) q).run st >>= k2] {true} := by
  have hInitOrNe : (∃ u, q = .initPrin u) ∨ (∀ u, q ≠ .initPrin u) := by
    cases q with | initPrin u => exact Or.inl ⟨u, rfl⟩ | _ => exact Or.inr (fun _ h => by cases h)
  rcases hInitOrNe with ⟨u, rfl⟩ | hNe
  · have hInv0 := hInv
    rcases hInv with ⟨hBaseRel, hRespEq, hAdvEq, hCache, hRootCache, hFgLen, hRootLen, hAdvLen,
      hValidEc, hSpkV, hPrins, hSpks, hOpks, hSess⟩
    have hPrinEq : st.sim.base.principals = hst.base.principals := hBaseRel.principals_eq
    unfold pqxdhAuthFgPreImpl1KeyDh3 liftAuthFgBase pqxdhAuthImpl1Key fgAuth1KeySimImpl
      fgAuth1KeyStepHaltPure fgAuth1KeyStepPure fgAuthInitPrin1KeyPure
    simp only [StateT_run_mk, StateT.run_bind, StateT.run_get, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, hPrinEq, bind_assoc, pure_bind]
    cases hAny : hst.base.principals.any (fun (idx, _) => idx == u.val)
    · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
        monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]
      refine evalDist_bind_true_mono_of_support sampleScalar32 _ _ (fun sk hSk => ?_)
      let entry : PrincipalEntry := {
        secIKA0 := sk, ikAPk := P.x25519Base sk,
        secIKAsign := sk, ikSignPk := P.x25519Base sk, corrupted := false }
      apply hCont (.initPrinResp entry.ikAPk entry.ikSignPk)
      · rw [AuthDh3.deadAuthDh3_eq_of_spk_sess P sIdx bIdx _ rfl rfl rfl]; exact hDead
      · refine ⟨⟨hBaseRel.secb_eq, by dsimp [erasePrincipalsOptFg], hBaseRel.spkBundles_eq,
          hBaseRel.opkEntries_eq, hBaseRel.sessions_eq, hBaseRel.usedSendSessions_eq,
          hBaseRel.usedRecvOPK_eq, hBaseRel.usedRecvNoOPK_eq, hBaseRel.usedKyberTriples_eq⟩,
          hRespEq, hAdvEq, hCache, hRootCache, by dsimp; omega, by dsimp; omega, by dsimp; omega,
          ⟨(validPrincipals_cons S u entry hst.base.principals hValidEc.1 hAny).1, hValidEc.2.1,
            hValidEc.2.2.1, hValidEc.2.2.2⟩, hSpkV, ?_, hSpks, hOpks, hSess⟩
        intro kv hkv; rcases List.mem_cons.mp hkv with rfl | hMem
        · exact ⟨length_of_mem_support_sampleScalar32 hSk, rfl⟩
        · exact hPrins kv hMem
    · simp only [↓reduceIte, StateT.run_pure, pure_bind]
      exact AuthDh3.fgAuthStepCoupling_dh3_unchanged S b P hP sIdx bIdx uSk vSk huSk hvSk rem hst
        st.sim hDead hInv0 .noneResp k1 (fun p => k2 (p.1, { st with sim := p.2 }))
        (fun r hst' sim' hDF' hInv' => hCont r hst' { st with sim := sim' } hDF' hInv')
  · have hPreEq : pqxdhAuthFgPreImpl1KeyDh3 sIdx bIdx (some uSk) (some vSk) S P q =
        pqxdhAuthFgPreImpl false sIdx bIdx (some uSk) (some vSk) S P q := by
      cases q <;> first | rfl | exact absurd rfl (hNe _)
    have hSimEq : (fgAuth1KeySimImpl P uSk P.isValidDhTriple false sIdx bIdx S b.q_total
        (P.x25519Base uSk) (P.x25519Base vSk) q).run st =
        ((fgAuthSimImpl P P.isValidDhTriple false sIdx bIdx S b.q_total
          (P.x25519Base uSk) (P.x25519Base vSk) q).run st.sim >>=
          fun p => pure (p.1, { st with sim := p.2 })) := by
      cases q with
      | initPrin u => exact absurd rfl (hNe u)
      | genSPK _ _ =>
        unfold fgAuth1KeySimImpl fgAuth1KeyStepHaltPure fgAuth1KeyStepPure fgAuthGenSPK1KeyPure
          fgAuthSimImpl; simp
      | _ => unfold fgAuth1KeySimImpl fgAuth1KeyStepHaltPure fgAuth1KeyStepPure fgAuthSimImpl; simp
    rw [hPreEq, hSimEq]; simp only [bind_assoc, pure_bind]
    exact AuthDh3.fgAuthStepCoupling_dh3 S b P hP sIdx bIdx uSk vSk huSk hvSk q rem hst st.sim
      hDead hInv k1 (fun p => k2 (p.1, { st with sim := p.2 }))
      (fun r hst' sim' hDF' hInv' => hCont r hst' { st with sim := sim' } hDF' hInv')
      hDeadCont

/-- Bounds `badAuthFgDh3At` in `runAuthFgLatchedSim1Key` by the `GapDhWithSign` advantage of
`fgAuth1KeyGapDhAdvAt false sIdx bIdx`. -/
theorem prob_badAuthFgDh3At_1Key_le_gapDhWithSign (S : Setup) (b : QueryBudget)
    (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P) (A : BoundedAdv (AuthAdversary S) b)
    (sIdx : ℕ) (hsIdx : sIdx ∈ Finset.range S.N_send_tot)
    (bIdx : ℕ) (_hbIdx : bIdx ∈ Finset.range S.N_spk_tot) :
    (𝒟[runAuthFgLatchedSim1Key S P A.1 >>= fun x =>
        pure (badAuthFgDh3At P b.q_ro sIdx bIdx x.2.2.base x.2.2.advRoLog
          x.2.2.respRecs)] {true}).toReal ≤
      GapDhWithSignReal P P.isValidDhTriple P.pow8 (fgAuth1KeyGapDhAdvAt false sIdx bIdx S b A) := by
  have hUnlatch :
      (runAuthFgLatchedSim1Key S P A.1 >>= fun x =>
        pure (badAuthFgDh3At P b.q_ro sIdx bIdx x.2.2.base x.2.2.advRoLog x.2.2.respRecs)) =
      (runAuthFgSim1Key S P A.1 >>= fun x =>
        pure (badAuthFgDh3At P b.q_ro sIdx bIdx x.2.2.base x.2.2.advRoLog x.2.2.respRecs)) := by
    unfold runAuthFgLatchedSim1Key runAuthFgSim1Key; simp only [bind_assoc, pure_bind]
    congr 1; funext secb
    have hSim := congrArg (· >>= fun p =>
        pure (badAuthFgDh3At P b.q_ro sIdx bIdx p.2.base p.2.advRoLog p.2.respRecs))
      (_root_.Proofs.SignalPqxdh.Security.map_proj_simulateQ unlatchFg
        ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
          (StateT (AuthFgCutoffState S) ProbComp) + pqxdhAuthFgLatchedImpl1Key S P)
        ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
          (StateT (AuthFgCutoffState S) ProbComp) + pqxdhAuthFgImpl1Key S P)
        (fun q hst => by
          cases q with
          | inl _ => simp [QueryImpl.liftTarget, StateT.run_monadLift, Prod.map]
          | inr gq => cases gq with
            | initPrin _ =>
              simp [pqxdhAuthFgLatchedImpl1Key, pqxdhAuthFgImpl1Key, liftAuthFgBase, unlatchFg,
                StateT.run_mk, Prod.map]
            | _ =>
              simp only [QueryImpl.add_apply_inr, pqxdhAuthFgLatchedImpl1Key, pqxdhAuthFgImpl1Key]
              exact map_unlatchFg_pqxdhAuthFgLatchedImpl S P _ hst)
        A.1.run (AuthFgCutoffState.empty S secb))
    dsimp only [unlatchFg_empty] at hSim
    rw [← hSim, map_eq_bind_pure_comp]; simp [Prod.map]
  rw [hUnlatch]
  have hCore :
      (𝒟[runAuthFgSim1Key S P A.1 >>= fun x =>
          pure (badAuthFgDh3AtCore P b.q_ro sIdx bIdx x.2.2.base x.2.2.advRoLog
            x.2.2.respRecs)] {true}).toReal ≤
        GapDhWithSignReal P P.isValidDhTriple P.pow8 (fgAuth1KeyGapDhAdvAt false sIdx bIdx S b A) := by
    have hsLt : sIdx < S.N_send_tot := Finset.mem_range.mp hsIdx
    unfold GapDhWithSignReal GapDhWithSign
    refine ENNReal.toReal_mono (MeasureTheory.measure_ne_top _ _) ?_
    rw [← evalDist_runAuthFgSim1Key_eq_preSample_dh3 sIdx bIdx P hP A.1
      (fun x => pure (badAuthFgDh3AtCore P b.q_ro sIdx bIdx x.2.2.base x.2.2.advRoLog x.2.2.respRecs)),
      gapDhWithSignExp_fgAuth1KeyGapDhAdvAt_eq]
    refine evalDist_bind_true_mono_of_support sampleScalar32 _ _ (fun uSk huSk => ?_)
    have huLen := length_of_mem_support_sampleScalar32 huSk
    refine evalDist_bind_true_mono_of_support sampleScalar32 _ _ (fun vSk hvSk => ?_)
    have hvLen := length_of_mem_support_sampleScalar32 hvSk
    refine evalDist_bind_true_mono_of_support ($ᵗ Bool) _ _ (fun secb _ => ?_)
    exact evalDist_simulateQ_le_of_step_or_dead
      (deadAuthDh3 P sIdx bIdx (P.x25519Base vSk))
      (fun rem hst st => AuthDh3.FgAuthSimInvDh3 S b P hP sIdx bIdx uSk vSk huLen hvLen rem hst st.sim)
      (pqxdhAuthFgPreImpl1KeyDh3 sIdx bIdx (some uSk) (some vSk) S P)
      (fgAuth1KeySimImpl P uSk P.isValidDhTriple false sIdx bIdx S b.q_total
        (P.x25519Base uSk) (P.x25519Base vSk))
      (pqxdhAuthFgPreImpl1KeyDh3_preserves_deadAuthDh3 P sIdx bIdx hsLt uSk vSk)
      (fgAuth1KeyStepCoupling_dh3 S b P hP sIdx bIdx uSk vSk huLen hvLen)
      (fun x => pure (badAuthFgDh3AtCore P b.q_ro sIdx bIdx x.2.base x.2.advRoLog x.2.respRecs))
      (fun x => pure (P.pow8 (pureExtractCdhFromAuthSimState S P P.isValidDhTriple false b.q_total
          (P.x25519Base uSk) (P.x25519Base vSk) x.2.sim) ==
        P.pow8 (P.x25519 uSk (P.x25519Base vSk))))
      (fun _ s1 hD => by simp [badAuthFgDh3AtCore_eq_false_of_deadAuthDh3 P b.q_ro sIdx bIdx (P.x25519Base vSk) s1 hD])
      (fun a rem s1 s2 hDF hInv =>
        AuthDh3.fgAuthSimInvDh3_terminal_le S b P hP b.q_ro sIdx bIdx uSk vSk huLen hvLen a rem s1 s2.sim hDF hInv)
      A.1.run b.q_total (QueryBounded.auth_total A.2)
      (AuthFgCutoffState.empty S secb) (FgAuth1KeySimState.empty S secb)
      (AuthDh3.fgAuthSimInvDh3_empty S b P hP sIdx bIdx uSk vSk huLen hvLen secb)
  refine le_trans ?_ hCore
  refine ENNReal.toReal_mono (MeasureTheory.measure_ne_top _ _) ?_
  refine evalDist_bind_true_mono_of_support (runAuthFgSim1Key S P A.1) _ _ (fun x _ => ?_)
  by_cases h : badAuthFgDh3At P b.q_ro sIdx bIdx x.2.2.base x.2.2.advRoLog x.2.2.respRecs = true
  · rw [h, badAuthFgDh3At_imp_core P b.q_ro sIdx bIdx _ _ _ h]
  · simp [Bool.eq_false_iff.mpr h]

end Proofs.SignalPqxdh.Security
