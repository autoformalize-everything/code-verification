/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHopB1 -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHopB3 -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyWrapBase
public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyHybrid -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyShallowSims -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.AuthSigHop1KeyA -- proof-setup: allow-public-import
public import VCVio.EvalDist.Monad.Basic
public import VCVio.OracleComp.EvalDist.Measure
import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHopB2
import Computational.Proofs.SignalPqxdh.Security.Collisions
import Computational.Proofs.SignalPqxdh.Security.CollisionsB
import Computational.Proofs.SignalPqxdh.Security.FgGapDhCouplingA
import Computational.Proofs.SignalPqxdh.Security.ReductionsAuthHandshake
import Computational.Proofs.SignalPqxdh.Security.RoKemHop
import Computational.Proofs.SignalPqxdh.Security.RoKemHopA
import Computational.Proofs.SignalPqxdh.Security.SigHop
import Computational.Proofs.SignalPqxdh.Security.SigHopC
import Computational.Proofs.SpecLemmas.SignalPqxdh.Game

/-!
# One-Key `Auth` Simplified/ShCr Simulators, Collision Bounds, and `G0 → G3` Hop

Consolidates the simplified one-key `Auth` and `KemShCr` simulators (`pqxdhAuthSimImpl1Key`,
`pqxdhAuthShCrSimImpl1Key`), target-index guessing, zero-slot clamping, `PrimBaseSpec` reduction
equivalence (`badKemShCrProbAuth_le_kemShCr1Key`), one-key EC/KEM collision step bounds,
`G2.1 → G3` hybrid-to-`KemShCr` coupling, and the assembled `auth1Key_hop_G0_G3_le` bound.
-/

public section

set_option autoImplicit false

open Classical
open scoped BigOperators ENNReal
open MeasureTheory OracleSpec OracleComp SignalPqxdh SignalPqxdh.Security

namespace Proofs.SignalPqxdh.Security

private abbrev setAuthSpk {S : Setup} (st : AuthState S)
    (bs : List ((Nat × Nat) × SpkBundleEntry)) : AuthState S :=
  { st with spkBundles := bs }

private abbrev fullAuthImpl {σ : Type} {S : Setup}
    (impl : QueryImpl (authSpec S) (StateT σ ProbComp)) :
    QueryImpl (unifSpec + authSpec S) (StateT σ ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + impl

local macro "simp_run" : tactic =>
  `(tactic| simp only [StateT.run_bind, StateT.run_get, StateT.run_monadLift, monadLift_self,
    StateT.run_set, StateT.run_pure, pure_bind, bind_assoc, simulateQ_bind, simulateQ_pure,
    simulateQ_embedUnif])

local macro "simp_supp" : tactic =>
  `(tactic| simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff])

local macro "simp_supp_at " h:ident : tactic =>
  `(tactic| simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at $h:ident)

private theorem opkEntries_map_markConsumed {α : Type} (key : Nat × Nat × Nat)
    (xs : List ((Nat × Nat × Nat) × OpkEntry)) (f : (Nat × Nat × Nat) × OpkEntry → α)
    (hf : ∀ idx e, f (idx, { e with consumed := true }) = f (idx, e)) :
    (xs.map fun (idx, e) =>
      if idx == key then (idx, { e with consumed := true }) else (idx, e)).map f = xs.map f := by
  rw [List.map_map]
  exact List.map_congr_left fun ⟨idx, e⟩ _ => by
    simp only [Function.comp_def]; split_ifs <;> [exact hf _ _; rfl]

private theorem mem_support_stateT_pure {σ α : Type} {a : α} {s : σ} {x : α × σ}
    (h : x ∈ support ((pure a : StateT σ ProbComp α).run s)) : x = (a, s) := by
  simpa [StateT.run_pure] using h

private theorem mem_support_liftShCrBase {S : Setup} {Base α : Type}
    (m : StateT Base ProbComp α) (hst : ShCrState S Base) (x : α × ShCrState S Base) :
    x ∈ support ((liftShCrBase m).run hst) ↔
      ∃ y ∈ support (m.run hst.base), x = (y.1, { hst with base := y.2 }) := by
  simp [liftShCrBase, StateT.run, eq_comm]

theorem hasBadRecPair_of_sub {S : Setup}
    (p : _root_.SignalPqxdh.Security.InitKemRecord S → _root_.SignalPqxdh.Security.RecvKemRecord → Bool)
    {h h' : AuthHybridState S} (hSub : HybridRecsSub h h')
    (hBad : h.initKemRecs.any (fun i => h.recvKemRecs.any (p i)) = true) :
    h'.initKemRecs.any (fun i => h'.recvKemRecs.any (p i)) = true := by
  rw [List.any_eq_true] at hBad ⊢; rcases hBad with ⟨i, hi, hBadR⟩
  rw [List.any_eq_true] at hBadR; rcases hBadR with ⟨r, hr, hPred⟩
  exact ⟨i, hSub.1 i hi, List.any_eq_true.mpr ⟨r, hSub.2 r hr, hPred⟩⟩

/-! ## Simplified one-key `Auth` simulator -/

/-- Simplified one-key `Auth` oracle agreeing with `pqxdhAuthSimImpl` outside `.initPrin`. -/
@[expose] def pqxdhAuthSimImpl1Key (S : Setup) (P : Primitives) :
    QueryImpl (authSpec S) (StateT (AuthState S) ProbComp)
  | .initPrin u => pqxdhAuthImpl1KeyG true true S P (.initPrin u)
  | q => pqxdhAuthSimImpl S P q

private theorem pqxdhAuthWithProvImpl1Key_eq_1KeyG (S : Setup) (P : Primitives)
    (provFn : ProvFnType) (q : AuthQuery S)
    (h1 : ∀ u i bundle m0 m1, q ≠ .sendOPK u i bundle m0 m1 := by intro _ _ _ _ _ h; cases h)
    (h2 : ∀ u i bundle m0 m1, q ≠ .sendNoOPK u i bundle m0 m1 := by intro _ _ _ _ _ h; cases h) :
    pqxdhAuthWithProvImpl1Key S P provFn q = pqxdhAuthImpl1KeyG true true S P q := by
  cases q with
  | initPrin _ => rfl
  | sendOPK u i bundle m0 m1 => exact absurd rfl (h1 u i bundle m0 m1)
  | sendNoOPK u i bundle m0 m1 => exact absurd rfl (h2 u i bundle m0 m1)
  | _ =>
    rw [pqxdhAuthWithProvImpl1Key_eq_of_ne_initPrin S P provFn _ (by intro _ h; cases h),
      SignalPqxdh.pqxdhAuthImpl1KeyG_eq_of_ne_initPrin true true S P _ (by intro _ h; cases h)]
    rfl

private theorem validOpkEntries_of_map_fst_eq {S : Setup}
    {xs ys : List ((Nat × Nat × Nat) × OpkEntry)}
    (hEq : xs.map Prod.fst = ys.map Prod.fst) (hV : ValidOpkEntries S ys) :
    ValidOpkEntries S xs := by
  refine ⟨fun e he => ?_, ?_⟩
  · rcases List.mem_map.mp (hEq ▸ List.mem_map_of_mem he) with ⟨e', he', h⟩; exact h ▸ hV.1 e' he'
  · have hSlot : xs.map (fun e => ecOpkSlotIdx S e.1) = ys.map (fun e => ecOpkSlotIdx S e.1) := by
      simpa [List.map_map, Function.comp_def] using congrArg (List.map (ecOpkSlotIdx S)) hEq
    rw [hSlot]; exact hV.2

private theorem pqxdhAuthSimImpl_commutes_projAuthSim1Key (S : Setup) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (q : AuthQuery S) (st : AuthState S) :
    CommutesRel (projAuthSim S P) st (pqxdhAuthSimImpl1Key S P q)
      (pqxdhAuthWithProvImpl1Key S P (checkBundleProvenanceNoOpk P) q) := by
  cases q with
  | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
    unfold pqxdhAuthSimImpl1Key pqxdhAuthSimImpl pqxdhAuthWithProvImpl1Key pqxdhAuthWithProvImpl
      pqxdhAuthImpl1Key pqxdhAuthImpl; dsimp only
    split_ifs
    · exact CommutesRel.pure _ st _
    · exact runAuthSendSim_commutes_projAuthSim S P _ u bundle m0 m1 st
  | recvOPK k j o msg | recvNoOPK k j o msg =>
    unfold pqxdhAuthSimImpl1Key pqxdhAuthSimImpl pqxdhAuthWithProvImpl1Key pqxdhAuthWithProvImpl
      pqxdhAuthImpl1Key pqxdhAuthImpl
    apply CommutesRel.get_bind; dsimp only [projAuthSim]; rw [koskSenderOk_map_cache]
    refine CommutesRel.ite _ _ _ (CommutesRel.pure _ st _) <|
      CommutesRel.ite _ _ _ (CommutesRel.pure _ st _) <|
      CommutesRel.ite _ _ _ (CommutesRel.pure _ st _) ?_
    rcases hPk : st.principals.find? (fun (idx, _) => idx == k.val) with _ | ⟨_, kEntry⟩
    · rw [hPk]; exact CommutesRel.pure _ st _
    rw [hPk]; dsimp only
    rcases hPb : st.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with _ | ⟨_, bEntry⟩
    · rw [hPb]; exact CommutesRel.pure _ st _
    rw [hPb]; dsimp only
    first
    | (refine CommutesRel.ite _ _ _ (CommutesRel.pure _ st _) ?_)
    | (rcases hPo : st.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) with _ | ⟨_, oEntry⟩
       · rw [hPo]; exact CommutesRel.pure _ st _
       rw [hPo]; dsimp only
       refine CommutesRel.ite _ _ _ (CommutesRel.pure _ st _) <|
         CommutesRel.ite _ _ _ (CommutesRel.pure _ st _) ?_)
    by_cases hct : msg.hdr.kemCt.length = kyberCtLen
    · simp only [show (msg.hdr.kemCt.length != kyberCtLen) = false by simp [hct],
        Bool.false_eq_true, ↓reduceIte]
      cases P.kemDecaps bEntry.pqspkSk msg.hdr.kemCt with
      | none => exact CommutesRel.pure _ st _
      | some ss =>
        dsimp only; apply CommutesRel.liftM_bind; intro drOut
        apply CommutesRel.liftM_bind; intro rkOut
        apply CommutesRel.set_bind; · rfl
        cases P.spqrInitRecv drOut.1.pqrKey msg.pqRatchetMsg with
        | none => exact CommutesRel.pure _ _ _
        | some spqr =>
          rcases spqr with ⟨_, spqrSalt?⟩; dsimp only
          cases P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed rkOut.1.2) spqrSalt?)
            (firstMsgAD msg.hdr.ikAPk kEntry.ikAPk msg.ephAPk msg.pqRatchetMsg) msg.aeadCt with
          | none => exact CommutesRel.pure _ _ _
          | some pt =>
            dsimp only
            cases findHonestPrincipal P st.principals msg.hdr.ikAPk with
            | none => apply CommutesRel.set_bind <;> rfl
            | some _ => dsimp only; split_ifs <;> (apply CommutesRel.set_bind <;> rfl)
    · rw [hP.kemDecaps_len_reject _ _ hct, show (msg.hdr.kemCt.length != kyberCtLen) = true by simp [hct]]
      simp only [↓reduceIte]; exact CommutesRel.pure _ st _
  | registerKey _ =>
    unfold pqxdhAuthSimImpl1Key pqxdhAuthSimImpl pqxdhAuthWithProvImpl1Key pqxdhAuthWithProvImpl
      pqxdhAuthImpl1Key pqxdhAuthImpl registerAdvKey
    apply CommutesRel.get_bind; dsimp only [projAuthSim]
    split_ifs <;> [exact CommutesRel.pure _ st _; exact CommutesRel.set_bind _ _ _ _ rfl (CommutesRel.pure _ _ _)]
  | corruptIK u | genSPK u _ =>
    rw [pqxdhAuthWithProvImpl1Key_eq_1KeyG S P _ _]
    unfold pqxdhAuthSimImpl1Key pqxdhAuthSimImpl pqxdhAuthImpl1KeyG pqxdhAuthImpl
    apply CommutesRel.get_bind; dsimp only [projAuthSim]
    try (refine CommutesRel.ite _ _ _ (CommutesRel.pure _ st _) ?_)
    cases st.principals.find? (fun (idx, _) => idx == u.val) <;> dsimp only
    · exact CommutesRel.pure _ st _
    · repeat (first
        | apply CommutesRel.pure | (apply CommutesRel.liftM_bind; intro _)
        | (apply CommutesRel.set_bind; rfl))
  | _ =>
    rw [pqxdhAuthWithProvImpl1Key_eq_1KeyG S P _ _]
    unfold pqxdhAuthSimImpl1Key pqxdhAuthSimImpl pqxdhAuthImpl1KeyG pqxdhAuthImpl
    apply CommutesRel.get_bind; dsimp only [projAuthSim]
    repeat (first
      | apply CommutesRel.pure | (rw [pure_bind, pure_bind])
      | (apply CommutesRel.liftM_bind; intro _) | (apply CommutesRel.set_bind; rfl)
      | apply CommutesRel.ite)

private theorem simulateQ_pqxdhAuthSimImplPrim1Key (S : Setup) (P : Primitives)
    (q : AuthQuery S) (st : AuthState S)
    (hPrin : st.principals.length ≤ S.N_dh) (hSpk : st.spkBundles.length ≤ S.N_dh)
    (hOpk : st.opkEntries.length ≤ S.N_dh) (hAdv : ValidAdvKeysPow8 P st.advKeys) :
    simulateQ (primBaseImpl P) ((pqxdhAuthSimImplPrim1Key S q).run st) =
      (pqxdhAuthSimImpl1Key S P q).run st := by
  unfold pqxdhAuthSimImplPrim1Key runAuthRecvOPKSimPrim runAuthRecvNoOPKSimPrim
    runAuthRecvFinishSimPrim runAuthRecvStep2SimPrim
    pqxdhAuthSimImpl1Key pqxdhAuthSimImpl pqxdhAuthImpl1KeyG pqxdhAuthImpl
  cases q with
  | initPrin u | genOPK u _ _ =>
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs
    · rfl
    · simp_run; congr 1
  | corruptIK u =>
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases st.principals.find? (fun (idx, _) => idx == u.val) <;> rfl
  | genSPK u j =>
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs
    · rfl
    · cases st.principals.find? (fun (idx, _) => idx == u.val) with
      | none => rfl
      | some _ => dsimp only; simp_run; simp only [simulateQ_sampleKemKeyGenPrim]; congr 1
  | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
    dsimp only; split_ifs
    · rfl
    · exact simulateQ_runAuthSendSimPrim S P _ u bundle m0 m1 st hPrin hSpk hOpk hAdv
  | recvOPK k j o msg | recvNoOPK k j o msg =>
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    split; · rfl
    split; · rfl
    simp_run; rw [simulateQ_koskSenderOkPrim S P st.principals st.advKeys msg.hdr.ikAPk hPrin hAdv, pure_bind]
    split; · rfl
    rcases hPk : st.principals.find? (fun (idx, _) => idx == k.val) with _ | ⟨_, kEntry⟩
    · rw [hPk]; rfl
    rw [hPk]; dsimp only
    rcases hPb : st.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with _ | ⟨_, bEntry⟩
    · rw [hPb]; rfl
    rw [hPb]; dsimp only
    first
    | (simp_run; rw [simulateQ_primQ_isCanonical, pure_bind, simulateQ_primQ_isCanonical, pure_bind])
    | (rcases hPo : st.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) with _ | ⟨_, oEntry⟩
       · rw [hPo]; rfl
       rw [hPo]; dsimp only; split; · rfl
       simp_run; rw [simulateQ_primQ_isCanonical, pure_bind, simulateQ_primQ_isCanonical, pure_bind])
    split; · rfl
    simp_run; rw [simulateQ_primQ_kemDecaps, pure_bind]
    cases P.kemDecaps bEntry.pqspkSk msg.hdr.kemCt with
    | none => rfl
    | some _ =>
      dsimp only; simp_run; repeat rw [simulateQ_primQ_x25519, pure_bind]
      rw [simulateQ_evalHkdfOrRoPrim]; congr 1; ext ⟨drKey, _⟩
      rw [simulateQ_primQ_x25519, pure_bind, simulateQ_evalRootKdfOrRoPrim]
      congr 1; ext ⟨⟨_, ck1_0⟩, _⟩; simp_run
      rw [simulateQ_primQ_chainKdfSeed, pure_bind, simulateQ_primQ_chainKdfNext, pure_bind,
        simulateQ_primQ_spqrInitRecv, pure_bind]
      cases P.spqrInitRecv drKey.pqrKey msg.pqRatchetMsg with
      | none => rfl
      | some spqr =>
        rcases spqr with ⟨_, spqrSalt?⟩; dsimp only; simp_run
        rw [simulateQ_primQ_deriveMsgKeys, pure_bind, simulateQ_primQ_aeadDec, pure_bind]
        cases P.aeadDec (P.deriveMsgKeys (P.chainKdfSeed ck1_0) spqrSalt?)
          (firstMsgAD msg.hdr.ikAPk kEntry.ikAPk msg.ephAPk msg.pqRatchetMsg) msg.aeadCt with
        | none => rfl
        | some _ =>
          dsimp only; simp_run
          rw [simulateQ_findHonestPrincipalPrim S P st.principals msg.hdr.ikAPk hPrin, pure_bind]
          cases findHonestPrincipal P st.principals msg.hdr.ikAPk <;> rfl
  | roQuery _ =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; simp_run
    rw [simulateQ_evalHkdfOrRoPrim]
  | roRootQuery _ _ =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; simp_run
    rw [simulateQ_evalRootKdfOrRoPrim]
  | revealDhSecrets => rfl
  | registerKey _ =>
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs
    · rfl
    · simp_run; rw [simulateQ_primQ_x25519Base, pure_bind, simulateQ_primQ_pow8, pure_bind]

private theorem pqxdhAuthSimImpl_validAuthSim_step1Key (S : Setup) (P : Primitives)
    (q : AuthQuery S) (st : AuthState S) (hV : ValidAuthSim S P st) :
    ∀ x ∈ support ((pqxdhAuthSimImpl1Key S P q).run st), ValidAuthSim S P x.2 := by
  rcases hV with ⟨hVP, hVS, hVO, hAdv⟩
  let proj := fun s : AuthState S => (s.principals, s.spkBundles, s.opkEntries, s.advKeys)
  have h_from_proj : ∀ m : StateT (AuthState S) ProbComp AuthResponse,
      PreservesAt proj st m → ∀ x ∈ support (m.run st), ValidAuthSim S P x.2 := fun m hp x hx => by
    have hs := hp x hx; simp only [proj, Prod.mk.injEq] at hs
    rcases hs with ⟨hp1, hp2, hp3, hp4⟩; exact ⟨hp1 ▸ hVP, hp2 ▸ hVS, hp3 ▸ hVO, hp4 ▸ hAdv⟩
  have hPure : ∀ r, ∀ x ∈ support ((pure r : StateT (AuthState S) ProbComp AuthResponse).run st),
      ValidAuthSim S P x.2 := fun r => h_from_proj (pure r) (PreservesAt.pure _ _ _)
  cases q with
  | initPrin u =>
    unfold pqxdhAuthSimImpl1Key pqxdhAuthImpl1KeyG; simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases hFresh : st.principals.any (fun (idx, _) => idx == u.val)
    · simp only [Bool.false_eq_true, ↓reduceIte]; simp_run; simp_supp
      rintro _ ⟨_, _, rfl⟩; exact ⟨(validPrincipals_cons S u _ st.principals hVP hFresh).1, hVS, hVO, hAdv⟩
    · exact hPure _
  | corruptIK u =>
    unfold pqxdhAuthSimImpl1Key pqxdhAuthSimImpl pqxdhAuthImpl; simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases st.principals.find? (fun (idx, _) => idx == u.val) with
    | none => exact hPure _
    | some _ =>
      simp_run; simp only [support_pure, Set.mem_singleton_iff]
      rintro _ rfl; exact ⟨(validPrincipals_map_corrupted S P u.val st.principals hVP).1, hVS, hVO, hAdv⟩
  | genSPK u j =>
    unfold pqxdhAuthSimImpl1Key pqxdhAuthSimImpl pqxdhAuthImpl; simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases hFresh : st.spkBundles.any (fun (k, _) => k == (u.val, j.val))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases st.principals.find? (fun (idx, _) => idx == u.val) with
      | none => exact hPure _
      | some _ =>
        simp_run; simp_supp
        rintro _ ⟨_, _, _, _, ⟨_, _⟩, _, _, _, rfl⟩
        exact ⟨hVP, (validSpkBundles_cons S u j _ st.spkBundles hVS hFresh).1, hVO, hAdv⟩
    · exact hPure _
  | genOPK u j o =>
    unfold pqxdhAuthSimImpl1Key pqxdhAuthSimImpl pqxdhAuthImpl; simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases hFresh : st.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val))
    · simp only [Bool.false_eq_true, ↓reduceIte]; simp_run; simp_supp
      rintro _ ⟨_, _, rfl⟩
      exact ⟨hVP, hVS, (validOpkEntries_cons S u j o _ st.opkEntries hVO hFresh).1, hAdv⟩
    · exact hPure _
  | recvOPK k j o msg =>
    let projOpk := fun s : AuthState S => (s.principals, s.spkBundles, s.opkEntries.map Prod.fst, s.advKeys)
    have h_step : ∀ (s : AuthState S) u t rc rrc,
        projOpk { s with
          opkEntries := s.opkEntries.map (fun (idx, e) =>
            if idx == (k.val, j.val, o.val) then (idx, { e with consumed := true }) else (idx, e)),
          usedRecvOPK := u, seenKyberBaseKeys := t, roCache := rc, rootRoCache := rrc } = projOpk s :=
      fun s _ _ _ _ => Prod.ext rfl (Prod.ext rfl (Prod.ext
        (opkEntries_map_markConsumed (k.val, j.val, o.val) s.opkEntries Prod.fst fun _ _ => rfl) rfl))
    have hp : PreservesAt projOpk st (pqxdhAuthSimImpl1Key S P (.recvOPK k j o msg)) := by
      unfold pqxdhAuthSimImpl1Key pqxdhAuthSimImpl; dsimp only
      repeat (first
        | with_reducible apply PreservesAt.pure | with_reducible apply PreservesAt.get_bind
        | (with_reducible apply PreservesAt.liftM_bind; intro _)
        | ((with_reducible apply PreservesAt.set_bind); first | rfl | exact h_step _ _ _ _ _) | split)
    intro x hx; have h_eq := hp x hx; simp only [projOpk, Prod.mk.injEq] at h_eq
    rcases h_eq with ⟨hp1, hp2, hp3, hp4⟩
    exact ⟨hp1 ▸ hVP, hp2 ▸ hVS, validOpkEntries_of_map_fst_eq hp3 hVO, hp4 ▸ hAdv⟩
  | registerKey _ =>
    unfold pqxdhAuthSimImpl1Key pqxdhAuthSimImpl; simp only [StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs
    · exact hPure _
    · simp_run; simp only [support_pure, Set.mem_singleton_iff]
      rintro _ rfl
      exact ⟨hVP, hVS, hVO, fun e he => (List.mem_cons.mp he).elim (fun h => h ▸ rfl) (hAdv e)⟩
  | sendOPK u i bnd m0 m1 | sendNoOPK u i bnd m0 m1 =>
    apply h_from_proj; unfold pqxdhAuthSimImpl1Key pqxdhAuthSimImpl; dsimp only
    split <;> [exact PreservesAt.pure _ _ _; exact runAuthSendSim_pres_proj S P _ u bnd m0 m1 st]
  | _ =>
    apply h_from_proj; unfold pqxdhAuthSimImpl1Key pqxdhAuthSimImpl pqxdhAuthImpl; dsimp only
    prove_preserves_at

/-! ## One-key `KemShCr` simulator and step invariants -/

@[expose] def pqxdhAuthShCrSimImpl1Key (embedTarget : Bool) (S : Setup) (P : Primitives) :
    QueryImpl (authSpec S) (StateT (AuthShCrState S) ProbComp)
  | .genSPK u j => runAuthShCrGenSPK embedTarget S P u j
  | .sendOPK u i bundle m0 m1 =>
    if bundle.opkB?.isNone then pure .noneResp
    else runAuthShCrSend embedTarget S P (.sendOPK u i) u bundle m0 m1
  | .sendNoOPK u i bundle m0 m1 =>
    if bundle.opkB?.isSome then pure .noneResp
    else runAuthShCrSend embedTarget S P (.sendNoOPK u i) u bundle m0 m1
  | .recvOPK k j o msg =>
    runShCrAcceptGeneric P AuthState.spkBundles isNoneAuthShCrResp
      (pqxdhAuthSimImpl1Key S P (.recvOPK k j o msg)) k j msg.hdr
  | .recvNoOPK k j l msg =>
    runShCrAcceptGeneric P AuthState.spkBundles isNoneAuthShCrResp
      (pqxdhAuthSimImpl1Key S P (.recvNoOPK k j l msg)) k j msg.hdr
  | q_other => liftAuthShCrBase (pqxdhAuthSimImpl1Key S P q_other)

@[expose] def tryPauseAuthQuery1Key (S : Setup) (P : Primitives)
    (sIdx : Nat) (gq : AuthQuery S)
    (cont : (authSpec S).Range gq → OracleComp (unifSpec + authSpec S) Bool)
    (hst : AuthShCrState S) : Option (PausedShCrKem S (AuthState S)) :=
  match gq, cont with
  | .sendOPK u i bundle m0 m1, cont =>
    if bundle.opkB?.isNone then none
    else tryPause4 P AuthState.principals (pqxdhAuthShCrSimImpl1Key true S P)
      (preCheckAuthSim S P (.sendOPK u i) u bundle m0 m1) (.sendOPK u i) bundle
      (finishAuthSimBase S P (.sendOPK u i) bundle m0 m1) sIdx cont hst
  | .sendNoOPK u i bundle m0 m1, cont =>
    if bundle.opkB?.isSome then none
    else tryPause4 P AuthState.principals (pqxdhAuthShCrSimImpl1Key true S P)
      (preCheckAuthSim S P (.sendNoOPK u i) u bundle m0 m1) (.sendNoOPK u i) bundle
      (finishAuthSimBase S P (.sendNoOPK u i) bundle m0 m1) sIdx cont hst
  | _, _ => none

@[expose] def shcrChoosePkAuthAt1Key (S : Setup) (P : Primitives)
    (bIdx sIdx : Nat) (A : AuthAdversary S) :
    Bytes → Bytes → ProbComp (Bytes × (Bytes → Bytes → ProbComp Bytes)) :=
  shcrChoosePkGenericAt P ($ᵗ Bool >>= fun secb => pure (AuthState.empty S secb))
    (pqxdhAuthShCrSimImpl1Key true S P) (tryPauseAuthQuery1Key S P) bIdx sIdx A.run

abbrev runAuth1KeyState {S : Setup} {σ : Type} (init : Bool → σ)
    (impl : QueryImpl (authSpec S) (StateT σ ProbComp)) (A : AuthAdversary S) :
    ProbComp (Bool × Bool × σ) := do
  let secb ← $ᵗ Bool
  let (b', st) ← (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + impl)
    A.run).run (init secb)
  return (secb, b', st)

private theorem map_runAuth1KeyState {S : Setup} {σ₁ σ₂ : Type} (proj : σ₁ → σ₂)
    (init₁ : Bool → σ₁) (init₂ : Bool → σ₂) (hInit : ∀ secb, proj (init₁ secb) = init₂ secb)
    (impl₁ : QueryImpl (authSpec S) (StateT σ₁ ProbComp))
    (impl₂ : QueryImpl (authSpec S) (StateT σ₂ ProbComp))
    (hStep : ∀ q s, Prod.map id proj <$> (impl₁ q).run s = (impl₂ q).run (proj s))
    (A : AuthAdversary S) :
    (fun (secb, b', s) => (secb, b', proj s)) <$> runAuth1KeyState init₁ impl₁ A =
      runAuth1KeyState init₂ impl₂ A := by
  unfold runAuth1KeyState; simp only [map_bind, map_pure]
  refine bind_congr fun secb => ?_
  have hsim := map_proj_simulateQ proj (fullAuthImpl impl₁) (fullAuthImpl impl₂)
    (fun q s => by
      cases q with
      | inl _ => simp [fullAuthImpl, QueryImpl.liftTarget, StateT.run_monadLift, Prod.map]
      | inr kq => exact hStep kq s) A.run (init₁ secb)
  rw [hInit secb] at hsim; rw [← hsim, bind_map_left]; rfl

@[expose] def runAuthShCrSim1Key (S : Setup) (P : Primitives) (A : AuthAdversary S) :
    ProbComp (Bool × Bool × AuthShCrState S) :=
  runAuth1KeyState (fun secb => { base := AuthState.empty S secb }) (pqxdhAuthShCrSimImpl1Key false S P) A

private noncomputable def badKemShCrProbAuthAt1Key (S : Setup) (P : Primitives)
    (idx : Nat) (A : AuthAdversary S) : ℝ :=
  (𝒟[runAuthShCrSim1Key S P A >>= fun (_, _, finalHst) =>
    pure (_root_.Proofs.SignalPqxdh.Security.hasBadKemShCrRecordsAt S P idx finalHst.initKemRecs
      finalHst.recvKemRecs)] {true}).toReal

private noncomputable def badKemShCrProbAuth1Key (S : Setup) (P : Primitives)
    (A : AuthAdversary S) : ℝ :=
  (𝒟[runAuthShCrSim1Key S P A >>= fun (_, _, finalHst) =>
    pure (_root_.Proofs.SignalPqxdh.Security.hasBadKemShCrRecords S P finalHst.initKemRecs
      finalHst.recvKemRecs)] {true}).toReal

private theorem pqxdhAuthSimImpl_preserves_spkBundles1Key (S : Setup) (P : Primitives)
    (q : AuthQuery S) (st : AuthState S)
    (hNotGen : ∀ u j, q ≠ .genSPK u j := by intro _ _ h; cases h) :
    ∀ y ∈ support ((pqxdhAuthSimImpl1Key S P q).run st), y.2.spkBundles = st.spkBundles := by
  cases q with
  | genSPK u j => exact False.elim (hNotGen u j rfl)
  | sendOPK u i bnd m0 m1 | sendNoOPK u i bnd m0 m1 =>
    intro y hy; unfold pqxdhAuthSimImpl1Key pqxdhAuthSimImpl at hy; dsimp only at hy
    split_ifs at hy
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy; subst hy; rfl
    · exact (runAuthSendSim_pres S P _ u bnd m0 m1 st y hy).2.1
  | _ =>
    change PreservesAt AuthState.spkBundles st (pqxdhAuthSimImpl1Key S P _)
    unfold pqxdhAuthSimImpl1Key pqxdhAuthSimImpl pqxdhAuthImpl1KeyG pqxdhAuthImpl
    dsimp only; prove_preserves_at

private theorem finishAuthSpk {S : Setup} {P : Primitives} {sid bundle m0 m1 st} :
    ∀ uInfo ek eph spqr ss ct out,
      out ∈ support (finishAuthSimBase S P sid bundle m0 m1 uInfo ek eph spqr ss ct st) →
      ∀ s', out.2 = some s' → s'.spkBundles = st.spkBundles :=
  fun uInfo ek eph spqr ss ct out hout =>
    finishAuthSimBase_spkBundles S P sid bundle m0 m1 uInfo ek eph spqr ss ct st out hout

theorem pqxdhAuthShCrSimImpl_clearFalse1Key (S : Setup) (P : Primitives)
    (q : AuthQuery S) (hst : AuthShCrState S) (hClear : clearShCrTarget hst = hst) :
    ∀ x ∈ support ((pqxdhAuthShCrSimImpl1Key false S P q).run hst), clearShCrTarget x.2 = x.2 := by
  cases q with
  | genSPK u j =>
    exact runShCrGenSPKGeneric_clearFalse P AuthState.principals AuthState.spkBundles
      setAuthSpk AuthResponse.noneResp AuthResponse.bundleResp u j hst hClear
  | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
    dsimp only [pqxdhAuthShCrSimImpl1Key, runAuthShCrSend]; split_ifs
    · exact fun _ hx => (mem_support_stateT_pure hx) ▸ hClear
    · exact runShCrInitiate4_clearFalse P AuthState.principals AuthResponse.noneResp _ _ bundle _ hst hClear
  | recvOPK k j _ msg | recvNoOPK k j _ msg =>
    exact runShCrAcceptGeneric_clearFalse P AuthState.spkBundles isNoneAuthShCrResp
      (pqxdhAuthSimImpl1Key S P _) k j msg.hdr hst hClear
  | _ => exact liftShCrBase_clearFalse (pqxdhAuthSimImpl1Key S P _) hst hClear

theorem pqxdhAuthShCrSimImpl_afterGen1Key (S : Setup) (P : Primitives) (bIdx : Nat)
    (q : AuthQuery S) (hst : AuthShCrState S) (hClear : clearShCrTarget hst = hst)
    (hGen : hasGeneratedTargetBundle S bIdx hst.base.spkBundles) :
    (∀ pk sk, (pqxdhAuthShCrSimImpl1Key true S P q).run (setShCrTarget hst bIdx pk sk) =
      Prod.map id (fun s' => setShCrTarget s' bIdx pk sk) <$>
        (pqxdhAuthShCrSimImpl1Key false S P q).run hst) ∧
    (∀ x ∈ support ((pqxdhAuthShCrSimImpl1Key false S P q).run hst),
      hasGeneratedTargetBundle S bIdx x.2.base.spkBundles) := by
  cases q with
  | genSPK u j =>
    exact runShCrGenSPKGeneric_afterGen P AuthState.principals AuthState.spkBundles
      setAuthSpk (fun _ _ => rfl) AuthResponse.noneResp AuthResponse.bundleResp u j bIdx hst hClear hGen
  | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
    dsimp only [pqxdhAuthShCrSimImpl1Key, runAuthShCrSend]; split_ifs
    · exact ⟨fun _ _ => by simp [StateT.run_pure, Prod.map], fun _ hx => (mem_support_stateT_pure hx) ▸ hGen⟩
    · exact runShCrInitiate4_afterGen P AuthState.principals AuthState.spkBundles AuthResponse.noneResp
        _ _ bundle _ bIdx hst finishAuthSpk hGen
  | recvOPK k j _ msg | recvNoOPK k j _ msg =>
    exact runShCrAcceptGeneric_afterGen P AuthState.spkBundles isNoneAuthShCrResp
      (pqxdhAuthSimImpl1Key S P _) k j msg.hdr bIdx hst
      (pqxdhAuthSimImpl_preserves_spkBundles1Key S P _ hst.base) hGen
  | _ =>
    exact liftShCrBase_afterGen AuthState.spkBundles (pqxdhAuthSimImpl1Key S P _) bIdx hst
      (pqxdhAuthSimImpl_preserves_spkBundles1Key S P _ hst.base) hGen

theorem pqxdhAuthShCrSimImpl_beforeGen1Key (S : Setup) (P : Primitives) (bIdx : Nat)
    (q : AuthQuery S) (hst : AuthShCrState S) (hClear : clearShCrTarget hst = hst)
    (hNotGen : ¬ hasGeneratedTargetBundle S bIdx hst.base.spkBundles) :
    (∀ pk sk, (pqxdhAuthShCrSimImpl1Key true S P q).run (setShCrTarget hst bIdx pk sk) =
      Prod.map id (fun s' => setShCrTarget s' bIdx pk sk) <$>
        (pqxdhAuthShCrSimImpl1Key false S P q).run hst) ∨
    ((∀ obs : (authSpec S).Range q × AuthShCrState S → ProbComp Bool,
      𝒟[sampleKemKeyGen P >>= fun pair =>
        (pqxdhAuthShCrSimImpl1Key true S P q).run (setShCrTarget hst bIdx pair.1 pair.2) >>= fun x =>
        obs (x.1, clearShCrTarget x.2)] =
      𝒟[(pqxdhAuthShCrSimImpl1Key false S P q).run hst >>= obs]) ∧
     (∀ pk sk, ∀ x ∈ support ((pqxdhAuthShCrSimImpl1Key true S P q).run (setShCrTarget hst bIdx pk sk)),
      x.2 = setShCrTarget (clearShCrTarget x.2) bIdx pk sk ∧
      hasGeneratedTargetBundle S bIdx (clearShCrTarget x.2).base.spkBundles)) := by
  cases q with
  | genSPK u j =>
    exact runShCrGenSPKGeneric_beforeGen P AuthState.principals AuthState.spkBundles
      setAuthSpk (fun _ _ => rfl) AuthResponse.noneResp AuthResponse.bundleResp u j bIdx hst hClear hNotGen
  | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
    left; intro pk sk; dsimp only [pqxdhAuthShCrSimImpl1Key, runAuthShCrSend]; split_ifs
    · simp [StateT.run_pure, Prod.map]
    · exact runShCrInitiate4_setShCrTarget P AuthState.principals AuthResponse.noneResp _ _ bundle _
        hst bIdx pk sk
  | recvOPK k j _ msg | recvNoOPK k j _ msg =>
    left; exact runShCrAcceptGeneric_setShCrTarget P AuthState.spkBundles isNoneAuthShCrResp
      (pqxdhAuthSimImpl1Key S P _) k j msg.hdr hst bIdx
  | _ => left; exact liftShCrBase_setShCrTarget (pqxdhAuthSimImpl1Key S P _) hst bIdx

theorem pqxdhAuthShCrSimImpl_validStep1Key (S : Setup) (P : Primitives) (bIdx : Nat) (pk sk : Bytes)
    (q : AuthQuery S) (hst : AuthShCrState S)
    (hV : ValidTargetRecv AuthState.spkBundles bIdx pk sk hst) :
    ∀ x ∈ support ((pqxdhAuthShCrSimImpl1Key true S P q).run hst),
      ValidTargetRecv AuthState.spkBundles bIdx pk sk x.2 := by
  cases q with
  | genSPK u j =>
    exact runShCrGenSPKGeneric_validStep P AuthState.principals AuthState.spkBundles
      setAuthSpk (fun _ _ => rfl) AuthResponse.noneResp AuthResponse.bundleResp u j bIdx pk sk hst hV
  | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
    dsimp only [pqxdhAuthShCrSimImpl1Key, runAuthShCrSend]; split_ifs
    · exact fun _ hx => (mem_support_stateT_pure hx) ▸ hV
    · exact runShCrInitiate4_validStep P AuthState.principals AuthState.spkBundles AuthResponse.noneResp
        _ _ bundle _ bIdx pk sk hst finishAuthSpk hV
  | recvOPK k j _ msg | recvNoOPK k j _ msg =>
    exact runShCrAcceptGeneric_validStep P AuthState.spkBundles isNoneAuthShCrResp
      (pqxdhAuthSimImpl1Key S P _) k j msg.hdr bIdx pk sk hst
      (pqxdhAuthSimImpl_preserves_spkBundles1Key S P _ hst.base) hV
  | _ =>
    exact liftShCrBase_validStep AuthState.spkBundles (pqxdhAuthSimImpl1Key S P _) bIdx pk sk hst
      (pqxdhAuthSimImpl_preserves_spkBundles1Key S P _ hst.base) hV

theorem pqxdhAuthShCrSimImpl_sendStep1Key (S : Setup) (P : Primitives)
    (q : AuthQuery S) (hst : AuthShCrState S) :
    ∀ x ∈ support ((pqxdhAuthShCrSimImpl1Key true S P q).run hst),
      hst.sendCount ≤ x.2.sendCount ∧
      (∀ i ∈ x.2.initKemRecs, i ∈ hst.initKemRecs ∨
        (i.sendIdx = hst.sendCount ∧ hst.sendCount < x.2.sendCount)) := by
  cases q with
  | genSPK u j =>
    exact runShCrGenSPKGeneric_sendStep' P AuthState.principals AuthState.spkBundles
      setAuthSpk AuthResponse.noneResp AuthResponse.bundleResp u j hst
  | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
    dsimp only [pqxdhAuthShCrSimImpl1Key, runAuthShCrSend]; split_ifs
    · exact fun _ hx => (mem_support_stateT_pure hx) ▸ ⟨le_rfl, fun _ hi => Or.inl hi⟩
    · exact runShCrInitiate4_sendStep P AuthState.principals AuthResponse.noneResp _ _ bundle _ hst
  | recvOPK k j _ msg | recvNoOPK k j _ msg =>
    exact runShCrAcceptGeneric_sendStep' P AuthState.spkBundles isNoneAuthShCrResp
      (pqxdhAuthSimImpl1Key S P _) k j msg.hdr hst
  | _ => exact liftShCrBase_sendStep (pqxdhAuthSimImpl1Key S P _) hst

theorem pqxdhAuthShCrSimImpl_pauseNone1Key (S : Setup) (P : Primitives) (sIdx : Nat)
    (gq : AuthQuery S) (cont : (authSpec S).Range gq → OracleComp (unifSpec + authSpec S) Bool)
    (hst : AuthShCrState S) (hLe : hst.sendCount ≤ sIdx)
    (hNone : tryPauseAuthQuery1Key S P sIdx gq cont hst = none) :
    ∀ x ∈ support ((pqxdhAuthShCrSimImpl1Key true S P gq).run hst), x.2.sendCount ≤ sIdx := by
  cases gq with
  | genSPK u j =>
    exact runShCrGenSPKGeneric_pauseNone P AuthState.principals AuthState.spkBundles
      setAuthSpk AuthResponse.noneResp AuthResponse.bundleResp u j sIdx hst hLe
  | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
    dsimp only [tryPauseAuthQuery1Key] at hNone; dsimp only [pqxdhAuthShCrSimImpl1Key, runAuthShCrSend]
    split_ifs at hNone ⊢
    · exact fun _ hx => (mem_support_stateT_pure hx) ▸ hLe
    · exact runShCrInitiate4_pauseNone P AuthState.principals (pqxdhAuthShCrSimImpl1Key true S P)
        AuthResponse.noneResp _ _ bundle _ sIdx cont hst hLe hNone
  | recvOPK k j _ msg | recvNoOPK k j _ msg =>
    exact runShCrAcceptGeneric_pauseNone P AuthState.spkBundles isNoneAuthShCrResp
      (pqxdhAuthSimImpl1Key S P _) k j msg.hdr sIdx hst hLe
  | _ => exact liftShCrBase_pauseNone (pqxdhAuthSimImpl1Key S P _) sIdx hst hLe

theorem pqxdhAuthShCrSimImpl_pauseSome1Key (S : Setup) (P : Primitives) (bIdx sIdx : Nat)
    (pk sk : Bytes) (gq : AuthQuery S)
    (cont : (authSpec S).Range gq → OracleComp (unifSpec + authSpec S) Bool)
    (hst : AuthShCrState S) (paused : PausedShCrKem S (AuthState S))
    (hV : ValidTargetRecv AuthState.spkBundles bIdx pk sk hst)
    (hSome : tryPauseAuthQuery1Key S P sIdx gq cont hst = some paused) :
    ∃ (noneOut : (authSpec S).Range gq)
      (postKem : Bytes → Bytes → ProbComp ((authSpec S).Range gq × AuthShCrState S)),
      (∀ ss ct, paused.resume ss ct =
        (postKem ss ct >>= fun y =>
          (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
            (StateT (AuthShCrState S) ProbComp) + pqxdhAuthShCrSimImpl1Key true S P) (cont y.1)).run y.2)) ∧
      (∀ obs : (authSpec S).Range gq × AuthShCrState S → ProbComp Bool,
        𝒟[(pqxdhAuthShCrSimImpl1Key true S P gq).run hst >>= obs] =
        𝒟[sampleCoins32 >>= fun r =>
          match P.kemEncaps paused.bundle.pqspkB r with
          | none => obs (noneOut, { hst with sendCount := sIdx + 1 })
          | some (ss, ct) => postKem ss ct >>= obs]) ∧
      (∀ ss ct, ∀ y ∈ support (postKem ss ct),
        ValidTargetRecv AuthState.spkBundles bIdx pk sk y.2 ∧ sIdx < y.2.sendCount ∧
        (∀ i ∈ y.2.initKemRecs, i ∈ hst.initKemRecs ∨
          (i.sendIdx = sIdx ∧ i.pqspkPk = paused.bundle.pqspkB ∧ i.kemCt = ct ∧ i.kemSs = ss))) := by
  cases gq with
  | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
    dsimp only [tryPauseAuthQuery1Key] at hSome; dsimp only [pqxdhAuthShCrSimImpl1Key, runAuthShCrSend]
    split_ifs at hSome ⊢
    exact runShCrInitiate4_pauseSome P AuthState.principals AuthState.spkBundles
      (pqxdhAuthShCrSimImpl1Key true S P) AuthResponse.noneResp _ _ bundle _ bIdx sIdx pk sk
      cont hst paused finishAuthSpk hV hSome
  | _ => cases hSome

theorem runAuthShCrSim1Key_eq_bind_empty {α : Type} (S : Setup) (P : Primitives)
    (A : AuthAdversary S) (f : AuthShCrState S → ProbComp α) :
    (runAuthShCrSim1Key S P A >>= fun (_, _, fh) => f fh) =
      (($ᵗ Bool >>= fun secb => pure (AuthState.empty S secb)) >>= fun b0 =>
        (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
          (StateT (AuthShCrState S) ProbComp) + pqxdhAuthShCrSimImpl1Key false S P) A.run).run
            { base := b0 } >>= fun x => f x.2) := by
  simp [runAuthShCrSim1Key]

private theorem badKemShCrProbAuthAt_le_kemShCrProb1Key (S : Setup) (P : Primitives)
    (idx : Nat) (A : AuthAdversary S) :
    badKemShCrProbAuthAt1Key S P idx A ≤
      (𝒟[kemShCrExpProb P (shcrChoosePkAuthAt1Key S P (idx / S.N_send_tot) (idx % S.N_send_tot) A)]
        {true}).toReal := by
  unfold badKemShCrProbAuthAt1Key shcrChoosePkAuthAt1Key
  rw [runAuthShCrSim1Key_eq_bind_empty S P A (fun fh =>
    pure (_root_.Proofs.SignalPqxdh.Security.hasBadKemShCrRecordsAt S P idx fh.initKemRecs fh.recvKemRecs))]
  exact ENNReal.toReal_mono (measure_ne_top _ _)
    (badKemShCrProbGenericAt_le_kemShCr P ($ᵗ Bool >>= fun secb => pure (AuthState.empty S secb))
      AuthState.spkBundles (pqxdhAuthShCrSimImpl1Key false S P) (pqxdhAuthShCrSimImpl1Key true S P)
      (tryPauseAuthQuery1Key S P) idx
      (fun _ hb0 => by simp_supp_at hb0; rcases hb0 with ⟨_, _, rfl⟩; rfl)
      (pqxdhAuthShCrSimImpl_clearFalse1Key S P)
      (pqxdhAuthShCrSimImpl_afterGen1Key S P (idx / S.N_send_tot))
      (pqxdhAuthShCrSimImpl_beforeGen1Key S P (idx / S.N_send_tot))
      (pqxdhAuthShCrSimImpl_validStep1Key S P (idx / S.N_send_tot))
      (pqxdhAuthShCrSimImpl_sendStep1Key S P)
      (pqxdhAuthShCrSimImpl_pauseNone1Key S P (idx % S.N_send_tot))
      (pqxdhAuthShCrSimImpl_pauseSome1Key S P (idx / S.N_send_tot) (idx % S.N_send_tot)) A.run)

/-! ## Shared query-bound step-invariant induction & zero-slot clamping -/

private theorem simulateQ_step_count_inv {S : Setup} {σ α : Type}
    (impl : QueryImpl (authSpec S) (StateT σ ProbComp))
    (p : (unifSpec + authSpec S).Domain → Bool) (Inv : σ → Prop) (cnt : σ → ℕ)
    (hStep : ∀ gq s, Inv s → ∀ y ∈ support ((impl gq).run s),
      Inv y.2 ∧ cnt y.2 ≤ cnt s + if p (.inr gq) then 1 else 0)
    (hInl : ∀ uq, p (.inl uq) = false)
    (oa : OracleComp (unifSpec + authSpec S) α) (n : ℕ)
    (hB : IsQueryBoundP oa (fun q => p q = true) n) (s : σ) (hInv : Inv s) :
    ∀ x ∈ support ((simulateQ (fullAuthImpl impl) oa).run s), Inv x.2 ∧ cnt x.2 ≤ cnt s + n := by
  induction oa using OracleComp.inductionOn generalizing n s with
  | pure _ =>
    intro x hx; simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hx
    subst hx; exact ⟨hInv, Nat.le_add_right _ _⟩
  | query_bind q k ih =>
    rw [isQueryBoundP_query_bind_iff] at hB
    cases q with
    | inl uq =>
      intro x hx; rw [simulateQ_run_query_inl, MonadAttach.mem_support_bind] at hx
      rcases hx with ⟨u, _, hx⟩
      exact ih u n (by simpa [hInl uq] using hB.2 u) s hInv x hx
    | inr gq =>
      intro x hx; rw [simulateQ_run_query_inr, MonadAttach.mem_support_bind] at hx
      rcases hx with ⟨y, hy, hx⟩
      rcases hStep gq s hInv y hy with ⟨hVy, hCy⟩
      cases hp : p (.inr gq)
      · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hCy
        rcases ih y.1 n (by simpa [hp] using hB.2 y.1) y.2 hVy x hx with ⟨hVx, hCx⟩
        exact ⟨hVx, by omega⟩
      · have hPos : 0 < n := hB.1.resolve_left (not_not.mpr hp)
        simp only [hp, ↓reduceIte] at hCy
        rcases ih y.1 (n - 1) (by simpa [hp] using hB.2 y.1) y.2 hVy x hx with ⟨hVx, hCx⟩
        exact ⟨hVx, by omega⟩

private theorem pqxdhAuthShCrSimImpl_validAuthSim_and_recvKemRecs1Key (embedTarget : Bool)
    (S : Setup) (P : Primitives) (gq : AuthQuery S) (hst : AuthShCrState S)
    (hV : ValidAuthSim S P hst.base) :
    ∀ x ∈ support ((pqxdhAuthShCrSimImpl1Key embedTarget S P gq).run hst),
      ValidAuthSim S P x.2.base ∧ x.2.recvKemRecs.length ≤ hst.recvKemRecs.length + 1 := by
  intro x hx
  cases gq with
  | genSPK u j =>
    dsimp only [pqxdhAuthShCrSimImpl1Key, runAuthShCrGenSPK, runShCrGenSPKGeneric, StateT.run] at hx
    have hCons : ∀ e, hst.base.spkBundles.any (fun (k, _) => k == (u.val, j.val)) = false →
        ValidAuthSim S P { hst.base with spkBundles := ((u.val, j.val), e) :: hst.base.spkBundles } :=
      fun e hF => ⟨hV.1, (validSpkBundles_cons S u j e hst.base.spkBundles hV.2.1 hF).1, hV.2.2⟩
    have hBase : x ∈ support ((liftShCrBase (genSpkBaseGeneric P AuthState.principals
        AuthState.spkBundles setAuthSpk AuthResponse.noneResp AuthResponse.bundleResp u j)).run hst) →
        ValidAuthSim S P x.2.base ∧ x.2.recvKemRecs.length ≤ hst.recvKemRecs.length + 1 := fun hx => by
      rcases (mem_support_liftShCrBase _ _ _).mp hx with ⟨y, hy, rfl⟩
      rcases mem_support_genSpkBaseGeneric P AuthState.principals AuthState.spkBundles setAuthSpk
        AuthResponse.noneResp AuthResponse.bundleResp u j hst.base y hy with rfl | ⟨_, _, _, _, _, _, hF, rfl⟩
      · exact ⟨hV, by simp⟩
      · exact ⟨hCons _ hF, by simp⟩
    have hTarget : x ∈ support ((genSpkTargetGeneric P AuthState.principals AuthState.spkBundles
        setAuthSpk AuthResponse.noneResp AuthResponse.bundleResp u j).run hst) →
        ValidAuthSim S P x.2.base ∧ x.2.recvKemRecs.length ≤ hst.recvKemRecs.length + 1 := fun hx => by
      rcases mem_support_genSpkTargetGeneric P AuthState.principals AuthState.spkBundles setAuthSpk
        AuthResponse.noneResp AuthResponse.bundleResp u j hst x hx with rfl | ⟨_, _, _, _, hF, rfl⟩
      · exact ⟨hV, by simp⟩
      · exact ⟨hCons _ hF, by simp⟩
    revert hx; cases embedTarget
    · exact hBase
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases hst.targetBIdx? with
      | none => exact hBase
      | some _ => dsimp only; split_ifs <;> [exact hTarget; exact hBase]
  | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
    dsimp only [pqxdhAuthShCrSimImpl1Key, runAuthShCrSend] at hx; split_ifs at hx
    · rcases mem_support_stateT_pure hx with rfl; exact ⟨hV, by simp⟩
    · rcases mem_support_runShCrInitiate4 P AuthState.principals AuthResponse.noneResp _ _ bundle _
        hst x hx with ⟨rfl, _⟩ | ⟨uInfo, _, _, rfl | ⟨ek, eph, spqr, ss, ct, ⟨resp, none | base'⟩, hout, rfl⟩⟩
      · exact ⟨hV, by simp⟩
      · exact ⟨hV, by simp⟩
      · exact ⟨hV, by simp [applyShCrFinish]⟩
      · exact ⟨finishAuthSimBase_validAuthSim S P _ bundle m0 m1 uInfo ek eph spqr ss ct
          hst.base hV (resp, some base') hout base' rfl, by simp [applyShCrFinish]⟩
  | recvOPK k j _ msg | recvNoOPK k j _ msg =>
    dsimp only [pqxdhAuthShCrSimImpl1Key] at hx; unfold runShCrAcceptGeneric at hx
    simp only [StateT.run_bind, MonadAttach.mem_support_bind] at hx; rcases hx with ⟨y, hy, hx⟩
    rcases (mem_support_liftShCrBase _ _ _).mp hy with ⟨z, hz, rfl⟩
    have hVz := pqxdhAuthSimImpl_validAuthSim_step1Key S P _ hst.base hV z hz
    rcases mem_support_recordAcceptKemGeneric P AuthState.spkBundles isNoneAuthShCrResp k j msg.hdr
      z.1 { hst with base := z.2 } x hx with rfl | ⟨_, _, _, _, _, rfl⟩ <;> exact ⟨hVz, by simp⟩
  | _ =>
    rcases (mem_support_liftShCrBase _ _ _).mp hx with ⟨z, hz, rfl⟩
    exact ⟨pqxdhAuthSimImpl_validAuthSim_step1Key S P _ hst.base hV z hz, by simp⟩

private def InitRecsBelowSendCount {S : Setup} {Base : Type} (hst : ShCrState S Base) : Prop :=
  ∀ i ∈ hst.initKemRecs, i.sendIdx < hst.sendCount

private theorem pqxdhAuthShCrSimImpl_false_countStep1Key (S : Setup) (P : Primitives)
    (q : AuthQuery S) (hst : AuthShCrState S) (hInv : InitRecsBelowSendCount hst) :
    ∀ x ∈ support ((pqxdhAuthShCrSimImpl1Key false S P q).run hst),
      InitRecsBelowSendCount x.2 ∧ x.2.sendCount ≤ hst.sendCount + 1 := by
  have hLift : ∀ (m : StateT (AuthState S) ProbComp AuthResponse),
      ∀ x ∈ support ((liftShCrBase m).run hst),
        InitRecsBelowSendCount x.2 ∧ x.2.sendCount ≤ hst.sendCount + 1 := fun _ _ hx => by
    rcases (mem_support_liftShCrBase _ _ _).mp hx with ⟨_, _, rfl⟩; exact ⟨hInv, Nat.le_succ _⟩
  cases q with
  | genSPK u j =>
    intro x hx
    change x ∈ support ((runShCrGenSPKGeneric false P AuthState.principals AuthState.spkBundles
      setAuthSpk AuthResponse.noneResp AuthResponse.bundleResp u j).run hst) at hx
    rw [runShCrGenSPKGeneric_false_run] at hx; exact hLift _ x hx
  | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
    intro x hx; dsimp only [pqxdhAuthShCrSimImpl1Key, runAuthShCrSend] at hx; split_ifs at hx
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hx
      subst hx; exact ⟨hInv, Nat.le_succ _⟩
    · rcases mem_support_runShCrInitiate4 P AuthState.principals AuthResponse.noneResp _ _ bundle _
        hst x hx with ⟨rfl, _⟩ | ⟨_, _, _, rfl | ⟨_, _, _, ss, ct, out, _, rfl⟩⟩
      · exact ⟨hInv, Nat.le_succ _⟩
      · exact ⟨fun i hi => Nat.lt_succ_of_lt (hInv i hi), le_rfl⟩
      · rcases applyShCrFinish_send _ bundle.pqspkB ss ct hst out with ⟨hcnt, hInit⟩
        refine ⟨fun i hi => ?_, le_of_eq hcnt⟩
        rw [hcnt]; rcases hInit i hi with hi' | ⟨hidx, _⟩
        · exact Nat.lt_succ_of_lt (hInv i hi')
        · rw [hidx]; exact Nat.lt_succ_self _
  | recvOPK k j _ msg | recvNoOPK k j _ msg =>
    intro x hx
    rcases runShCrAcceptGeneric_sendStep P AuthState.spkBundles isNoneAuthShCrResp
      (pqxdhAuthSimImpl1Key S P _) k j msg.hdr hst x hx with ⟨h1, h2⟩
    exact ⟨fun i hi => by rw [h1]; rw [h2] at hi; exact hInv i hi, by omega⟩
  | _ => exact hLift (pqxdhAuthSimImpl1Key S P _)

private theorem badKemShCrProbAuthAt1Key_eq_zero_of_le (S : Setup) (P : Primitives) (idx q : Nat)
    (A : AuthAdversary S) (hA : OracleComp.IsQueryBoundP A.run (fun q => isGameQuery q = true) q)
    (hle : q ≤ idx % S.N_send_tot) :
    badKemShCrProbAuthAt1Key S P idx A = 0 := by
  unfold badKemShCrProbAuthAt1Key
  have hZero :
      𝒟[runAuthShCrSim1Key S P A >>= fun (_, _, finalHst) =>
        (pure (hasBadKemShCrRecordsAt S P idx finalHst.initKemRecs finalHst.recvKemRecs) : ProbComp Bool)] =
      𝒟[runAuthShCrSim1Key S P A >>= fun _ => (pure false : ProbComp Bool)] := by
    refine OracleComp.evalDist_bind_congr_of_support _ _ _ (fun ⟨secb, b', fh⟩ ht => ?_)
    unfold runAuthShCrSim1Key at ht
    simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at ht
    obtain ⟨secb0, -, ⟨b0, fh0⟩, hx, hEq⟩ := ht
    injection hEq with _ hEq2; injection hEq2 with _ hEq3; subst hEq3
    obtain ⟨hInv, hCnt⟩ := simulateQ_step_count_inv (pqxdhAuthShCrSimImpl1Key false S P) isGameQuery
      InitRecsBelowSendCount (fun s : AuthShCrState S => s.sendCount)
      (fun gq s hI y hy => pqxdhAuthShCrSimImpl_false_countStep1Key S P gq s hI y hy)
      (fun _ => rfl) A.run q hA { base := AuthState.empty S secb0 } (fun _ hi => by simp at hi) _ hx
    dsimp only at hInv hCnt ⊢
    rw [hasBadKemShCrRecordsAt_eq_false_of_forall_ne S P idx _ _
      (fun i hi heq => by have := hInv i hi; change fh.sendCount ≤ 0 + q at hCnt; omega)]
  rw [hZero, OracleComp.evalDist_bind_const]; simp [evalDist_pure]

private theorem sum_range_mul_div_mod' (n m : Nat) (hm : 0 < m) (f : Nat → Nat → ℝ) :
    (∑ idx ∈ Finset.range (n * m), f (idx / m) (idx % m)) =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range m, f i j := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1; refine Finset.sum_congr rfl (fun j hj => ?_)
    have hj_lt : j < m := Finset.mem_range.mp hj
    rw [Nat.add_comm (k * m) j, Nat.add_mul_div_right j k hm, Nat.div_eq_of_lt hj_lt,
      Nat.zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj_lt]

/-! ## `PrimBaseSpec` equivalence and `badKemShCrProbAuth_le_kemShCr1Key` -/

private def shcrReductionAuthAtPair1Key (S : Setup) (b : QueryBudget) (bIdx sIdx : ℕ)
    (A : AuthAdversary S) : KemShCrAdv where
  State := AuthShCrFinishState S
  choosePk := choosePkAuthPrimAt1Key S b bIdx sIdx A
  findCollision := findCollisionAuthPrim1Key S b
  q_prim := primQueryBudget S b

private def toPaused1Key {S : Setup} (P : Primitives) (d : PausedShCrAuthData S) :
    PausedShCrKem S (AuthState S) where
  bundle := d.bundle
  resume := fun ss kemCt =>
    postKem4 d.sid d.bundle d.uInfo (finishAuthSimBase S P d.sid d.bundle d.m0 d.m1) d.hst ss kemCt >>=
      fun y => (simulateQ (fullAuthImpl (pqxdhAuthShCrSimImpl1Key true S P)) (d.cont y.1)).run y.2

private theorem simulateQ_pqxdhAuthShCrPrimImpl1Key (embedTarget : Bool) (S : Setup) (P : Primitives)
    (gq : AuthQuery S) (hst : AuthShCrState S) (hV : ValidAuthSim S P hst.base) :
    simulateQ (primBaseImpl P) ((pqxdhAuthShCrPrimImpl1Key embedTarget S gq).run hst) =
      (pqxdhAuthShCrSimImpl1Key embedTarget S P gq).run hst := by
  rcases validAuthSim_lengths_le S P hst.base hV with ⟨hPrin, hSpk, hOpk⟩
  have hLift : ∀ q, simulateQ (primBaseImpl P) ((liftShCrBasePrim (pqxdhAuthSimImplPrim1Key S q)).run hst) =
      (liftShCrBase (pqxdhAuthSimImpl1Key S P q)).run hst := fun q =>
    simulateQ_liftShCrBasePrim P _ _ hst
      (simulateQ_pqxdhAuthSimImplPrim1Key S P q hst.base hPrin hSpk hOpk hV.2.2.2)
  cases gq with
  | genSPK u j =>
    dsimp only [pqxdhAuthShCrPrimImpl1Key, pqxdhAuthShCrSimImpl1Key, runAuthShCrGenSPKPrim1Key,
      runAuthShCrGenSPK, runShCrGenSPKGeneric, StateT.run]
    split_ifs
    · exact hLift (.genSPK u j)
    · cases hst.targetBIdx? with
      | none => exact hLift (.genSPK u j)
      | some _ => dsimp only; split_ifs <;> [exact simulateQ_genSpkTargetAuthPrim S P u j hst; exact hLift (.genSPK u j)]
  | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
    dsimp only [pqxdhAuthShCrPrimImpl1Key, pqxdhAuthShCrSimImpl1Key]; split_ifs
    · rfl
    · exact simulateQ_runAuthShCrSendPrim S P _ u bundle m0 m1 hst hV
  | recvOPK k j _ msg | recvNoOPK k j _ msg =>
    dsimp only [pqxdhAuthShCrPrimImpl1Key, pqxdhAuthShCrSimImpl1Key]
    unfold runAuthShCrAcceptPrim1Key runShCrAcceptGeneric
    simp only [StateT.run_bind, simulateQ_bind, hLift]
    congr 1; ext x
    exact simulateQ_recordAcceptKemGenericPrim P AuthState.spkBundles isNoneAuthShCrResp k j msg.hdr x.1 x.2
  | _ => exact hLift _

private theorem simulateQ_runWithFuelAuthShCrPrim1Key (S : Setup) (P : Primitives)
    (oa : OracleComp (unifSpec + authSpec S) Bool) (hst : AuthShCrState S) (fuel : ℕ)
    (hV : ValidAuthSim S P hst.base)
    (hb : IsQueryBoundP oa (fun q => isGameQuery q = true) fuel) :
    simulateQ (primBaseImpl P) (runWithFuelAuthShCrPrim1Key S oa hst fuel) =
      (simulateQ (fullAuthImpl (pqxdhAuthShCrSimImpl1Key true S P)) oa).run hst := by
  induction oa using OracleComp.inductionOn generalizing hst fuel with
  | pure _ => simp [runWithFuelAuthShCrPrim1Key]
  | query_bind q oa ih =>
    rw [isQueryBoundP_query_bind_iff] at hb
    cases q with
    | inl uq =>
      simp only [runWithFuelAuthShCrPrim1Key, OracleComp.construct_query_bind, fullAuthImpl,
        QueryImpl.simulateQ_add_query_left, QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply,
        StateT.run_bind, StateT.run_monadLift, monadLift_self, pure_bind, bind_assoc,
        simulateQ_bind, simulateQ_embedUnif]
      exact bind_congr fun u => ih u hst fuel hV
        (by simpa only [show isGameQuery (.inl uq : ℕ ⊕ AuthQuery S) = false from rfl,
          Bool.false_eq_true, ↓reduceIte] using hb.2 u)
    | inr gq =>
      have hPos : 0 < fuel := hb.1.resolve_left (not_not.mpr rfl)
      cases fuel with
      | zero => omega
      | succ f =>
        simp only [runWithFuelAuthShCrPrim1Key, OracleComp.construct_query_bind, simulateQ_bind,
          simulateQ_pqxdhAuthShCrPrimImpl1Key true S P gq hst hV, StateT.run_bind,
          fullAuthImpl, QueryImpl.simulateQ_add_query_right]
        exact bind_congr_of_support _ _ _ fun x hx => ih x.1 x.2 f
          (pqxdhAuthShCrSimImpl_validAuthSim_and_recvKemRecs1Key true S P gq hst hV x hx).1
          (by simpa only [show isGameQuery (.inr gq : ℕ ⊕ AuthQuery S) = true from rfl,
            ↓reduceIte, Nat.add_sub_cancel] using hb.2 x.1)

private theorem simulateQ_stepUntilShCrFuelAuthPrim1Key (S : Setup) (P : Primitives) (sIdx : ℕ)
    (oa : OracleComp (unifSpec + authSpec S) Bool) (hst : AuthShCrState S) (fuel : ℕ)
    (hV : ValidAuthSim S P hst.base)
    (hb : IsQueryBoundP oa (fun q => isGameQuery q = true) fuel) :
    (Sum.map id (toPaused1Key P) <$>
      simulateQ (primBaseImpl P) (stepUntilShCrFuelAuthPrim1Key S sIdx oa hst fuel) =
      stepUntilShCr (pqxdhAuthShCrSimImpl1Key true S P) (tryPauseAuthQuery1Key S P sIdx) oa hst) ∧
    (∀ res ∈ support (simulateQ (primBaseImpl P) (stepUntilShCrFuelAuthPrim1Key S sIdx oa hst fuel)),
      match res with
      | Sum.inl done => done.2.recvKemRecs.length ≤ hst.recvKemRecs.length + fuel
      | Sum.inr d    => ValidPausedShCrAuthData S P (hst.recvKemRecs.length + fuel) d) := by
  have hMap : ∀ (gq : AuthQuery S) (cont : (authSpec S).Range gq → OracleComp (unifSpec + authSpec S) Bool)
      (hst' : AuthShCrState S),
      (tryPauseAuthQueryData S P sIdx gq cont hst').map (toPaused1Key P) =
        tryPauseAuthQuery1Key S P sIdx gq cont hst' := fun gq cont hst' => by
    cases gq with
    | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
      dsimp only [tryPauseAuthQueryData, tryPauseAuthQuery1Key, tryPause4]; split
      · rfl
      · cases preCheckAuthSim S P _ u bundle m0 m1 hst'.base with
        | none => rfl | some _ => dsimp only; split_ifs <;> rfl
    | _ => rfl
  induction oa using OracleComp.inductionOn generalizing hst fuel with
  | pure _ =>
    refine ⟨by simp [stepUntilShCrFuelAuthPrim1Key, stepUntilShCr], fun res hres => ?_⟩
    simp only [stepUntilShCrFuelAuthPrim1Key, OracleComp.construct_pure, simulateQ_pure,
      support_pure, Set.mem_singleton_iff] at hres; subst hres; exact Nat.le_add_right _ _
  | query_bind q oa ih =>
    rw [isQueryBoundP_query_bind_iff] at hb
    cases q with
    | inl uq =>
      have h_cont : ∀ u, IsQueryBoundP (oa u) (fun q => isGameQuery q = true) fuel := fun u => by
        simpa only [show isGameQuery (.inl uq : ℕ ⊕ AuthQuery S) = false from rfl,
          Bool.false_eq_true, ↓reduceIte] using hb.2 u
      simp only [stepUntilShCrFuelAuthPrim1Key, OracleComp.construct_query_bind, simulateQ_bind,
        simulateQ_embedUnif]
      refine ⟨?_, fun res hres => ?_⟩
      · rw [stepUntilShCr_query_inl, map_bind]
        exact bind_congr fun u => (ih u hst fuel hV (h_cont u)).1
      · rcases MonadAttach.mem_support_bind.mp hres with ⟨u, _, hres⟩
        exact (ih u hst fuel hV (h_cont u)).2 res hres
    | inr gq =>
      have hPos : 0 < fuel := hb.1.resolve_left (not_not.mpr rfl)
      cases fuel with
      | zero => omega
      | succ f =>
        have h_cont : ∀ r, IsQueryBoundP (oa r) (fun q => isGameQuery q = true) f := fun r => by
          simpa only [show isGameQuery (.inr gq : ℕ ⊕ AuthQuery S) = true from rfl,
            ↓reduceIte, Nat.add_sub_cancel] using hb.2 r
        simp only [stepUntilShCrFuelAuthPrim1Key, OracleComp.construct_query_bind, simulateQ_bind,
          simulateQ_tryPauseAuthQueryPrim S P sIdx gq oa hst hV, pure_bind]
        cases h_d : tryPauseAuthQueryData S P sIdx gq oa hst with
        | some d =>
          refine ⟨?_, fun res hres => ?_⟩
          · rw [stepUntilShCr_query_inr, ← hMap gq oa hst, h_d]; simp [simulateQ_pure]
          · simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hres; subst hres
            rcases tryPauseAuthQueryData_some_props S P sIdx gq oa hst d h_d with ⟨h_hst, h_cb⟩
            exact ⟨h_hst ▸ hV, f, by rw [h_hst]; omega, h_cb f h_cont⟩
        | none =>
          simp only [simulateQ_bind, simulateQ_pqxdhAuthShCrPrimImpl1Key true S P gq hst hV]
          refine ⟨?_, fun res hres => ?_⟩
          · rw [stepUntilShCr_query_inr, ← hMap gq oa hst, h_d, Option.map_none, map_bind]
            exact bind_congr_of_support _ _ _ fun x hx => (ih x.1 x.2 f
              (pqxdhAuthShCrSimImpl_validAuthSim_and_recvKemRecs1Key true S P gq hst hV x hx).1
              (h_cont x.1)).1
          · rcases MonadAttach.mem_support_bind.mp hres with ⟨x, hx, hres⟩
            have ⟨hVx, hRecx⟩ := pqxdhAuthShCrSimImpl_validAuthSim_and_recvKemRecs1Key true S P gq hst hV x hx
            have h_ih := (ih x.1 x.2 f hVx (h_cont x.1)).2 res hres
            cases res with
            | inl _ => omega
            | inr d => rcases h_ih with ⟨hVd, f', hf', hCont⟩; exact ⟨hVd, f', by omega, hCont⟩

private theorem kemShCrExp_shcrReductionAuthAtPair_eq1Key (S : Setup) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (b : QueryBudget) (bIdx sIdx : ℕ)
    (A : AuthAdversary S) (hA : QueryBounded A b) :
    kemShCrExp P (shcrReductionAuthAtPair1Key S b bIdx sIdx A) =
      kemShCrExpProb P (shcrChoosePkAuthAt1Key S P bIdx sIdx A) := by
  unfold kemShCrExp shcrReductionAuthAtPair1Key kemShCrExpProb shcrChoosePkAuthAt1Key
    shcrChoosePkGenericAt choosePkAuthPrimAt1Key findCollisionAuthPrim1Key
  dsimp only; congr 1; ext ⟨pk, sk⟩; simp_run
  refine bind_congr fun secb => ?_
  let initSt : AuthShCrState S :=
    { base := AuthState.empty S secb, targetBIdx? := some bIdx, targetPk := pk, targetSk := sk }
  have hNil := validEcLists_nil S
  have hV0 : ValidAuthSim S P initSt.base :=
    ⟨hNil.1, hNil.2.1, hNil.2.2.1, fun _ h => False.elim (List.not_mem_nil h)⟩
  have ⟨hSimStep, hSupStep⟩ := simulateQ_stepUntilShCrFuelAuthPrim1Key S P sIdx A.run initSt
    b.q_total hV0 (SignalPqxdh.QueryBounded.auth_total hA)
  rw [← hSimStep, bind_map_left]
  refine bind_congr_of_support _ _ _ fun res hres => ?_
  have hValidRes := hSupStep res hres
  have h_rec0 : initSt.recvKemRecs.length + b.q_total = b.q_total := Nat.zero_add _
  rw [h_rec0] at hValidRes
  cases res with
  | inl done =>
    dsimp only [Sum.map, Sum.elim, Function.comp_def, id] at hValidRes ⊢; congr 1; ext r
    cases hEnc : P.kemEncaps pk r with
    | none => rfl
    | some p =>
      rcases p with ⟨ss, ct⟩; dsimp only
      rw [pure_bind, simulateQ_extractCollidingKemCtPrim b.q_total P pk sk pk ct ss done.2.recvKemRecs hValidRes,
        pure_bind]
      exact kemShCrWin_pure_eq_of_cwf P hP hEnc
  | inr d =>
    dsimp only [Sum.map, Sum.elim, Function.comp_def, toPaused1Key] at hValidRes ⊢; congr 1; ext r
    cases hEnc : P.kemEncaps d.bundle.pqspkB r with
    | none => rfl
    | some p =>
      rcases p with ⟨ss, ct⟩; dsimp only; rcases hValidRes with ⟨hVd, f, hf_le, hCont⟩
      have hSimRes : simulateQ (primBaseImpl P) (resumePausedAuthPrim1Key S b.q_total d ss ct) =
          (toPaused1Key P d).resume ss ct := by
        unfold resumePausedAuthPrim1Key toPaused1Key; dsimp only
        rw [simulateQ_bind, simulateQ_postKemAuthPrim S P d.sid d.bundle d.m0 d.m1 d.uInfo d.hst ss ct]
        exact bind_congr_of_support _ _ _ fun y hy =>
          simulateQ_runWithFuelAuthShCrPrim1Key S P (d.cont y.1) y.2 b.q_total
            (postKem4_validAuthSim_and_recvKemRecs S P d.sid d.bundle d.m0 d.m1 d.uInfo
              d.hst ss ct hVd y hy).1 ((hCont y.1).mono (by omega))
      rw [simulateQ_bind, hSimRes, bind_assoc, bind_assoc]
      refine bind_congr_of_support _ _ _ fun z hz => ?_
      rcases MonadAttach.mem_support_bind.mp hz with ⟨y, hy, hz⟩
      have ⟨hVy, hRecy⟩ := postKem4_validAuthSim_and_recvKemRecs S P d.sid d.bundle d.m0 d.m1
        d.uInfo d.hst ss ct hVd y hy
      have ⟨_, hRecz⟩ := simulateQ_step_count_inv (pqxdhAuthShCrSimImpl1Key true S P) isGameQuery
        (fun s => ValidAuthSim S P s.base) (fun s => s.recvKemRecs.length)
        (fun gq s hI y' hy' => pqxdhAuthShCrSimImpl_validAuthSim_and_recvKemRecs1Key true S P gq s hI y' hy')
        (fun _ => rfl) (d.cont y.1) f (hCont y.1) y.2 hVy z hz
      rw [simulateQ_extractCollidingKemCtPrim b.q_total P pk sk d.bundle.pqspkB ct ss z.2.recvKemRecs
        (by rw [hRecy] at hRecz; omega), pure_bind]
      exact kemShCrWin_pure_eq_of_cwf P hP hEnc

private theorem badKemShCrProbAuth_le_kemShCr1Key (S : Setup) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b) :
    badKemShCrProbAuth1Key S P A.val ≤
      (S.N_spk_tot : ℝ) * (S.N_send_tot : ℝ) * KemShCrReal P (shcrReductionAuth1Key S b A) := by
  let M := min b.q_total S.N_send_tot
  have hMN : M ≤ S.N_send_tot := Nat.min_le_right _ _
  have hSum : badKemShCrProbAuth1Key S P A.val ≤
      ∑ idx ∈ Finset.range (S.N_spk_tot * S.N_send_tot), badKemShCrProbAuthAt1Key S P idx A.val :=
    toReal_any_range_le_sum (runAuthShCrSim1Key S P A.val) (S.N_spk_tot * S.N_send_tot)
      (fun idx (_, _, fh) => hasBadKemShCrRecordsAt S P idx fh.initKemRecs fh.recvKemRecs)
  rcases Nat.eq_zero_or_pos S.N_send_tot with hN0 | hNpos
  · simp only [hN0, Nat.mul_zero, Finset.range_zero, Finset.sum_empty] at hSum
    simpa [hN0] using hSum
  let f : Nat → Nat → ℝ := fun i j => badKemShCrProbAuthAt1Key S P (i * S.N_send_tot + j) A.val
  have hClamp : badKemShCrProbAuth1Key S P A.val ≤
      ∑ i ∈ Finset.range S.N_spk_tot, ∑ j ∈ Finset.range M, f i j := by
    refine hSum.trans (le_of_eq ?_)
    rw [Finset.sum_congr rfl (fun idx _ => show badKemShCrProbAuthAt1Key S P idx A.val =
          f (idx / S.N_send_tot) (idx % S.N_send_tot) by dsimp only [f]; rw [Nat.mul_comm, Nat.div_add_mod]),
        sum_range_mul_div_mod' S.N_spk_tot S.N_send_tot hNpos f]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hIco : ∑ j ∈ Finset.Ico M S.N_send_tot, f i j = 0 := Finset.sum_eq_zero fun j hj => by
      rcases Finset.mem_Ico.mp hj with ⟨h1, h2⟩
      exact badKemShCrProbAuthAt1Key_eq_zero_of_le S P _ b.q_total A.val
        (SignalPqxdh.QueryBounded.auth_total A.property)
        (by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h2]; omega)
    rw [← Finset.sum_range_add_sum_Ico _ hMN, hIco, add_zero]
  rcases Nat.eq_zero_or_pos M with hM0 | hMpos
  · simp only [hM0, Finset.range_zero, Finset.sum_empty, Finset.sum_const_zero] at hClamp
    exact hClamp.trans (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ENNReal.toReal_nonneg)
  have hMulSum : ((S.N_spk_tot * M : ℕ) : ℝ) * KemShCrReal P (shcrReductionAuth1Key S b A) =
      ∑ i ∈ Finset.range S.N_spk_tot, ∑ j ∈ Finset.range M,
        KemShCrReal P (shcrReductionAuthAtPair1Key S b i j A.val) := by
    have hSwap : 𝒟[kemShCrExp P (shcrReductionAuth1Key S b A)] =
        𝒟[sampleIndexRange (S.N_spk_tot * M) >>= fun idx =>
          kemShCrExp P (shcrReductionAuthAtPair1Key S b (idx / M) (idx % M) A.val)] := by
      unfold kemShCrExp _root_.SignalPqxdh.Security.shcrReductionAuth1Key
        _root_.SignalPqxdh.Security.shcrReductionAuthCore1Key shcrReductionAuthAtPair1Key
      dsimp only; simp only [simulateQ_bind, simulateQ_embedUnif, bind_assoc]
      rw [OracleComp.evalDist_bind_bind_swap]; rfl
    unfold KemShCrReal KemShCr; rw [hSwap, mul_toReal_sampleIndexRange_bind_eq_sum]
    exact sum_range_mul_div_mod' S.N_spk_tot M hMpos fun i j =>
      (𝒟[kemShCrExp P (shcrReductionAuthAtPair1Key S b i j A.val)] {true}).toReal
  calc badKemShCrProbAuth1Key S P A.val
      ≤ ∑ i ∈ Finset.range S.N_spk_tot, ∑ j ∈ Finset.range M, f i j := hClamp
    _ ≤ ∑ i ∈ Finset.range S.N_spk_tot, ∑ j ∈ Finset.range M,
          KemShCrReal P (shcrReductionAuthAtPair1Key S b i j A.val) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => ?_
        have hlt : j < S.N_send_tot := lt_of_lt_of_le (Finset.mem_range.mp hj) hMN
        have h := badKemShCrProbAuthAt_le_kemShCrProb1Key S P (i * S.N_send_tot + j) A.val
        rw [show (i * S.N_send_tot + j) / S.N_send_tot = i by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ hNpos, Nat.div_eq_of_lt hlt, Nat.zero_add],
            show (i * S.N_send_tot + j) % S.N_send_tot = j by
              rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]] at h
        unfold KemShCrReal KemShCr
        rwa [kemShCrExp_shcrReductionAuthAtPair_eq1Key S P hP b i j A.val A.property]
    _ = ((S.N_spk_tot * M : ℕ) : ℝ) * KemShCrReal P (shcrReductionAuth1Key S b A) := hMulSum.symm
    _ ≤ (S.N_spk_tot : ℝ) * (S.N_send_tot : ℝ) * KemShCrReal P (shcrReductionAuth1Key S b A) := by
        push_cast
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by exact_mod_cast hMN) (Nat.cast_nonneg _)) ENNReal.toReal_nonneg

/-! ## One-key EC & KEM collision step bounds -/

private theorem pqxdhAuthImpl_ec_step1Key (useRo checkAuth : Bool) (S : Setup) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (q : AuthQuery S) (st : AuthState S) (s1 s2 : Nat)
    (hV : ValidAuthEc S P st) :
    (∀ x ∈ support ((pqxdhAuthImpl1KeyG useRo checkAuth S P q).run st), ValidAuthEc S P x.2) ∧
    probExpect ((pqxdhAuthImpl1KeyG useRo checkAuth S P q).run st)
      (fun x => ecPairPotential P (ecTaggedAuth S P x.2) s1 s2) ≤
      ecPairPotential P (ecTaggedAuth S P st) s1 s2 := by
  let Goal : StateT (AuthState S) ProbComp AuthResponse → Prop := fun m =>
    (∀ x ∈ support (m.run st), ValidAuthEc S P x.2) ∧
    probExpect (m.run st) (fun x => ecPairPotential P (ecTaggedAuth S P x.2) s1 s2) ≤
      ecPairPotential P (ecTaggedAuth S P st) s1 s2
  change Goal _
  let proj := fun s : AuthState S =>
    (s.principals, s.spkBundles, s.opkEntries, s.sessions, s.usedSendSessions)
  have h_from_proj : ∀ s : AuthState S, proj s = proj st →
      ValidAuthEc S P s ∧ ecTaggedAuth S P s = ecTaggedAuth S P st := fun s hs => by
    simp only [proj, Prod.mk.injEq] at hs; rcases hs with ⟨hp, hsb, hop, hss, hus⟩
    exact ⟨by unfold ValidAuthEc ValidEcLists sessPksAuth at hV ⊢; rw [hp, hsb, hop, hss, hus]; exact hV,
      by unfold ecTaggedAuth sessPksAuth; rw [hp, hsb, hop, hss]⟩
  have hPres : ∀ {m}, PreservesAt proj st m → Goal m := fun hp =>
    ⟨fun x hx => (h_from_proj x.2 (hp x hx)).1,
     probExpect_const_le_of_support _ _ _ fun x hx => by rw [(h_from_proj x.2 (hp x hx)).2]⟩
  have hPure : Goal (pure AuthResponse.noneResp) := hPres (PreservesAt.pure _ _ _)
  rcases hV with ⟨⟨hVP, hVS, hVO, hVSess⟩, hUsed⟩
  cases q with
  | initPrin u =>
    unfold Goal pqxdhAuthImpl1KeyG; simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases hFresh : st.principals.any (fun (idx, _) => idx == u.val)
    · simp only [Bool.false_eq_true, ↓reduceIte]; simp_run
      let mkP : Bytes → PrincipalEntry := fun sk =>
        { secIKA0 := sk, ikAPk := P.x25519Base sk, secIKAsign := sk, ikSignPk := P.x25519Base sk, corrupted := false }
      refine ⟨fun x hx => ?_, ?_⟩
      · simp_supp_at hx; rcases hx with ⟨_, _, rfl⟩
        exact ⟨⟨(validPrincipals_cons S u _ st.principals hVP hFresh).1, hVS, hVO, hVSess⟩, hUsed⟩
      · simp only [probExpect_bind, probExpect_pure]
        exact probExpect_ecTaggedFromLists_cons_prin_le S P hP u st.principals st.spkBundles
          st.opkEntries (sessPksAuth S P st) (validPrincipals_cons S u (mkP []) st.principals hVP hFresh).2
          mkP (fun _ => rfl) s1 s2
    · exact hPure
  | corruptIK u =>
    unfold Goal pqxdhAuthImpl1KeyG; simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases st.principals.find? (fun (idx, _) => idx == u.val) with
    | none => exact hPure
    | some _ =>
      simp_run; simp only [probExpect_pure]
      have h_corr := validPrincipals_map_corrupted S P u.val st.principals hVP
      exact ⟨fun x hx => by rw [support_pure, Set.mem_singleton_iff] at hx; subst hx
                            exact ⟨⟨h_corr.1, hVS, hVO, hVSess⟩, hUsed⟩,
        by unfold ecTaggedAuth ecTaggedFromLists; dsimp only [sessPksAuth]; rw [h_corr.2]⟩
  | genSPK u j =>
    unfold Goal pqxdhAuthImpl1KeyG; simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases hFresh : st.spkBundles.any (fun (k, _) => k == (u.val, j.val))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases st.principals.find? (fun (idx, _) => idx == u.val) with
      | none => exact hPure
      | some p =>
        rcases p with ⟨_, uEntry⟩; simp_run
        refine ⟨fun x hx => ?_, ?_⟩
        · simp_supp_at hx; rcases hx with ⟨_, _, _, _, ⟨_, _⟩, _, _, _, rfl⟩
          exact ⟨⟨hVP, (validSpkBundles_cons S u j _ st.spkBundles hVS hFresh).1, hVO, hVSess⟩, hUsed⟩
        · simp only [probExpect_bind, probExpect_pure]
          rw [probExpect_swap sampleScalar32 sampleRandom64]
          apply probExpect_const_le_of_support; intro rSpk _
          rw [probExpect_swap sampleScalar32 (sampleKemKeyGen P)]
          apply probExpect_const_le_of_support; rintro ⟨pqspkPk, pqspkSk⟩ _
          rw [probExpect_swap sampleScalar32 sampleRandom64]
          apply probExpect_const_le_of_support; intro rPq _
          let mkS : Bytes → SpkBundleEntry := fun spkSk =>
            { spkSk := spkSk, spkPk := P.x25519Base spkSk,
              spkSig := P.sigSign uEntry.secIKAsign (encodeEC (P.x25519Base spkSk)) rSpk,
              pqspkSk := pqspkSk, pqspkPk := pqspkPk,
              pqspkSig := P.sigSign uEntry.secIKAsign (encodeKEM pqspkPk) rPq }
          exact probExpect_ecTaggedFromLists_cons_spk_le S P hP u j st.principals st.spkBundles
            st.opkEntries (sessPksAuth S P st) hVP
            (validSpkBundles_cons S u j (mkS []) st.spkBundles hVS hFresh).2 mkS (fun _ => rfl) s1 s2
    · exact hPure
  | genOPK u j o =>
    unfold Goal pqxdhAuthImpl1KeyG; simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases hFresh : st.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val))
    · simp only [Bool.false_eq_true, ↓reduceIte]; simp_run
      let mkO : Bytes → OpkEntry := fun sk => { opkSk := sk, opkPk := P.x25519Base sk, consumed := false }
      refine ⟨fun x hx => ?_, ?_⟩
      · simp_supp_at hx; rcases hx with ⟨_, _, rfl⟩
        exact ⟨⟨hVP, hVS, (validOpkEntries_cons S u j o _ st.opkEntries hVO hFresh).1, hVSess⟩, hUsed⟩
      · simp only [probExpect_bind, probExpect_pure]
        exact probExpect_ecTaggedFromLists_cons_opk_le S P hP u j o st.principals st.spkBundles
          st.opkEntries (sessPksAuth S P st) hVP hVS
          (validOpkEntries_cons S u j o (mkO []) st.opkEntries hVO hFresh).2 mkO (fun _ => rfl) s1 s2
    · exact hPure
  | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
    unfold Goal pqxdhAuthImpl1KeyG; simp only [StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs
    · exact hPure
    · first
      | exact runAuthSend_ec_step useRo S P hP (.sendOPK u i) trivial u bundle m0 m1 st s1 s2
          ⟨⟨hVP, hVS, hVO, hVSess⟩, hUsed⟩
      | exact runAuthSend_ec_step useRo S P hP (.sendNoOPK u i) trivial u bundle m0 m1 st s1 s2
          ⟨⟨hVP, hVS, hVO, hVSess⟩, hUsed⟩
  | recvOPK k j o msg =>
    let projOpk := fun s : AuthState S =>
      (s.principals, s.spkBundles,
       s.opkEntries.map (fun (idx, o) => (ecOpkSlotIdx S idx, P.pow8 o.opkPk)),
       s.opkEntries.map Prod.fst, s.sessions, s.usedSendSessions)
    have h_step1 : ∀ (s : AuthState S) w u t so ro rc rrc,
        projOpk { s with
          hasWonAuth := w,
          opkEntries := s.opkEntries.map (fun (idx, e) =>
            if idx == (k.val, j.val, o.val) then (idx, { e with consumed := true }) else (idx, e)),
          usedRecvOPK := u, seenKyberBaseKeys := t, sentOPKEvents := so,
          recvdOPKEvents := ro, roCache := rc, rootRoCache := rrc } = projOpk s :=
      fun s _ _ _ _ _ _ _ => Prod.ext rfl (Prod.ext rfl (Prod.ext
        (opkEntries_map_markConsumed _ s.opkEntries _ fun _ _ => rfl) (Prod.ext
        (opkEntries_map_markConsumed _ s.opkEntries Prod.fst fun _ _ => rfl) (Prod.ext rfl rfl))))
    have hp : PreservesAt projOpk st (pqxdhAuthImpl1KeyG useRo checkAuth S P (.recvOPK k j o msg)) := by
      unfold pqxdhAuthImpl1KeyG; dsimp only
      repeat (first
        | with_reducible apply PreservesAt.pure | with_reducible apply PreservesAt.get_bind
        | (with_reducible apply PreservesAt.liftM_bind; intro _)
        | (with_reducible apply PreservesAt.set_bind; first | rfl | exact h_step1 _ _ _ _ _ _ _ _) | split)
    suffices h_supp : ∀ x ∈ support ((pqxdhAuthImpl1KeyG useRo checkAuth S P (.recvOPK k j o msg)).run st),
        ValidAuthEc S P x.2 ∧ ecTaggedAuth S P x.2 = ecTaggedAuth S P st from
      ⟨fun x hx => (h_supp x hx).1,
       probExpect_const_le_of_support _ _ _ fun x hx => by rw [(h_supp x hx).2]⟩
    intro x hx; have h_eq := hp x hx; simp only [projOpk, Prod.mk.injEq] at h_eq
    rcases h_eq with ⟨hp1, hp2, hp3, hp4, hsess, hp6⟩
    have hp5 : sessPksAuth S P x.2 = sessPksAuth S P st := by unfold sessPksAuth; rw [hsess]
    exact ⟨⟨⟨hp1 ▸ hVP, hp2 ▸ hVS, validOpkEntries_of_map_fst_eq hp4 hVO, hp5 ▸ hVSess⟩,
      by rw [hp6, hp5, hUsed]⟩, by unfold ecTaggedAuth ecTaggedFromLists; rw [hp1, hp2, hp3, hp5]⟩
  | _ => refine hPres ?_; unfold pqxdhAuthImpl1KeyG; dsimp only; prove_preserves_at

private theorem pqxdhAuthImpl_valid_and_potential_le1Key (useRo checkAuth : Bool) (S : Setup)
    (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P) (b1 b2 : Nat)
    (q : AuthQuery S) (st : AuthState S) (hV : ValidSpkBundlesKem S st.spkBundles) :
    (∀ x ∈ support ((pqxdhAuthImpl1KeyG useRo checkAuth S P q).run st),
        ValidSpkBundlesKem S x.2.spkBundles) ∧
    probExpect ((pqxdhAuthImpl1KeyG useRo checkAuth S P q).run st)
      (fun x => kemPairPotential S x.2.spkBundles b1 b2) ≤
      kemPairPotential S st.spkBundles b1 b2 := by
  cases q with
  | initPrin u =>
    have hp : PreservesAt AuthState.spkBundles st (pqxdhAuthImpl1KeyG useRo checkAuth S P (.initPrin u)) := by
      unfold pqxdhAuthImpl1KeyG; dsimp only; prove_preserves_at
    exact ⟨fun x hx => (hp x hx) ▸ hV,
      probExpect_const_le_of_support _ _ _ (fun x hx => by rw [hp x hx])⟩
  | _ =>
    rw [SignalPqxdh.pqxdhAuthImpl1KeyG_eq_of_ne_initPrin useRo checkAuth S P _ (by intro _ h; cases h)]
    exact pqxdhAuthImpl_valid_and_potential_le useRo checkAuth S P hP b1 b2 _ st hV

/-! ## `G2.1 → G3` hybrid-to-`KemShCr` coupling -/

theorem map_base_pqxdhAuthHybridKoskImpl_g3_1Key (S : Setup) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (q : AuthQuery S) (hst : AuthHybridState S) :
    Prod.map id AuthHybridState.base <$> (pqxdhAuthHybridKoskImpl1Key .g3 true true S P q).run hst =
      (pqxdhAuthWithProvFrozenImpl1Key S P (checkBundleProvenanceExact P) q).run hst.base := by
  by_cases hInit : ∃ u, q = .initPrin u
  · rcases hInit with ⟨u, rfl⟩
    unfold pqxdhAuthWithProvFrozenImpl1Key freezeImpl pqxdhAuthHybridKoskImpl1Key liftAuthBase
    rw [pqxdhAuthWithProvImpl1Key_eq_1KeyG S P _ _ (by intro _ _ _ _ _ h; cases h)
      (by intro _ _ _ _ _ h; cases h)]
    cases hWon : hst.base.hasWonAuth <;>
      simp [hWon, StateT.run_bind, StateT.run_get, StateT.run_monadLift, monadLift_self,
        StateT.run_set, StateT.run_pure, bind_assoc, pure_bind, map_eq_bind_pure_comp, Prod.map]
  · have hNe : ∀ u, q ≠ .initPrin u := fun u h => hInit ⟨u, h⟩
    have hF : pqxdhAuthWithProvFrozenImpl1Key S P (checkBundleProvenanceExact P) q =
        pqxdhAuthWithProvFrozenImpl S P (checkBundleProvenanceExact P) q := by
      unfold pqxdhAuthWithProvFrozenImpl1Key pqxdhAuthWithProvFrozenImpl freezeImpl
      rw [pqxdhAuthWithProvImpl1Key_eq_of_ne_initPrin _ _ _ q hNe]
    rw [hF, pqxdhAuthHybridKoskImpl1Key_eq_of_ne_initPrin .g3 true true S P q hNe]
    exact (pqxdhAuthHybridKoskImpl_g3_commutes_base S P hP q hst).symm

@[expose] def runAuthKoskG3_1Key (S : Setup) (P : Primitives) (A : AuthAdversary S) :
    ProbComp (Bool × Bool × AuthHybridState S) :=
  runAuth1KeyState (AuthHybridState.empty S) (pqxdhAuthHybridKoskImpl1Key .g3 true true S P) A

@[expose] def pqxdhAuthHybridKoskUnfrozenImpl1Key (S : Setup) (P : Primitives) :
    QueryImpl (authSpec S) (StateT (AuthHybridState S) ProbComp)
  | .sendOPK u i bundle m0 m1 => do
    if bundle.opkB?.isNone then return .noneResp
    runAuthHybridSendKosk .g3 true S P (.sendOPK u i) u bundle m0 m1
  | .sendNoOPK u i bundle m0 m1 => do
    if bundle.opkB?.isSome then return .noneResp
    runAuthHybridSendKosk .g3 true S P (.sendNoOPK u i) u bundle m0 m1
  | q_other =>
    StateT.mk (fun h =>
      (pqxdhAuthHybridKoskImpl1Key .g3 true true S P q_other).run (clearHybridWon h))

theorem pqxdhAuthHybridKoskImpl_g3_eq_freeze1Key (S : Setup) (P : Primitives)
    (q : AuthQuery S) (h : AuthHybridState S) :
    (pqxdhAuthHybridKoskImpl1Key .g3 true true S P q).run h =
      (freezeImpl (fun h : AuthHybridState S => h.base.hasWonAuth)
        (fun _ => .noneResp) (pqxdhAuthHybridKoskUnfrozenImpl1Key S P) q).run h := by
  simp only [freezeImpl, StateT.run_bind, StateT.run_get, pure_bind]
  cases hWon : h.base.hasWonAuth
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases q with
    | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ =>
      unfold pqxdhAuthHybridKoskImpl1Key pqxdhAuthHybridKoskUnfrozenImpl1Key
      simp [StateT.run_bind, StateT.run_get, pure_bind, hWon]
    | _ =>
      change (pqxdhAuthHybridKoskImpl1Key .g3 true true S P _).run h =
        (pqxdhAuthHybridKoskImpl1Key .g3 true true S P _).run (clearHybridWon h)
      rw [clearHybridWon_eq_self h hWon]
  · unfold pqxdhAuthHybridKoskImpl1Key; simp [StateT.run_bind, StateT.run_get, pure_bind, hWon]

private def runAuthKoskG3Unfrozen1Key (S : Setup) (P : Primitives) (A : AuthAdversary S) :
    ProbComp (Bool × Bool × AuthHybridState S) :=
  runAuth1KeyState (AuthHybridState.empty S) (pqxdhAuthHybridKoskUnfrozenImpl1Key S P) A

@[expose] def pqxdhAuthHybridShCrImpl1Key (S : Setup) (P : Primitives) :
    QueryImpl (authSpec S) (StateT (AuthHybridShCrState S) ProbComp)
  | .sendOPK u i bundle m0 m1 =>
    if bundle.opkB?.isNone then pure .noneResp
    else runShCrInitiate4 P (fun h => h.base.principals) AuthResponse.noneResp
      (fun h => preCheckAuthSim S P (.sendOPK u i) u bundle m0 m1 h.base) (.sendOPK u i) bundle
      (finishAuthHybridG3Base S P (.sendOPK u i) bundle m0 m1)
  | .sendNoOPK u i bundle m0 m1 =>
    if bundle.opkB?.isSome then pure .noneResp
    else runShCrInitiate4 P (fun h => h.base.principals) AuthResponse.noneResp
      (fun h => preCheckAuthSim S P (.sendNoOPK u i) u bundle m0 m1 h.base) (.sendNoOPK u i) bundle
      (finishAuthHybridG3Base S P (.sendNoOPK u i) bundle m0 m1)
  | .recvOPK k j o msg =>
    runShCrAcceptGeneric P (fun h => h.base.spkBundles) isNoneAuthShCrResp
      (pqxdhAuthHybridKoskUnfrozenImpl1Key S P (.recvOPK k j o msg)) k j msg.hdr
  | .recvNoOPK k j l msg =>
    runShCrAcceptGeneric P (fun h => h.base.spkBundles) isNoneAuthShCrResp
      (pqxdhAuthHybridKoskUnfrozenImpl1Key S P (.recvNoOPK k j l msg)) k j msg.hdr
  | q_other => liftShCrBase (pqxdhAuthHybridKoskUnfrozenImpl1Key S P q_other)

private def runAuthHybridShCr1Key (S : Setup) (P : Primitives) (A : AuthAdversary S) :
    ProbComp (Bool × Bool × AuthHybridShCrState S) :=
  runAuth1KeyState (fun secb => { base := AuthHybridState.empty S secb }) (pqxdhAuthHybridShCrImpl1Key S P) A

private theorem runAuthHybridShCr_map_base1Key (S : Setup) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (A : AuthAdversary S) :
    (fun (secb, b', finalHst) => (secb, b', finalHst.base)) <$> runAuthHybridShCr1Key S P A =
      runAuthKoskG3Unfrozen1Key S P A :=
  map_runAuth1KeyState ShCrState.base _ _ (fun _ => rfl) _ _ (fun kq hst => by
    cases kq with
    | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
      dsimp only [pqxdhAuthHybridShCrImpl1Key, pqxdhAuthHybridKoskUnfrozenImpl1Key]; split_ifs
      · simp [StateT.run_pure, Prod.map]
      · exact map_base_runAuthHybridShCrSend S P hP _ u bundle m0 m1 hst
    | recvOPK k j _ msg | recvNoOPK k j _ msg =>
      exact map_base_runShCrAcceptGeneric P (fun h : AuthHybridState S => h.base.spkBundles)
        isNoneAuthShCrResp (pqxdhAuthHybridKoskUnfrozenImpl1Key S P _) k j msg.hdr hst
    | _ => exact map_base_liftShCrBase (pqxdhAuthHybridKoskUnfrozenImpl1Key S P _) hst) A

private theorem runAuthHybridShCr_map_shcr1Key (S : Setup) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (A : AuthAdversary S) :
    (fun (secb, b', finalHst) => (secb, b', mapShCrBase (projHybridToSim S P) finalHst)) <$>
      runAuthHybridShCr1Key S P A = runAuthShCrSim1Key S P A := by
  have hClear : ∀ (q : AuthQuery S) (h : AuthHybridState S),
      Prod.map id (projHybridToSim S P) <$>
        (pqxdhAuthHybridKoskImpl1Key .g3 true true S P q).run (clearHybridWon h) =
      (pqxdhAuthSimImpl1Key S P q).run (projHybridToSim S P h) := fun q h => by
    have hComp : Prod.map id (projHybridToSim S P) <$>
        (pqxdhAuthHybridKoskImpl1Key .g3 true true S P q).run (clearHybridWon h) =
        Prod.map id (projAuthSim S P) <$> (Prod.map id eraseOpkAuthSessions <$>
          (Prod.map id AuthHybridState.base <$>
            (pqxdhAuthHybridKoskImpl1Key .g3 true true S P q).run (clearHybridWon h))) := by
      simp only [Functor.map_map]; rfl
    rw [hComp, map_base_pqxdhAuthHybridKoskImpl_g3_1Key S P hP q (clearHybridWon h)]
    change Prod.map id (projAuthSim S P) <$> (Prod.map id eraseOpkAuthSessions <$>
        (pqxdhAuthWithProvImpl1Key S P (checkBundleProvenanceExact P) q).run (clearHybridWon h).base) = _
    unfold eraseOpkAuthSessions
    rw [(pqxdhAuthWithProvImpl1Key_commutes_mapAuthSessions S P eraseOpkTriples
          (checkBundleProvenanceNoOpk P) (checkBundleProvenanceExact P)
          (checkBundleProvenanceNoOpk_eq_eraseOpk_exact P) q (clearHybridWon h).base).symm]
    exact (pqxdhAuthSimImpl_commutes_projAuthSim1Key S P hP q
      (eraseOpkAuthSessions (clearHybridWon h).base)).symm
  exact map_runAuth1KeyState (mapShCrBase (projHybridToSim S P)) _ _
    (fun secb => by
      dsimp only [mapShCrBase, projHybridToSim, AuthHybridState.empty,
        eraseOpkAuthSessions, mapAuthSessions_empty, projAuthSim_empty])
    _ _ (fun kq hst => by
      cases kq with
      | genSPK u j =>
        unfold pqxdhAuthHybridShCrImpl1Key pqxdhAuthShCrSimImpl1Key runAuthShCrGenSPK
        rw [runShCrGenSPKGeneric_false_run]
        exact mapShCrBase_liftShCrBase (projHybridToSim S P) _ _ hst (hClear (.genSPK u j) hst.base)
      | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
        dsimp only [pqxdhAuthHybridShCrImpl1Key, pqxdhAuthShCrSimImpl1Key, runAuthShCrSend]; split_ifs
        · simp [StateT.run_pure, Prod.map]
        · exact mapShCrBase_runShCrInitiate4 P (projHybridToSim S P) (fun h => h.base.principals)
            AuthState.principals AuthResponse.noneResp _ _ _ bundle _ _ hst rfl
            (by unfold preCheckAuthSim projHybridToSim projAuthSim eraseOpkAuthSessions mapAuthSessions
                dsimp only; rw [koskBundleOk_map_cache])
            (fun uInfo hpc ek eph spqr ss ct =>
              map_projHybridToSim_finishAuthHybridG3Base S P _ bundle m0 m1 uInfo ek eph spqr ss ct
                hst.base (preCheckAuthSim_peerPrincipal S P _ u bundle m0 m1 hst.base.base uInfo hpc))
      | recvOPK k j _ msg | recvNoOPK k j _ msg =>
        refine mapShCrBase_runShCrAcceptGeneric P (projHybridToSim S P)
          (fun h => h.base.spkBundles) AuthState.spkBundles isNoneAuthShCrResp _ _ k j msg.hdr hst ?_
          (fun _ => rfl)
        dsimp only [pqxdhAuthHybridKoskUnfrozenImpl1Key, StateT.run_mk]; exact hClear _ hst.base
      | _ =>
        refine mapShCrBase_liftShCrBase (projHybridToSim S P) _ _ hst ?_
        dsimp only [pqxdhAuthHybridKoskUnfrozenImpl1Key, StateT.run_mk]; exact hClear _ hst.base) A

private theorem pqxdhAuthHybridKoskImpl_recv_step1Key (S : Setup) (P : Primitives)
    (k : Fin S.N_id) (j : Fin S.N_recv) (arm : Fin S.N_opk ⊕ Fin S.N_no_opk) (msg : PreKeyMsg)
    (h : AuthHybridState S) : SatisfiesAt (RecvHybridStep P k j msg.hdr h) h
      (pqxdhAuthHybridKoskUnfrozenImpl1Key S P
        (arm.elim (fun o => .recvOPK k j o msg) (fun l => .recvNoOPK k j l msg))) := by
  have h0 : RecvHybridStep P k j msg.hdr h (clearHybridWon h) := ⟨rfl, rfl, Or.inl rfl⟩
  rcases arm with o | o <;> (
    change SatisfiesAt (RecvHybridStep P k j msg.hdr h) (clearHybridWon h)
      (pqxdhAuthHybridKoskImpl1Key .g3 true true S P _)
    unfold pqxdhAuthHybridKoskImpl1Key; apply SatisfiesAt.get_bind; dsimp only [clearHybridWon]
    simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    refine SatisfiesAt.ite_return _ _ _ _ h0 fun _ => SatisfiesAt.ite_return _ _ _ _ h0 fun _ =>
      SatisfiesAt.ite_return _ _ _ _ h0 fun _ => ?_
    rcases hPk : h.base.principals.find? (fun (idx, _) => idx == k.val) with _ | ⟨_, kEntry⟩
    · rw [hPk]; exact SatisfiesAt.pure _ _ _ h0
    rw [hPk]; dsimp only
    rcases hfind : h.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with _ | ⟨idxPair, bEntry⟩
    · rw [hfind]; exact SatisfiesAt.pure _ _ _ h0
    rw [hfind]; dsimp only
    first
    | (refine SatisfiesAt.ite_return _ _ _ _ h0 fun _ => ?_)
    | (rcases hPo : h.base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) with _ | ⟨_, oEntry⟩
       · rw [hPo]; exact SatisfiesAt.pure _ _ _ h0
       rw [hPo]; dsimp only
       refine SatisfiesAt.ite_return _ _ _ _ h0 fun _ => SatisfiesAt.ite_return _ _ _ _ h0 fun _ => ?_)
    cases hdec : P.kemDecaps bEntry.pqspkSk msg.hdr.kemCt with
    | none => exact SatisfiesAt.pure _ _ _ h0
    | some ss =>
      dsimp only; apply SatisfiesAt.set_bind; apply SatisfiesAt.liftM_bind; intro sr; apply SatisfiesAt.set_bind
      have h1 : ∀ s' : AuthHybridState S,
          s'.initKemRecs = h.initKemRecs → s'.base.spkBundles = h.base.spkBundles →
          s'.recvKemRecs =
            ({ k := k.val, j := j.val, pqspkPk := bEntry.pqspkPk, pqspkSk := bEntry.pqspkSk,
               kemCt := msg.hdr.kemCt, kemSs := ss } : _root_.SignalPqxdh.Security.RecvKemRecord) ::
              h.recvKemRecs →
          RecvHybridStep P k j msg.hdr h s' := fun _ hI hS hR =>
        ⟨hI, hS, Or.inr ⟨idxPair, bEntry, ss, hfind, hdec, hR⟩⟩
      cases sr.1 with
      | none => exact SatisfiesAt.pure _ _ _ (h1 _ rfl rfl rfl)
      | some _ =>
        cases findHonestPrincipal P h.base.principals msg.hdr.ikAPk <;> dsimp only
        · apply SatisfiesAt.set_bind; exact SatisfiesAt.pure _ _ _ (h1 _ rfl rfl rfl)
        · split_ifs <;> (apply SatisfiesAt.set_bind; exact SatisfiesAt.pure _ _ _ (h1 _ rfl rfl rfl)))

theorem authHybridKoskUnfrozen_recsSub1Key (S : Setup) (P : Primitives)
    (q : AuthQuery S) (h : AuthHybridState S) (x : (authSpec S).Range q × AuthHybridState S)
    (hx : x ∈ support ((pqxdhAuthHybridKoskUnfrozenImpl1Key S P q).run h)) :
    HybridRecsSub h x.2 := by
  have hRecv : ∀ k j (arm : Fin S.N_opk ⊕ Fin S.N_no_opk) msg x,
      x ∈ support ((pqxdhAuthHybridKoskUnfrozenImpl1Key S P
        (arm.elim (fun o => .recvOPK k j o msg) (fun l => .recvNoOPK k j l msg))).run h) →
      HybridRecsSub h x.2 := fun k j arm msg x hx => by
    rcases pqxdhAuthHybridKoskImpl_recv_step1Key S P k j arm msg h x hx with
      ⟨hInit, _, hR | ⟨_, _, _, _, _, hR⟩⟩
    · exact ⟨fun _ hi => hInit ▸ hi, fun _ hr => hR ▸ hr⟩
    · exact ⟨fun _ hi => hInit ▸ hi, fun _ hr => hR ▸ List.mem_cons_of_mem _ hr⟩
  cases q with
  | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
    exact (SatisfiesAt.ite_return (HybridRecsSub h) h _ _ ⟨fun _ hi => hi, fun _ hr => hr⟩
      (fun _ => runAuthHybridSendKosk_g3_sub S P _ u bundle m0 m1 h)) x hx
  | recvOPK k j o msg => exact hRecv k j (.inl o) msg x hx
  | recvNoOPK k j l msg => exact hRecv k j (.inr l) msg x hx
  | _ =>
    change x ∈ support ((do
      let hst ← get; if true && hst.base.hasWonAuth then return AuthResponse.noneResp
      liftAuthBase (pqxdhAuthImpl1KeyG true true S P _) :
        StateT (AuthHybridState S) ProbComp AuthResponse).run (clearHybridWon h)) at hx
    simp only [clearHybridWon, StateT.run_bind, StateT.run_get, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte, pure_bind, liftAuthBase, StateT.run_monadLift,
      monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc,
      MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hx
    rcases hx with ⟨_, _, rfl⟩; exact ⟨fun _ hi => hi, fun _ hr => hr⟩

private theorem simulateQ_pqxdhAuthHybridShCrImpl_invariant1Key {S : Setup} (P : Primitives)
    {α : Type} (oa : OracleComp (unifSpec + authSpec S) α) (n : Nat)
    (hBound : OracleComp.IsQueryBoundP oa isAuthSendQuery n)
    (hst : AuthHybridShCrState S) (hV : ValidHybridShCr S hst) (x : α × AuthHybridShCrState S)
    (hx : x ∈ support ((simulateQ (fullAuthImpl (pqxdhAuthHybridShCrImpl1Key S P)) oa).run hst)) :
    ValidHybridShCr S x.2 ∧ x.2.sendCount ≤ hst.sendCount + n :=
  simulateQ_step_count_inv (pqxdhAuthHybridShCrImpl1Key S P)
    (fun q => decide (isAuthSendQuery q)) (ValidHybridShCr S) (fun s => s.sendCount)
    (fun gq hst' hV' y hy => by
      have hR : ∀ k j (arm : Fin S.N_opk ⊕ Fin S.N_no_opk) msg,
          y ∈ support ((pqxdhAuthHybridShCrImpl1Key S P
            (arm.elim (fun o => .recvOPK k j o msg) (fun l => .recvNoOPK k j l msg))).run hst') →
          ValidHybridShCr S y.2 ∧ y.2.sendCount ≤ hst'.sendCount + 0 := fun k j arm msg hy' => by
        rcases runShCrAcceptGeneric_validHybridShCr P _ k j msg.hdr hst' hV'
          (pqxdhAuthHybridKoskImpl_recv_step1Key S P k j arm msg hst'.base) y
          (by cases arm <;> exact hy') with ⟨hV'', hS⟩
        exact ⟨hV'', by omega⟩
      cases gq with
      | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
        dsimp only [pqxdhAuthHybridShCrImpl1Key, isAuthSendQuery] at hy ⊢; split_ifs at hy
        · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hy
          subst hy; exact ⟨hV', Nat.le_succ _⟩
        · exact runShCrInitiate4_validHybridShCr P _ u bundle m0 m1 hst' hV' y hy
      | recvOPK k j o msg => exact hR k j (.inl o) msg hy
      | recvNoOPK k j l msg => exact hR k j (.inr l) msg hy
      | _ =>
        rcases liftShCrBase_liftAuthBase_validHybridShCr (pqxdhAuthImpl1KeyG true true S P _)
          hst' hV' y hy with ⟨hV'', hS⟩
        exact ⟨hV'', by simp [isAuthSendQuery, hS]⟩)
    (fun _ => rfl) oa n (by simpa only [decide_eq_true_iff] using hBound) hst hV x hx

/-! ## Generic `G3 → ShCrSim` bad-record transfer & assembled `G0 → G3` hop -/

theorem prob_runAuthKoskG3_le_shCrSim1Key (S : Setup) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b)
    (badHyb : AuthHybridState S → Bool)
    (badRecs : List (_root_.Proofs.SignalPqxdh.Security.InitKemRecord S) →
      List _root_.Proofs.SignalPqxdh.Security.RecvKemRecord → Bool)
    (hSub : ∀ h h', HybridRecsSub h h' → badHyb h = true → badHyb h' = true)
    (hImp : ∀ hst, ValidHybridShCr S hst → hst.sendCount ≤ S.N_send_tot →
      badHyb hst.base = true → badRecs hst.initKemRecs hst.recvKemRecs = true) :
    (𝒟[runAuthKoskG3_1Key S P A.val >>= fun (_, _, st) => pure (badHyb st)] {true}).toReal ≤
    (𝒟[runAuthShCrSim1Key S P A.val >>= fun (_, _, fh) =>
      pure (badRecs fh.initKemRecs fh.recvKemRecs)] {true}).toReal := by
  refine le_trans ?_ (show (𝒟[runAuthKoskG3Unfrozen1Key S P A.val >>= fun (_, _, st) =>
      pure (badHyb st)] {true}).toReal ≤ _ by
    rw [show (runAuthKoskG3Unfrozen1Key S P A.val >>= fun (_, _, st) => pure (badHyb st)) =
          (runAuthHybridShCr1Key S P A.val >>= fun (_, _, fh) => pure (badHyb fh.base)) by
          rw [← runAuthHybridShCr_map_base1Key S P hP A.val, bind_map_left],
        show (runAuthShCrSim1Key S P A.val >>= fun (_, _, fh) =>
            pure (badRecs fh.initKemRecs fh.recvKemRecs)) =
          (runAuthHybridShCr1Key S P A.val >>= fun (_, _, fh) =>
            pure (badRecs fh.initKemRecs fh.recvKemRecs)) by
          rw [← runAuthHybridShCr_map_shcr1Key S P hP A.val, bind_map_left]; rfl]
    refine toReal_bind_bool_mono_of_support _ _ _ fun ⟨_, _, fh⟩ hmem => ?_
    unfold runAuthHybridShCr1Key at hmem; simp_supp_at hmem
    rcases hmem with ⟨secb0, _, ⟨b0, _⟩, hsim, hEq⟩
    injection hEq with _ hEq2; injection hEq2 with _ hEq3; subst hEq3
    rcases simulateQ_pqxdhAuthHybridShCrImpl_invariant1Key P A.val.run S.N_send_tot A.property.2.1
      { base := AuthHybridState.empty S secb0 } ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
      (b0, fh) hsim with ⟨hV, hSend⟩
    exact hImp fh hV (by simpa using hSend))
  refine (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mpr ?_
  unfold runAuthKoskG3_1Key runAuthKoskG3Unfrozen1Key
  rw [evalDist_bind_true_eq_probExpect_ite, evalDist_bind_true_eq_probExpect_ite]
  simp only [probExpect_bind, probExpect_pure]
  rw [show pqxdhAuthHybridKoskImpl1Key .g3 true true S P =
      freezeImpl (fun h : AuthHybridState S => h.base.hasWonAuth)
        (fun _ => .noneResp) (pqxdhAuthHybridKoskUnfrozenImpl1Key S P) by
      funext q; apply StateT.ext; intro h; exact pqxdhAuthHybridKoskImpl_g3_eq_freeze1Key S P q h]
  refine probExpect_mono_of_support ($ᵗ Bool) _ _ fun secb _ => ?_
  have h := evalDist_simulateQ_bad_freeze_le_unfrozen
    (fun h : AuthHybridState S => h.base.hasWonAuth) (fun _ => .noneResp)
    (pqxdhAuthHybridKoskUnfrozenImpl1Key S P) badHyb
    (fun q h x hx hBad => hSub h x.2 (authHybridKoskUnfrozen_recsSub1Key S P q h x hx) hBad)
    A.val.run (AuthHybridState.empty S secb)
  rwa [evalDist_bind_true_eq_probExpect_ite, evalDist_bind_true_eq_probExpect_ite] at h

/-- Bounds `|Auth1KeyAdvantageReal - authFixedAdvG3_1Key|` via `hSig`, collision bounds, and
`shcrReductionAuth1Key`. -/
theorem auth1Key_hop_G0_G3_le (S : Setup) (P : Primitives)
    (hCWF : CryptoWellFormedPrimitivesδ P) (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b)
    (sigTerm : ℝ)
    (hSig : |(𝒟[authExpG0_1WithProvFrozen1Key (checkBundleProvenance P) S P A.val].boolBias).toReal -
      (𝒟[authExpG1WithProvFrozen1Key (checkBundleProvenanceExact P) S P A.val].boolBias).toReal| ≤
        sigTerm) :
    |Auth1KeyAdvantageReal S P A.val - authFixedAdvG3_1Key S P A.val| ≤
      sigTerm +
      ((S.N_dh * (S.N_dh - 1) : ℕ) : ℝ) / (2 : ℝ) ^ 251 +
      ((S.N_spk_tot * (S.N_spk_tot - 1) : ℕ) : ℝ) / (2 : ℝ) ^ 256 +
      (S.N_spk_tot : ℝ) * (S.N_send_tot : ℝ) * KemShCrReal P (shcrReductionAuth1Key S b A) := by
  let fr := pqxdhAuthWithProvFrozenImpl1Key S P (checkBundleProvenance P)
  let rOrig := runAuthWithProvFrozen1Key (checkBundleProvenance P) S P A.val
  let rExact := runAuthWithProvFrozen1Key (checkBundleProvenanceExact P) S P A.val
  let rG3 := runAuthKoskG3_1Key S P A.val
  let b0 := (𝒟[authExpG0Frozen1Key S P A.val].boolBias).toReal
  let b01 := (𝒟[authExpG0_1WithProvFrozen1Key (checkBundleProvenance P) S P A.val].boolBias).toReal
  let b1 := (𝒟[authExpG1WithProvFrozen1Key (checkBundleProvenanceExact P) S P A.val].boolBias).toReal
  let b21 := (𝒟[authExpG2_1WithProvFrozen1Key (checkBundleProvenanceExact P) S P A.val].boolBias).toReal
  have hG0 : Auth1KeyAdvantageReal S P A.val = b0 := by
    unfold Auth1KeyAdvantageReal Auth1KeyAdvantage; rw [evalDist_pqxdhAuth1KeyExp_eq_G0Frozen1Key]
  have hFrRun : ∀ q (st : AuthState S), (fr q).run st =
      if st.hasWonAuth = true then pure (.noneResp, st)
      else (pqxdhAuthImpl1KeyG true true S P q).run st := fun q st => by
    simp only [fr, pqxdhAuthWithProvFrozenImpl1Key, freezeImpl,
      pqxdhAuthWithProvImpl1Key_checkBundleProvenance, SignalPqxdh.pqxdhAuthImpl1KeyG_true_true,
      StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs <;> simp [StateT.run_pure]
  have hFrInv : ∀ (Inv : AuthState S → Prop),
      (∀ q st, Inv st → ∀ x ∈ support ((pqxdhAuthImpl1KeyG true true S P q).run st), Inv x.2) →
      ∀ q st, Inv st → ∀ x ∈ support ((fr q).run st), Inv x.2 := fun _ hS q st hV x hx => by
    rw [hFrRun] at hx; split_ifs at hx
    · simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact hV
    · exact hS q st hV x hx
  have hFrExp : ∀ (Inv : AuthState S → Prop) (Φ : AuthState S → ENNReal),
      (∀ q st, Inv st → probExpect ((pqxdhAuthImpl1KeyG true true S P q).run st) (fun x => Φ x.2) ≤ Φ st) →
      ∀ q st, Inv st → probExpect ((fr q).run st) (fun x => Φ x.2) ≤ Φ st := fun _ _ hS q st hV => by
    rw [hFrRun]; split_ifs <;> [simp [probExpect_pure]; exact hS q st hV]
  have hEc := ecCollProb_le_of_step S.N_dh P (ValidAuthEc S P) (ecTaggedAuth S P) (hasEcPkCollisionAuth P) fr
    (AuthState.empty S) (fun _ => ⟨validEcLists_nil S, rfl⟩) (fun _ => rfl)
    (fun st hV => validTaggedPks_ecTaggedFromLists S P st.principals st.spkBundles st.opkEntries
      (sessPksAuth S P st) hV.1)
    (fun st _ => by simp [hasEcPkCollisionAuth, map_snd_ecTaggedAuth])
    (hFrInv _ fun q st hV => (pqxdhAuthImpl_ec_step1Key true true S P hCWF q st 0 0 hV).1)
    (fun q st s1 s2 hV => hFrExp _ (fun s => ecPairPotential P (ecTaggedAuth S P s) s1 s2)
      (fun q' st' hV' => (pqxdhAuthImpl_ec_step1Key true true S P hCWF q' st' s1 s2 hV').2) q st hV)
    A.val.run
  have hKem : (𝒟[rExact >>= fun (_, _, st) => pure (hasKemPkCollisionAuth st)] {true}).toReal ≤
      ((S.N_spk_tot * (S.N_spk_tot - 1) : ℕ) : ℝ) / (2 : ℝ) ^ 256 := by
    have h_map : ∀ (f : Bool × Bool × Bool → Bool × Bool × Bool) (p1 p2 : ProvFnType)
        (_ : ∀ p b o bnd, p1 p b o bnd = f (p2 p b o bnd)),
        (runAuthWithProvFrozen1Key p1 S P A.val >>= fun (_, _, s) => pure (hasKemPkCollisionAuth s)) =
        (runAuthWithProvFrozen1Key p2 S P A.val >>= fun (_, _, s) => pure (hasKemPkCollisionAuth s)) :=
      fun f p1 p2 hp => by rw [runAuthWithProvFrozen1Key_eq_map S P f p1 p2 hp A.val, bind_map_left]; rfl
    dsimp only [rExact]
    rw [← h_map eraseOpkTriples (checkBundleProvenanceNoOpk P) (checkBundleProvenanceExact P)
          (checkBundleProvenanceNoOpk_eq_eraseOpk_exact P),
        h_map eraseOpkTriples (checkBundleProvenanceNoOpk P) (checkBundleProvenanceDual P)
          (checkBundleProvenanceNoOpk_eq_eraseOpk_dual P),
        ← h_map squashTriples (checkBundleProvenanceSquashed P) (checkBundleProvenanceDual P)
          (checkBundleProvenanceSquashed_eq_squash_dual P),
        h_map squashTriples (checkBundleProvenanceSquashed P) (checkBundleProvenance P)
          (checkBundleProvenanceSquashed_eq_squash_orig P)]
    exact kemCollProb_simulateQ_le S AuthState.spkBundles (AuthState.empty S) (fun _ => rfl) fr
      (hFrInv _ fun q st hV => (pqxdhAuthImpl_valid_and_potential_le1Key true true S P hCWF 0 0 q st hV).1)
      (fun b1 b2 q st hV => hFrExp _ (fun s => kemPairPotential S s.spkBundles b1 b2)
        (fun q' st' hV' => (pqxdhAuthImpl_valid_and_potential_le1Key true true S P hCWF b1 b2 q' st' hV').2) q st hV)
      A.val.run
  have h0 : |b0 - b01| ≤ _ :=
    (abs_sub_boolBias_abort_le rOrig (fun (_, _, st) => hasEcPkCollisionAuth P st) (contAuth S P)).trans hEc
  have h2 : |b1 - b21| ≤ _ :=
    (abs_sub_boolBias_abort_or_le rExact (fun (_, _, st) => hasEcPkCollisionAuth P st || hasBadSigAuth st)
      (fun (_, _, st) => hasKemPkCollisionAuth st) (contAuth S P)).trans hKem
  have h2_1_3 : |b21 - authFixedAdvG3_1Key S P A.val| ≤
      (𝒟[rG3 >>= fun (_, _, st) => pure (hasBadKemShCrAuth P st)] {true}).toReal := by
    have hMapBase : (fun (secb, b', st) => (secb, b', st.base)) <$> rG3 = rExact :=
      map_runAuth1KeyState AuthHybridState.base _ _ (fun _ => rfl) _ _
        (fun kq hst => map_base_pqxdhAuthHybridKoskImpl_g3_1Key S P hCWF kq hst) A.val
    let pBase : AuthState S → Bool := fun st =>
      (hasEcPkCollisionAuth P st || hasBadSigAuth st) || hasKemPkCollisionAuth st
    change |b21 - (𝒟[authFixedExpAtStage1Key .g3 S P A.val].boolBias).toReal| ≤ _
    dsimp only [b21]
    rw [authFixedExpAtStage_eq_authKoskExpAtStage1Key .g3 S P A.val,
        show authExpG2_1WithProvFrozen1Key (checkBundleProvenanceExact P) S P A.val =
          (rG3 >>= fun (secb, b', st) => if pBase st.base then $ᵗ Bool else contAuth S P (secb, b', st.base)) by
          unfold authExpG2_1WithProvFrozen1Key; dsimp only [rExact] at hMapBase; rw [← hMapBase, bind_map_left],
        show authKoskExpAtStage1Key .g3 S P A.val =
          (rG3 >>= fun (secb, b', st) =>
            if pBase st.base || hasBadKemShCrAuth P st then $ᵗ Bool else contAuth S P (secb, b', st.base)) by
          unfold authKoskExpAtStage1Key rG3 runAuthKoskG3_1Key contAuth pBase
          simp only [bind_assoc, pure_bind]; rfl]
    exact abs_sub_boolBias_abort_or_le rG3 (fun (_, _, st) => pBase st.base)
      (fun (_, _, st) => hasBadKemShCrAuth P st) (fun (secb, b', st) => contAuth S P (secb, b', st.base))
  have hShCrProb : (𝒟[rG3 >>= fun (_, _, st) => pure (hasBadKemShCrAuth P st)] {true}).toReal ≤
      badKemShCrProbAuth1Key S P A.val :=
    prob_runAuthKoskG3_le_shCrSim1Key S P hCWF b A (hasBadKemShCrAuth P)
      (_root_.Proofs.SignalPqxdh.Security.hasBadKemShCrRecords S P)
      (fun _ _ hSub hBad => hasBadRecPair_of_sub _ hSub hBad)
      (fun hst hV hSend => hasBadKemShCrAuth_imp_hasBadKemShCrRecords P hst hV hSend)
  have hShCrRed := badKemShCrProbAuth_le_kemShCr1Key S P hCWF b A
  have ht1 := abs_sub_le b0 b01 b1
  have ht2 := abs_sub_le b0 b1 b21
  have ht3 := abs_sub_le b0 b21 (authFixedAdvG3_1Key S P A.val)
  rw [hG0]; set_option exponentiation.threshold 512 in linarith

end Proofs.SignalPqxdh.Security
