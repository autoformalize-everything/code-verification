/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.SigHopC -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.Collisions
import ProofLib.Solvers
import VCVio.EvalDist.Monad.Basic
import VCVio.OracleComp.Constructions.SampleableType.Measure

public section

/-!
# Bad-Signature Hop for `KeyInd` and `HndlKeyInd`

Bounds the advantage change from adding the bad-signature abort (`G0_1 → G1`, `H0_1 → H1`) by
`N_id * SigEufCma` via a per-principal signature-forgery reduction and union bound, and combines
it with the EC-collision hop.
-/

set_option autoImplicit false

namespace SignalPqxdh.Security

open SignalPqxdh
open OracleSpec OracleComp
open MeasureTheory
open scoped ENNReal

attribute [local supp_simp] StateT.run_bind StateT.run_get StateT.run_set StateT.run_pure
  StateT.run_monadLift monadLift_self MonadAttach.mem_support_bind support_pure
  Set.mem_singleton_iff pure_bind bind_assoc

@[expose] def noOpkSlotFlatIdx (S : Setup) (p : Nat × Nat × Nat) : Nat :=
  (p.1 * S.N_recv + p.2.1) * S.N_no_opk + p.2.2

theorem noOpkSlotFlatIdx_lt (S : Setup) {u j l : Nat}
    (hu : u < S.N_id) (hj : j < S.N_recv) (hl : l < S.N_no_opk) :
    noOpkSlotFlatIdx S (u, j, l) < S.N_no_opk_tot := by
  have h_uj : u * S.N_recv + j + 1 ≤ S.N_id * S.N_recv := spkSlotFlatIdx_lt S hu hj
  have h1 : (u * S.N_recv + j) * S.N_no_opk + S.N_no_opk = (u * S.N_recv + j + 1) * S.N_no_opk := by
    nat_ring
  unfold noOpkSlotFlatIdx Setup.N_no_opk_tot Setup.N_spk_tot
  exact (Nat.add_lt_add_left hl _).trans_le (h1 ▸ by bound_solve)

theorem noOpkSlotFlatIdx_inj (S : Setup) {k1 k2 : Nat × Nat × Nat}
    (hj1 : k1.2.1 < S.N_recv) (hl1 : k1.2.2 < S.N_no_opk)
    (hj2 : k2.2.1 < S.N_recv) (hl2 : k2.2.2 < S.N_no_opk)
    (heq : noOpkSlotFlatIdx S k1 = noOpkSlotFlatIdx S k2) : k1 = k2 := by
  rcases k1 with ⟨u1, j1, l1⟩; rcases k2 with ⟨u2, j2, l2⟩
  dsimp [noOpkSlotFlatIdx] at hj1 hl1 hj2 hl2 heq
  have hdiv1 : ((u1 * S.N_recv + j1) * S.N_no_opk + l1) / S.N_no_opk = u1 * S.N_recv + j1 := by
    nat_divmod
  have hdiv2 : ((u2 * S.N_recv + j2) * S.N_no_opk + l2) / S.N_no_opk = u2 * S.N_recv + j2 := by
    nat_divmod
  have hpair := spkSlotFlatIdx_inj S hj1 hj2 (show spkSlotFlatIdx S (u1, j1) = spkSlotFlatIdx S (u2, j2)
    by dsimp [spkSlotFlatIdx]; rw [← hdiv1, ← hdiv2, heq])
  injection hpair with hu hj; subst hu hj
  exact congrArg (fun l => (u1, j1, l)) (Nat.add_left_cancel heq)

@[expose] def ValidUsedRecvOpk (S : Setup) (used : List (Nat × Nat × Nat)) : Prop :=
  (∀ x ∈ used, x.1 < S.N_id ∧ x.2.1 < S.N_recv ∧ x.2.2 < S.N_opk) ∧
  (used.map (opkSlotFlatIdx S)).Nodup

@[expose] def ValidUsedRecvNoOpk (S : Setup) (used : List (Nat × Nat × Nat)) : Prop :=
  (∀ x ∈ used, x.1 < S.N_id ∧ x.2.1 < S.N_recv ∧ x.2.2 < S.N_no_opk) ∧
  (used.map (noOpkSlotFlatIdx S)).Nodup

private theorem validUsedRecv_cons {N1 N2 N3 : Nat} (idx : Nat × Nat × Nat → Nat)
    (hInj : ∀ {a b : Nat × Nat × Nat},
      a.2.1 < N2 → a.2.2 < N3 → b.2.1 < N2 → b.2.2 < N3 → idx a = idx b → a = b)
    (k : Fin N1) (j : Fin N2) (o : Fin N3) (used : List (Nat × Nat × Nat))
    (hB : ∀ x ∈ used, x.1 < N1 ∧ x.2.1 < N2 ∧ x.2.2 < N3) (hNd : (used.map idx).Nodup)
    (hFresh : used.contains (k.val, j.val, o.val) = false) :
    (∀ x ∈ (k.val, j.val, o.val) :: used, x.1 < N1 ∧ x.2.1 < N2 ∧ x.2.2 < N3) ∧
    (((k.val, j.val, o.val) :: used).map idx).Nodup := by
  refine ⟨fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ ⟨k.isLt, j.isLt, o.isLt⟩) (hB x),
    List.nodup_cons.mpr ⟨fun hmem => ?_, hNd⟩⟩
  rcases List.mem_map.mp hmem with ⟨x, hx, hxeq⟩
  have hb := hB x hx
  have hEq : x = (k.val, j.val, o.val) := hInj hb.2.1 hb.2.2 j.isLt o.isLt hxeq
  have hc : used.contains (k.val, j.val, o.val) = true := List.contains_iff_mem.mpr (hEq ▸ hx)
  rw [hFresh] at hc; cases hc

theorem validUsedRecvOpk_cons (S : Setup) (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk)
    (used : List (Nat × Nat × Nat)) (hV : ValidUsedRecvOpk S used)
    (hFresh : used.contains (k.val, j.val, o.val) = false) :
    ValidUsedRecvOpk S ((k.val, j.val, o.val) :: used) :=
  validUsedRecv_cons (opkSlotFlatIdx S) (opkSlotFlatIdx_inj S) k j o used hV.1 hV.2 hFresh

theorem validUsedRecvNoOpk_cons (S : Setup) (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk)
    (used : List (Nat × Nat × Nat)) (hV : ValidUsedRecvNoOpk S used)
    (hFresh : used.contains (k.val, j.val, l.val) = false) :
    ValidUsedRecvNoOpk S ((k.val, j.val, l.val) :: used) :=
  validUsedRecv_cons (noOpkSlotFlatIdx S) (noOpkSlotFlatIdx_inj S) k j l used hV.1 hV.2 hFresh

@[expose] def ValidKeyIndResp (S : Setup) (st : KeyIndState S) : Prop :=
  ValidUsedRecvOpk S st.usedRecvOPK ∧
  ValidUsedRecvNoOpk S st.usedRecvNoOPK ∧
  st.respSessions.length ≤ st.usedRecvOPK.length + st.usedRecvNoOPK.length

theorem validKeyIndResp_empty (S : Setup) (secb : Bool) :
    ValidKeyIndResp S (KeyIndState.empty S secb) :=
  ⟨⟨fun _ h => False.elim (List.not_mem_nil h), List.nodup_nil⟩,
   ⟨fun _ h => False.elim (List.not_mem_nil h), List.nodup_nil⟩, Nat.le_refl 0⟩

theorem validKeyIndResp_length_le (S : Setup) (st : KeyIndState S) (hR : ValidKeyIndResp S st) :
    st.respSessions.length ≤ S.N_sess_tot := by
  have hsub1 : (st.usedRecvOPK.map (opkSlotFlatIdx S)).Subperm (List.range S.N_opk_tot) :=
    hR.1.2.subperm fun y hy => by
      rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
      have hb := hR.1.1 x hx; exact List.mem_range.mpr (opkSlotFlatIdx_lt S hb.1 hb.2.1 hb.2.2)
  have hsub2 : (st.usedRecvNoOPK.map (noOpkSlotFlatIdx S)).Subperm (List.range S.N_no_opk_tot) :=
    hR.2.1.2.subperm fun y hy => by
      rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
      have hb := hR.2.1.1 x hx; exact List.mem_range.mpr (noOpkSlotFlatIdx_lt S hb.1 hb.2.1 hb.2.2)
  have hle1 : st.usedRecvOPK.length ≤ S.N_opk_tot := by simpa using hsub1.length_le
  have hle2 : st.usedRecvNoOPK.length ≤ S.N_no_opk_tot := by simpa using hsub2.length_le
  have hle3 := hR.2.2
  unfold Setup.N_sess_tot Setup.N_recv_tot; bound_solve

theorem mem_support_recordKeyIndResp (S : Setup) (P : Primitives)
    (r : KeyIndRespEntry S) (st : KeyIndState S)
    (x : Unit × KeyIndState S) (hx : x ∈ support ((recordKeyIndResp S P r).run st)) :
    x.2.usedRecvOPK = st.usedRecvOPK ∧ x.2.usedRecvNoOPK = st.usedRecvNoOPK ∧
    x.2.respSessions.length = st.respSessions.length + 1 := by
  unfold recordKeyIndResp at hx; dsimp only at hx
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hx
  split at hx <;> supp_solve

theorem pqxdhKeyIndCachedImpl_validKeyIndResp_step (useRo : Bool) (S : Setup) (P : Primitives)
    (q : KeyIndQuery S) (st : KeyIndState S) (hR : ValidKeyIndResp S st) :
    ∀ x ∈ support ((pqxdhKeyIndCachedImpl useRo S P q).run st), ValidKeyIndResp S x.2 := by
  let proj := fun s : KeyIndState S => (s.usedRecvOPK, s.usedRecvNoOPK, s.respSessions.length)
  have h_from_proj : ∀ m : StateT (KeyIndState S) ProbComp KeyIndResponse,
      PreservesAt proj st m → ∀ x ∈ support (m.run st), ValidKeyIndResp S x.2 := fun m hp x hx => by
    have h := hp x hx
    have h1 : x.2.usedRecvOPK = st.usedRecvOPK := congrArg Prod.fst h
    have h2 : x.2.usedRecvNoOPK = st.usedRecvNoOPK := congrArg (Prod.fst ∘ Prod.snd) h
    have h3 : x.2.respSessions.length = st.respSessions.length := congrArg (Prod.snd ∘ Prod.snd) h
    unfold ValidKeyIndResp at hR ⊢
    rw [h1, h2, h3]; exact hR
  cases q with
  | acceptOPK k j o hdr =>
    change SatisfiesAt (ValidKeyIndResp S) st (pqxdhKeyIndCachedImpl useRo S P (.acceptOPK k j o hdr))
    unfold pqxdhKeyIndCachedImpl pqxdhKeyIndImpl; dsimp only
    apply SatisfiesAt.get_bind
    apply SatisfiesAt.ite_return _ _ _ _ hR; intro _
    apply SatisfiesAt.ite_return _ _ _ _ hR; intro hFresh
    apply SatisfiesAt.ite_return _ _ _ _ hR; intro _
    split; swap; · exact SatisfiesAt.pure _ _ _ hR
    split; swap; · exact SatisfiesAt.pure _ _ _ hR
    split; swap; · exact SatisfiesAt.pure _ _ _ hR
    apply SatisfiesAt.ite_return _ _ _ _ hR; intro _
    split; swap; · exact SatisfiesAt.pure _ _ _ hR
    split; swap; · exact SatisfiesAt.pure _ _ _ hR
    apply SatisfiesAt.liftM_bind; intro _ x hx
    simp only [StateT.run_bind, StateT.run_set, pure_bind, MonadAttach.mem_support_bind] at hx
    rcases hx with ⟨y, hy, hx2⟩
    have hrec := mem_support_recordKeyIndResp S P _ _ y hy
    have hy_eq : x.2 = y.2 := by split at hx2 <;> simp at hx2 <;> exact congrArg Prod.snd hx2
    rw [hy_eq]; dsimp only at hrec
    exact ⟨hrec.1 ▸ validUsedRecvOpk_cons S k j o st.usedRecvOPK hR.1 hFresh, hrec.2.1 ▸ hR.2.1,
      by rw [hrec.2.2, hrec.1, hrec.2.1, List.length_cons]; have := hR.2.2; bound_solve⟩
  | acceptNoOPK k j l hdr =>
    change SatisfiesAt (ValidKeyIndResp S) st
      (pqxdhKeyIndCachedImpl useRo S P (.acceptNoOPK k j l hdr))
    unfold pqxdhKeyIndCachedImpl pqxdhKeyIndImpl; dsimp only
    apply SatisfiesAt.get_bind
    apply SatisfiesAt.ite_return _ _ _ _ hR; intro _
    apply SatisfiesAt.ite_return _ _ _ _ hR; intro hFresh
    apply SatisfiesAt.ite_return _ _ _ _ hR; intro _
    split; swap; · exact SatisfiesAt.pure _ _ _ hR
    split; swap; · exact SatisfiesAt.pure _ _ _ hR
    split; swap; · exact SatisfiesAt.pure _ _ _ hR
    split; swap; · exact SatisfiesAt.pure _ _ _ hR
    apply SatisfiesAt.liftM_bind; intro _ x hx
    simp only [StateT.run_bind, StateT.run_set, pure_bind, MonadAttach.mem_support_bind] at hx
    rcases hx with ⟨y, hy, hx2⟩
    have hrec := mem_support_recordKeyIndResp S P _ _ y hy
    have hy_eq : x.2 = y.2 := by split at hx2 <;> simp at hx2 <;> exact congrArg Prod.snd hx2
    rw [hy_eq]; dsimp only at hrec
    exact ⟨hrec.1 ▸ hR.1, hrec.2.1 ▸ validUsedRecvNoOpk_cons S k j l st.usedRecvNoOPK hR.2.1 hFresh,
      by rw [hrec.2.2, hrec.1, hrec.2.1, List.length_cons]; have := hR.2.2; bound_solve⟩
  | testSession _ | revealSessionKey _ =>
    apply h_from_proj; unfold pqxdhKeyIndCachedImpl pqxdhKeyIndImpl; dsimp only
    repeat (first
      | with_reducible apply PreservesAt.pure
      | with_reducible apply PreservesAt.get_bind
      | ((with_reducible apply PreservesAt.set_bind); rfl)
      | ((with_reducible apply PreservesAt.set_bind);
          exact Prod.ext rfl (Prod.ext rfl (List.length_map _)))
      | split)
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | initiateOPK _ _ _ | initiateNoOPK _ _ _
  | roQuery _ | revealDhSecrets | registerKey _ | revealSpkSk _ _ =>
    apply h_from_proj
    unfold pqxdhKeyIndCachedImpl pqxdhKeyIndImpl runKeyIndInitiate; dsimp only; prove_preserves_at

@[expose] def ValidKeyIndEcC (S : Setup) (P : Primitives) (st : KeyIndState S) : Prop :=
  ValidKeyIndEc S st ∧ ValidAdvKeysPow8 P st.advKeys ∧ ValidKeyIndResp S st

theorem pqxdhKeyIndCachedImpl_validKeyIndEc_step (useRo : Bool) (S : Setup) (P : Primitives)
    (q : KeyIndQuery S) (st : KeyIndState S) (hV : ValidKeyIndEc S st) :
    ∀ x ∈ support ((pqxdhKeyIndCachedImpl useRo S P q).run st), ValidKeyIndEc S x.2 := by
  cases q with
  | registerKey sk =>
    unfold pqxdhKeyIndCachedImpl; dsimp only
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs <;> (intro x hx; supp_norm; exact hV)
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | initiateOPK _ _ _ | initiateNoOPK _ _ _
  | acceptOPK _ _ _ _ | acceptNoOPK _ _ _ _ | testSession _ | revealSessionKey _ | roQuery _
  | revealDhSecrets | revealSpkSk _ _ =>
    exact pqxdhKeyIndImpl_validKeyIndEc_step useRo S P _ st hV

theorem pqxdhKeyIndCachedImpl_validAdvKeysPow8_step (useRo : Bool) (S : Setup) (P : Primitives)
    (q : KeyIndQuery S) (st : KeyIndState S) (hAdv : ValidAdvKeysPow8 P st.advKeys) :
    ∀ x ∈ support ((pqxdhKeyIndCachedImpl useRo S P q).run st), ValidAdvKeysPow8 P x.2.advKeys := by
  have h_from_adv : ∀ m : StateT (KeyIndState S) ProbComp KeyIndResponse,
      PreservesAt (fun s => s.advKeys) st m →
      ∀ x ∈ support (m.run st), ValidAdvKeysPow8 P x.2.advKeys := fun m hp x hx => by
    have h_eq : x.2.advKeys = st.advKeys := hp x hx; rw [h_eq]; exact hAdv
  cases q with
  | registerKey sk =>
    unfold pqxdhKeyIndCachedImpl; dsimp only
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs
    · intro x hx; supp_solve
    · intro x hx; supp_norm; intro e he
      exact (List.mem_cons.mp he).elim (fun h => h ▸ rfl) (hAdv e)
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | initiateOPK _ _ _ | initiateNoOPK _ _ _
  | acceptOPK _ _ _ _ | acceptNoOPK _ _ _ _ | testSession _ | revealSessionKey _ | roQuery _
  | revealDhSecrets | revealSpkSk _ _ =>
    apply h_from_adv
    unfold pqxdhKeyIndCachedImpl pqxdhKeyIndImpl runKeyIndInitiate; dsimp only; prove_preserves_at

theorem pqxdhKeyIndCachedImpl_validKeyIndEcC_step (useRo : Bool) (S : Setup) (P : Primitives)
    (q : KeyIndQuery S) (st : KeyIndState S) (hV : ValidKeyIndEcC S P st) :
    ∀ x ∈ support ((pqxdhKeyIndCachedImpl useRo S P q).run st), ValidKeyIndEcC S P x.2 :=
  fun x hx => ⟨pqxdhKeyIndCachedImpl_validKeyIndEc_step useRo S P q st hV.1 x hx,
    pqxdhKeyIndCachedImpl_validAdvKeysPow8_step useRo S P q st hV.2.1 x hx,
    pqxdhKeyIndCachedImpl_validKeyIndResp_step useRo S P q st hV.2.2 x hx⟩

@[expose] def cacheKeyIndAdvKeys (S : Setup) (P : Primitives) (st : KeyIndState S) : KeyIndState S :=
  { st with advKeys := st.advKeys.map (fun (_, pk) => (P.pow8 pk, pk)) }

@[simp]
theorem isAdvRegistered_map_cache (P : Primitives) (advKeys : List (Bytes × Bytes)) (pk : Bytes) :
    isAdvRegistered P (advKeys.map (fun (_, pk') => (P.pow8 pk', pk'))) pk =
      isAdvRegistered P advKeys pk := by
  unfold isAdvRegistered; rw [List.any_map]; rfl

@[simp]
theorem koskBundleOk_map_cache (P : Primitives)
    (principals : List (Nat × PrincipalEntry))
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (opkEntries : List ((Nat × Nat × Nat) × OpkEntry))
    (advKeys : List (Bytes × Bytes)) (bundle : PreKeyBundleInput) :
    koskBundleOk P principals spkBundles opkEntries
      (advKeys.map (fun (_, pk') => (P.pow8 pk', pk'))) bundle =
      koskBundleOk P principals spkBundles opkEntries advKeys bundle := by
  unfold koskBundleOk; cases bundle.opkB? <;> simp [isAdvRegistered_map_cache]

@[simp]
theorem koskSenderOk_map_cache (P : Primitives)
    (principals : List (Nat × PrincipalEntry))
    (advKeys : List (Bytes × Bytes)) (ikAPk : Bytes) :
    koskSenderOk P principals (advKeys.map (fun (_, pk') => (P.pow8 pk', pk'))) ikAPk =
      koskSenderOk P principals advKeys ikAPk := by
  unfold koskSenderOk; simp [isAdvRegistered_map_cache]

theorem CommutesRel.recordKeyIndResp_bind_cache (S : Setup) (P : Primitives)
    (st : KeyIndState S) (r : KeyIndRespEntry S)
    {f1 f2 : PUnit → StateT (KeyIndState S) ProbComp KeyIndResponse}
    (hf : ∀ s', CommutesRel (cacheKeyIndAdvKeys S P) s' (f1 PUnit.unit) (f2 PUnit.unit)) :
    CommutesRel (cacheKeyIndAdvKeys S P) st
      (recordKeyIndResp S P r >>= f1) (recordKeyIndResp S P r >>= f2) := by
  unfold recordKeyIndResp; simp only [bind_assoc]
  apply CommutesRel.get_bind; dsimp only [cacheKeyIndAdvKeys]
  cases st.sessions.find? (fun s => keyIndPartner P s r) with
  | some _ =>
    dsimp only; simp only [bind_assoc]; rw [pure_bind, pure_bind]
    exact CommutesRel.set_bind (cacheKeyIndAdvKeys S P) st _ _ rfl (hf _)
  | none =>
    dsimp only; simp only [bind_assoc]
    exact CommutesRel.liftM_bind (cacheKeyIndAdvKeys S P) st sampleDRKey96 fun _ =>
      CommutesRel.set_bind (cacheKeyIndAdvKeys S P) st _ _ rfl (hf _)

macro "prove_commutes_rel_cache" : tactic =>
  `(tactic| repeat (first
    | apply CommutesRel.pure
    | (rw [pure_bind, pure_bind])
    | (apply CommutesRel.recordKeyIndResp_bind_cache; intro _)
    | (apply CommutesRel.liftM_bind; intro _)
    | (apply CommutesRel.set_bind; rfl)
    | apply CommutesRel.ite
    | split))

theorem runKeyIndInitiate_commutes_cache (useRo : Bool) (S : Setup) (P : Primitives)
    (sid : SessionId S) (u : Fin S.N_id) (bundle : PreKeyBundleInput) (st : KeyIndState S) :
    CommutesRel (cacheKeyIndAdvKeys S P) st
      (runKeyIndInitiate useRo S P sid u bundle) (runKeyIndInitiate useRo S P sid u bundle) := by
  unfold runKeyIndInitiate; apply CommutesRel.get_bind; dsimp only [cacheKeyIndAdvKeys]
  rw [koskBundleOk_map_cache]; prove_commutes_rel_cache

theorem pqxdhKeyIndCachedImpl_commutes_cache (useRo : Bool) (S : Setup) (P : Primitives)
    (q : KeyIndQuery S) (st : KeyIndState S) :
    CommutesRel (cacheKeyIndAdvKeys S P) st
      (pqxdhKeyIndCachedImpl useRo S P q) (pqxdhKeyIndImpl useRo S P q) := by
  cases q with
  | initiateOPK u i bundle =>
    unfold pqxdhKeyIndCachedImpl pqxdhKeyIndImpl; apply CommutesRel.get_bind
    by_cases h : bundle.opkB?.isNone = true
    · simp only [h, ↓reduceIte]; prove_commutes_rel_cache
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      exact runKeyIndInitiate_commutes_cache useRo S P _ u bundle st
  | initiateNoOPK u i bundle =>
    unfold pqxdhKeyIndCachedImpl pqxdhKeyIndImpl; apply CommutesRel.get_bind
    by_cases h : bundle.opkB?.isSome = true
    · simp only [h, ↓reduceIte]; prove_commutes_rel_cache
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      exact runKeyIndInitiate_commutes_cache useRo S P _ u bundle st
  | acceptOPK _ _ _ _ | acceptNoOPK _ _ _ _ =>
    unfold pqxdhKeyIndCachedImpl pqxdhKeyIndImpl; apply CommutesRel.get_bind
    dsimp only [cacheKeyIndAdvKeys]; rw [koskSenderOk_map_cache]; prove_commutes_rel_cache
  | registerKey sk =>
    unfold pqxdhKeyIndCachedImpl pqxdhKeyIndImpl registerAdvKey; apply CommutesRel.get_bind
    dsimp only [cacheKeyIndAdvKeys]
    by_cases h : (sk.length != 32) = true
    · simp only [h, ↓reduceIte]; prove_commutes_rel_cache
    · simp only [h, Bool.false_eq_true, ↓reduceIte]; prove_commutes_rel_cache
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | testSession _ | revealSessionKey _
  | roQuery _ | revealDhSecrets | revealSpkSk _ _ =>
    unfold pqxdhKeyIndCachedImpl pqxdhKeyIndImpl; apply CommutesRel.get_bind
    dsimp only [cacheKeyIndAdvKeys, isKeyIndSessionTestable]; prove_commutes_rel_cache

theorem CommutesRel.simulateQ_add_unif {ι : Type} {spec : OracleSpec.{0, 0} ι} {St α : Type}
    (proj : St → St) (impl1 impl2 : QueryImpl spec (StateT St ProbComp))
    (h_step : ∀ q st, CommutesRel proj st (impl1 q) (impl2 q))
    (oa : OracleComp (unifSpec + spec) α) (st : St) :
    CommutesRel proj st
      (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT St ProbComp) + impl1) oa)
      (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT St ProbComp) + impl2) oa) := by
  induction oa using OracleComp.inductionOn generalizing st with
  | pure a => exact CommutesRel.pure proj st a
  | query_bind q f ih =>
    unfold CommutesRel at ih ⊢
    cases q with
    | inl uq =>
      simp only [simulateQ_bind, StateT.run_bind, QueryImpl.simulateQ_add_query_left,
        QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply, StateT.run_monadLift,
        monadLift_self, bind_assoc, pure_bind, map_bind]
      exact bind_congr (fun u => ih u st)
    | inr gq =>
      have hq : (impl1 gq).run (proj st) = Prod.map id proj <$> (impl2 gq).run st := h_step gq st
      simp only [simulateQ_bind, StateT.run_bind, QueryImpl.simulateQ_add_query_right]
      rw [hq, bind_map_left, map_bind]
      exact bind_congr (fun p => ih p.1 p.2)

theorem evalDist_pure_bool_true (b : Bool) :
    𝒟[(pure b : ProbComp Bool)] {true} = if b then 1 else 0 := by
  cases b <;> simp

theorem evalDist_bind_true_eq_probExpect_ite {α : Type} (mx : ProbComp α) (p : α → Bool) :
    𝒟[mx >>= fun a => pure (p a)] {true} = probExpect mx (fun a => if p a then 1 else 0) := by
  rw [evalDist_bind_true_eq_probExpect]
  exact congrArg _ (funext fun a => evalDist_pure_bool_true (p a))

theorem pqxdhKeyIndImpl_initiateOPK_pres (useRo : Bool) (S : Setup) (P : Primitives)
    (u : Fin S.N_id) (i : Fin S.N_send_opk) (b : PreKeyBundleInput) (st : KeyIndState S) :
    SatisfiesAt (InitPostKeyInd P b st) st (pqxdhKeyIndImpl useRo S P (.initiateOPK u i b)) :=
  SatisfiesAt.get_bind _ st (SatisfiesAt.ite_return _ st _ _ (initPostKeyInd_refl P b st)
    (fun _ => runKeyIndInitiate_pres useRo S P (.sendOPK u i) u b st))

theorem pqxdhKeyIndImpl_initiateNoOPK_pres (useRo : Bool) (S : Setup) (P : Primitives)
    (u : Fin S.N_id) (i : Fin S.N_send_no_opk) (b : PreKeyBundleInput) (st : KeyIndState S) :
    SatisfiesAt (InitPostKeyInd P b st) st (pqxdhKeyIndImpl useRo S P (.initiateNoOPK u i b)) :=
  SatisfiesAt.get_bind _ st (SatisfiesAt.ite_return _ st _ _ (initPostKeyInd_refl P b st)
    (fun _ => runKeyIndInitiate_pres useRo S P (.sendNoOPK u i) u b st))

theorem isQueryBoundP_isRight_of_isGameQuery {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type}
    {oa : OracleComp (unifSpec + spec) α} {n : Nat}
    (h : IsQueryBoundP oa (fun q => isGameQuery q = true) n) :
    IsQueryBoundP oa (fun q => q.isRight = true) n := by
  have heq : (isGameQuery : Nat ⊕ ι → Bool) = Sum.isRight := funext fun q => by cases q <;> rfl
  rwa [heq] at h

theorem peerPartyIdx_lt {S : Setup} (hN : 0 < S.N_id) (P : Primitives)
    (principals : List (Nat × PrincipalEntry)) (peerIkPk : Bytes) :
    peerPartyIdx S P principals peerIkPk < S.N_id := by
  unfold peerPartyIdx
  cases findHonestPrincipal P principals peerIkPk with
  | none => exact hN
  | some p => dsimp only; cond_solve!

theorem sessionId_pos_N_id {S : Setup} (sid : SessionId S) : 0 < S.N_id := by
  cases sid with
  | sendOPK u _ | sendNoOPK u _ | recvOPK u _ | recvNoOPK u _ => exact u.pos

/-- Per-principal `badSig` predicate in `KeyInd` attributing a forged bundle to principal `k`
outside principal public-key collisions. -/
@[expose] def hasBadSigKeyIndAt (S : Setup) (P : Primitives) (k : Nat) (st : KeyIndState S) : Bool :=
  (keyIndSigLens S).badAt P k st

theorem hasDuplicateBytes_append_of_left :
    ∀ (xs ys : List Bytes), hasDuplicateBytes xs = true → hasDuplicateBytes (xs ++ ys) = true
  | [], _, h => by simp [hasDuplicateBytes] at h
  | x :: xs, ys, h => by
    simp only [List.cons_append, hasDuplicateBytes, Bool.or_eq_true, List.contains_iff_mem,
      List.mem_append] at h ⊢
    exact h.elim (Or.inl ∘ Or.inl) (Or.inr ∘ hasDuplicateBytes_append_of_left xs ys)

end SignalPqxdh.Security

namespace SignalPqxdh

export Security (PreservesAt SatisfiesAt CommutesRel badPeersKeyInd keyIndSigLens
  stepKeyIndForSigPrim simulateForSigPrim simulateKeyIndForSigPrim
  sigReductionKeyIndCoreRun sigReductionKeyIndCore sigReductionKeyInd
  sigReductionHndlKeyInd sigReduction hasBadSigKeyIndAt)

end SignalPqxdh

namespace Proofs.SignalPqxdh.Security

export _root_.SignalPqxdh.Security (PreservesAt SatisfiesAt CommutesRel badPeersKeyInd
  keyIndSigLens stepKeyIndForSigPrim simulateForSigPrim simulateKeyIndForSigPrim
  sigReductionKeyIndCoreRun sigReductionKeyIndCore sigReductionKeyInd
  sigReductionHndlKeyInd sigReduction hasBadSigKeyIndAt)

end Proofs.SignalPqxdh.Security
