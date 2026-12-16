/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.SigHopA -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.CollisionsC -- proof-setup: allow-public-import
import LibsignalBinary.UntrustedSpecs.E2E.Pqxdh
import ProofLib.Solvers
import VCVio.EvalDist.Monad.Basic

public section

set_option autoImplicit false

namespace SignalPqxdh.Security

open SignalPqxdh
open OracleSpec OracleComp
open MeasureTheory
open scoped ENNReal
open LibsignalBinary.UntrustedSpecs.E2E.Pqxdh (encodeEC_ne_encodeKEM)

attribute [local supp_simp] StateT.run_bind StateT.run_get StateT.run_set StateT.run_pure
  StateT.run_monadLift monadLift_self MonadAttach.mem_support_bind support_pure
  Set.mem_singleton_iff pure_bind bind_assoc

theorem length_lt_of_nodup_lt {L : List Nat} {N : Nat} (x : Nat)
    (hNodup : (x :: L).Nodup) (hlt : ∀ y ∈ x :: L, y < N) : L.length < N := by
  have hle := (hNodup.subperm (fun y hy => List.mem_range.mpr (hlt y hy))).length_le
  simp only [List.length_cons, List.length_range] at hle
  bound_solve

/-! ## Bundle forgery extraction and `CleanPeers` invariant -/

theorem encodeEC_injective {pk1 pk2 : Bytes} (h : encodeEC pk1 = encodeEC pk2) : pk1 = pk2 :=
  List.tail_eq_of_cons_eq h

theorem encodeKEM_injective {pk1 pk2 : Bytes} (h : encodeKEM pk1 = encodeKEM pk2) : pk1 = pk2 :=
  List.tail_eq_of_cons_eq h

@[expose] def bundleSignedMessages (k : Nat) (spkBundles : List ((Nat × Nat) × SpkBundleEntry)) :
    List Bytes :=
  (spkBundles.filter (fun ((u, _), _) => u == k)).flatMap
    (fun (_, b) => [encodeEC b.spkPk, encodeKEM b.pqspkPk])

theorem encodeEC_mem_bundleSignedMessages_iff
    (k : Nat) (spkBundles : List ((Nat × Nat) × SpkBundleEntry)) (pk : Bytes) :
    encodeEC pk ∈ bundleSignedMessages k spkBundles ↔
    ∃ idx b, ((idx, b) ∈ spkBundles ∧ idx.1 = k ∧ b.spkPk = pk) := by
  unfold bundleSignedMessages
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨⟨⟨u, j⟩, b⟩, hfilt, hmem⟩
    rw [List.mem_filter, beq_iff_eq] at hfilt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h_ec | h_kem
    · exact ⟨(u, j), b, hfilt.1, hfilt.2, (encodeEC_injective h_ec).symm⟩
    · exact False.elim (encodeEC_ne_encodeKEM pk b.pqspkPk h_kem)
  · rintro ⟨⟨u, j⟩, b, hmem, rfl, rfl⟩
    exact ⟨((u, j), b), List.mem_filter.mpr ⟨hmem, by cond_solve⟩, List.mem_cons_self⟩

theorem encodeKEM_mem_bundleSignedMessages_iff
    (k : Nat) (spkBundles : List ((Nat × Nat) × SpkBundleEntry)) (pk : Bytes) :
    encodeKEM pk ∈ bundleSignedMessages k spkBundles ↔
    ∃ idx b, ((idx, b) ∈ spkBundles ∧ idx.1 = k ∧ b.pqspkPk = pk) := by
  unfold bundleSignedMessages
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨⟨⟨u, j⟩, b⟩, hfilt, hmem⟩
    rw [List.mem_filter, beq_iff_eq] at hfilt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h_ec | h_kem
    · exact False.elim (encodeEC_ne_encodeKEM b.spkPk pk h_ec.symm)
    · exact ⟨(u, j), b, hfilt.1, hfilt.2, (encodeKEM_injective h_kem).symm⟩
  · rintro ⟨⟨u, j⟩, b, hmem, rfl, rfl⟩
    exact ⟨((u, j), b), List.mem_filter.mpr ⟨hmem, by cond_solve⟩,
      List.mem_cons_of_mem _ List.mem_cons_self⟩

theorem forgedEC_not_mem_bundleSignedMessages
    (k : Nat) (spkBundles : List ((Nat × Nat) × SpkBundleEntry)) (pk_ec : Bytes)
    (h_fresh : ∀ idx b, (idx, b) ∈ spkBundles → idx.1 = k → b.spkPk ≠ pk_ec) :
    encodeEC pk_ec ∉ bundleSignedMessages k spkBundles := by
  rw [encodeEC_mem_bundleSignedMessages_iff]
  rintro ⟨idx, b, hmem, hk, heq⟩; exact h_fresh idx b hmem hk heq

theorem forgedKEM_not_mem_bundleSignedMessages
    (k : Nat) (spkBundles : List ((Nat × Nat) × SpkBundleEntry)) (pk_pq : Bytes)
    (h_fresh : ∀ idx b, (idx, b) ∈ spkBundles → idx.1 = k → b.pqspkPk ≠ pk_pq) :
    encodeKEM pk_pq ∉ bundleSignedMessages k spkBundles := by
  rw [encodeKEM_mem_bundleSignedMessages_iff]
  rintro ⟨idx, b, hmem, hk, heq⟩; exact h_fresh idx b hmem hk heq

theorem bundleSignedMessages_cons_of_ne (k u j : Nat) (b : SpkBundleEntry)
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry)) (hne : (u == k) = false) :
    bundleSignedMessages k (((u, j), b) :: spkBundles) = bundleSignedMessages k spkBundles := by
  simp [bundleSignedMessages, hne]

theorem bundleSignedMessages_cons_eq (k j : Nat) (b : SpkBundleEntry)
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry)) :
    bundleSignedMessages k (((k, j), b) :: spkBundles) =
      encodeEC b.spkPk :: encodeKEM b.pqspkPk :: bundleSignedMessages k spkBundles := by
  simp [bundleSignedMessages]

theorem flatMap_encodeEC_encodeKEM_length (L : List ((Nat × Nat) × SpkBundleEntry)) :
    (L.flatMap (fun (_, b) => [encodeEC b.spkPk, encodeKEM b.pqspkPk])).length = 2 * L.length := by
  list_sum_solve

theorem bundleSignedMessages_length_add_two_le (S : Setup) (u : Fin S.N_id) (j : Fin S.N_recv)
    (bEntry : SpkBundleEntry) (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (hV : ValidSpkBundles S spkBundles)
    (hFresh : spkBundles.any (fun (k, _) => k == (u.val, j.val)) = false) :
    (bundleSignedMessages u.val spkBundles).length + 2 ≤ 2 * min S.N_spk_tot S.N_recv := by
  have hV' := (validSpkBundles_cons S u j bEntry spkBundles hV hFresh).1
  let F := spkBundles.filter (fun ((u0, _), _) => u0 == u.val)
  let L := F.map (fun e => e.1.2)
  have hF_u : ∀ e ∈ F, e.1.1 = u.val := fun e he => beq_iff_eq.mp (List.mem_filter.mp he).2
  have hNdF : ((((u.val, j.val), bEntry) :: F).map (fun e => ecSpkSlotIdx S e.1)).Nodup :=
    hV'.2.sublist ((List.Sublist.cons_cons _ List.filter_sublist).map _)
  have hMapEq :
      ((((u.val, j.val), bEntry) :: F).map (fun e => ecSpkSlotIdx S e.1)).map
        (fun z => z - (S.N_id + u.val * S.N_recv)) = j.val :: L := by
    simp only [L, ecSpkSlotIdx, spkSlotFlatIdx, List.map_cons, List.map_map, Function.comp_def]
    refine congrArg₂ List.cons (by omega) (List.map_congr_left fun e he => ?_)
    rw [hF_u e he]; omega
  have hNodupSub : (j.val :: L).Nodup := by
    rw [← hMapEq]
    refine hNdF.map_on fun a ha b hb heq => ?_
    rcases List.mem_map.mp ha with ⟨ea, hea, rfl⟩
    rcases List.mem_map.mp hb with ⟨eb, heb, rfl⟩
    have hua : ea.1.1 = u.val := (List.mem_cons.mp hea).elim (fun h => h ▸ rfl) (hF_u ea)
    have hub : eb.1.1 = u.val := (List.mem_cons.mp heb).elim (fun h => h ▸ rfl) (hF_u eb)
    unfold ecSpkSlotIdx spkSlotFlatIdx at heq ⊢; rw [hua, hub] at heq ⊢; omega
  have hlt : ∀ y ∈ j.val :: L, y < S.N_recv := fun y hy =>
    (List.mem_cons.mp hy).elim (fun h => h ▸ j.isLt) fun hmem => by
      rcases List.mem_map.mp hmem with ⟨e, he, rfl⟩
      exact (hV.1 e (List.mem_filter.mp he).1).2
  have hFLen : F.length < S.N_recv := by
    simpa [L] using length_lt_of_nodup_lt j.val hNodupSub hlt
  have hMin : min S.N_spk_tot S.N_recv = S.N_recv :=
    Nat.min_eq_right (Nat.le_mul_of_pos_left _ u.pos)
  have hBsmLen : (bundleSignedMessages u.val spkBundles).length = 2 * F.length :=
    flatMap_encodeEC_encodeKEM_length F
  rw [hBsmLen, hMin]; bound_solve

theorem bundleSignedMessages_map_revealed (k : Nat) (target : Nat × Nat) :
    ∀ (spkBundles : List ((Nat × Nat) × SpkBundleEntry)),
      bundleSignedMessages k (spkBundles.map (fun (idx, b) =>
        if idx == target then (idx, { b with revealed := true }) else (idx, b))) =
      bundleSignedMessages k spkBundles
  | [] => rfl
  | ((u, j), b) :: tl => by
    rw [List.map_cons]
    have ih := bundleSignedMessages_map_revealed k target tl
    cases ht : ((u, j) == target) <;> simp only [ht, ↓reduceIte, Bool.false_eq_true] <;>
    · cases hk : (u == k)
      · rw [bundleSignedMessages_cons_of_ne k u j _ _ hk,
            bundleSignedMessages_cons_of_ne k u j b _ hk, ih]
      · have h_eq : u = k := beq_iff_eq.mp hk; subst h_eq
        rw [bundleSignedMessages_cons_eq, bundleSignedMessages_cons_eq, ih]

@[expose] def SpksPreserved (S : Setup) (spks spks' : List ((Nat × Nat) × SpkBundleEntry)) : Prop :=
  (ValidSpkBundles S spks → ValidSpkBundles S spks') ∧
  (∀ k, (∀ e ∈ spks, e.1.1 ≠ k) → (∀ e ∈ spks', e.1.1 ≠ k)) ∧
  spks'.length = spks.length ∧
  (∀ k, bundleSignedMessages k spks' = bundleSignedMessages k spks)

theorem spksPreserved_of_eq (S : Setup) {spks spks' : List ((Nat × Nat) × SpkBundleEntry)}
    (h : spks' = spks) : SpksPreserved S spks spks' := by
  subst h; exact ⟨id, fun _ => id, rfl, fun _ => rfl⟩

theorem spksPreserved_map_revealed (S : Setup) (P : Primitives) (target : Nat × Nat)
    (spks : List ((Nat × Nat) × SpkBundleEntry)) :
    SpksPreserved S spks (spks.map (fun (idx, b) =>
      if idx == target then (idx, { b with revealed := true }) else (idx, b))) := by
  refine ⟨fun hVS => (validSpkBundles_map_revealed S P target spks hVS).1, ?_, List.length_map _,
      fun k => bundleSignedMessages_map_revealed k target spks⟩
  intro k hNotK e he
  rcases List.mem_map.mp he with ⟨⟨idx, b⟩, hmem, h_eq⟩
  cases h : (idx == target) <;> simp [h] at h_eq <;> (subst h_eq; exact hNotK (idx, b) hmem)

theorem extractBundleForgery_valid_euf_cma
    (P : Primitives) (targetParty : Nat) (targetPk : Bytes)
    (principals : List (Nat × PrincipalEntry))
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (bundle : PreKeyBundleInput) {mStar sigStar : Bytes}
    (h_ext : extractBundleForgery P targetParty targetPk principals spkBundles bundle none =
      some (mStar, sigStar)) :
    isHonestUncorruptedPeer P principals bundle.ikB = some targetParty ∧
    P.sigVerify targetPk mStar sigStar = true ∧
    mStar ∉ bundleSignedMessages targetParty spkBundles := by
  unfold extractBundleForgery at h_ext
  cases h_peer : isHonestUncorruptedPeer P principals bundle.ikB with
  | none => simp [h_peer] at h_ext
  | some k =>
    simp only [h_peer] at h_ext
    by_cases hk : (k == targetParty) = true
    · simp only [hk, ↓reduceIte] at h_ext
      have hk_eq : k = targetParty := by cond_solve
      subst hk_eq
      set spkExact := spkBundles.any (fun ((u, _), b) => u == k && b.spkPk == bundle.spkB)
      set pqspkExact := spkBundles.any (fun ((u, _), b) => u == k && b.pqspkPk == bundle.pqspkB)
      by_cases h_ec : (P.sigVerify targetPk (encodeEC bundle.spkB) bundle.spkSig && !spkExact) = true
      · simp only [h_ec, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h_ext
        rcases h_ext with ⟨rfl, rfl⟩
        rw [Bool.and_eq_true, Bool.not_eq_true'] at h_ec
        refine ⟨rfl, h_ec.1, forgedEC_not_mem_bundleSignedMessages k spkBundles bundle.spkB ?_⟩
        intro ⟨u, j⟩ b hmem hu heq; subst hu
        have hany : spkExact = true := List.any_eq_true.mpr ⟨((u, j), b), hmem, by simp [heq]⟩
        rw [h_ec.2] at hany; cases hany
      · simp only [h_ec, Bool.false_eq_true, ↓reduceIte] at h_ext
        by_cases h_kem :
            (P.sigVerify targetPk (encodeKEM bundle.pqspkB) bundle.pqspkSig && !pqspkExact) = true
        · simp only [h_kem, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h_ext
          rcases h_ext with ⟨rfl, rfl⟩
          rw [Bool.and_eq_true, Bool.not_eq_true'] at h_kem
          refine ⟨rfl, h_kem.1, forgedKEM_not_mem_bundleSignedMessages k spkBundles bundle.pqspkB ?_⟩
          intro ⟨u, j⟩ b hmem hu heq; subst hu
          have hany : pqspkExact = true := List.any_eq_true.mpr ⟨((u, j), b), hmem, by simp [heq]⟩
          rw [h_kem.2] at hany; cases hany
        · simp [h_kem] at h_ext
    · simp [hk] at h_ext

theorem spkExact_imp_spkHon (P : Primitives) (k : Nat)
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry)) (spkB : Bytes)
    (h : spkBundles.any (fun ((u, _), b) => u == k && b.spkPk == spkB) = true) :
    spkBundles.any (fun ((u, _), b) => u == k && P.pow8 b.spkPk == P.pow8 spkB) = true := by
  rw [List.any_eq_true] at h ⊢
  rcases h with ⟨⟨⟨u, j⟩, b⟩, hmem, hand⟩
  have ⟨h1, h2⟩ : u = k ∧ b.spkPk = spkB := by cond_solve
  exact ⟨((u, j), b), hmem, by simp [h1, h2]⟩

theorem findHonestPrincipal_of_isHonestUncorruptedPeer_eq_some
    (P : Primitives) (principals : List (Nat × PrincipalEntry)) (ikB : Bytes) {k : Nat}
    (h : isHonestUncorruptedPeer P principals ikB = some k) :
    ∃ entry, findHonestPrincipal P principals ikB = some (k, entry) ∧
      (k, entry) ∈ principals ∧
      (P.pow8 ikB == P.pow8 entry.ikAPk) = true ∧
      entry.corrupted = false := by
  unfold isHonestUncorruptedPeer at h
  cases hf : findHonestPrincipal P principals ikB with
  | none => simp [hf] at h
  | some p =>
    rcases p with ⟨u, e⟩; simp only [hf] at h
    cases hc : e.corrupted with
    | true => simp [hc] at h
    | false =>
      simp only [hc, Bool.not_false, ↓reduceIte, Option.some.injEq] at h; subst h
      exact ⟨e, rfl, List.mem_of_find?_eq_some hf,
        List.find?_some (p := fun x : Nat × PrincipalEntry => P.pow8 ikB == P.pow8 x.2.ikAPk) hf, hc⟩

theorem extractBundleForgery_complete_of_badSig
    (P : Primitives) (targetParty : Nat) (targetPk : Bytes)
    (principals : List (Nat × PrincipalEntry))
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (opkEntries : List ((Nat × Nat × Nat) × OpkEntry))
    (bundle : PreKeyBundleInput) (prevForgery : Option (Bytes × Bytes))
    (h_peer : isHonestUncorruptedPeer P principals bundle.ikB = some targetParty)
    (h_sig_ec : P.sigVerify targetPk (encodeEC bundle.spkB) bundle.spkSig = true)
    (h_sig_kem : P.sigVerify targetPk (encodeKEM bundle.pqspkB) bundle.pqspkSig = true)
    (h_bad : !(let (spkHon, _, pqspkHon) :=
      checkBundleProvenance P principals spkBundles opkEntries bundle; spkHon && pqspkHon) = true) :
    (extractBundleForgery P targetParty targetPk principals spkBundles bundle prevForgery).isSome =
        true := by
  cases prevForgery with
  | some _ => rfl
  | none =>
    obtain ⟨_, h_find, _, _, _⟩ :=
      findHonestPrincipal_of_isHonestUncorruptedPeer_eq_some P principals bundle.ikB h_peer
    unfold extractBundleForgery
    simp only [h_peer, beq_self_eq_true, ↓reduceIte, h_sig_ec, h_sig_kem, Bool.true_and]
    unfold checkBundleProvenance at h_bad; simp only [h_find] at h_bad
    cases h_se : spkBundles.any (fun ((u, _), b) => u == targetParty && b.spkPk == bundle.spkB) with
    | false => simp
    | true =>
      have h_sh := spkExact_imp_spkHon P targetParty spkBundles bundle.spkB h_se
      cases h_pe :
          spkBundles.any (fun ((u, _), b) => u == targetParty && b.pqspkPk == bundle.pqspkB) with
      | false => simp
      | true => simp [h_sh, h_pe] at h_bad

@[expose] def peerPartyIdx (S : Setup) (P : Primitives)
    (principals : List (Nat × PrincipalEntry)) (peerIkPk : Bytes) : Nat :=
  match findHonestPrincipal P principals peerIkPk with
  | some (k, _) => if k < S.N_id then k else 0
  | none        => 0

/-- Every peer `ikB ∈ peers` of a fresh session with `!spkHonest || !pqspkHonest` resolves to some
honest principal `u ≠ k` (`u < S.N_id`) in `principals`. -/
@[expose] def CleanPeers (S : Setup) (P : Primitives) (k : Nat)
    (principals : List (Nat × PrincipalEntry)) (peers : List Bytes) : Prop :=
  ∀ ikB ∈ peers, ∃ u e,
    (u, e) ∈ principals ∧ u < S.N_id ∧ u ≠ k ∧ (P.pow8 ikB == P.pow8 e.ikAPk) = true

theorem cleanPeers_nil (S : Setup) (P : Primitives) (k : Nat)
    (principals : List (Nat × PrincipalEntry)) : CleanPeers S P k principals [] :=
  fun _ h => False.elim (List.not_mem_nil h)

theorem cleanPeers_cons_principal (S : Setup) (P : Primitives) (k u0 : Nat) (e0 : PrincipalEntry)
    (principals : List (Nat × PrincipalEntry)) (peers : List Bytes)
    (hClean : CleanPeers S P k principals peers) :
    CleanPeers S P k ((u0, e0) :: principals) peers := fun ikB hikB => by
  obtain ⟨u, e, hmem, hlt, hne, hpow⟩ := hClean ikB hikB
  exact ⟨u, e, List.mem_cons_of_mem _ hmem, hlt, hne, hpow⟩

theorem cleanPeers_corrupt (S : Setup) (P : Primitives) (k u0 : Nat)
    (principals : List (Nat × PrincipalEntry)) (peers : List Bytes)
    (hClean : CleanPeers S P k principals peers) :
    CleanPeers S P k
      (principals.map (fun (idx, e) =>
        if idx == u0 then (idx, { e with corrupted := true }) else (idx, e)))
      peers := fun ikB hikB => by
  obtain ⟨u, e, hmem, hlt, hne, hpow⟩ := hClean ikB hikB
  by_cases hu : (u == u0) = true
  · exact ⟨u, { e with corrupted := true }, List.mem_map.mpr ⟨(u, e), hmem, by simp [hu]⟩,
      hlt, hne, hpow⟩
  · exact ⟨u, e, List.mem_map.mpr ⟨(u, e), hmem, by simp [hu]⟩, hlt, hne, hpow⟩

theorem cleanPeers_cons_of_before (S : Setup) (P : Primitives) (k : Nat)
    (principals : List (Nat × PrincipalEntry)) (peers : List Bytes) (ikB : Bytes)
    (hPrin : ∀ p ∈ principals, p.1 < S.N_id ∧ p.1 ≠ k)
    (hClean : CleanPeers S P k principals peers)
    (hFresh : (isHonestUncorruptedPeer P principals ikB).isSome = true) :
    CleanPeers S P k principals (ikB :: peers) := fun x hx =>
  (List.mem_cons.mp hx).elim (fun h => by
    subst h
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hFresh
    obtain ⟨e, _, hmem_p, hpow, _⟩ :=
      findHonestPrincipal_of_isHonestUncorruptedPeer_eq_some P principals x hu
    exact ⟨u, e, hmem_p, (hPrin (u, e) hmem_p).1, (hPrin (u, e) hmem_p).2, hpow⟩)
    (hClean x)

theorem cleanPeers_cons_of_safe (S : Setup) (P : Primitives) (k : Nat)
    (principals : List (Nat × PrincipalEntry)) (peers : List Bytes) (ikB : Bytes)
    (hLt : ∀ p ∈ principals, p.1 < S.N_id)
    (hCorr : ∀ e, (k, e) ∈ principals → e.corrupted = true)
    (hClean : CleanPeers S P k principals peers)
    (hFresh : (isHonestUncorruptedPeer P principals ikB).isSome = true) :
    CleanPeers S P k principals (ikB :: peers) := fun x hx =>
  (List.mem_cons.mp hx).elim (fun h => by
    subst h
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hFresh
    obtain ⟨e, _, hmem_p, hpow, hnotcorr⟩ :=
      findHonestPrincipal_of_isHonestUncorruptedPeer_eq_some P principals x hu
    have hne : u ≠ k := fun hEq => by rw [hEq] at hmem_p; rw [hCorr e hmem_p] at hnotcorr; cases hnotcorr
    exact ⟨u, e, hmem_p, hLt (u, e) hmem_p, hne, hpow⟩)
    (hClean x)

theorem find?_idx_eq_some_of_mem :
    ∀ (principals : List (Nat × PrincipalEntry)),
      (principals.map Prod.fst).Nodup →
      ∀ (u : Nat) (e : PrincipalEntry), (u, e) ∈ principals →
      principals.find? (fun (idx, _) => idx == u) = some (u, e)
  | [], _, _, _, hmem => False.elim (List.not_mem_nil hmem)
  | x :: xs, hNodup, u, e, hmem => by
    rw [List.map_cons, List.nodup_cons] at hNodup
    rcases List.mem_cons.mp hmem with rfl | hxs
    · simp [List.find?]
    · have hne : (x.1 == u) = false := beq_eq_false_iff_ne.mpr fun heq =>
        hNodup.1 (heq ▸ List.mem_map.mpr ⟨(u, e), hxs, rfl⟩)
      simp [List.find?, hne, find?_idx_eq_some_of_mem xs hNodup.2 u e hxs]

theorem mem_principals_unique {principals : List (Nat × PrincipalEntry)}
    (hNodup : (principals.map Prod.fst).Nodup)
    {u : Nat} {e1 e2 : PrincipalEntry}
    (h1 : (u, e1) ∈ principals) (h2 : (u, e2) ∈ principals) : e1 = e2 := by
  have hf := (find?_idx_eq_some_of_mem principals hNodup u e1 h1).symm.trans
    (find?_idx_eq_some_of_mem principals hNodup u e2 h2)
  injection hf with hpair; injection hpair

theorem cleanPeers_cons_of_extractBundleForgery_eq_none
    (S : Setup) (P : Primitives) (k : Nat) (sk : Bytes)
    (principals : List (Nat × PrincipalEntry))
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (opkEntries : List ((Nat × Nat × Nat) × OpkEntry))
    (peers : List Bytes) (bundle : PreKeyBundleInput)
    (hPrin : ValidPrincipals S principals)
    (hk : ∃ e, (k, e) ∈ principals ∧ e.secIKAsign = sk ∧ e.ikSignPk = P.sigPkGen sk ∧
        e.corrupted = false)
    (hClean : CleanPeers S P k principals peers)
    (hfg : extractBundleForgery P k (P.sigPkGen sk) principals spkBundles bundle none = none)
    (h_sig_ec :
      P.sigVerify (resolveSigPk P principals bundle.ikB) (encodeEC bundle.spkB) bundle.spkSig = true)
    (h_sig_kem :
      P.sigVerify (resolveSigPk P principals bundle.ikB) (encodeKEM bundle.pqspkB) bundle.pqspkSig =
        true)
    (h_fresh : (isHonestUncorruptedPeer P principals bundle.ikB).isSome = true)
    (h_bad : !(let (spkHon, _, pqspkHon) :=
      checkBundleProvenance P principals spkBundles opkEntries bundle; spkHon && pqspkHon) = true) :
    CleanPeers S P k principals (bundle.ikB :: peers) := fun x hx =>
  (List.mem_cons.mp hx).elim (fun h => by
    subst h
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp h_fresh
    obtain ⟨e, hfind, hmem_p, hpow, _⟩ :=
      findHonestPrincipal_of_isHonestUncorruptedPeer_eq_some P principals bundle.ikB hu
    have hne : u ≠ k := by
      intro rfl
      rcases hk with ⟨ek, hmem_k, _, hpk_k, _⟩
      have he_eq : e = ek := mem_principals_unique hPrin.2 hmem_p hmem_k
      subst he_eq
      have hres : resolveSigPk P principals bundle.ikB = P.sigPkGen sk := by
        unfold resolveSigPk; rw [hfind]; exact hpk_k
      rw [hres] at h_sig_ec h_sig_kem
      have h_some := extractBundleForgery_complete_of_badSig P u (P.sigPkGen sk)
        principals spkBundles opkEntries bundle none hu h_sig_ec h_sig_kem h_bad
      rw [hfg] at h_some; cases h_some
    exact ⟨u, e, hmem_p, hPrin.1 (u, e) hmem_p, hne, hpow⟩)
    (hClean x)

theorem any_peerPartyIdx_eq_false_of_cleanPeers (S : Setup) (P : Primitives) (k : Nat)
    (principals : List (Nat × PrincipalEntry)) (peers : List Bytes)
    (hClean : CleanPeers S P k principals peers) :
    (peers.any (fun ikB => peerPartyIdx S P principals ikB == k) && noPrinPkColl P principals) =
        false := by
  by_cases hColl : noPrinPkColl P principals = true
  · simp only [hColl, Bool.and_true, List.any_eq_false]
    intro ikB hikB
    obtain ⟨u, e, hmem, hlt, hne, hpow⟩ := hClean ikB hikB
    have hfind := findHonestPrincipal_eq_some_of_noPrinPkColl P principals u e ikB hColl hmem
      (beq_iff_eq.mp hpow).symm
    simp [peerPartyIdx, hfind, hlt, beq_eq_false_iff_ne.mpr hne]
  · simp [Bool.eq_false_iff.mpr hColl]

/-! ## Generic `SigGameLens` and step lemmas -/

theorem validPrincipals_corrupt (S : Setup) (u : Nat)
    (principals : List (Nat × PrincipalEntry)) (hVP : ValidPrincipals S principals) :
    ValidPrincipals S (principals.map (fun (idx, e) =>
      if idx == u then (idx, { e with corrupted := true }) else (idx, e))) := by
  have hMapFst :
      (principals.map (fun (idx, e) =>
        if idx == u then (idx, { e with corrupted := true }) else (idx, e))).map Prod.fst =
      principals.map Prod.fst := by
    rw [List.map_map]
    refine List.map_congr_left fun ⟨idx, _⟩ _ => by dsimp only [Function.comp_def]; cond_solve!
  refine ⟨fun p hp => ?_, hMapFst ▸ hVP.2⟩
  rcases List.mem_map.mp hp with ⟨⟨idx, e0⟩, hmem, h_eq⟩
  have hidx : p.1 = idx := by
    by_cases hu : (idx == u) = true <;> simp [hu] at h_eq <;> simp [← h_eq]
  exact hidx ▸ hVP.1 (idx, e0) hmem

theorem mem_corrupt_map (u idx : Nat) (e : PrincipalEntry)
    (principals : List (Nat × PrincipalEntry)) :
    (idx, e) ∈ principals.map (fun (i, e0) =>
      if i == u then (i, { e0 with corrupted := true }) else (i, e0)) ↔
    ∃ e0, (idx, e0) ∈ principals ∧
      e = (if idx == u then { e0 with corrupted := true } else e0) := by
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨i, e0⟩, hmem, h_eq⟩
    by_cases hu : (i == u) = true <;> (
      simp [hu] at h_eq; rcases h_eq with ⟨rfl, rfl⟩; exact ⟨e0, hmem, by simp [hu]⟩)
  · rintro ⟨e0, hmem, rfl⟩
    exact ⟨(idx, e0), hmem, by cond_solve!⟩

structure SigGameLens (S : Setup) (St R : Type) where
  prins        : St → List (Nat × PrincipalEntry)
  putPrins     : St → List (Nat × PrincipalEntry) → St
  spks         : St → List ((Nat × Nat) × SpkBundleEntry)
  putSpks      : St → List ((Nat × Nat) × SpkBundleEntry) → St
  badPeers     : St → List Bytes
  noneResp     : R
  initPrinResp : Bytes → Bytes → R
  corrResp     : Bytes → Bytes → R
  bundleResp   : PreKeyBundleInput → R
  prins_putPrins    : ∀ st p, prins (putPrins st p) = p
  spks_putPrins     : ∀ st p, spks (putPrins st p) = spks st
  badPeers_putPrins : ∀ st p, badPeers (putPrins st p) = badPeers st
  putPrins_putPrins : ∀ st p1 p2, putPrins (putPrins st p1) p2 = putPrins st p2
  prins_putSpks     : ∀ st s, prins (putSpks st s) = prins st
  spks_putSpks      : ∀ st s, spks (putSpks st s) = s
  badPeers_putSpks  : ∀ st s, badPeers (putSpks st s) = badPeers st
  putPrins_putSpks  : ∀ st s p, putPrins (putSpks st s) p = putSpks (putPrins st p) s

namespace SigGameLens

variable {S : Setup} {St R : Type} (L : SigGameLens S St R)

attribute [simp] SigGameLens.prins_putPrins SigGameLens.spks_putPrins
  SigGameLens.badPeers_putPrins SigGameLens.putPrins_putPrins
  SigGameLens.prins_putSpks SigGameLens.spks_putSpks
  SigGameLens.badPeers_putSpks SigGameLens.putPrins_putSpks

@[expose] def badAt (P : Primitives) (k : Nat) (st : St) : Bool :=
  ((L.badPeers st).any (fun ikB => peerPartyIdx S P (L.prins st) ikB == k)) &&
    noPrinPkColl P (L.prins st)

@[expose] def Safe (P : Primitives) (k : Nat) (st : St) : Prop :=
  ValidPrincipals S (L.prins st) ∧
  (∃ e, (k, e) ∈ L.prins st) ∧
  (∀ e, (k, e) ∈ L.prins st → e.corrupted = true) ∧
  CleanPeers S P k (L.prins st) (L.badPeers st)

theorem safe_badAt_eq_false (P : Primitives) (k : Nat) (st : St)
    (h : L.Safe P k st) : L.badAt P k st = false :=
  any_peerPartyIdx_eq_false_of_cleanPeers S P k (L.prins st) (L.badPeers st) h.2.2.2

@[expose] def realCorruptIK (u : Fin S.N_id) : StateT St ProbComp R := do
  let st ← get
  match (L.prins st).find? (fun (idx, _) => idx == u.val) with
  | none => return L.noneResp
  | some (_, entry) =>
    let principals' := (L.prins st).map (fun (idx, e) =>
      if idx == u.val then (idx, { e with corrupted := true }) else (idx, e))
    set (L.putPrins st principals')
    return L.corrResp entry.secIKA0 entry.secIKAsign

@[expose] def realGenSPK (P : Primitives) (u : Fin S.N_id) (j : Fin S.N_recv) :
    StateT St ProbComp R := do
  let st ← get
  if (L.spks st).any (fun (k, _) => k == (u.val, j.val)) then
    return L.noneResp
  let some (_, uEntry) := (L.prins st).find? (fun (idx, _) => idx == u.val)
    | return L.noneResp
  let spkSk ← liftM sampleScalar32
  let spkPk := P.x25519Base spkSk
  let rSpk ← liftM sampleRandom64
  let spkSig := P.sigSign uEntry.secIKAsign (encodeEC spkPk) rSpk
  let (pqspkPk, pqspkSk) ← liftM (sampleKemKeyGen P)
  let rPq ← liftM sampleRandom64
  let pqspkSig := P.sigSign uEntry.secIKAsign (encodeKEM pqspkPk) rPq
  let bEntry : SpkBundleEntry := {
    spkSk := spkSk, spkPk := spkPk, spkSig := spkSig,
    pqspkSk := pqspkSk, pqspkPk := pqspkPk, pqspkSig := pqspkSig
  }
  set (L.putSpks st (((u.val, j.val), bEntry) :: L.spks st))
  let bundleOut : PreKeyBundleInput := {
    ikB := uEntry.ikAPk, spkId := UInt32.ofNat j.val, spkB := spkPk, spkSig := spkSig,
    opkB? := none, pqspkId := UInt32.ofNat j.val, pqspkB := pqspkPk, pqspkSig := pqspkSig
  }
  return L.bundleResp bundleOut

/-! ### Support characterization and `Safe` step preservation lemmas -/

theorem mem_support_realCorruptIK (u : Fin S.N_id) (st : St)
    (x : R × St) (hx : x ∈ support ((L.realCorruptIK u).run st)) :
    ((L.prins st).find? (fun (i, _) => i == u.val) = none ∧ x = (L.noneResp, st)) ∨
    (∃ idx entry,
      (L.prins st).find? (fun (i, _) => i == u.val) = some (idx, entry) ∧
      x = (L.corrResp entry.secIKA0 entry.secIKAsign,
           L.putPrins st ((L.prins st).map (fun (i, e) =>
             if i == u.val then (i, { e with corrupted := true }) else (i, e))))) := by
  unfold realCorruptIK at hx
  cases hf : (L.prins st).find? (fun (i, _) => i == u.val) with
  | none =>
    simp only [StateT.run_bind, StateT.run_get, pure_bind, hf] at hx; supp_solve
  | some p =>
    rcases p with ⟨idx, entry⟩
    simp only [StateT.run_bind, StateT.run_get, pure_bind, hf] at hx
    supp_norm; exact ⟨idx, entry, ⟨rfl, rfl⟩, rfl⟩

theorem mem_support_realGenSPK (P : Primitives) (u : Fin S.N_id) (j : Fin S.N_recv) (st : St)
    (x : R × St) (hx : x ∈ support ((L.realGenSPK P u j).run st)) :
    x = (L.noneResp, st) ∨
    ((L.spks st).any (fun (key, _) => key == (u.val, j.val)) = false ∧
      ∃ idx uEntry bEntry bundleOut,
        (L.prins st).find? (fun (i, _) => i == u.val) = some (idx, uEntry) ∧
        x = (L.bundleResp bundleOut, L.putSpks st (((u.val, j.val), bEntry) :: L.spks st))) := by
  unfold realGenSPK at hx
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hx
  cases hAny : (L.spks st).any (fun (key, _) => key == (u.val, j.val)) with
  | true => rw [hAny] at hx; supp_solve
  | false =>
    rw [hAny] at hx; simp only [Bool.false_eq_true, ↓reduceIte] at hx
    cases hf : (L.prins st).find? (fun (i, _) => i == u.val) with
    | none => rw [hf] at hx; supp_solve
    | some p =>
      rcases p with ⟨idx, uEntry⟩; rw [hf] at hx; supp_norm
      exact Or.inr ⟨idx, uEntry, _, _, ⟨rfl, rfl⟩, rfl, rfl⟩

theorem safe_step_corruptIK (P : Primitives) (k : Nat) (u : Fin S.N_id) (st : St)
    (hSafe : L.Safe P k st) :
    ∀ x ∈ support ((L.realCorruptIK u).run st), L.Safe P k x.2 := by
  rcases hSafe with ⟨hVP, ⟨ek, hek⟩, hCorr, hClean⟩
  intro x hx
  rcases L.mem_support_realCorruptIK u st x hx with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩
  · exact ⟨hVP, ⟨ek, hek⟩, hCorr, hClean⟩
  · refine ⟨by simpa using validPrincipals_corrupt S u.val (L.prins st) hVP, ?_, ?_,
      by simpa using cleanPeers_corrupt S P k u.val (L.prins st) (L.badPeers st) hClean⟩
    · simp only [L.prins_putPrins]
      exact ⟨if k == u.val then { ek with corrupted := true } else ek,
        (mem_corrupt_map u.val k _ (L.prins st)).mpr ⟨ek, hek, rfl⟩⟩
    · intro e he
      simp only [L.prins_putPrins, mem_corrupt_map] at he
      rcases he with ⟨e0, hmem, rfl⟩
      by_cases hu : (k == u.val) = true <;> simp [hu, hCorr e0 hmem]

theorem safe_step_genSPK (P : Primitives) (k : Nat) (u : Fin S.N_id) (j : Fin S.N_recv) (st : St)
    (hSafe : L.Safe P k st) :
    ∀ x ∈ support ((L.realGenSPK P u j).run st), L.Safe P k x.2 := by
  rcases hSafe with ⟨hVP, hek, hCorr, hClean⟩
  intro x hx
  rcases L.mem_support_realGenSPK P u j st x hx with rfl | ⟨_, _, _, _, _, _, rfl⟩
  · exact ⟨hVP, hek, hCorr, hClean⟩
  · simp only [Safe, L.prins_putSpks, L.badPeers_putSpks]
    exact ⟨hVP, hek, hCorr, hClean⟩

theorem safe_step_initiate (P : Primitives) (k : Nat) (bundle : PreKeyBundleInput)
    (realInit : StateT St ProbComp R) (st : St)
    (h_pres : ∀ x ∈ support (realInit.run st),
      L.prins x.2 = L.prins st ∧ L.spks x.2 = L.spks st ∧
      (L.badPeers x.2 = L.badPeers st ∨
       (∃ opkEntries, L.badPeers x.2 = bundle.ikB :: L.badPeers st ∧
         P.sigVerify (resolveSigPk P (L.prins st) bundle.ikB) (encodeEC bundle.spkB) bundle.spkSig =
             true ∧
         P.sigVerify (resolveSigPk P (L.prins st) bundle.ikB) (encodeKEM bundle.pqspkB)
             bundle.pqspkSig = true ∧
         (isHonestUncorruptedPeer P (L.prins st) bundle.ikB).isSome = true ∧
         !(let (spkHon, _, pqspkHon) :=
           checkBundleProvenance P (L.prins st) (L.spks st) opkEntries bundle;
             spkHon && pqspkHon) = true)))
    (hSafe : L.Safe P k st) :
    ∀ x ∈ support (realInit.run st), L.Safe P k x.2 := by
  rcases hSafe with ⟨hVP, hek, hCorr, hClean⟩
  intro x hx
  rcases h_pres x hx with ⟨hp, _, hbp | ⟨_, hbp, _, _, hFresh, _⟩⟩
  · unfold Safe; rw [hp, hbp]; exact ⟨hVP, hek, hCorr, hClean⟩
  · unfold Safe; rw [hp, hbp]
    exact ⟨hVP, hek, hCorr,
      cleanPeers_cons_of_safe S P k (L.prins st) (L.badPeers st) bundle.ikB hVP.1 hCorr hClean
        hFresh⟩

theorem safe_step_other (P : Primitives) (k : Nat)
    (realOther : StateT St ProbComp R) (st : St)
    (h_pres : ∀ x ∈ support (realOther.run st),
      L.prins x.2 = L.prins st ∧ SpksPreserved S (L.spks st) (L.spks x.2) ∧
      L.badPeers x.2 = L.badPeers st)
    (hSafe : L.Safe P k st) :
    ∀ x ∈ support (realOther.run st), L.Safe P k x.2 := by
  rcases hSafe with ⟨hVP, hek, hCorr, hClean⟩
  intro x hx
  rcases h_pres x hx with ⟨hp, _, hbp⟩
  unfold Safe; rw [hp, hbp]; exact ⟨hVP, hek, hCorr, hClean⟩

end SigGameLens

end SignalPqxdh.Security
