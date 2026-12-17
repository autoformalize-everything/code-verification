/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyM5BadRootRecv -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHopC6c3 -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHopC2b
import Computational.Proofs.SignalPqxdh.Security.Collisions
import Computational.Proofs.SpecLemmas.SignalPqxdh.Game

/-!
# Audit M5 Type-(b2) root-key collision invariants and RO-cache isolation (Part 2)

Defines the monotone strengthened `DH1` bad event `badAuthM5Dh1StrongLatched`, the step-preserved
trace invariant `AuthM5B2RunInv`, and the forward/reverse RO-cache isolation lemmas used in
`Auth1KeyM5BadRootRecvC.lean` and `Auth1KeyM5Mon.lean`.
-/

public section

set_option autoImplicit false

open scoped ENNReal
open OracleSpec OracleComp
open SignalPqxdh SignalPqxdh.Security
open Proofs.SignalPqxdh.Security.FgGapDh

namespace Proofs.SignalPqxdh.Security

/-! ## Section 1: Monotone strengthened `DH1` bad event & list helpers -/

/-- Shared uniqueness lemma for lists with duplicate-free projected keys. -/
theorem eq_of_nodup_map_key {α β : Type} (f : α → β) {l : List α}
    (hNd : (l.map f).Nodup) {x y : α} (hx : x ∈ l) (hy : y ∈ l) (hEq : f x = f y) : x = y := by
  induction l with
  | nil => nomatch hx
  | cons hd tl ih =>
    rw [List.map_cons, List.nodup_cons] at hNd
    rcases List.mem_cons.mp hx with rfl | hxt <;> rcases List.mem_cons.mp hy with hye | hyt
    · exact hye.symm
    · exact False.elim (hNd.1 (List.mem_map.mpr ⟨y, hyt, hEq.symm⟩))
    · subst hye; exact False.elim (hNd.1 (List.mem_map.mpr ⟨x, hxt, hEq⟩))
    · exact ih hNd.2 hxt hyt

/-- Lookup preservation across the `corruptIK uVal` principal-list map. -/
theorem find?_map_corruptIK (l : List (ℕ × PrincipalEntry)) (uVal target : ℕ) :
    (l.map (fun (idx, e) =>
      if idx == uVal then (idx, { e with corrupted := true }) else (idx, e))).find?
      (fun (u, _) => u == target) =
    (l.find? (fun (u, _) => u == target)).map (fun (idx, e) =>
      if idx == uVal then (idx, { e with corrupted := true }) else (idx, e)) := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨idx, e⟩
    rw [List.map_cons, List.find?_cons, List.find?_cons]; dsimp only
    cases hU : (idx == uVal) <;> cases hT : (idx == target) <;>
      simp only [hU, hT, Bool.false_eq_true, ↓reduceIte, Option.map_some, ih]

/-- Strengthened per-index `DH1` bad event requiring a non-empty (32-byte) secret key witness in
    Clauses 3–4, making the predicate monotone under state extensions. -/
@[expose] def badAuthM5Dh1StrongAt {S : Setup} (P : Primitives) (maxLen uIdx bIdx : ℕ)
    (st : AuthState S) (advRoLog : List Bytes)
    (sendRecs : List (Nat × Bytes)) (respRecs : List AuthRespRecord) : Bool :=
  match st.principals.find? (fun (u, _) => u == uIdx),
        st.spkBundles.find? (fun (k, _) => spkBundleFlatIdxVal S k == bIdx) with
  | some (_, uEntry), some (_, bEntry) =>
    let zTarget := P.x25519 uEntry.secIKA0 bEntry.spkPk
    let spkErased := eraseSpkBundlesFg S bIdx st.spkBundles
    let advKeyPows := st.advKeys.map (fun (sk, pk) => (sk, P.pow8 pk))
    !uEntry.corrupted &&
    ((advKeyPows.take maxLen).any (fun (_, powPk) => powPk == P.pow8 uEntry.ikAPk) ||
     (advRoLog.take maxLen).any (fun sec => FgGapDh.extractDh1 sec == zTarget) ||
     (sendRecs.take S.N_dh).any (fun rec =>
       !(lookupAuthSpkSkTake S P spkErased advKeyPows rec.2).isEmpty &&
       (initSendRecDh1Cand S P st.principals spkErased advKeyPows rec == zTarget)) ||
     (respRecs.take S.N_sess_tot).any (fun r =>
       respAuthCandGuard S spkErased r.bKey &&
       (respAuthDh1Cand S P spkErased r == zTarget)))
  | _, _ => false

/-- Sticky strengthened per-index `DH1` bad event on `AuthM5G4TraceState S`. -/
@[expose] def badAuthM5Dh1StrongLatchedAt {S : Setup} (P : Primitives) (maxLen uIdx bIdx : ℕ)
    (tr : AuthM5G4TraceState S) : Bool :=
  tr.latchedDh1.contains (uIdx, bIdx) ||
    badAuthM5Dh1StrongAt P maxLen uIdx bIdx tr.mst.hyb.base tr.advRoLog tr.sendRecs tr.respRecs

/-- Disjunction of `badAuthM5Dh1StrongLatchedAt` over `(uIdx, bIdx) ∈ range N_id × range N_spk_tot`. -/
@[expose] def badAuthM5Dh1StrongLatched {S : Setup} (P : Primitives) (maxLen : ℕ)
    (tr : AuthM5G4TraceState S) : Bool :=
  (List.range S.N_id).any (fun uIdx =>
    (List.range S.N_spk_tot).any (fun bIdx =>
      badAuthM5Dh1StrongLatchedAt P maxLen uIdx bIdx tr))

private theorem badAuthM5Dh1StrongAt_imp_badAuthM5Dh1At {S : Setup} (P : Primitives)
    (maxLen uIdx bIdx : ℕ) (st : AuthState S) (advRoLog : List Bytes)
    (sendRecs : List (Nat × Bytes)) (respRecs : List AuthRespRecord)
    (h : badAuthM5Dh1StrongAt P maxLen uIdx bIdx st advRoLog sendRecs respRecs = true) :
    badAuthM5Dh1At P maxLen uIdx bIdx st advRoLog sendRecs respRecs = true := by
  unfold badAuthM5Dh1StrongAt at h; unfold badAuthM5Dh1At
  cases hU : st.principals.find? (fun (u, _) => u == uIdx) with
  | none => rw [hU] at h; cases h
  | some up =>
    rw [hU] at h
    cases hB : st.spkBundles.find? (fun (k, _) => spkBundleFlatIdxVal S k == bIdx) with
    | none => rw [hB] at h; cases h
    | some bp =>
      rw [hB] at h; dsimp only at h ⊢
      simp only [Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true] at h ⊢
      refine ⟨h.1, ?_⟩
      rcases h.2 with ((h12 | ⟨rec, hr, _, hEq⟩) | ⟨r, hr, _, hEq⟩)
      · exact Or.inl (Or.inl h12)
      · exact Or.inl (Or.inr ⟨rec, hr, hEq⟩)
      · exact Or.inr ⟨r, hr, hEq⟩

theorem badAuthM5Dh1StrongLatched_imp {S : Setup} (P : Primitives) (maxLen : ℕ)
    (tr : AuthM5G4TraceState S)
    (h : badAuthM5Dh1StrongLatched P maxLen tr = true) :
    badAuthM5Dh1Latched P maxLen tr = true := by
  unfold badAuthM5Dh1StrongLatched badAuthM5Dh1StrongLatchedAt at h
  unfold badAuthM5Dh1Latched badAuthM5Dh1LatchedAt
  simp only [List.any_eq_true, Bool.or_eq_true] at h ⊢
  rcases h with ⟨uIdx, huR, bIdx, hbR, hL | hA⟩
  · exact ⟨uIdx, huR, bIdx, hbR, Or.inl hL⟩
  · exact ⟨uIdx, huR, bIdx, hbR, Or.inr (badAuthM5Dh1StrongAt_imp_badAuthM5Dh1At P maxLen uIdx
      bIdx tr.mst.hyb.base tr.advRoLog tr.sendRecs tr.respRecs hA)⟩

private theorem badDh1Strong_of_clause {S : Setup} (P : Primitives) (maxLen : ℕ)
    (tr : AuthM5G4TraceState S) (hKS : ValidAuthKeyStoresFull S P tr.mst.hyb.base)
    {u_r k j : ℕ} {senderEntry : PrincipalEntry} {bEntry : SpkBundleEntry}
    (huMem : (u_r, senderEntry) ∈ tr.mst.hyb.base.principals)
    (huNC : (!senderEntry.corrupted) = true)
    (hbMem : ((k, j), bEntry) ∈ tr.mst.hyb.base.spkBundles)
    (hClause :
      let bIdx := spkBundleFlatIdxVal S (k, j)
      let zTarget := P.x25519 senderEntry.secIKA0 bEntry.spkPk
      let spkErased := eraseSpkBundlesFg S bIdx tr.mst.hyb.base.spkBundles
      let advKeyPows := tr.mst.hyb.base.advKeys.map (fun (sk, pk) => (sk, P.pow8 pk))
      (advKeyPows.take maxLen).any (fun (_, powPk) => powPk == P.pow8 senderEntry.ikAPk) = true ∨
      (tr.advRoLog.take maxLen).any (fun sec => FgGapDh.extractDh1 sec == zTarget) = true ∨
      (tr.sendRecs.take S.N_dh).any (fun rec =>
        !(lookupAuthSpkSkTake S P spkErased advKeyPows rec.2).isEmpty &&
        (initSendRecDh1Cand S P tr.mst.hyb.base.principals spkErased advKeyPows rec == zTarget)) = true ∨
      (tr.respRecs.take S.N_sess_tot).any (fun r =>
        respAuthCandGuard S spkErased r.bKey &&
        (respAuthDh1Cand S P spkErased r == zTarget)) = true) :
    badAuthM5Dh1StrongLatched P maxLen tr = true := by
  have hFindU := find_principals_eq_some_of_mem hKS.1.1 huMem
  have hFindB := find_spkBundles_flatIdx_eq_some_of_mem hKS.1.2.1 hbMem
  unfold badAuthM5Dh1StrongLatched badAuthM5Dh1StrongLatchedAt
  simp only [List.any_eq_true, List.mem_range, Bool.or_eq_true]
  refine ⟨u_r, hKS.1.1.1 (u_r, senderEntry) huMem, spkBundleFlatIdxVal S (k, j),
    List.mem_range.mp (spkBundleFlatIdxVal_mem_range hKS.1.2.1 hbMem), Or.inr ?_⟩
  unfold badAuthM5Dh1StrongAt; rw [hFindU, hFindB]; dsimp only
  simp only [huNC, Bool.true_and, Bool.or_eq_true]
  rcases hClause with h1 | h2 | h3 | h4
  · exact Or.inl (Or.inl (Or.inl h1))
  · exact Or.inl (Or.inl (Or.inr h2))
  · exact Or.inl (Or.inr h3)
  · exact Or.inr h4

/-! ### Helper lemmas for `badAuthM5Dh1StrongAt` monotonicity -/

private theorem lookupAuthSpkSkTake_nonEmpty_info_m5 {S : Setup} (P : Primitives) (bIdx : ℕ)
    {st : AuthState S} (hKS : ValidAuthKeyStoresFull S P st) (spkPk : Bytes)
    (hNE : (!(lookupAuthSpkSkTake S P (eraseSpkBundlesFg S bIdx st.spkBundles)
      (st.advKeys.map (fun (sk, pk) => (sk, P.pow8 pk))) spkPk).isEmpty) = true) :
    let sk := lookupAuthSpkSkTake S P (eraseSpkBundlesFg S bIdx st.spkBundles)
      (st.advKeys.map (fun (sk, pk) => (sk, P.pow8 pk))) spkPk
    sk.length = 32 ∧ P.pow8 (P.x25519Base sk) = P.pow8 spkPk := by
  dsimp only
  unfold lookupAuthSpkSkTake at hNE ⊢; dsimp only at hNE ⊢
  cases hF1 : ((eraseSpkBundlesFg S bIdx st.spkBundles).take S.N_dh).find?
      (fun (_, b) => !b.spkSk.isEmpty && P.pow8 b.spkPk == P.pow8 spkPk) with
  | some p =>
    rw [hF1] at hNE; dsimp only at hNE ⊢
    rcases Bool.and_eq_true_iff.mp (List.find?_some (p := fun (x : (Nat × Nat) × SpkBundleEntry) =>
      !x.2.spkSk.isEmpty && P.pow8 x.2.spkPk == P.pow8 spkPk) hF1) with ⟨hSkNE, hPow⟩
    rcases List.mem_map.mp (List.mem_of_mem_take (List.mem_of_find?_eq_some hF1)) with
      ⟨⟨k0, b0⟩, hb0Mem, hEq⟩
    have hSkEq : p.2.spkSk = b0.spkSk ∧ p.2.spkPk = b0.spkPk := by
      dsimp only [eraseSpkBundleEntryFg] at hEq
      by_cases hHit : (FgGapDh.spkBundleFlatIdxVal S k0 == bIdx) = true
      · simp only [hHit, ↓reduceIte] at hEq
        have hEmp : p.2.spkSk.isEmpty = true := by rw [← hEq]; rfl
        rw [hEmp] at hSkNE; cases hSkNE
      · simp only [hHit] at hEq; rw [← hEq]; exact ⟨rfl, rfl⟩
    have hb0Info := hKS.1.2.2.2.2.1 (k0, b0) hb0Mem
    exact ⟨by rw [hSkEq.1]; exact hb0Info.1,
      by rw [hSkEq.1, ← hb0Info.2.1, ← hSkEq.2]; exact beq_iff_eq.mp hPow⟩
  | none =>
    rw [hF1] at hNE; dsimp only at hNE ⊢
    cases hF2 : (st.advKeys.map (fun (sk, pk) => (sk, P.pow8 pk))).find?
        (fun (_, powPk) => powPk == P.pow8 spkPk) with
    | none => rw [hF2] at hNE; cases hNE
    | some ap =>
      rw [hF2] at hNE; dsimp only at hNE ⊢
      have hPow : ap.2 = P.pow8 spkPk := beq_iff_eq.mp (List.find?_some
        (p := fun (x : Bytes × Bytes) => x.2 == P.pow8 spkPk) hF2)
      rcases List.mem_map.mp (List.mem_of_find?_eq_some hF2) with ⟨⟨sk0, pk0⟩, hkvMem, hEq⟩
      have h1 : ap.1 = sk0 := congrArg Prod.fst hEq.symm
      have h2 : P.pow8 pk0 = ap.2 := congrArg Prod.snd hEq
      have hAdv := hKS.1.2.2.2.2.2.2 (sk0, pk0) hkvMem
      exact ⟨by rw [h1]; exact hAdv.1, by rw [h1, ← hAdv.2, h2, hPow]⟩

private theorem lookupAuthSpkSkTake_mono_of_traceSub {S : Setup} (P : Primitives) (bIdx : ℕ)
    {st1 st2 : AuthState S} (hKS2 : ValidAuthKeyStoresFull S P st2) (hSub : AuthBaseTraceSub st1 st2)
    (spkPk : Bytes)
    (hNE1 : (!(lookupAuthSpkSkTake S P (eraseSpkBundlesFg S bIdx st1.spkBundles)
      (st1.advKeys.map (fun (sk, pk) => (sk, P.pow8 pk))) spkPk).isEmpty) = true) :
    let sk2 := lookupAuthSpkSkTake S P (eraseSpkBundlesFg S bIdx st2.spkBundles)
      (st2.advKeys.map (fun (sk, pk) => (sk, P.pow8 pk))) spkPk
    (!sk2.isEmpty) = true ∧ sk2.length = 32 ∧ P.pow8 (P.x25519Base sk2) = P.pow8 spkPk := by
  dsimp only
  have hTakeE2 : (eraseSpkBundlesFg S bIdx st2.spkBundles).take S.N_dh =
      eraseSpkBundlesFg S bIdx st2.spkBundles :=
    List.take_of_length_le (by
      unfold eraseSpkBundlesFg; rw [List.length_map]
      exact (validAuthKeyStoresFull_lengths_le S P st2 hKS2).2.1)
  have hNonEmpty2 :
      (!(lookupAuthSpkSkTake S P (eraseSpkBundlesFg S bIdx st2.spkBundles)
        (st2.advKeys.map (fun (sk, pk) => (sk, P.pow8 pk))) spkPk).isEmpty) = true := by
    unfold lookupAuthSpkSkTake at hNE1 ⊢; dsimp only at hNE1 ⊢; rw [hTakeE2]
    cases hF2 : (eraseSpkBundlesFg S bIdx st2.spkBundles).find?
        (fun (_, b) => !b.spkSk.isEmpty && P.pow8 b.spkPk == P.pow8 spkPk) with
    | some p2 =>
      exact (Bool.and_eq_true_iff.mp (List.find?_some (p := fun (x : (Nat × Nat) × SpkBundleEntry) =>
        !x.2.spkSk.isEmpty && P.pow8 x.2.spkPk == P.pow8 spkPk) hF2)).1
    | none =>
      dsimp only
      cases hF1 : ((eraseSpkBundlesFg S bIdx st1.spkBundles).take S.N_dh).find?
          (fun (_, b) => !b.spkSk.isEmpty && P.pow8 b.spkPk == P.pow8 spkPk) with
      | some p1 =>
        rcases List.mem_map.mp (List.mem_of_mem_take (List.mem_of_find?_eq_some hF1)) with
          ⟨x0, hx0Mem, hx0Eq⟩
        exact False.elim (List.find?_eq_none.mp hF2 p1
          (List.mem_map.mpr ⟨x0, hSub.spkBundles_sub.subset hx0Mem, hx0Eq⟩)
          (List.find?_some (p := fun (x : (Nat × Nat) × SpkBundleEntry) =>
            !x.2.spkSk.isEmpty && P.pow8 x.2.spkPk == P.pow8 spkPk) hF1))
      | none =>
        rw [hF1] at hNE1; dsimp only at hNE1
        cases hA1 : (st1.advKeys.map (fun (sk, pk) => (sk, P.pow8 pk))).find?
            (fun (_, powPk) => powPk == P.pow8 spkPk) with
        | none => rw [hA1] at hNE1; cases hNE1
        | some a1 =>
          rcases List.mem_map.mp (List.mem_of_find?_eq_some hA1) with ⟨kv, hkvMem1, hkvEq⟩
          cases hA2 : (st2.advKeys.map (fun (sk, pk) => (sk, P.pow8 pk))).find?
              (fun (_, powPk) => powPk == P.pow8 spkPk) with
          | none =>
            exact False.elim (List.find?_eq_none.mp hA2 a1
              (List.mem_map.mpr ⟨kv, hSub.advKeys_sub.subset hkvMem1, hkvEq⟩)
              (List.find?_some (p := fun (x : Bytes × Bytes) => x.2 == P.pow8 spkPk) hA1))
          | some a2 =>
            rcases List.mem_map.mp (List.mem_of_find?_eq_some hA2) with ⟨⟨sk2, pk2⟩, hkv2, hEq2⟩
            have h1 : a2.1 = sk2 := congrArg Prod.fst hEq2.symm
            have hLen32 := (hKS2.1.2.2.2.2.2.2 (sk2, pk2) hkv2).1
            dsimp only; rw [h1]; cases sk2 <;> simp_all
  have hInfo2 := lookupAuthSpkSkTake_nonEmpty_info_m5 P bIdx hKS2 spkPk hNonEmpty2
  exact ⟨hNonEmpty2, hInfo2.1, hInfo2.2⟩

private theorem initSendRecDh1Cand_mono_of_traceSub {S : Setup} (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (bIdx : ℕ)
    {st1 st2 : AuthState S} (hKS1 : ValidAuthKeyStoresFull S P st1)
    (hKS2 : ValidAuthKeyStoresFull S P st2) (hSub : AuthBaseTraceSub st1 st2)
    (rec : Nat × Bytes) (hSender : ∃ uE, (rec.1, uE) ∈ st1.principals)
    (hNE1 : (!(lookupAuthSpkSkTake S P (eraseSpkBundlesFg S bIdx st1.spkBundles)
      (st1.advKeys.map (fun (sk, pk) => (sk, P.pow8 pk))) rec.2).isEmpty) = true) :
    let sk2 := lookupAuthSpkSkTake S P (eraseSpkBundlesFg S bIdx st2.spkBundles)
      (st2.advKeys.map (fun (sk, pk) => (sk, P.pow8 pk))) rec.2
    (!sk2.isEmpty) = true ∧
    initSendRecDh1Cand S P st2.principals (eraseSpkBundlesFg S bIdx st2.spkBundles)
      (st2.advKeys.map (fun (sk, pk) => (sk, P.pow8 pk))) rec =
    initSendRecDh1Cand S P st1.principals (eraseSpkBundlesFg S bIdx st1.spkBundles)
      (st1.advKeys.map (fun (sk, pk) => (sk, P.pow8 pk))) rec := by
  dsimp only
  have hInfo1 := lookupAuthSpkSkTake_nonEmpty_info_m5 P bIdx hKS1 rec.2 hNE1
  have hMono2 := lookupAuthSpkSkTake_mono_of_traceSub P bIdx hKS2 hSub rec.2 hNE1
  refine ⟨hMono2.1, ?_⟩
  rcases hSender with ⟨uE1, huE1Mem⟩
  rcases hSub.exists_prin huE1Mem with ⟨uE2, huE2Mem, _, hIkEq⟩
  have hIk1 := hKS1.1.2.2.2.1 (rec.1, uE1) huE1Mem
  have hw := hP.toWellFormedPrimitivesδ
  unfold initSendRecDh1Cand lookupSenderIkPk
  rw [find_principals_eq_some_of_mem hKS1.1.1 huE1Mem,
      find_principals_eq_some_of_mem hKS2.1.1 huE2Mem]; dsimp only
  rw [hIkEq, hIk1.2, ← hw.x25519_comm uE1.secIKA0, ← hw.x25519_comm uE1.secIKA0]
  exact hP.x25519_pow8_congr uE1.secIKA0 _ _ (hw.x25519Base_len _) (hw.x25519Base_len _)
    (hMono2.2.2.trans hInfo1.2.symm)

private theorem respAuthCand_mono_of_traceSub {S : Setup} (P : Primitives) (bIdx : ℕ)
    {st1 st2 : AuthState S} (hKS1 : ValidAuthKeyStoresFull S P st1)
    (hKS2 : ValidAuthKeyStoresFull S P st2) (hSub : AuthBaseTraceSub st1 st2)
    (r : AuthRespRecord)
    (hGuard1 : respAuthCandGuard S (eraseSpkBundlesFg S bIdx st1.spkBundles) r.bKey = true) :
    respAuthCandGuard S (eraseSpkBundlesFg S bIdx st2.spkBundles) r.bKey = true ∧
    respAuthDh1Cand S P (eraseSpkBundlesFg S bIdx st2.spkBundles) r =
    respAuthDh1Cand S P (eraseSpkBundlesFg S bIdx st1.spkBundles) r := by
  have hTake : ∀ {st : AuthState S}, ValidAuthKeyStoresFull S P st →
      (eraseSpkBundlesFg S bIdx st.spkBundles).take S.N_dh = eraseSpkBundlesFg S bIdx st.spkBundles :=
    fun {st} hKS => List.take_of_length_le (by
      unfold eraseSpkBundlesFg; rw [List.length_map]
      exact (validAuthKeyStoresFull_lengths_le S P st hKS).2.1)
  have hTake1 := hTake hKS1; have hTake2 := hTake hKS2
  unfold respAuthCandGuard at hGuard1 ⊢; rw [hTake1] at hGuard1; rw [hTake2]
  cases hF1 : (eraseSpkBundlesFg S bIdx st1.spkBundles).find? (fun (idx, _) => idx == r.bKey) with
  | none => rw [hF1] at hGuard1; cases hGuard1
  | some p1 =>
    rw [hF1] at hGuard1; dsimp only at hGuard1
    have hp1Key : p1.1 = r.bKey :=
      beq_iff_eq.mp (List.find?_some (p := fun (x : (Nat × Nat) × SpkBundleEntry) => x.1 == r.bKey) hF1)
    rcases List.mem_map.mp (List.mem_of_find?_eq_some hF1) with ⟨⟨k0, b0⟩, hb0Mem1, hEq0⟩
    have hp1Mem2 : p1 ∈ eraseSpkBundlesFg S bIdx st2.spkBundles :=
      List.mem_map.mpr ⟨(k0, b0), hSub.spkBundles_sub.subset hb0Mem1, hEq0⟩
    have hNodup2 : ((eraseSpkBundlesFg S bIdx st2.spkBundles).map Prod.fst).Nodup := by
      have hMap : (eraseSpkBundlesFg S bIdx st2.spkBundles).map Prod.fst =
          st2.spkBundles.map Prod.fst := by unfold eraseSpkBundlesFg; rw [List.map_map]; rfl
      rw [hMap]
      have hVS := hKS2.1.2.1.2
      rw [show (st2.spkBundles.map (fun e => ecSpkSlotIdx S e.1)) =
        (st2.spkBundles.map Prod.fst).map (ecSpkSlotIdx S) by rw [List.map_map]; rfl] at hVS
      exact List.Nodup.of_map _ hVS
    have hF2 : (eraseSpkBundlesFg S bIdx st2.spkBundles).find? (fun (idx, _) => idx == r.bKey) =
        some p1 := by
      cases hF2' : (eraseSpkBundlesFg S bIdx st2.spkBundles).find? (fun (idx, _) => idx == r.bKey) with
      | none => exact False.elim (List.find?_eq_none.mp hF2' p1 hp1Mem2 (beq_iff_eq.mpr hp1Key))
      | some p2 =>
        have hp2Key : p2.1 = r.bKey :=
          beq_iff_eq.mp (List.find?_some (p := fun (x : (Nat × Nat) × SpkBundleEntry) => x.1 == r.bKey) hF2')
        rw [eq_of_nodup_map_key Prod.fst hNodup2 (List.mem_of_find?_eq_some hF2') hp1Mem2 (hp2Key.trans hp1Key.symm)]
    rw [hF2]; refine ⟨hGuard1, ?_⟩
    unfold respAuthDh1Cand respAuthCand; rw [hTake1, hTake2, hF1, hF2]

private theorem badAuthM5Dh1StrongAt_mono_of_traceSub {S : Setup} (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (maxLen uIdx bIdx : ℕ)
    {st1 st2 : AuthState S} {advRo1 advRo2 : List Bytes}
    {send1 send2 : List (Nat × Bytes)} {resp1 resp2 : List AuthRespRecord}
    (hKS1 : ValidAuthKeyStoresFull S P st1) (hKS2 : ValidAuthKeyStoresFull S P st2)
    (hSub : AuthBaseTraceSub st1 st2)
    (hAdvLen2 : st2.advKeys.length ≤ maxLen) (hRoLen2 : advRo2.length ≤ maxLen)
    (hSendLen2 : send2.length ≤ S.N_dh) (hRespLen2 : resp2.length ≤ S.N_sess_tot)
    (hRoSub : advRo1.Sublist advRo2) (hSendSub : send1.Sublist send2)
    (hRespSub : resp1.Sublist resp2)
    (hSendSenders : ∀ rec ∈ send1, ∃ uE, (rec.1, uE) ∈ st1.principals)
    (hNotCorr2 : ∀ uE2, st2.principals.find? (fun (u, _) => u == uIdx) = some (uIdx, uE2) →
      (!uE2.corrupted) = true)
    (hAt1 : badAuthM5Dh1StrongAt P maxLen uIdx bIdx st1 advRo1 send1 resp1 = true) :
    badAuthM5Dh1StrongAt P maxLen uIdx bIdx st2 advRo2 send2 resp2 = true := by
  unfold badAuthM5Dh1StrongAt at hAt1 ⊢
  cases hU1 : st1.principals.find? (fun (u, _) => u == uIdx) with
  | none => rw [hU1] at hAt1; cases hAt1
  | some up1 =>
    rw [hU1] at hAt1
    cases hB1 : st1.spkBundles.find? (fun (k, _) => spkBundleFlatIdxVal S k == bIdx) with
    | none => rw [hB1] at hAt1; cases hAt1
    | some bp1 =>
      rw [hB1] at hAt1; dsimp only at hAt1
      rcases up1 with ⟨u1, uE1⟩
      have hu1Key : u1 = uIdx :=
        beq_iff_eq.mp (List.find?_some (p := fun (x : Nat × PrincipalEntry) => x.1 == uIdx) hU1)
      subst hu1Key
      have hb1Key : spkBundleFlatIdxVal S bp1.1 = bIdx :=
        beq_iff_eq.mp (List.find?_some (p := fun (x : (Nat × Nat) × SpkBundleEntry) =>
          spkBundleFlatIdxVal S x.1 == bIdx) hB1)
      rcases hSub.exists_prin (List.mem_of_find?_eq_some hU1) with ⟨uE2, hu2Mem, hSecEq, hIkEq⟩
      have hU2 := find_principals_eq_some_of_mem hKS2.1.1 hu2Mem
      have hB2 : st2.spkBundles.find? (fun (k, _) => spkBundleFlatIdxVal S k == bIdx) = some bp1 := by
        rw [← hb1Key]
        exact find_spkBundles_flatIdx_eq_some_of_mem hKS2.1.2.1
          (hSub.spkBundles_sub.subset (List.mem_of_find?_eq_some hB1))
      rw [hU2, hB2]; dsimp only
      rw [hNotCorr2 uE2 hU2, Bool.true_and, hIkEq, hSecEq,
          List.take_of_length_le (by rw [List.length_map]; exact hAdvLen2),
          List.take_of_length_le hRoLen2, List.take_of_length_le hSendLen2,
          List.take_of_length_le hRespLen2]
      simp only [Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true] at hAt1 ⊢
      rcases hAt1.2 with (((⟨ap, hM, hE⟩ | ⟨sec, hM, hE⟩) | ⟨rec, hM, hNE1, hC1⟩) | ⟨r, hM, hG1, hC1⟩)
      · exact Or.inl (Or.inl (Or.inl ⟨ap, (hSub.advKeys_sub.map _).subset (List.mem_of_mem_take hM), hE⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨sec, hRoSub.subset (List.mem_of_mem_take hM), hE⟩))
      · have hm1 := List.mem_of_mem_take hM
        rcases initSendRecDh1Cand_mono_of_traceSub P hP bIdx hKS1 hKS2 hSub rec
          (hSendSenders rec hm1) hNE1 with ⟨hNE2, hCEq⟩
        exact Or.inl (Or.inr ⟨rec, hSendSub.subset hm1, hNE2, by rw [hCEq]; exact hC1⟩)
      · have hm1 := List.mem_of_mem_take hM
        rcases respAuthCand_mono_of_traceSub P bIdx hKS1 hKS2 hSub r hG1 with ⟨hG2, hCEq⟩
        exact Or.inr ⟨r, hRespSub.subset hm1, hG2, by rw [hCEq]; exact hC1⟩

/-! ## Section 2: Trace invariants and 4-origin `roCache` provenance -/

@[expose] def AuthM5SendRoOrigin (S : Setup) (P : Primitives) (bs : AuthM5B2TraceState S)
    (secrets : Bytes) : Prop :=
  ∃ (st0 : AuthState S) (u : Fin S.N_id) (uEntry0 uEntry : PrincipalEntry)
    (bundle : PreKeyBundleInput) (kemCoins ss_s : Bytes)
    (sessEntry : AuthInitiatorEntry S) (s_ideal : IdealAuthSession S)
    (initRec : _root_.SignalPqxdh.Security.InitKemRecord S),
    ValidAuthKeyStores S P st0 ∧
    AuthBaseTraceSub st0 bs.tr.mst.hyb.base ∧
    st0.principals.find? (fun (idx, _) => idx == u.val) = some (u.val, uEntry0) ∧
    uEntry.ikAPk = uEntry0.ikAPk ∧
    (isGameSpk P st0.spkBundles bundle.spkB || isAdvRegistered P st0.advKeys bundle.spkB) = true ∧
    s_ideal.peerIkPk = bundle.ikB ∧
    s_ideal.peerSpkPk = bundle.spkB ∧
    s_ideal.peerPqspkPk = bundle.pqspkB ∧
    ValidIdealAuthSession S P bs.tr.mst.hyb s_ideal sessEntry u.val uEntry kemCoins ss_s initRec ∧
    secrets = idealSessionSecrets P uEntry sessEntry.ekASk ss_s s_ideal ∧
    (u.val, bundle.spkB) ∈ bs.tr.sendRecs ∧
    ((let peerPrincipal? := findHonestPrincipal P st0.principals bundle.ikB
      let isFreshPeer := peerPrincipal?.elim false (fun p => !p.2.corrupted)
      let pqspkHon :=
        (checkBundleProvenanceExact P st0.principals st0.spkBundles st0.opkEntries bundle).2.2
      let spkHonIdeal := checkBundleSpkHonIdeal P st0.principals st0.spkBundles bundle
      isFreshPeer || (peerPrincipal?.isSome && spkHonIdeal && pqspkHon)) = false)

@[expose] def AuthM5NonB2RespOrigin (S : Setup) (P : Primitives) (bs : AuthM5B2TraceState S)
    (secrets : Bytes) : Prop :=
  ∃ (r : AuthRespRecord) (b_r : SpkBundleEntry),
    r ∈ bs.tr.respRecs ∧
    (r.bKey, b_r) ∈ bs.tr.mst.hyb.base.spkBundles ∧
    r.ikAPk.length = 32 ∧
    FgGapDh.extractDh1 secrets = P.x25519 b_r.spkSk r.ikAPk ∧
    ((∃ sk_a pk_a, (sk_a, pk_a) ∈ bs.tr.mst.hyb.base.advKeys ∧
        P.pow8 r.ikAPk = P.pow8 pk_a) ∨
     (∃ u_p pEntry, (u_p, pEntry) ∈ bs.tr.mst.hyb.base.principals ∧
        P.pow8 r.ikAPk = P.pow8 pEntry.ikAPk ∧ pEntry.corrupted = true))

@[expose] def ValidB2SrcRec (S : Setup) (P : Primitives) (bs : AuthM5B2TraceState S)
    (sr : AuthM5B2SrcRec) : Prop :=
  sr.srcSlot < bs.recvCount ∧
  ∃ (uEntry : PrincipalEntry) (k : Fin S.N_id) (j : Fin S.N_recv)
    (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry)
    (opkPk? dh4? : Option Bytes) (ss_r : Bytes)
    (rKem : _root_.SignalPqxdh.Security.RecvKemRecord) (hdr : HandshakeHdr)
    (rRec : AuthRespRecord),
    sr.bKey = (k.val, j.val) ∧
    (sr.uIdx, uEntry) ∈ bs.tr.mst.hyb.base.principals ∧
    P.pow8 hdr.ikAPk = P.pow8 uEntry.ikAPk ∧
    ValidAuthRespHandshake S P bs.tr.mst.hyb k j kEntry bEntry opkPk? dh4? ss_r rKem hdr ∧
    sr.secrets = recvHandshakeSecrets P kEntry bEntry dh4? ss_r hdr ∧
    rRec ∈ bs.tr.respRecs ∧
    rRec.bKey = (k.val, j.val) ∧
    rRec.ikAPk = hdr.ikAPk ∧
    rRec.ekAPk = hdr.ekAPk ∧
    hdr.ikAPk.length = 32

@[expose] def AuthM5B2RoOriginInv (S : Setup) (P : Primitives) (bs : AuthM5B2TraceState S) : Prop :=
  ∀ secrets dk,
    bs.tr.mst.hyb.base.roCache.find? (fun (s, _) => s == secrets) = some (secrets, dk) →
    secrets ∈ bs.tr.advRoLog ∨
    AuthM5SendRoOrigin S P bs secrets ∨
    AuthM5NonB2RespOrigin S P bs secrets ∨
    (∃ sr ∈ bs.b2SrcRecs, sr.secrets = secrets ∧ sr.rkStar = dk.rootKey)

structure AuthM5B2RunInv (S : Setup) (b : QueryBudget) (P : Primitives)
    (remTotal remRoRoot remSend remRecv : ℕ) (bs : AuthM5B2TraceState S) : Prop where
  validKS         : ValidAuthKeyStoresFull S P bs.tr.mst.hyb.base
  validIdeal      : ValidAllIdealAuthSessions S P bs.tr.mst.hyb
  advRoLen        : bs.tr.advRoLog.length + remTotal ≤ b.q_total
  advKeyLen       : bs.tr.mst.hyb.base.advKeys.length + remTotal ≤ b.q_total
  sendRecsLen     : bs.tr.sendRecs.length + remSend ≤ S.N_send_tot
  respRecsLen     : bs.tr.respRecs.length + remRecv ≤ S.N_recv_tot
  recvCountLe     : bs.recvCount + remRecv ≤ S.N_recv_tot
  nonB2Len        : bs.nonB2RootKeys.length + remRoRoot + remSend + remRecv ≤
                      b.q_roRoot + S.N_send_tot + S.N_recv_tot
  sendRecsSenders : ∀ rec ∈ bs.tr.sendRecs, ∃ uE, (rec.1, uE) ∈ bs.tr.mst.hyb.base.principals
  validB2Srcs     : ∀ sr ∈ bs.b2SrcRecs, ValidB2SrcRec S P bs sr
  b2SrcNodup      : (bs.b2SrcRecs.map AuthM5B2SrcRec.srcSlot).Nodup
  b2LatchedLt     : ∀ s ∈ bs.b2SrcHitLatched, s < bs.recvCount
  roOrigin        : AuthM5B2RoOriginInv S P bs
  hitSound        : (!bs.b2RootHitAtRec.isEmpty) = true →
                      isAuthG3Abort P bs.tr.mst.hyb = true ∨
                      badAuthM5Dh1StrongLatched P b.q_total bs.tr = true ∨
                      ∃ sr ∈ bs.b2SrcRecs, badRootHitB2FromSrc sr.srcSlot bs = true

private theorem validAuthRespHandshake_of_traceSub {S : Setup} (P : Primitives)
    {hst1 hst2 : AuthHybridState S} (hSub : AuthHybridTraceSub hst1 hst2)
    {k : Fin S.N_id} {j : Fin S.N_recv} {kEntry : PrincipalEntry} {bEntry : SpkBundleEntry}
    {opkPk? dh4? : Option Bytes} {ss_r : Bytes}
    {rKem : _root_.SignalPqxdh.Security.RecvKemRecord} {hdr : HandshakeHdr}
    (hr : ValidAuthRespHandshake S P hst1 k j kEntry bEntry opkPk? dh4? ss_r rKem hdr) :
    ∃ kEntry2, kEntry2.secIKA0 = kEntry.secIKA0 ∧ kEntry2.ikAPk = kEntry.ikAPk ∧
      ValidAuthRespHandshake S P hst2 k j kEntry2 bEntry opkPk? dh4? ss_r rKem hdr := by
  rcases hr with ⟨hkMem, hbMem, hIkL, hEkL, hCanon, hDec, hrKemMem, hPk, hSk, hCt, hSs, hOpk⟩
  rcases hSub.base_sub.exists_prin hkMem with ⟨kEntry2, hk2Mem, hSec, hIk⟩
  refine ⟨kEntry2, hSec, hIk, hk2Mem, hSub.base_sub.spkBundles_sub.subset hbMem,
    hIkL, hEkL, hCanon, hDec, hSub.recvRecs_sub.subset hrKemMem, hPk, hSk, hCt, hSs, ?_⟩
  rcases hOpk with ⟨rfl, rfl⟩ | ⟨o, oEntry, hoMem, hOpkEq, hDh4⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · rcases List.mem_map.mp (hSub.base_sub.opk_keys_sub.subset
      (List.mem_map.mpr ⟨((k.val, j.val, o), oEntry), hoMem, rfl⟩)) with ⟨⟨idx2, oE2⟩, ho2Mem, hPair⟩
    injection hPair with hIdxEq hRest; injection hRest with hSkEq hPkEq; subst hIdxEq
    exact Or.inr ⟨o, oE2, ho2Mem, by rw [hPkEq]; exact hOpkEq, by rw [hSkEq]; exact hDh4⟩

private theorem authM5SendRoOrigin_of_traceSub {S : Setup} (P : Primitives)
    {bs1 bs2 : AuthM5B2TraceState S} {secrets : Bytes}
    (hSub : AuthHybridTraceSub bs1.tr.mst.hyb bs2.tr.mst.hyb)
    (hSendSub : bs1.tr.sendRecs.Sublist bs2.tr.sendRecs)
    (hOrig : AuthM5SendRoOrigin S P bs1 secrets) :
    AuthM5SendRoOrigin S P bs2 secrets := by
  rcases hOrig with ⟨st0, u, uEntry0, uEntry1, bundle, kemCoins, ss_s,
    sessEntry, s_ideal, initRec, hKS0, hSub0, hFU0, hIkEq1, hKosk0,
    hPeerIk, hPeerSpk, hPeerPq, hVi1, hSec1, hInSend, hNonId⟩
  rcases validIdealAuthSession_of_traceSub P hSub hVi1 with ⟨uEntry2, hSecEq, hIkEq2, hVi2⟩
  exact ⟨st0, u, uEntry0, uEntry2, bundle, kemCoins, ss_s, sessEntry, s_ideal, initRec,
    hKS0, hSub0.trans hSub.base_sub, hFU0, hIkEq2.trans hIkEq1, hKosk0,
    hPeerIk, hPeerSpk, hPeerPq, hVi2, by rw [hSec1]; unfold idealSessionSecrets; rw [hSecEq],
    hSendSub.subset hInSend, hNonId⟩

private theorem authM5NonB2RespOrigin_of_traceSub {S : Setup} (P : Primitives)
    {bs1 bs2 : AuthM5B2TraceState S} {secrets : Bytes}
    (hSub : AuthHybridTraceSub bs1.tr.mst.hyb bs2.tr.mst.hyb)
    (hRespSub : bs1.tr.respRecs.Sublist bs2.tr.respRecs)
    (hCorrMono : ∀ u p1, (u, p1) ∈ bs1.tr.mst.hyb.base.principals → p1.corrupted = true →
      ∃ p2, (u, p2) ∈ bs2.tr.mst.hyb.base.principals ∧ p2.ikAPk = p1.ikAPk ∧ p2.corrupted = true)
    (hOrig : AuthM5NonB2RespOrigin S P bs1 secrets) :
    AuthM5NonB2RespOrigin S P bs2 secrets := by
  rcases hOrig with ⟨r, b_r, hrMem, hbMem, hLen, hDh1, hCase⟩
  refine ⟨r, b_r, hRespSub.subset hrMem, hSub.base_sub.spkBundles_sub.subset hbMem, hLen, hDh1, ?_⟩
  rcases hCase with ⟨sk_a, pk_a, hAdv, hPow⟩ | ⟨u_p, pE1, hpMem, hPow, hCorr⟩
  · exact Or.inl ⟨sk_a, pk_a, hSub.base_sub.advKeys_sub.subset hAdv, hPow⟩
  · rcases hCorrMono u_p pE1 hpMem hCorr with ⟨pE2, hp2Mem, hIkEq, hCorr2⟩
    exact Or.inr ⟨u_p, pE2, hp2Mem, by rw [hIkEq]; exact hPow, hCorr2⟩

private theorem validB2SrcRec_of_traceSub {S : Setup} (P : Primitives)
    {bs1 bs2 : AuthM5B2TraceState S} {sr : AuthM5B2SrcRec}
    (hSub : AuthHybridTraceSub bs1.tr.mst.hyb bs2.tr.mst.hyb)
    (hRespSub : bs1.tr.respRecs.Sublist bs2.tr.respRecs)
    (hRcLe : bs1.recvCount ≤ bs2.recvCount) (hV : ValidB2SrcRec S P bs1 sr) :
    ValidB2SrcRec S P bs2 sr := by
  rcases hV with ⟨hLt, uE1, k, j, kE1, bE, opkPk?, dh4?, ss_r, rKem, hdr, rRec,
    hbKey, huMem, hPowU, hr1, hSec, hrRecMem, hrRecBk, hrRecIk, hrRecEk, hHdrLen⟩
  rcases hSub.base_sub.exists_prin huMem with ⟨uE2, hu2Mem, _, huIkEq⟩
  rcases validAuthRespHandshake_of_traceSub P hSub hr1 with ⟨kE2, hkSecEq, _, hr2⟩
  refine ⟨Nat.lt_of_lt_of_le hLt hRcLe, uE2, k, j, kE2, bE, opkPk?, dh4?, ss_r, rKem, hdr, rRec,
    hbKey, hu2Mem, by rw [huIkEq]; exact hPowU, hr2, ?_, hRespSub.subset hrRecMem,
    hrRecBk, hrRecIk, hrRecEk, hHdrLen⟩
  rw [hSec]; unfold recvHandshakeSecrets; rw [hkSecEq]

theorem authHybridExtends_of_traceSub {S : Setup} (P : Primitives)
    {hst1 hst2 : AuthHybridState S} (hSub : AuthHybridTraceSub hst1 hst2) :
    AuthHybridExtends P hst1 hst2 :=
  ⟨by have h := hSub.base_sub.prin_keys_sub.map (fun (_, _, ik) => P.pow8 ik)
      rw [List.map_map, List.map_map] at h; exact h,
   hSub.base_sub.spkBundles_sub.map _,
   by have h := hSub.base_sub.opk_keys_sub.map (fun (_, _, pk) => P.pow8 pk)
      rw [List.map_map, List.map_map] at h; exact h,
   hSub.base_sub.spkBundles_sub.map _,
   hSub.base_sub.sessions_sub, hSub.initRecs_sub, hSub.recvRecs_sub⟩

/-! ## Section 3: Forward & Reverse RO-Cache Isolation Lemmas -/

private theorem noEc_noKem_of_not_abort {S : Setup} (P : Primitives) {hst : AuthHybridState S}
    (hAbF : isAuthG3Abort P hst = false) :
    hasEcPkCollisionAuth P hst = false ∧ hasBadKemShCrAuth P hst = false := by
  unfold isAuthG3Abort at hAbF
  simp only [Bool.or_eq_false_iff] at hAbF
  exact ⟨hAbF.1.1.1, hAbF.2⟩

private theorem spkEntry_eq_of_mem_same_key {S : Setup} (P : Primitives)
    {st : AuthState S} (hKS : ValidAuthKeyStoresFull S P st)
    {key : ℕ × ℕ} {b1 b2 : SpkBundleEntry}
    (h1 : (key, b1) ∈ st.spkBundles) (h2 : (key, b2) ∈ st.spkBundles) : b1 = b2 := by
  have hf1 := find_spkBundles_flatIdx_eq_some_of_mem hKS.1.2.1 h1
  rw [find_spkBundles_flatIdx_eq_some_of_mem hKS.1.2.1 h2] at hf1
  injection hf1 with hP; injection hP with _ hE; exact hE.symm

private theorem badDh1Strong_of_mem_advRoLog {S : Setup} (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (maxLen : ℕ) (tr : AuthM5G4TraceState S)
    (hKS : ValidAuthKeyStoresFull S P tr.mst.hyb.base) (hRoLen : tr.advRoLog.length ≤ maxLen)
    {u_r k j : ℕ} {senderEntry : PrincipalEntry} {bEntry : SpkBundleEntry}
    {ikAPk_hdr secrets : Bytes}
    (huMem : (u_r, senderEntry) ∈ tr.mst.hyb.base.principals)
    (huNC : (!senderEntry.corrupted) = true) (hPowIk : P.pow8 ikAPk_hdr = P.pow8 senderEntry.ikAPk)
    (hbMem : ((k, j), bEntry) ∈ tr.mst.hyb.base.spkBundles)
    (hRoMem : secrets ∈ tr.advRoLog)
    (hDh1 : FgGapDh.extractDh1 secrets = P.x25519 bEntry.spkSk ikAPk_hdr) :
    badAuthM5Dh1StrongLatched P maxLen tr = true := by
  have huIk := hKS.1.2.2.2.1 (u_r, senderEntry) huMem
  have hbSpk := hKS.1.2.2.2.2.1 ((k, j), bEntry) hbMem
  have hTargetEq : P.x25519 bEntry.spkSk ikAPk_hdr = P.x25519 senderEntry.secIKA0 bEntry.spkPk := by
    rw [x25519_comm_of_pow8_eq_auth P hP bEntry.spkSk senderEntry.secIKA0 ikAPk_hdr
      (by rw [hPowIk, huIk.2]), ← hbSpk.2.1]
  refine badDh1Strong_of_clause P maxLen tr hKS huMem huNC hbMem (Or.inr (Or.inl ?_))
  rw [List.take_of_length_le hRoLen]
  exact List.any_eq_true.mpr ⟨secrets, hRoMem, beq_iff_eq.mpr (hDh1.trans hTargetEq)⟩

private theorem badDh1Strong_of_advKey_pow8_eq {S : Setup} (P : Primitives) (maxLen : ℕ)
    (tr : AuthM5G4TraceState S) (hKS : ValidAuthKeyStoresFull S P tr.mst.hyb.base)
    (hAdvLen : tr.mst.hyb.base.advKeys.length ≤ maxLen)
    {u_r k j : ℕ} {senderEntry : PrincipalEntry} {bEntry : SpkBundleEntry} {sk_a pk_a : Bytes}
    (huMem : (u_r, senderEntry) ∈ tr.mst.hyb.base.principals)
    (huNC : (!senderEntry.corrupted) = true) (hbMem : ((k, j), bEntry) ∈ tr.mst.hyb.base.spkBundles)
    (hAdvMem : (sk_a, pk_a) ∈ tr.mst.hyb.base.advKeys)
    (hPowEq : P.pow8 pk_a = P.pow8 senderEntry.ikAPk) :
    badAuthM5Dh1StrongLatched P maxLen tr = true := by
  refine badDh1Strong_of_clause P maxLen tr hKS huMem huNC hbMem (Or.inl ?_)
  rw [List.take_of_length_le (by rw [List.length_map]; exact hAdvLen)]
  exact List.any_eq_true.mpr ⟨(sk_a, P.pow8 pk_a), List.mem_map.mpr ⟨(sk_a, pk_a), hAdvMem, rfl⟩,
    beq_iff_eq.mpr hPowEq⟩

private theorem badDh1Strong_of_respRec_ne {S : Setup} (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (maxLen : ℕ) (tr : AuthM5G4TraceState S)
    (hKS : ValidAuthKeyStoresFull S P tr.mst.hyb.base) (hRespLen : tr.respRecs.length ≤ S.N_sess_tot)
    {u_r k j : ℕ} {senderEntry : PrincipalEntry} {bEntry b_r : SpkBundleEntry}
    {ikAPk_hdr : Bytes} {r : AuthRespRecord}
    (huMem : (u_r, senderEntry) ∈ tr.mst.hyb.base.principals)
    (huNC : (!senderEntry.corrupted) = true) (hPowIk : P.pow8 ikAPk_hdr = P.pow8 senderEntry.ikAPk)
    (hbMem : ((k, j), bEntry) ∈ tr.mst.hyb.base.spkBundles) (hrMem : r ∈ tr.respRecs)
    (hbrMem : (r.bKey, b_r) ∈ tr.mst.hyb.base.spkBundles) (hNe : r.bKey ≠ (k, j))
    (hDh1 : P.x25519 b_r.spkSk r.ikAPk = P.x25519 bEntry.spkSk ikAPk_hdr) :
    badAuthM5Dh1StrongLatched P maxLen tr = true := by
  have huIk := hKS.1.2.2.2.1 (u_r, senderEntry) huMem
  have hbSpk := hKS.1.2.2.2.2.1 ((k, j), bEntry) hbMem
  have hbrSpk := hKS.1.2.2.2.2.1 (r.bKey, b_r) hbrMem
  have hTargetEq : P.x25519 bEntry.spkSk ikAPk_hdr = P.x25519 senderEntry.secIKA0 bEntry.spkPk := by
    rw [x25519_comm_of_pow8_eq_auth P hP bEntry.spkSk senderEntry.secIKA0 ikAPk_hdr
      (by rw [hPowIk, huIk.2]), ← hbSpk.2.1]
  rcases respAuthCand_eraseSpkBundlesFg_eq_of_ne P hKS.1.2.1
    (validAuthKeyStoresFull_lengths_le S P tr.mst.hyb.base hKS).2.1 hbrMem hbMem hNe
    r.ikAPk with ⟨hCand, hGuard⟩
  refine badDh1Strong_of_clause P maxLen tr hKS huMem huNC hbMem (Or.inr (Or.inr (Or.inr ?_)))
  rw [List.take_of_length_le hRespLen]
  refine List.any_eq_true.mpr ⟨r, hrMem, Bool.and_eq_true_iff.mpr
    ⟨hGuard hbrSpk.1, beq_iff_eq.mpr (by unfold respAuthDh1Cand; rw [hCand, hDh1, hTargetEq])⟩⟩

private theorem badDh1Strong_of_sendRec_spk_ne {S : Setup} (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (maxLen : ℕ) (tr : AuthM5G4TraceState S)
    (hKS : ValidAuthKeyStoresFull S P tr.mst.hyb.base) (hSendLen : tr.sendRecs.length ≤ S.N_dh)
    {u_r u_s k j : ℕ} {senderEntry uEntry_s : PrincipalEntry} {bEntry : SpkBundleEntry}
    {sessEntry : AuthInitiatorEntry S} {ikAPk_hdr : Bytes}
    (huMem_r : (u_r, senderEntry) ∈ tr.mst.hyb.base.principals)
    (huNC : (!senderEntry.corrupted) = true) (hPowIk : P.pow8 ikAPk_hdr = P.pow8 senderEntry.ikAPk)
    (huMem_s : (u_s, uEntry_s) ∈ tr.mst.hyb.base.principals)
    (hbMem : ((k, j), bEntry) ∈ tr.mst.hyb.base.spkBundles)
    (hSendRecMem : (u_s, sessEntry.peerSpkPk) ∈ tr.sendRecs)
    (hsSender : sessionSenderIdx sessEntry.sid = u_s)
    (hSpkReg : (isGameSpk P tr.mst.hyb.base.spkBundles sessEntry.peerSpkPk ||
      isAdvRegistered P tr.mst.hyb.base.advKeys sessEntry.peerSpkPk) = true)
    (hSpkNe : P.pow8 sessEntry.peerSpkPk ≠ P.pow8 bEntry.spkPk)
    (hDh1 : P.x25519 uEntry_s.secIKA0 sessEntry.peerSpkPk = P.x25519 bEntry.spkSk ikAPk_hdr) :
    badAuthM5Dh1StrongLatched P maxLen tr = true := by
  have hFindB := find_spkBundles_flatIdx_eq_some_of_mem hKS.1.2.1 hbMem
  have hbSpk := hKS.1.2.2.2.2.1 ((k, j), bEntry) hbMem
  have hSpkUnique : ∀ kv ∈ tr.mst.hyb.base.spkBundles,
      kv.2.spkSk.length = 32 ∧ kv.2.spkPk = P.x25519Base kv.2.spkSk ∧
      ((spkBundleFlatIdxVal S kv.1 == spkBundleFlatIdxVal S (k, j)) = true →
        kv.2.spkSk = bEntry.spkSk) := fun kv hkv => by
    have hkvSpk := hKS.1.2.2.2.2.1 kv hkv
    refine ⟨hkvSpk.1, hkvSpk.2.1, fun hFlatEq => ?_⟩
    have hFB1 := find_spkBundles_flatIdx_eq_some_of_mem hKS.1.2.1 hkv
    rw [beq_iff_eq.mp hFlatEq, hFindB] at hFB1
    injection hFB1 with hP1; injection hP1 with _ hbEq; rw [hbEq]
  rcases dh1_eq_imp_initAuthDh1Cand_eq_of_pow8_spk_ne_any_sender P hP
    (spkBundleFlatIdxVal S (k, j)) tr.mst.hyb.base.principals tr.mst.hyb.base.spkBundles
    (tr.mst.hyb.base.advKeys.map (fun (sk, pk) => (sk, P.pow8 pk))) tr.mst.hyb.base.advKeys
    sessEntry u_s uEntry_s senderEntry bEntry ikAPk_hdr
    (hKS.1.2.2.2.1 (u_s, uEntry_s) huMem_s) (hKS.1.2.2.2.1 (u_r, senderEntry) huMem_r)
    ⟨hbSpk.1, hbSpk.2.1⟩ (by rw [hsSender]; exact find_principals_eq_some_of_mem hKS.1.1 huMem_s)
    hSpkUnique (validAuthKeyStoresFull_lengths_le S P tr.mst.hyb.base hKS).2.1 rfl
    hKS.1.2.2.2.2.2.2 hSpkReg hPowIk hSpkNe hDh1 with ⟨hGuard, hCandEq⟩
  refine badDh1Strong_of_clause P maxLen tr hKS huMem_r huNC hbMem (Or.inr (Or.inr (Or.inl ?_)))
  rw [List.take_of_length_le hSendLen]
  refine List.any_eq_true.mpr ⟨(u_s, sessEntry.peerSpkPk), hSendRecMem, Bool.and_eq_true_iff.mpr
    ⟨(Bool.and_eq_true_iff.mp hGuard).1, beq_iff_eq.mpr ?_⟩⟩
  change initAuthDh1Cand S P tr.mst.hyb.base.principals _ _ sessEntry = _ at hCandEq
  unfold initSendRecDh1Cand; unfold initAuthDh1Cand at hCandEq; rw [hsSender] at hCandEq; exact hCandEq

private theorem badDh1Strong_of_sendRec_advKey_pow8_eq {S : Setup} (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (maxLen : ℕ) (tr : AuthM5G4TraceState S)
    (hKS : ValidAuthKeyStoresFull S P tr.mst.hyb.base)
    (hNoEc : hasEcPkCollisionAuth P tr.mst.hyb = false) (hSendLen : tr.sendRecs.length ≤ S.N_dh)
    {uIdx k j : ℕ} {uEntry : PrincipalEntry} {bEntry : SpkBundleEntry} {s : AuthInitiatorEntry S}
    (huMem : (uIdx, uEntry) ∈ tr.mst.hyb.base.principals) (huNC : (!uEntry.corrupted) = true)
    (hbMem : ((k, j), bEntry) ∈ tr.mst.hyb.base.spkBundles)
    (hSendRecMem : (uIdx, s.peerSpkPk) ∈ tr.sendRecs) (hsMem : s ∈ tr.mst.hyb.base.sessions)
    (hsSender : sessionSenderIdx s.sid = uIdx)
    (hAdvReg : isAdvRegistered P tr.mst.hyb.base.advKeys s.peerSpkPk = true)
    (hPowEq : P.pow8 bEntry.spkPk = P.pow8 s.peerSpkPk) :
    badAuthM5Dh1StrongLatched P maxLen tr = true := by
  have hLengths := validAuthKeyStoresFull_lengths_le S P tr.mst.hyb.base hKS
  have hCand := (subcase4B_advKey_imp_badAuthFgDh1AtNonEmpty P hP maxLen uIdx
    (spkBundleFlatIdxVal S (k, j)) tr.mst.hyb tr.advRoLog tr.respRecs hNoEc
    (find_principals_eq_some_of_mem hKS.1.1 huMem)
    (find_spkBundles_flatIdx_eq_some_of_mem hKS.1.2.1 hbMem) huNC
    (hKS.1.2.2.2.1 (uIdx, uEntry) huMem) hKS.1.2.2.2.2.2.2
    (by rw [List.take_of_length_le hLengths.2.2.2]; exact hsMem) hsSender hAdvReg hPowEq).1
  have hFindNone := find_nonEmpty_eraseSpkBundlesFg_eq_none_of_noEc P tr.mst.hyb hNoEc hbMem rfl hPowEq
  have hNE : (!(lookupAuthSpkSkTake S P
      (eraseSpkBundlesFg S (spkBundleFlatIdxVal S (k, j)) tr.mst.hyb.base.spkBundles)
      (tr.mst.hyb.base.advKeys.map (fun (sk, pk) => (sk, P.pow8 pk))) s.peerSpkPk).isEmpty) = true := by
    unfold lookupAuthSpkSkTake; dsimp only; rw [hFindNone]; dsimp only
    cases hFA : (tr.mst.hyb.base.advKeys.map (fun (sk, pk) => (sk, P.pow8 pk))).find?
        (fun (_, wPk) => wPk == P.pow8 s.peerSpkPk) with
    | none =>
      rcases List.any_eq_true.mp hAdvReg with ⟨⟨sk0, pk0⟩, hkv, hP0⟩
      exact False.elim (List.find?_eq_none.mp hFA (sk0, P.pow8 pk0)
        (List.mem_map.mpr ⟨(sk0, pk0), hkv, rfl⟩) (beq_iff_eq.mpr (beq_iff_eq.mp hP0).symm))
    | some ap =>
      rcases List.mem_map.mp (List.mem_of_find?_eq_some hFA) with ⟨⟨sk0, pk0⟩, hkv, hEq⟩
      have h1 : ap.1 = sk0 := congrArg Prod.fst hEq.symm
      have h32 := (hKS.1.2.2.2.2.2.2 (sk0, pk0) hkv).1
      dsimp only; rw [h1]; cases sk0 <;> simp_all
  refine badDh1Strong_of_clause P maxLen tr hKS huMem huNC hbMem (Or.inr (Or.inr (Or.inl ?_)))
  rw [List.take_of_length_le hSendLen]
  refine List.any_eq_true.mpr ⟨(uIdx, s.peerSpkPk), hSendRecMem, Bool.and_eq_true_iff.mpr
    ⟨hNE, beq_iff_eq.mpr ?_⟩⟩
  unfold initSendRecDh1Cand lookupAuthSpkSkTake
  unfold initAuthDh1CandNonEmpty lookupSpkSkTakeNonEmpty at hCand
  rw [hsSender] at hCand; exact hCand

private theorem b2Recv_sendRoOrigin_imp_abort_or_badDh1 {S : Setup} (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (maxLen : ℕ) (bs : AuthM5B2TraceState S)
    (hKS : ValidAuthKeyStoresFull S P bs.tr.mst.hyb.base)
    (hSendLen : bs.tr.sendRecs.length ≤ S.N_dh)
    {k : Fin S.N_id} {j : Fin S.N_recv} {u_r : ℕ}
    {kEntry senderEntry : PrincipalEntry} {bEntry : SpkBundleEntry}
    {opkPk? dh4? : Option Bytes} {ss_r : Bytes}
    {rKem : _root_.SignalPqxdh.Security.RecvKemRecord} {hdr : HandshakeHdr}
    (hr : ValidAuthRespHandshake S P { bs.tr.mst.hyb with recvKemRecs := rKem :: bs.tr.mst.hyb.recvKemRecs }
      k j kEntry bEntry opkPk? dh4? ss_r rKem hdr)
    (hFp : findHonestPrincipal P bs.tr.mst.hyb.base.principals hdr.ikAPk = some (u_r, senderEntry))
    (hHon : (!senderEntry.corrupted) = true)
    (hOrig : AuthM5SendRoOrigin S P bs (recvHandshakeSecrets P kEntry bEntry dh4? ss_r hdr)) :
    isAuthG3Abort P { bs.tr.mst.hyb with recvKemRecs := rKem :: bs.tr.mst.hyb.recvKemRecs } = true ∨
    badAuthM5Dh1StrongLatched P maxLen bs.tr = true := by
  let hstDec := { bs.tr.mst.hyb with recvKemRecs := rKem :: bs.tr.mst.hyb.recvKemRecs }
  by_cases hAbDec : isAuthG3Abort P hstDec = true
  · exact Or.inl hAbDec
  · right
    rcases noEc_noKem_of_not_abort P (Bool.eq_false_iff.mpr hAbDec) with ⟨hNoEc, hNoBadKem⟩
    rcases hOrig with ⟨st0, u, uEntry0, uEntry, bundle, kemCoins, ss_s,
      sessEntry, s_ideal, initRec, hKS0, hSub0, hFU0, hIkEq, hKosk0,
      hPeerIk, hPeerSpk, hPeerPq, hVi, hSecEq, hInSend, hNonId⟩
    rcases secrets_eq_imp_components P hP hstDec hNoBadKem hVi hr hSecEq.symm with
      ⟨_, hDh1, _, _, _, _, _⟩
    have hFp' : bs.tr.mst.hyb.base.principals.find? (fun (_, e) => P.pow8 hdr.ikAPk == P.pow8 e.ikAPk) =
        some (u_r, senderEntry) := hFp
    have huMem_r := List.mem_of_find?_eq_some hFp'
    have hPowIk_r : P.pow8 hdr.ikAPk = P.pow8 senderEntry.ikAPk :=
      beq_iff_eq.mp (List.find?_some (p := fun (x : Nat × PrincipalEntry) =>
        P.pow8 hdr.ikAPk == P.pow8 x.2.ikAPk) hFp')
    have hSessSpk : sessEntry.peerSpkPk = bundle.spkB := by rw [hVi.2.2.2.2.2.1, hPeerSpk]
    have hSendIdx : sessionSenderIdx sessEntry.sid = u.val := by
      rw [hVi.2.1, hVi.2.2.2.2.2.2.2.2.2.1]
    by_cases hPowSpk : P.pow8 bEntry.spkPk = P.pow8 s_ideal.peerSpkPk
    · have hMatch := secrets_eq_imp_matchIdealAuthHandshake_of_pow8_spk_eq P hP hstDec
        hKS.1 hNoBadKem hVi hr hPowSpk hSecEq.symm
      unfold matchIdealAuthHandshake at hMatch
      simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
      rcases hMatch with ⟨⟨⟨⟨⟨⟨hPowIkA, hPowIkB⟩, _⟩, _⟩, _⟩, hPqEq⟩, _⟩
      by_cases hIn0 : ∃ b0, ((k.val, j.val), b0) ∈ st0.spkBundles
      · exfalso
        rcases hIn0 with ⟨b0, hb0Mem0⟩
        have hCond := subcase4A_sendRoOrigin_imp_idealSend P st0 bs.tr.mst.hyb hKS0 hSub0
          hKS.1 hNoEc hr.1 hr.2.1 hb0Mem0
          (by rw [hPowIkB, hPeerIk]) (by rw [hPowSpk, hPeerSpk]) (by rw [hPqEq, hPeerPq])
        cases hFP0 : findHonestPrincipal P st0.principals bundle.ikB <;>
          simp only [hFP0, Option.elim] at hCond hNonId <;> (rw [hNonId] at hCond; cases hCond)
      · have hNotIn0 : ∀ b0, ((k.val, j.val), b0) ∉ st0.spkBundles := fun b0 hb0 => hIn0 ⟨b0, hb0⟩
        have huMem_s := hVi.2.2.2.2.2.2.2.2.1
        have hPrinEq := eq_of_nodup_map_auth (fun (_, e) => P.pow8 e.ikAPk)
          (nodup_principals_of_hasEcPkCollisionAuth_false P bs.tr.mst.hyb hNoEc) huMem_r huMem_s
          (by dsimp only; rw [← hPowIk_r, hPowIkA, hVi.2.2.2.2.2.2.2.2.2.2.1])
        rw [(Prod.mk.inj hPrinEq).2] at hHon
        rcases Bool.or_eq_true_iff.mp hKosk0 with hGame0 | hAdv0
        · exfalso
          have hEcT := (subcase4B_honest_spk_imp_hasEcPkCollisionAuth P st0 bs.tr.mst.hyb
            hNotIn0 (hSub0.subSpk P) hr.2.1 hGame0 (by rw [hPowSpk, hPeerSpk])).1
          exact Bool.noConfusion (hNoEc.symm.trans hEcT)
        · have hAdv1 : isAdvRegistered P bs.tr.mst.hyb.base.advKeys sessEntry.peerSpkPk = true := by
            rw [hSessSpk]; unfold isAdvRegistered at hAdv0 ⊢
            rcases List.any_eq_true.mp hAdv0 with ⟨kv, hkv, hP0⟩
            exact List.any_eq_true.mpr ⟨kv, hSub0.subAdv kv hkv, hP0⟩
          exact badDh1Strong_of_sendRec_advKey_pow8_eq P hP maxLen bs.tr hKS hNoEc hSendLen
            huMem_s hHon hr.2.1 (hSessSpk ▸ hInSend) hVi.1 hSendIdx hAdv1
            (by rw [hPowSpk, hPeerSpk, ← hSessSpk])
    · exact badDh1Strong_of_sendRec_spk_ne P hP maxLen bs.tr hKS hSendLen huMem_r hHon hPowIk_r
        hVi.2.2.2.2.2.2.2.2.1 hr.2.1 (hSessSpk ▸ hInSend) hSendIdx
        (isGameSpk_or_isAdvRegistered_mono_of_traceSub P hSub0 sessEntry.peerSpkPk (by rw [hSessSpk]; exact hKosk0))
        (fun h => hPowSpk (by rw [← h, hSessSpk, hPeerSpk]))
        (by rw [hSessSpk, ← hPeerSpk]; exact hDh1)

private theorem b2Recv_nonB2RespOrigin_imp_abort_or_badDh1 {S : Setup} (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (maxLen : ℕ) (bs : AuthM5B2TraceState S)
    (hKS : ValidAuthKeyStoresFull S P bs.tr.mst.hyb.base)
    (hAdvLen : bs.tr.mst.hyb.base.advKeys.length ≤ maxLen)
    (hRespLen : bs.tr.respRecs.length ≤ S.N_sess_tot)
    {u_r k j : ℕ} {senderEntry : PrincipalEntry} {bEntry : SpkBundleEntry}
    {ikAPk_hdr secrets : Bytes}
    (huMem : (u_r, senderEntry) ∈ bs.tr.mst.hyb.base.principals)
    (huNC : (!senderEntry.corrupted) = true) (hPowIk : P.pow8 ikAPk_hdr = P.pow8 senderEntry.ikAPk)
    (hHdrLen : ikAPk_hdr.length = 32) (hbMem : ((k, j), bEntry) ∈ bs.tr.mst.hyb.base.spkBundles)
    (hDh1 : FgGapDh.extractDh1 secrets = P.x25519 bEntry.spkSk ikAPk_hdr)
    (hOrig : AuthM5NonB2RespOrigin S P bs secrets) :
    isAuthG3Abort P bs.tr.mst.hyb = true ∨ badAuthM5Dh1StrongLatched P maxLen bs.tr = true := by
  by_cases hAb : isAuthG3Abort P bs.tr.mst.hyb = true
  · exact Or.inl hAb
  · right
    have hNoEc := (noEc_noKem_of_not_abort P (Bool.eq_false_iff.mpr hAb)).1
    rcases hOrig with ⟨r, b_r, hrMem, hbrMem, hrLen, hrDh1, hCase⟩
    by_cases hNe : r.bKey ≠ (k, j)
    · exact badDh1Strong_of_respRec_ne P hP maxLen bs.tr hKS hRespLen huMem huNC hPowIk hbMem
        hrMem hbrMem hNe (hrDh1.symm.trans hDh1)
    · push Not at hNe
      have hbrEq := spkEntry_eq_of_mem_same_key P hKS (hNe ▸ hbrMem) hbMem
      subst hbrEq
      have hPowR : P.pow8 r.ikAPk = P.pow8 senderEntry.ikAPk :=
        (hP.x25519_inj_pow8 b_r.spkSk r.ikAPk ikAPk_hdr
          (hKS.1.2.2.2.2.1 ((k, j), b_r) hbMem).1 hrLen hHdrLen (hrDh1.symm.trans hDh1)).trans hPowIk
      rcases hCase with ⟨sk_a, pk_a, hAdv, hPowA⟩ | ⟨u_p, pE, hpMem, hPowP, hCorr⟩
      · exact badDh1Strong_of_advKey_pow8_eq P maxLen bs.tr hKS hAdvLen huMem huNC hbMem hAdv
          (hPowA.symm.trans hPowR)
      · exfalso
        have hEq := eq_of_nodup_map_auth (fun (_, e) => P.pow8 e.ikAPk)
          (nodup_principals_of_hasEcPkCollisionAuth_false P bs.tr.mst.hyb hNoEc) hpMem huMem
          (by dsimp only; rw [← hPowP, hPowR])
        rw [(Prod.mk.inj hEq).2] at hCorr; rw [hCorr] at huNC; cases huNC

private theorem b2Recv_b2SrcOrigin_imp_abort_or_badDh1_or_same_sender {S : Setup} (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (maxLen : ℕ) (bs : AuthM5B2TraceState S)
    (hKS : ValidAuthKeyStoresFull S P bs.tr.mst.hyb.base)
    (hRespLen : bs.tr.respRecs.length ≤ S.N_sess_tot)
    {u_r k j : ℕ} {senderEntry : PrincipalEntry} {bEntry : SpkBundleEntry}
    {ikAPk_hdr secrets : Bytes} {sr : AuthM5B2SrcRec}
    (huMem : (u_r, senderEntry) ∈ bs.tr.mst.hyb.base.principals)
    (huNC : (!senderEntry.corrupted) = true) (hPowIk : P.pow8 ikAPk_hdr = P.pow8 senderEntry.ikAPk)
    (hHdrLen : ikAPk_hdr.length = 32) (hbMem : ((k, j), bEntry) ∈ bs.tr.mst.hyb.base.spkBundles)
    (hDh1 : FgGapDh.extractDh1 secrets = P.x25519 bEntry.spkSk ikAPk_hdr)
    (hValidSr : ValidB2SrcRec S P bs sr) (hSecSr : sr.secrets = secrets) :
    isAuthG3Abort P bs.tr.mst.hyb = true ∨ badAuthM5Dh1StrongLatched P maxLen bs.tr = true ∨
    sr.uIdx = u_r := by
  by_cases hAb : isAuthG3Abort P bs.tr.mst.hyb = true
  · exact Or.inl hAb
  · have hNoEc := (noEc_noKem_of_not_abort P (Bool.eq_false_iff.mpr hAb)).1
    rcases hValidSr with ⟨_, uE0, k0, j0, kE0, bE0, _, _, _, _, hdr0, rRec0,
      _, hu0Mem, hPow0, hr0, hSec0, hrRec0Mem, hrRec0Bk, hrRec0Ik, _, hHdr0Len⟩
    have hDh10 : FgGapDh.extractDh1 secrets = P.x25519 bE0.spkSk rRec0.ikAPk := by
      rw [← hSecSr, hSec0, hrRec0Ik]; unfold recvHandshakeSecrets
      exact extractDh1_buildSecrets (hP.toWellFormedPrimitivesδ.x25519_len bE0.spkSk hdr0.ikAPk)
    by_cases hNe : rRec0.bKey ≠ (k, j)
    · exact Or.inr (Or.inl (badDh1Strong_of_respRec_ne P hP maxLen bs.tr hKS hRespLen huMem huNC
        hPowIk hbMem hrRec0Mem (by rw [hrRec0Bk]; exact hr0.2.1) hNe (hDh10.symm.trans hDh1)))
    · push Not at hNe
      have hbE0Eq := spkEntry_eq_of_mem_same_key P hKS
        (by rw [← hrRec0Bk.symm.trans hNe]; exact hr0.2.1) hbMem
      subst hbE0Eq
      have hPowEq : P.pow8 uE0.ikAPk = P.pow8 senderEntry.ikAPk := by
        rw [← hPow0, ← hrRec0Ik]
        exact (hP.x25519_inj_pow8 bE0.spkSk rRec0.ikAPk ikAPk_hdr
          (hKS.1.2.2.2.2.1 ((k, j), bE0) hbMem).1 (by rw [hrRec0Ik]; exact hHdr0Len)
          hHdrLen (hDh10.symm.trans hDh1)).trans hPowIk
      exact Or.inr (Or.inr (congrArg Prod.fst (eq_of_nodup_map_auth (fun (_, e) => P.pow8 e.ikAPk)
        (nodup_principals_of_hasEcPkCollisionAuth_false P bs.tr.mst.hyb hNoEc) hu0Mem huMem hPowEq)))

theorem b2SrcRec_hit_by_roQuery_imp_badDh1 {S : Setup} (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (maxLen : ℕ) (bs : AuthM5B2TraceState S)
    (hKS : ValidAuthKeyStoresFull S P bs.tr.mst.hyb.base)
    (hRoLen : (bs.tr.advRoLog.length + 1) ≤ maxLen) {sr : AuthM5B2SrcRec}
    (hValidSr : ValidB2SrcRec S P bs sr)
    (hNC : ∀ uE, bs.tr.mst.hyb.base.principals.find? (fun (u, _) => u == sr.uIdx) =
      some (sr.uIdx, uE) → (!uE.corrupted) = true) :
    badAuthM5Dh1StrongLatched P maxLen
      { bs.tr with advRoLog := sr.secrets :: bs.tr.advRoLog } = true := by
  rcases hValidSr with ⟨_, uE, _, _, _, bE, _, _, _, _, hdr, _,
    _, huMem, hPowU, hr, hSec, _, _, _, _, _⟩
  exact badDh1Strong_of_mem_advRoLog P hP maxLen
    { bs.tr with advRoLog := sr.secrets :: bs.tr.advRoLog } hKS (by dsimp; omega)
    huMem (hNC uE (find_principals_eq_some_of_mem hKS.1.1 huMem)) hPowU hr.2.1
    (List.mem_cons_self ..) (by
      rw [hSec]; unfold recvHandshakeSecrets
      exact extractDh1_buildSecrets (hP.toWellFormedPrimitivesδ.x25519_len bE.spkSk hdr.ikAPk))

theorem b2SrcRec_hit_by_nonIdealSend_imp_abort_or_badDh1 {S : Setup} (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (maxLen : ℕ)
    (bs bs' : AuthM5B2TraceState S)
    (hKS0 : ValidAuthKeyStoresFull S P bs.tr.mst.hyb.base)
    (hKS' : ValidAuthKeyStoresFull S P bs'.tr.mst.hyb.base)
    (hSub : AuthHybridTraceSub bs.tr.mst.hyb bs'.tr.mst.hyb)
    (hSendLen' : bs'.tr.sendRecs.length ≤ S.N_dh)
    {sr : AuthM5B2SrcRec} (hValidSr : ValidB2SrcRec S P bs sr)
    (hNC' : ∀ uE, bs'.tr.mst.hyb.base.principals.find? (fun (u, _) => u == sr.uIdx) =
      some (sr.uIdx, uE) → (!uE.corrupted) = true)
    {u : Fin S.N_id} {uEntry : PrincipalEntry} {bundle : PreKeyBundleInput}
    {kemCoins ss_s : Bytes} {sessEntry : AuthInitiatorEntry S}
    {s_ideal : IdealAuthSession S} {initRec : _root_.SignalPqxdh.Security.InitKemRecord S}
    (hKosk0 : (isGameSpk P bs.tr.mst.hyb.base.spkBundles bundle.spkB ||
      isAdvRegistered P bs.tr.mst.hyb.base.advKeys bundle.spkB) = true)
    (hPeerIk : s_ideal.peerIkPk = bundle.ikB) (hPeerSpk : s_ideal.peerSpkPk = bundle.spkB)
    (hPeerPq : s_ideal.peerPqspkPk = bundle.pqspkB)
    (hVi' : ValidIdealAuthSession S P bs'.tr.mst.hyb s_ideal sessEntry u.val uEntry kemCoins ss_s initRec)
    (hSecEq : idealSessionSecrets P uEntry sessEntry.ekASk ss_s s_ideal = sr.secrets)
    (hInSend' : (u.val, bundle.spkB) ∈ bs'.tr.sendRecs)
    (hNonId : (let peerPrincipal? := findHonestPrincipal P bs.tr.mst.hyb.base.principals bundle.ikB
      let isFreshPeer := peerPrincipal?.elim false (fun p => !p.2.corrupted)
      let pqspkHon :=
        (checkBundleProvenanceExact P bs.tr.mst.hyb.base.principals bs.tr.mst.hyb.base.spkBundles
          bs.tr.mst.hyb.base.opkEntries bundle).2.2
      let spkHonIdeal := checkBundleSpkHonIdeal P bs.tr.mst.hyb.base.principals
        bs.tr.mst.hyb.base.spkBundles bundle
      isFreshPeer || (peerPrincipal?.isSome && spkHonIdeal && pqspkHon)) = false) :
    isAuthG3Abort P bs'.tr.mst.hyb = true ∨ badAuthM5Dh1StrongLatched P maxLen bs'.tr = true := by
  by_cases hAb' : isAuthG3Abort P bs'.tr.mst.hyb = true
  · exact Or.inl hAb'
  · right
    rcases noEc_noKem_of_not_abort P (Bool.eq_false_iff.mpr hAb') with ⟨hNoEc', hNoBadKem'⟩
    rcases hValidSr with ⟨_, uE0, _, _, _, bE, _, dh4?, ss_r, _, hdr, _,
      _, hu0Mem, hPow0, hr0, hSecSr, _, _, _, _, _⟩
    rcases hSub.base_sub.exists_prin hu0Mem with ⟨uE', hu'Mem, _, huIkEq⟩
    have huNC' := hNC' uE' (find_principals_eq_some_of_mem hKS'.1.1 hu'Mem)
    rcases validAuthRespHandshake_of_traceSub P hSub hr0 with ⟨kE', hkSecEq, _, hr'⟩
    have hSecEq' : idealSessionSecrets P uEntry sessEntry.ekASk ss_s s_ideal =
        recvHandshakeSecrets P kE' bE dh4? ss_r hdr := by
      rw [hSecEq, hSecSr]; unfold recvHandshakeSecrets; rw [hkSecEq]
    rcases secrets_eq_imp_components P hP bs'.tr.mst.hyb hNoBadKem' hVi' hr' hSecEq' with
      ⟨_, hDh1, _, _, _, _, _⟩
    have hSessSpk : sessEntry.peerSpkPk = bundle.spkB := by rw [hVi'.2.2.2.2.2.1, hPeerSpk]
    have hSendIdx : sessionSenderIdx sessEntry.sid = u.val := by
      rw [hVi'.2.1, hVi'.2.2.2.2.2.2.2.2.2.1]
    by_cases hPowSpk : P.pow8 bE.spkPk = P.pow8 s_ideal.peerSpkPk
    · exfalso
      have hMatch := secrets_eq_imp_matchIdealAuthHandshake_of_pow8_spk_eq P hP bs'.tr.mst.hyb
        hKS'.1 hNoBadKem' hVi' hr' hPowSpk hSecEq'
      unfold matchIdealAuthHandshake at hMatch; simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
      rcases hMatch with ⟨⟨⟨⟨⟨⟨_, hPowIkB⟩, _⟩, _⟩, _⟩, hPqEq⟩, _⟩
      have hCond := subcase4A_sendRoOrigin_imp_idealSend P bs.tr.mst.hyb.base bs'.tr.mst.hyb
        hKS0.1 hSub.base_sub hKS'.1 hNoEc' hr'.1 hr'.2.1 hr0.2.1
        (by rw [hPowIkB, hPeerIk]) (by rw [hPowSpk, hPeerSpk]) (by rw [hPqEq, hPeerPq])
      cases hFP0 : findHonestPrincipal P bs.tr.mst.hyb.base.principals bundle.ikB <;>
        simp only [hFP0, Option.elim] at hCond hNonId <;> (rw [hNonId] at hCond; cases hCond)
    · exact badDh1Strong_of_sendRec_spk_ne P hP maxLen bs'.tr hKS' hSendLen' hu'Mem huNC'
        (hPow0.trans (congrArg P.pow8 huIkEq.symm)) hVi'.2.2.2.2.2.2.2.2.1 hr'.2.1
        (hSessSpk ▸ hInSend') hSendIdx
        (isGameSpk_or_isAdvRegistered_mono_of_traceSub P hSub.base_sub sessEntry.peerSpkPk
          (by rw [hSessSpk]; exact hKosk0))
        (fun h => hPowSpk (by rw [← h, hSessSpk, hPeerSpk]))
        (by rw [hSessSpk, ← hPeerSpk]; exact hDh1)

theorem b2SrcRec_hit_by_nonB2Recv_imp_abort_or_badDh1 {S : Setup} (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (maxLen : ℕ) (bs : AuthM5B2TraceState S)
    (hKS : ValidAuthKeyStoresFull S P bs.tr.mst.hyb.base)
    (hAdvLen : bs.tr.mst.hyb.base.advKeys.length ≤ maxLen)
    (hRespLen : bs.tr.respRecs.length + 1 ≤ S.N_sess_tot)
    {sr : AuthM5B2SrcRec} (hValidSr : ValidB2SrcRec S P bs sr)
    (hNC : ∀ uE, bs.tr.mst.hyb.base.principals.find? (fun (u, _) => u == sr.uIdx) =
      some (sr.uIdx, uE) → (!uE.corrupted) = true)
    {k j : ℕ} {bEntry : SpkBundleEntry} {msg : PreKeyMsg}
    (hbMem : ((k, j), bEntry) ∈ bs.tr.mst.hyb.base.spkBundles)
    (hKosk : koskSenderOk P bs.tr.mst.hyb.base.principals bs.tr.mst.hyb.base.advKeys msg.hdr.ikAPk = true)
    (hIkLen : msg.hdr.ikAPk.length = 32)
    (hNonB2 : (findHonestPrincipal P bs.tr.mst.hyb.base.principals msg.hdr.ikAPk).bind
      (fun (sIdx, sE) => if !sE.corrupted then some sIdx else none) = none)
    (hDh1Eq : P.x25519 bEntry.spkSk msg.hdr.ikAPk = FgGapDh.extractDh1 sr.secrets) :
    let rRec : AuthRespRecord := { bKey := (k, j), ikAPk := msg.hdr.ikAPk, ekAPk := msg.hdr.ekAPk }
    isAuthG3Abort P bs.tr.mst.hyb = true ∨
    badAuthM5Dh1StrongLatched P maxLen { bs.tr with respRecs := rRec :: bs.tr.respRecs } = true := by
  dsimp only
  by_cases hAb : isAuthG3Abort P bs.tr.mst.hyb = true
  · exact Or.inl hAb
  · right
    have hNoEc := (noEc_noKem_of_not_abort P (Bool.eq_false_iff.mpr hAb)).1
    rcases hValidSr with ⟨_, uE, k0, j0, _, bE0, _, _, _, _, hdr0, _,
      _, huMem, hPow0, hr0, hSec0, _, _, _, _, hHdr0Len⟩
    have huNC := hNC uE (find_principals_eq_some_of_mem hKS.1.1 huMem)
    have hDh1Sr : FgGapDh.extractDh1 sr.secrets = P.x25519 bE0.spkSk hdr0.ikAPk := by
      rw [hSec0]; unfold recvHandshakeSecrets
      exact extractDh1_buildSecrets (hP.toWellFormedPrimitivesδ.x25519_len bE0.spkSk hdr0.ikAPk)
    by_cases hNe : (k, j) ≠ (k0.val, j0.val)
    · exact badDh1Strong_of_respRec_ne P hP maxLen
        { bs.tr with respRecs :=
            { bKey := (k, j), ikAPk := msg.hdr.ikAPk, ekAPk := msg.hdr.ekAPk } :: bs.tr.respRecs }
        hKS (by dsimp; omega) huMem huNC hPow0 hr0.2.1 (List.mem_cons_self ..) hbMem hNe
        (hDh1Eq.trans hDh1Sr)
    · push Not at hNe
      have hbEq := spkEntry_eq_of_mem_same_key P hKS (hNe ▸ hbMem) hr0.2.1
      subst hbEq
      have hPowMsg : P.pow8 msg.hdr.ikAPk = P.pow8 uE.ikAPk :=
        (hP.x25519_inj_pow8 bEntry.spkSk msg.hdr.ikAPk hdr0.ikAPk
          (hKS.1.2.2.2.2.1 ((k, j), bEntry) hbMem).1 hIkLen hHdr0Len (hDh1Eq.trans hDh1Sr)).trans hPow0
      cases hFP : findHonestPrincipal P bs.tr.mst.hyb.base.principals msg.hdr.ikAPk with
      | some sp =>
        rcases sp with ⟨sIdx, sE⟩
        rw [hFP] at hNonB2; dsimp only [Option.bind_some] at hNonB2
        have hCorr : sE.corrupted = true := by cases hC : sE.corrupted <;> simp_all
        have hFP' : bs.tr.mst.hyb.base.principals.find?
            (fun (_, e) => P.pow8 msg.hdr.ikAPk == P.pow8 e.ikAPk) = some (sIdx, sE) := hFP
        have hPowS : P.pow8 msg.hdr.ikAPk = P.pow8 sE.ikAPk :=
          beq_iff_eq.mp (List.find?_some (p := fun (x : Nat × PrincipalEntry) =>
            P.pow8 msg.hdr.ikAPk == P.pow8 x.2.ikAPk) hFP')
        have hEq := eq_of_nodup_map_auth (fun (_, e) => P.pow8 e.ikAPk)
          (nodup_principals_of_hasEcPkCollisionAuth_false P bs.tr.mst.hyb hNoEc)
          (List.mem_of_find?_eq_some hFP') huMem (by dsimp only; rw [← hPowS, hPowMsg])
        rw [(Prod.mk.inj hEq).2] at hCorr; rw [hCorr] at huNC; cases huNC
      | none =>
        unfold koskSenderOk at hKosk
        rcases Bool.or_eq_true_iff.mp hKosk with hHon | hAdv
        · exfalso; unfold isGameIdKey at hHon; rw [hFP] at hHon; cases hHon
        · rcases List.any_eq_true.mp hAdv with ⟨⟨sk_a, pk_a⟩, hAdvMem, hPowA⟩
          exact badDh1Strong_of_advKey_pow8_eq P maxLen
            { bs.tr with respRecs :=
                { bKey := (k, j), ikAPk := msg.hdr.ikAPk, ekAPk := msg.hdr.ekAPk } :: bs.tr.respRecs }
            hKS hAdvLen huMem huNC hbMem hAdvMem ((beq_iff_eq.mp hPowA).symm.trans hPowMsg)

/-! ## Section 4: Step preservation of `AuthM5B2RunInv` and `badRootHitB2FromSrc` -/

theorem authM5B2RunInv_empty (S : Setup) (b : QueryBudget) (P : Primitives) (secb : Bool) :
    AuthM5B2RunInv S b P b.q_total b.q_roRoot S.N_send_tot S.N_recv_tot
      (AuthM5B2TraceState.empty S secb) :=
  { validKS := validAuthKeyStoresFull_empty S P secb
    validIdeal := validAllIdealAuthSessions_empty S P secb
    advRoLen := by simp [AuthM5B2TraceState.empty, AuthM5G4TraceState.empty]
    advKeyLen := by simp [AuthM5B2TraceState.empty, AuthM5G4TraceState.empty, AuthM5State.empty,
      AuthHybridState.empty, AuthState.empty]
    sendRecsLen := by simp [AuthM5B2TraceState.empty, AuthM5G4TraceState.empty]
    respRecsLen := by simp [AuthM5B2TraceState.empty, AuthM5G4TraceState.empty]
    recvCountLe := by simp [AuthM5B2TraceState.empty]
    nonB2Len := by simp [AuthM5B2TraceState.empty]
    sendRecsSenders := by intro _ h; cases h
    validB2Srcs := by intro _ h; cases h
    b2SrcNodup := by simp [AuthM5B2TraceState.empty]
    b2LatchedLt := by intro _ h; cases h
    roOrigin := by intro _ _ h; cases h
    hitSound := by simp [AuthM5B2TraceState.empty] }

private theorem badRootHitB2FromSrc_mono_nonCorrupt {S : Setup} (srcSlot : ℕ)
    {bs1 bs2 : AuthM5B2TraceState S}
    (hPrinEq : bs2.tr.mst.hyb.base.principals = bs1.tr.mst.hyb.base.principals)
    (hNonB2Sub : bs1.nonB2RootKeys.Sublist bs2.nonB2RootKeys)
    (hSrcSub : bs1.b2SrcRecs.Sublist bs2.b2SrcRecs)
    (hLatchSub : bs1.b2SrcHitLatched.Sublist bs2.b2SrcHitLatched)
    (hHit : badRootHitB2FromSrc srcSlot bs1 = true) :
    badRootHitB2FromSrc srcSlot bs2 = true := by
  unfold badRootHitB2FromSrc at hHit ⊢
  simp only [Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true, Bool.and_eq_true] at hHit ⊢
  rcases hHit with hL | ⟨r, hr, h12, hRk⟩
  · exact Or.inl (hLatchSub.subset hL)
  · exact Or.inr ⟨r, hSrcSub.subset hr, by rw [hPrinEq]; exact h12, hNonB2Sub.subset hRk⟩

private theorem badRootHitB2FromSrc_mono_initPrin {S : Setup} (srcSlot uVal : ℕ)
    (entry : PrincipalEntry) {bs1 bs2 : AuthM5B2TraceState S}
    (hNotIn : (bs1.tr.mst.hyb.base.principals.any (fun (idx, _) => idx == uVal)) = false)
    (hPrinEq : bs2.tr.mst.hyb.base.principals = (uVal, entry) :: bs1.tr.mst.hyb.base.principals)
    (hNonB2Eq : bs2.nonB2RootKeys = bs1.nonB2RootKeys)
    (hSrcEq : bs2.b2SrcRecs = bs1.b2SrcRecs)
    (hLatchEq : bs2.b2SrcHitLatched = bs1.b2SrcHitLatched)
    (hHit : badRootHitB2FromSrc srcSlot bs1 = true) :
    badRootHitB2FromSrc srcSlot bs2 = true := by
  unfold badRootHitB2FromSrc at hHit ⊢
  rw [hPrinEq, hNonB2Eq, hSrcEq, hLatchEq]
  rcases Bool.or_eq_true_iff.mp hHit with hL | hA
  · exact Bool.or_eq_true_iff.mpr (Or.inl hL)
  · rcases List.any_eq_true.mp hA with ⟨r, hrMem, hrCond⟩
    rcases Bool.and_eq_true_iff.mp hrCond with ⟨h12, hRk⟩
    rcases Bool.and_eq_true_iff.mp h12 with ⟨hSlot, hFind⟩
    cases hF : bs1.tr.mst.hyb.base.principals.find? (fun (u, _) => u == r.uIdx) with
    | none => rw [hF] at hFind; cases hFind
    | some pu =>
      rw [hF] at hFind
      have hpuKey : pu.1 = r.uIdx :=
        beq_iff_eq.mp (List.find?_some (p := fun (x : Nat × PrincipalEntry) => x.1 == r.uIdx) hF)
      have hNe : (uVal == r.uIdx) = false := by
        cases hEq : (uVal == r.uIdx)
        · rfl
        · exfalso
          have hA1 : bs1.tr.mst.hyb.base.principals.any (fun (idx, _) => idx == uVal) = true :=
            List.any_eq_true.mpr ⟨pu, List.mem_of_find?_eq_some hF,
              beq_iff_eq.mpr (hpuKey.trans (beq_iff_eq.mp hEq).symm)⟩
          rw [hNotIn] at hA1; cases hA1
      refine Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr ⟨r, hrMem, ?_⟩))
      rw [List.find?_cons]; dsimp only; rw [hNe, hF]
      exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hSlot, hFind⟩, hRk⟩

private theorem badRootHitB2FromSrc_mono_corruptIK {S : Setup} (srcSlot uVal : ℕ)
    (uEntry : PrincipalEntry) {bs1 bs2 : AuthM5B2TraceState S}
    (hFindU : bs1.tr.mst.hyb.base.principals.find? (fun (u, _) => u == uVal) = some (uVal, uEntry))
    (hPrinEq : bs2.tr.mst.hyb.base.principals = bs1.tr.mst.hyb.base.principals.map
      (fun (idx, e) => if idx == uVal then (idx, { e with corrupted := true }) else (idx, e)))
    (hNonB2Eq : bs2.nonB2RootKeys = bs1.nonB2RootKeys)
    (hSrcEq : bs2.b2SrcRecs = bs1.b2SrcRecs)
    (hLatchEq : bs2.b2SrcHitLatched =
      if !uEntry.corrupted then
        (bs1.b2SrcRecs.filter (fun r => r.uIdx == uVal && bs1.nonB2RootKeys.contains r.rkStar)).map
          (fun r => r.srcSlot) ++ bs1.b2SrcHitLatched
      else bs1.b2SrcHitLatched)
    (hHit : badRootHitB2FromSrc srcSlot bs1 = true) :
    badRootHitB2FromSrc srcSlot bs2 = true := by
  unfold badRootHitB2FromSrc at hHit ⊢
  rw [hPrinEq, hNonB2Eq, hSrcEq, hLatchEq]
  rcases Bool.or_eq_true_iff.mp hHit with hL | hA
  · refine Bool.or_eq_true_iff.mpr (Or.inl (List.contains_iff_mem.mpr ?_))
    split_ifs
    · exact List.mem_append_right _ (List.contains_iff_mem.mp hL)
    · exact List.contains_iff_mem.mp hL
  · rcases List.any_eq_true.mp hA with ⟨r, hrMem, hrCond⟩
    rcases Bool.and_eq_true_iff.mp hrCond with ⟨h12, hRk⟩
    rcases Bool.and_eq_true_iff.mp h12 with ⟨hSlot, hFind⟩
    by_cases hEqU : r.uIdx = uVal
    · subst hEqU; rw [hFindU] at hFind; dsimp only at hFind; simp only [hFind, ↓reduceIte]
      refine Bool.or_eq_true_iff.mpr (Or.inl (List.contains_iff_mem.mpr
        (List.mem_append_left _ (List.mem_map.mpr ⟨r, ?_, beq_iff_eq.mp hSlot⟩))))
      exact List.mem_filter.mpr ⟨hrMem, by rw [beq_self_eq_true, Bool.true_and]; exact hRk⟩
    · refine Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr ⟨r, hrMem, ?_⟩))
      rw [find?_map_corruptIK]
      cases hF : bs1.tr.mst.hyb.base.principals.find? (fun (u, _) => u == r.uIdx) with
      | none => rw [hF] at hFind; cases hFind
      | some pu =>
        have hpuK : pu.1 = r.uIdx :=
          beq_iff_eq.mp (List.find?_some (p := fun (x : Nat × PrincipalEntry) => x.1 == r.uIdx) hF)
        rw [hF] at hFind; simp only [Option.map_some, hpuK, beq_eq_false_iff_ne.mpr hEqU,
          Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true]
        exact ⟨⟨hSlot, hFind⟩, hRk⟩

private theorem badAuthM5Dh1StrongLatched_mono_corruptIK {S : Setup} (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (maxLen uVal : ℕ)
    {tr1 tr2 : AuthM5G4TraceState S}
    (hKS1 : ValidAuthKeyStoresFull S P tr1.mst.hyb.base)
    (hKS2 : ValidAuthKeyStoresFull S P tr2.mst.hyb.base)
    (hAdvLen : tr1.mst.hyb.base.advKeys.length ≤ maxLen) (hRoLen : tr1.advRoLog.length ≤ maxLen)
    (hSendLen : tr1.sendRecs.length ≤ S.N_dh) (hRespLen : tr1.respRecs.length ≤ S.N_sess_tot)
    (hSendSenders : ∀ rec ∈ tr1.sendRecs, ∃ uE, (rec.1, uE) ∈ tr1.mst.hyb.base.principals)
    (hSub : AuthBaseTraceSub tr1.mst.hyb.base tr2.mst.hyb.base)
    (hPrinEq : tr2.mst.hyb.base.principals = tr1.mst.hyb.base.principals.map
      (fun (idx, e) => if idx == uVal then (idx, { e with corrupted := true }) else (idx, e)))
    (hAdvKeysEq : tr2.mst.hyb.base.advKeys = tr1.mst.hyb.base.advKeys)
    (hRoEq : tr2.advRoLog = tr1.advRoLog) (hSendEq : tr2.sendRecs = tr1.sendRecs)
    (hRespEq : tr2.respRecs = tr1.respRecs)
    (hLatchEq : tr2.latchedDh1 = latchDh1M5ForPrincipal S P uVal tr1.mst.hyb.base tr1.advRoLog
      tr1.sendRecs tr1.respRecs tr1.latchedDh1)
    (hBad : badAuthM5Dh1StrongLatched P maxLen tr1 = true) :
    badAuthM5Dh1StrongLatched P maxLen tr2 = true := by
  unfold badAuthM5Dh1StrongLatched badAuthM5Dh1StrongLatchedAt at hBad ⊢
  simp only [List.any_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hBad ⊢
  rcases hBad with ⟨uIdx, huR, bIdx, hbR, hL | hA⟩
  · exact ⟨uIdx, huR, bIdx, hbR, Or.inl (by rw [hLatchEq, mem_latchDh1M5ForPrincipal_iff]; exact Or.inr hL)⟩
  · by_cases hEqU : uIdx = uVal
    · subst hEqU
      refine ⟨uIdx, huR, bIdx, hbR, Or.inl ?_⟩
      rw [hLatchEq, mem_latchDh1M5ForPrincipal_iff]
      exact Or.inl ⟨rfl, List.mem_range.mp hbR, badAuthM5Dh1At_imp_max P maxLen uIdx bIdx _ _ _ _
        (badAuthM5Dh1StrongAt_imp_badAuthM5Dh1At P maxLen uIdx bIdx _ _ _ _ hA)⟩
    · refine ⟨uIdx, huR, bIdx, hbR, Or.inr ?_⟩
      refine badAuthM5Dh1StrongAt_mono_of_traceSub P hP maxLen uIdx bIdx hKS1 hKS2 hSub
        (by rw [hAdvKeysEq]; exact hAdvLen) (by rw [hRoEq]; exact hRoLen)
        (by rw [hSendEq]; exact hSendLen) (by rw [hRespEq]; exact hRespLen)
        (by rw [hRoEq]) (by rw [hSendEq]) (by rw [hRespEq]) hSendSenders (fun uE2 hFU2 => ?_) hA
      rw [hPrinEq, find?_map_corruptIK] at hFU2
      cases hU1 : tr1.mst.hyb.base.principals.find? (fun (u, _) => u == uIdx) with
      | none => rw [hU1] at hFU2; cases hFU2
      | some pu1 =>
        have hK1 : pu1.1 = uIdx :=
          beq_iff_eq.mp (List.find?_some (p := fun (x : Nat × PrincipalEntry) => x.1 == uIdx) hU1)
        rw [hU1] at hFU2
        simp only [Option.map_some, hK1, beq_eq_false_iff_ne.mpr hEqU, Bool.false_eq_true, ↓reduceIte] at hFU2
        injection hFU2 with hP2; injection hP2 with _ hE2; subst hE2
        unfold badAuthM5Dh1StrongAt at hA; rw [hU1] at hA
        cases hB1 : tr1.mst.hyb.base.spkBundles.find? (fun (k, _) => spkBundleFlatIdxVal S k == bIdx) with
        | none => rw [hB1] at hA; cases hA
        | some _ => rw [hB1] at hA; exact (Bool.and_eq_true_iff.mp hA).1

private theorem badAuthM5Dh1StrongLatched_mono_nonCorrupt {S : Setup} (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (maxLen : ℕ)
    {tr1 tr2 : AuthM5G4TraceState S}
    (hKS1 : ValidAuthKeyStoresFull S P tr1.mst.hyb.base)
    (hKS2 : ValidAuthKeyStoresFull S P tr2.mst.hyb.base)
    (hSub : AuthBaseTraceSub tr1.mst.hyb.base tr2.mst.hyb.base)
    (hAdvLen2 : tr2.mst.hyb.base.advKeys.length ≤ maxLen) (hRoLen2 : tr2.advRoLog.length ≤ maxLen)
    (hSendLen2 : tr2.sendRecs.length ≤ S.N_dh) (hRespLen2 : tr2.respRecs.length ≤ S.N_sess_tot)
    (hRoSub : tr1.advRoLog.Sublist tr2.advRoLog) (hSendSub : tr1.sendRecs.Sublist tr2.sendRecs)
    (hRespSub : tr1.respRecs.Sublist tr2.respRecs)
    (hLatchSub : tr1.latchedDh1.Sublist tr2.latchedDh1)
    (hSendSenders : ∀ rec ∈ tr1.sendRecs, ∃ uE, (rec.1, uE) ∈ tr1.mst.hyb.base.principals)
    (hPrinSub : tr1.mst.hyb.base.principals.Sublist tr2.mst.hyb.base.principals)
    (hBad : badAuthM5Dh1StrongLatched P maxLen tr1 = true) :
    badAuthM5Dh1StrongLatched P maxLen tr2 = true := by
  unfold badAuthM5Dh1StrongLatched badAuthM5Dh1StrongLatchedAt at hBad ⊢
  simp only [List.any_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hBad ⊢
  rcases hBad with ⟨uIdx, huR, bIdx, hbR, hL | hA⟩
  · exact ⟨uIdx, huR, bIdx, hbR, Or.inl (hLatchSub.subset hL)⟩
  · refine ⟨uIdx, huR, bIdx, hbR, Or.inr ?_⟩
    refine badAuthM5Dh1StrongAt_mono_of_traceSub P hP maxLen uIdx bIdx hKS1 hKS2 hSub
      hAdvLen2 hRoLen2 hSendLen2 hRespLen2 hRoSub hSendSub hRespSub hSendSenders (fun uE2 hFU2 => ?_) hA
    unfold badAuthM5Dh1StrongAt at hA
    cases hU1 : tr1.mst.hyb.base.principals.find? (fun (u, _) => u == uIdx) with
    | none => rw [hU1] at hA; cases hA
    | some up1 =>
      rw [hU1] at hA
      cases hB1 : tr1.mst.hyb.base.spkBundles.find? (fun (k, _) => spkBundleFlatIdxVal S k == bIdx) with
      | none => rw [hB1] at hA; cases hA
      | some _ =>
        rw [hB1] at hA; rcases up1 with ⟨u1, uE1⟩
        have hu1Key : u1 = uIdx :=
          beq_iff_eq.mp (List.find?_some (p := fun (x : Nat × PrincipalEntry) => x.1 == uIdx) hU1)
        subst hu1Key
        have hF2' := find_principals_eq_some_of_mem hKS2.1.1 (hPrinSub.subset (List.mem_of_find?_eq_some hU1))
        rw [hF2'] at hFU2; injection hFU2 with hP2; injection hP2 with _ hEq; subst hEq
        exact (Bool.and_eq_true_iff.mp hA).1

/-! ### Shared step-preservation packaging helpers -/

@[expose] def AuthM5B2StepPost {S : Setup} (b : QueryBudget) (P : Primitives)
    (remT remRR remS remR : ℕ) (bs bs' : AuthM5B2TraceState S) : Prop :=
  AuthM5B2RunInv S b P remT remRR remS remR bs' ∧
  AuthHybridTraceSub bs.tr.mst.hyb bs'.tr.mst.hyb ∧
  bs.nonB2RootKeys.Sublist bs'.nonB2RootKeys ∧
  bs.b2SrcRecs.Sublist bs'.b2SrcRecs ∧
  bs.b2SrcHitLatched.Sublist bs'.b2SrcHitLatched ∧
  (isAuthG3Abort P bs.tr.mst.hyb = true → isAuthG3Abort P bs'.tr.mst.hyb = true) ∧
  (badAuthM5Dh1StrongLatched P b.q_total bs.tr = true →
    badAuthM5Dh1StrongLatched P b.q_total bs'.tr = true) ∧
  (∀ srcSlot, badRootHitB2FromSrc srcSlot bs = true → badRootHitB2FromSrc srcSlot bs' = true)

private theorem badDh1_mono_of_nonCorrupt_inv {S : Setup} {b : QueryBudget} {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) {remT remRR remS remR : ℕ}
    {bs bs' : AuthM5B2TraceState S}
    (hInv : AuthM5B2RunInv S b P remT remRR remS remR bs)
    (hKS' : ValidAuthKeyStoresFull S P bs'.tr.mst.hyb.base)
    (hSub : AuthBaseTraceSub bs.tr.mst.hyb.base bs'.tr.mst.hyb.base)
    (hAdvLen : bs'.tr.mst.hyb.base.advKeys.length ≤ b.q_total)
    (hRoLen : bs'.tr.advRoLog.length ≤ b.q_total)
    (hSendLen : bs'.tr.sendRecs.length ≤ S.N_send_tot)
    (hRespLen : bs'.tr.respRecs.length ≤ S.N_recv_tot)
    (hRoSub : bs.tr.advRoLog.Sublist bs'.tr.advRoLog := by exact List.Sublist.refl _)
    (hSendSub : bs.tr.sendRecs.Sublist bs'.tr.sendRecs := by exact List.Sublist.refl _)
    (hRespSub : bs.tr.respRecs.Sublist bs'.tr.respRecs := by exact List.Sublist.refl _)
    (hLatchSub : bs.tr.latchedDh1.Sublist bs'.tr.latchedDh1 := by exact List.Sublist.refl _)
    (hPrinSub : bs.tr.mst.hyb.base.principals.Sublist bs'.tr.mst.hyb.base.principals := by exact List.Sublist.refl _) :
    badAuthM5Dh1StrongLatched P b.q_total bs.tr = true →
    badAuthM5Dh1StrongLatched P b.q_total bs'.tr = true :=
  badAuthM5Dh1StrongLatched_mono_nonCorrupt P hP b.q_total hInv.validKS hKS' hSub
    hAdvLen hRoLen
    (by have : S.N_send_tot ≤ S.N_dh := (by unfold Setup.N_dh; omega); omega)
    (by have : S.N_recv_tot ≤ S.N_sess_tot := (by unfold Setup.N_sess_tot; omega); omega)
    hRoSub hSendSub hRespSub hLatchSub hInv.sendRecsSenders hPrinSub

private theorem roOrigin_lift_old {S : Setup} (P : Primitives)
    {bs bs' : AuthM5B2TraceState S}
    (hInv : AuthM5B2RoOriginInv S P bs)
    (hSub : AuthHybridTraceSub bs.tr.mst.hyb bs'.tr.mst.hyb)
    {sec : Bytes} {dk : DRKey}
    (hF : bs.tr.mst.hyb.base.roCache.find? (fun (s, _) => s == sec) = some (sec, dk))
    (hAdvRoSub : bs.tr.advRoLog.Sublist bs'.tr.advRoLog := by exact List.Sublist.refl _)
    (hSndSub : bs.tr.sendRecs.Sublist bs'.tr.sendRecs := by exact List.Sublist.refl _)
    (hRspSub : bs.tr.respRecs.Sublist bs'.tr.respRecs := by exact List.Sublist.refl _)
    (hSrcSub : bs.b2SrcRecs.Sublist bs'.b2SrcRecs := by exact List.Sublist.refl _)
    (hCorrMono : ∀ u0 p1, (u0, p1) ∈ bs.tr.mst.hyb.base.principals → p1.corrupted = true →
      ∃ p2, (u0, p2) ∈ bs'.tr.mst.hyb.base.principals ∧ p2.ikAPk = p1.ikAPk ∧ p2.corrupted = true :=
      by exact fun _ p hm hc => ⟨p, hm, rfl, hc⟩) :
    sec ∈ bs'.tr.advRoLog ∨ AuthM5SendRoOrigin S P bs' sec ∨ AuthM5NonB2RespOrigin S P bs' sec ∨
    (∃ sr ∈ bs'.b2SrcRecs, sr.secrets = sec ∧ sr.rkStar = dk.rootKey) := by
  rcases hInv sec dk hF with h1 | h2 | h3 | ⟨sr, hsr, hs⟩
  · exact Or.inl (hAdvRoSub.subset h1)
  · exact Or.inr (Or.inl (authM5SendRoOrigin_of_traceSub P hSub hSndSub h2))
  · exact Or.inr (Or.inr (Or.inl (authM5NonB2RespOrigin_of_traceSub P hSub hRspSub hCorrMono h3)))
  · exact Or.inr (Or.inr (Or.inr ⟨sr, hSrcSub.subset hsr, hs⟩))

private theorem roOrigin_of_same_roCache {S : Setup} (P : Primitives)
    {bs bs' : AuthM5B2TraceState S}
    (hInv : AuthM5B2RoOriginInv S P bs)
    (hSub : AuthHybridTraceSub bs.tr.mst.hyb bs'.tr.mst.hyb)
    (hRoEq : bs'.tr.mst.hyb.base.roCache = bs.tr.mst.hyb.base.roCache)
    (hAdvRoSub : bs.tr.advRoLog.Sublist bs'.tr.advRoLog := by exact List.Sublist.refl _)
    (hSndSub : bs.tr.sendRecs.Sublist bs'.tr.sendRecs := by exact List.Sublist.refl _)
    (hRspSub : bs.tr.respRecs.Sublist bs'.tr.respRecs := by exact List.Sublist.refl _)
    (hSrcSub : bs.b2SrcRecs.Sublist bs'.b2SrcRecs := by exact List.Sublist.refl _)
    (hCorrMono : ∀ u0 p1, (u0, p1) ∈ bs.tr.mst.hyb.base.principals → p1.corrupted = true →
      ∃ p2, (u0, p2) ∈ bs'.tr.mst.hyb.base.principals ∧ p2.ikAPk = p1.ikAPk ∧ p2.corrupted = true :=
      by exact fun _ p hm hc => ⟨p, hm, rfl, hc⟩) :
    AuthM5B2RoOriginInv S P bs' := fun _ _ hF =>
  roOrigin_lift_old P hInv hSub (by rw [← hRoEq]; exact hF) hAdvRoSub hSndSub hRspSub hSrcSub hCorrMono

private theorem authHybridTraceSub_of_roCaches {S : Setup} (hst : AuthHybridState S)
    (rc : List (Bytes × DRKey)) (rrc : List ((Bytes × Bytes) × (Bytes × Bytes))) :
    AuthHybridTraceSub hst
      { hst with base := { hst.base with roCache := rc, rootRoCache := rrc } } :=
  ⟨⟨List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _,
    List.Sublist.refl _⟩, List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _⟩

private theorem authM5B2RunInv_lift_simple {S : Setup} (b : QueryBudget) (P : Primitives)
    (remT remRR remS remR remRR' : ℕ) {bs bs' : AuthM5B2TraceState S}
    (hInv : AuthM5B2RunInv S b P (remT + 1) remRR remS remR bs)
    (hKS' : ValidAuthKeyStoresFull S P bs'.tr.mst.hyb.base)
    (hSub : AuthHybridTraceSub bs.tr.mst.hyb bs'.tr.mst.hyb)
    (hAdvRoLen : bs'.tr.advRoLog.length + remT ≤ b.q_total)
    (hAdvKeyLen : bs'.tr.mst.hyb.base.advKeys.length + remT ≤ b.q_total)
    (hNBLen : bs'.nonB2RootKeys.length + remRR' + remS + remR ≤ b.q_roRoot + S.N_send_tot + S.N_recv_tot)
    (hRoOrig : AuthM5B2RoOriginInv S P bs')
    (hMonoDh : badAuthM5Dh1StrongLatched P b.q_total bs.tr = true →
      badAuthM5Dh1StrongLatched P b.q_total bs'.tr = true)
    (hMonoB2 : ∀ slot, badRootHitB2FromSrc slot bs = true → badRootHitB2FromSrc slot bs' = true := by exact fun _ => id)
    (hNBSub : bs.nonB2RootKeys.Sublist bs'.nonB2RootKeys := by exact List.Sublist.refl _)
    (hLatSub : bs.b2SrcHitLatched.Sublist bs'.b2SrcHitLatched := by exact List.Sublist.refl _)
    (hLatLt : ∀ s ∈ bs'.b2SrcHitLatched, s < bs'.recvCount := by exact hInv.b2LatchedLt)
    (hIdEq : bs'.tr.mst.hyb.idealSessions = bs.tr.mst.hyb.idealSessions := by exact rfl)
    (hSndEq : bs'.tr.sendRecs = bs.tr.sendRecs := by exact rfl)
    (hRspEq : bs'.tr.respRecs = bs.tr.respRecs := by exact rfl)
    (hRcEq : bs'.recvCount = bs.recvCount := by exact rfl)
    (hSrcEq : bs'.b2SrcRecs = bs.b2SrcRecs := by exact rfl)
    (hHitEq : bs'.b2RootHitAtRec = bs.b2RootHitAtRec := by exact rfl) :
    AuthM5B2StepPost b P remT remRR' remS remR bs bs' := by
  have hAb := isAuthG3Abort_mono_of_extends P (authHybridExtends_of_traceSub P hSub)
  refine ⟨{ validKS := hKS'
            validIdeal := validAllIdealAuthSessions_of_traceSub P hSub hIdEq hInv.validIdeal
            advRoLen := hAdvRoLen
            advKeyLen := hAdvKeyLen
            sendRecsLen := by rw [hSndEq]; exact hInv.sendRecsLen
            respRecsLen := by rw [hRspEq]; exact hInv.respRecsLen
            recvCountLe := by rw [hRcEq]; exact hInv.recvCountLe
            nonB2Len := hNBLen
            sendRecsSenders := fun rec hrec => by
              rw [hSndEq] at hrec
              rcases hInv.sendRecsSenders rec hrec with ⟨uE, huE⟩
              rcases hSub.base_sub.exists_prin huE with ⟨uE', huE', _, _⟩; exact ⟨uE', huE'⟩
            validB2Srcs := fun sr hsr => by
              rw [hSrcEq] at hsr
              exact validB2SrcRec_of_traceSub P hSub (by rw [hRspEq]) (by rw [hRcEq]) (hInv.validB2Srcs sr hsr)
            b2SrcNodup := by rw [hSrcEq]; exact hInv.b2SrcNodup
            b2LatchedLt := hLatLt
            roOrigin := hRoOrig
            hitSound := fun hNE => by
              rw [hHitEq] at hNE
              rcases hInv.hitSound hNE with hA | hD | ⟨sr, hsr, hH⟩
              · exact Or.inl (hAb hA)
              · exact Or.inr (Or.inl (hMonoDh hD))
              · exact Or.inr (Or.inr ⟨sr, by rw [hSrcEq]; exact hsr, hMonoB2 sr.srcSlot hH⟩) },
    hSub, hNBSub, by rw [hSrcEq], hLatSub, hAb, hMonoDh, hMonoB2⟩

private theorem authM5B2StepPost_refl {S : Setup} {b : QueryBudget} {P : Primitives}
    {remT remRR remS remR remT' remRR' remS' remR' : ℕ} {bs : AuthM5B2TraceState S}
    (hT : remT' ≤ remT) (hRR : remRR' ≤ remRR) (hS : remS' ≤ remS) (hR : remR' ≤ remR)
    (hInv : AuthM5B2RunInv S b P remT remRR remS remR bs) :
    AuthM5B2StepPost b P remT' remRR' remS' remR' bs bs :=
  ⟨{ hInv with
      advRoLen := by have := hInv.advRoLen; omega
      advKeyLen := by have := hInv.advKeyLen; omega
      sendRecsLen := by have := hInv.sendRecsLen; omega
      respRecsLen := by have := hInv.respRecsLen; omega
      recvCountLe := by have := hInv.recvCountLe; omega
      nonB2Len := by have := hInv.nonB2Len; omega },
   AuthHybridTraceSub.refl _, List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _,
   id, id, fun _ => id⟩

/-! ### Step preservation for `send` -/

private theorem authM5B2SendStep_preserves_inv {S : Setup} (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (sid : SessionId S) (u : Fin S.N_id)
    (bundle : PreKeyBundleInput) (m0 m1 : Bytes)
    (remT remRR remS remR : ℕ) (bs : AuthM5B2TraceState S)
    (hInv : AuthM5B2RunInv S b P (remT + 1) remRR (remS + 1) remR bs)
    (hSendSid : (∃ i, sid = .sendOPK u i) ∨ (∃ i, sid = .sendNoOPK u i))
    {x : AuthResponse × AuthM5B2TraceState S}
    (hx : x ∈ support (authM5B2SendStep S P sid u bundle m0 m1 bs)) :
    AuthM5B2StepPost b P remT remRR remS remR bs x.2 := by
  have hRefl := authM5B2StepPost_refl (Nat.le_succ remT) le_rfl (Nat.le_succ remS) le_rfl hInv
  have hIfSup : ∀ (c : Bool) (m : ProbComp (AuthResponse × AuthM5B2TraceState S)),
      x ∈ support (if c then pure (.noneResp, bs) else m) →
      AuthM5B2StepPost b P remT remRR remS remR bs x.2 ∨ (c = false ∧ x ∈ support m) := by
    intro c m h; cases c
    · exact Or.inr ⟨rfl, h⟩
    · simp only [↓reduceIte, mem_support_pure_iff] at h; rw [h]; exact Or.inl hRefl
  unfold authM5B2SendStep at hx; dsimp only at hx
  rcases hIfSup _ _ hx with h | ⟨_, hx⟩; · exact h
  rcases hIfSup _ _ hx with h | ⟨h2F, hx⟩; · exact h
  cases hFU : bs.tr.mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
  | none => rw [hFU, mem_support_pure_iff] at hx; rw [hx]; exact hRefl
  | some pu =>
    rw [hFU] at hx; dsimp only at hx
    rcases pu with ⟨uIdx0, uEntry⟩
    have huMem0 := List.mem_of_find?_eq_some hFU
    have huKey0 : uIdx0 = u.val :=
      beq_iff_eq.mp (List.find?_some (p := fun (x : Nat × PrincipalEntry) => x.1 == u.val) hFU)
    subst huKey0
    rcases hIfSup _ _ hx with h | ⟨_, hx⟩; · exact h
    rcases hIfSup _ _ hx with h | ⟨h4F, hx⟩; · exact h
    have hKosk : koskBundleOk P bs.tr.mst.hyb.base.principals bs.tr.mst.hyb.base.spkBundles
        bs.tr.mst.hyb.base.opkEntries bs.tr.mst.hyb.base.advKeys bundle = true :=
      by simpa only [Bool.not_eq_false'] using h4F
    simp only [MonadAttach.mem_support_bind] at hx
    rcases hx with ⟨ekASk, hek, kemCoins, _, ephASk, _, spqrCoins, _, hRest⟩
    rcases hIfSup _ _ hRest with h | ⟨_, hRest⟩; · exact h
    cases hEnc : P.kemEncaps bundle.pqspkB kemCoins with
    | none => rw [hEnc, mem_support_pure_iff] at hRest; rw [hRest]; exact hRefl
    | some sc =>
      rcases sc with ⟨ss, kemCt⟩
      rw [hEnc] at hRest; dsimp only at hRest
      set isFresh : Bool :=
        (findHonestPrincipal P bs.tr.mst.hyb.base.principals bundle.ikB).elim false (fun p => !p.2.corrupted)
      set prov := checkBundleProvenanceExact P bs.tr.mst.hyb.base.principals
        bs.tr.mst.hyb.base.spkBundles bs.tr.mst.hyb.base.opkEntries bundle
      set isIdealSend : Bool :=
        isFresh || ((findHonestPrincipal P bs.tr.mst.hyb.base.principals bundle.ikB).isSome &&
          checkBundleSpkHonIdeal P bs.tr.mst.hyb.base.principals bs.tr.mst.hyb.base.spkBundles bundle && prov.2.2)
      set secrets := buildSecrets (P.x25519 uEntry.secIKA0 bundle.spkB)
        (P.x25519 ekASk bundle.ikB) (P.x25519 ekASk bundle.spkB)
        (bundle.opkB?.map (fun (_, opkPk) => P.x25519 ekASk opkPk)) ss
      set msgPlain := if isFresh then (if bs.tr.mst.hyb.base.secb then m1 else m0) else m0
      have hSpqrSome : ∀ pqrKey, ∃ pqrStA spqrSalt? pqMsg,
          P.spqrInitSend pqrKey spqrCoins = some (pqrStA, spqrSalt?, pqMsg) := fun pqrKey => by
        have hS := hP.toWellFormedPrimitivesδ.spqrInitSend_some pqrKey spqrCoins
        cases hP0 : P.spqrInitSend pqrKey spqrCoins with
        | none => rw [hP0] at hS; cases hS
        | some triple => rcases triple with ⟨a, b0, c⟩; exact ⟨a, b0, c, rfl⟩
      have hExtract : ∃ drKey roCache' rk1 ck1_0 rootRoCache' mkSeed ck1_1 pqrStA spqrSalt? pqRatchetMsg mk,
          (if isIdealSend = true then roCache' = bs.tr.mst.hyb.base.roCache
           else (drKey, roCache') ∈ support (evalHkdfOrRo true P bs.tr.mst.hyb.base.roCache secrets)) ∧
          P.spqrInitSend drKey.pqrKey spqrCoins = some (pqrStA, spqrSalt?, pqRatchetMsg) ∧
          x = (let ad := firstMsgAD uEntry.ikAPk bundle.ikB (P.x25519Base ephASk) pqRatchetMsg
               let (resp, mst') := finishAuthM5Send P sid uEntry
                 (findHonestPrincipal P bs.tr.mst.hyb.base.principals bundle.ikB)
                 isFresh isIdealSend bundle m0 m1 ekASk (P.x25519Base ekASk) ss kemCt
                 ephASk (P.x25519Base ephASk) prov.1 prov.2.1 prov.2.2
                 drKey rk1 ck1_0 mkSeed ck1_1 spqrSalt? pqRatchetMsg mk ad (P.aeadEnc mk ad msgPlain) msgPlain
                 roCache' rootRoCache' bs.tr.mst
               (resp, { bs with
                 tr := { bs.tr with
                   mst := mst',
                   sendRecs := if isIdealSend then bs.tr.sendRecs else (u.val, bundle.spkB) :: bs.tr.sendRecs },
                 nonB2RootKeys := if isIdealSend then bs.nonB2RootKeys else drKey.rootKey :: bs.nonB2RootKeys })) := by
        by_cases hId : isIdealSend = true
        · simp only [hId, ↓reduceIte, pure_bind, MonadAttach.mem_support_bind] at hRest ⊢
          rcases hRest with ⟨drKey, _, rk1, _, ck1_0, _, mkSeed, _, ck1_1, _, hRest⟩
          rcases hSpqrSome drKey.pqrKey with ⟨pqrStA, spqrSalt?, pqRatchetMsg, hSpqrEq⟩
          rw [hSpqrEq] at hRest; dsimp only at hRest
          simp only [MonadAttach.mem_support_bind, mem_support_pure_iff] at hRest
          rcases hRest with ⟨mk, _, hPure⟩
          exact ⟨drKey, bs.tr.mst.hyb.base.roCache, rk1, ck1_0, bs.tr.mst.hyb.base.rootRoCache,
            mkSeed, ck1_1, pqrStA, spqrSalt?, pqRatchetMsg, mk, rfl, hSpqrEq, hPure⟩
        · have hIdF : isIdealSend = false := Bool.eq_false_iff.mpr hId
          simp only [hIdF, Bool.false_eq_true, ↓reduceIte, pure_bind, MonadAttach.mem_support_bind] at hRest ⊢
          rcases hRest with ⟨⟨drKey, roCache'⟩, hDrSup, ⟨⟨rk1, ck1_0⟩, rootRoCache'⟩, _, hRest⟩
          rcases hSpqrSome drKey.pqrKey with ⟨pqrStA, spqrSalt?, pqRatchetMsg, hSpqrEq⟩
          rw [hSpqrEq] at hRest; dsimp only at hRest; rw [mem_support_pure_iff] at hRest
          exact ⟨drKey, roCache', rk1, ck1_0, rootRoCache', P.chainKdfSeed ck1_0, P.chainKdfNext ck1_0,
            pqrStA, spqrSalt?, pqRatchetMsg, P.deriveMsgKeys (P.chainKdfSeed ck1_0) spqrSalt?,
            hDrSup, hSpqrEq, hRest⟩
      rcases hExtract with ⟨drKey, roCache', rk1, ck1_0, rootRoCache', mkSeed, ck1_1,
        pqrStA, spqrSalt?, pqRatchetMsg, mk, hDrInfo, _, hXEq⟩
      subst hXEq
      set ad := firstMsgAD uEntry.ikAPk bundle.ikB (P.x25519Base ephASk) pqRatchetMsg
      set sessEntry : AuthInitiatorEntry S := {
        sid := sid, peerIkPk := bundle.ikB, peerSpkPk := bundle.spkB,
        peerOpkPk? := bundle.opkB?.map Prod.snd, peerPqspkPk := bundle.pqspkB,
        spkHonest := prov.1, opkHonest := prov.2.1, pqspkHonest := prov.2.2,
        ekASk := ekASk, ephASk := ephASk, fresh := isFresh, challenged := isFresh && (m0 != m1) }
      set initRec : _root_.SignalPqxdh.Security.InitKemRecord S :=
        { sid := sid, pqspkPk := bundle.pqspkB, kemCt := kemCt, kemSs := ss }
      set s_ideal : IdealAuthSession S := {
        sid := sid, ikAPk := uEntry.ikAPk, peerIkPk := bundle.ikB, peerSpkPk := bundle.spkB,
        peerOpkPk? := bundle.opkB?.map Prod.snd, ekAPk := P.x25519Base ekASk,
        peerPqspkPk := bundle.pqspkB, kemCt := kemCt, ephAPk := P.x25519Base ephASk,
        spqrSalt? := spqrSalt?, pqRatchetMsg := pqRatchetMsg, ad := ad,
        aeadCt := P.aeadEnc mk ad msgPlain, msgPlain := msgPlain, drKey := drKey, rk1 := rk1,
        ck1_0 := ck1_0, mkSeed := mkSeed, ck1_1 := ck1_1, deriveMessageKeys := mk }
      set fin := finishAuthM5Send P sid uEntry
        (findHonestPrincipal P bs.tr.mst.hyb.base.principals bundle.ikB)
        isFresh isIdealSend bundle m0 m1 ekASk (P.x25519Base ekASk) ss kemCt
        ephASk (P.x25519Base ephASk) prov.1 prov.2.1 prov.2.2
        drKey rk1 ck1_0 mkSeed ck1_1 spqrSalt? pqRatchetMsg mk ad (P.aeadEnc mk ad msgPlain) msgPlain
        roCache' rootRoCache' bs.tr.mst
      have hFinBase :
          fin.2.hyb.base.principals = bs.tr.mst.hyb.base.principals ∧
          fin.2.hyb.base.spkBundles = bs.tr.mst.hyb.base.spkBundles ∧
          fin.2.hyb.base.opkEntries = bs.tr.mst.hyb.base.opkEntries ∧
          fin.2.hyb.base.advKeys = bs.tr.mst.hyb.base.advKeys ∧
          fin.2.hyb.base.sessions = sessEntry :: bs.tr.mst.hyb.base.sessions ∧
          fin.2.hyb.base.usedSendSessions = sid :: bs.tr.mst.hyb.base.usedSendSessions ∧
          fin.2.hyb.base.roCache = roCache' ∧
          fin.2.hyb.initKemRecs = initRec :: bs.tr.mst.hyb.initKemRecs ∧
          fin.2.hyb.recvKemRecs = bs.tr.mst.hyb.recvKemRecs ∧
          fin.2.hyb.idealSessions =
            (if isIdealSend then s_ideal :: bs.tr.mst.hyb.idealSessions else bs.tr.mst.hyb.idealSessions) := by
        dsimp only [fin]; unfold finishAuthM5Send
        cases findHonestPrincipal P bs.tr.mst.hyb.base.principals bundle.ikB <;>
          cases hOpk : bundle.opkB? <;>
          simp only [hOpk, s_ideal, sessEntry, initRec] <;>
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      rcases hFinBase with ⟨hPrinEq, hSpkEq, hOpkEq, hAdvEq, hSessEq, hUsedEq, hRoEq,
        hInitEq, hRecvEq, hIdealEq⟩
      set bs' : AuthM5B2TraceState S :=
        { bs with
          tr := { bs.tr with
            mst := fin.2,
            sendRecs := if isIdealSend then bs.tr.sendRecs else (u.val, bundle.spkB) :: bs.tr.sendRecs },
          nonB2RootKeys := if isIdealSend then bs.nonB2RootKeys else drKey.rootKey :: bs.nonB2RootKeys }
      have hSubHyb : AuthHybridTraceSub bs.tr.mst.hyb bs'.tr.mst.hyb :=
        ⟨⟨by rw [hPrinEq], by rw [hSpkEq], by rw [hOpkEq], by rw [hAdvEq],
          by rw [hSessEq]; exact List.sublist_cons_self _ _⟩,
         by rw [hInitEq]; exact List.sublist_cons_self _ _, by rw [hRecvEq],
         by rw [hIdealEq]; split_ifs; exact List.sublist_cons_self _ _; exact List.Sublist.refl _⟩
      have hSendSub : bs.tr.sendRecs.Sublist bs'.tr.sendRecs := by
        dsimp [bs']; split_ifs; exact List.Sublist.refl _; exact List.sublist_cons_self _ _
      have hNonB2Sub : bs.nonB2RootKeys.Sublist bs'.nonB2RootKeys := by
        dsimp [bs']; split_ifs; exact List.Sublist.refl _; exact List.sublist_cons_self _ _
      have hValidPeer := koskBundleOk_imp_validPeerKeys P bs.tr.mst.hyb.base hInv.validKS.1 bundle hKosk
      have hValidKS' : ValidAuthKeyStoresFull S P bs'.tr.mst.hyb.base := by
        rcases hInv.validKS with ⟨hKS, hVSI, hUsed⟩
        refine ⟨⟨by rw [hPrinEq]; exact hKS.1, by rw [hSpkEq]; exact hKS.2.1,
          by rw [hOpkEq]; exact hKS.2.2.1, by rw [hPrinEq]; exact hKS.2.2.2.1,
          by rw [hSpkEq, hPrinEq]; exact hKS.2.2.2.2.1,
          by rw [hOpkEq]; exact hKS.2.2.2.2.2.1, by rw [hAdvEq]; exact hKS.2.2.2.2.2.2⟩, ?_, ?_⟩
        · unfold sessPksAuth; rw [hSessEq, List.map_cons, List.map_cons]; dsimp only
          refine (validSessionIds_cons S sid ((sessPksAuth S P bs.tr.mst.hyb.base).map Prod.fst)
            (by rcases hSendSid with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> trivial) hVSI ?_).1
          rw [← hUsed]; apply List.any_eq_false.mpr; intro s0 hs0 hEq
          have hC : bs.tr.mst.hyb.base.usedSendSessions.contains sid = true :=
            List.contains_iff_mem.mpr (beq_iff_eq.mp hEq ▸ hs0)
          rw [h2F] at hC; cases hC
        · unfold sessPksAuth; rw [hUsedEq, hSessEq, List.map_cons, List.map_cons]; dsimp only; rw [hUsed]; rfl
      have hViNew : ValidIdealAuthSession S P bs'.tr.mst.hyb s_ideal sessEntry u.val uEntry
          kemCoins ss initRec :=
        ⟨by rw [hSessEq]; exact List.mem_cons_self .., rfl, length_of_mem_support_sampleScalar32 hek,
         rfl, rfl, rfl, rfl, rfl, by rw [hPrinEq]; exact huMem0,
         by rcases hSendSid with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl, rfl, hEnc,
         by rw [hInitEq]; exact List.mem_cons_self .., rfl, rfl, rfl,
         hValidPeer.1, hValidPeer.2.1, hValidPeer.2.2⟩
      have hSpkRegNew : (isGameSpk P bs'.tr.mst.hyb.base.spkBundles sessEntry.peerSpkPk ||
          isAdvRegistered P bs'.tr.mst.hyb.base.advKeys sessEntry.peerSpkPk) = true := by
        rw [hSpkEq, hAdvEq]; unfold koskBundleOk at hKosk
        exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hKosk).1).2
      have hSendRecsLen' : bs'.tr.sendRecs.length + remS ≤ S.N_send_tot := by
        dsimp [bs']; split_ifs <;> (have := hInv.sendRecsLen; (try rw [List.length_cons]); omega)
      have hMonoDh : badAuthM5Dh1StrongLatched P b.q_total bs.tr = true →
          badAuthM5Dh1StrongLatched P b.q_total bs'.tr = true :=
        badDh1_mono_of_nonCorrupt_inv hP hInv hValidKS' hSubHyb.base_sub
          (by rw [hAdvEq]; have := hInv.advKeyLen; omega) (by dsimp [bs']; have := hInv.advRoLen; omega)
          (by omega) (by dsimp [bs']; have := hInv.respRecsLen; omega)
          (hSendSub := hSendSub) (hPrinSub := by rw [hPrinEq])
      have hMonoB2 : ∀ slot, badRootHitB2FromSrc slot bs = true → badRootHitB2FromSrc slot bs' = true :=
        fun slot => badRootHitB2FromSrc_mono_nonCorrupt slot hPrinEq hNonB2Sub (List.Sublist.refl _) (List.Sublist.refl _)
      have hAb := isAuthG3Abort_mono_of_extends P (authHybridExtends_of_traceSub P hSubHyb)
      refine ⟨{
        validKS := hValidKS'
        validIdeal := fun s0 hs0 => by
          have hOld : s0 ∈ bs.tr.mst.hyb.idealSessions →
              ∃ se u0 uE0 kc ss0 iR,
                ValidIdealAuthSession S P bs'.tr.mst.hyb s0 se u0 uE0 kc ss0 iR ∧
                (isGameSpk P bs'.tr.mst.hyb.base.spkBundles se.peerSpkPk ||
                  isAdvRegistered P bs'.tr.mst.hyb.base.advKeys se.peerSpkPk) = true := fun hM => by
            rcases hInv.validIdeal s0 hM with ⟨se, u0, uE0, kc, ss0, iR, hVi0, hSpk0⟩
            rcases validIdealAuthSession_of_traceSub P hSubHyb hVi0 with ⟨uE1, _, _, hVi1⟩
            exact ⟨se, u0, uE1, kc, ss0, iR, hVi1,
              isGameSpk_or_isAdvRegistered_mono_of_traceSub P hSubHyb.base_sub _ hSpk0⟩
          rw [hIdealEq] at hs0; split_ifs at hs0
          · rcases List.mem_cons.mp hs0 with rfl | hTl
            · exact ⟨sessEntry, u.val, uEntry, kemCoins, ss, initRec, hViNew, hSpkRegNew⟩
            · exact hOld hTl
          · exact hOld hs0
        advRoLen := by dsimp [bs']; have := hInv.advRoLen; omega
        advKeyLen := by rw [hAdvEq]; have := hInv.advKeyLen; omega
        sendRecsLen := hSendRecsLen'
        respRecsLen := hInv.respRecsLen
        recvCountLe := hInv.recvCountLe
        nonB2Len := by dsimp [bs']; split_ifs <;> (have := hInv.nonB2Len; (try rw [List.length_cons]); omega)
        sendRecsSenders := fun rec hrec => by
          rw [hPrinEq]; dsimp [bs'] at hrec; split_ifs at hrec
          · exact hInv.sendRecsSenders rec hrec
          · rcases List.mem_cons.mp hrec with rfl | hTl
            · exact ⟨uEntry, huMem0⟩
            · exact hInv.sendRecsSenders rec hTl
        validB2Srcs := fun sr hsr => validB2SrcRec_of_traceSub P hSubHyb (List.Sublist.refl _) (Nat.le_refl _) (hInv.validB2Srcs sr hsr)
        b2SrcNodup := hInv.b2SrcNodup
        b2LatchedLt := hInv.b2LatchedLt
        roOrigin := fun sec dk hF => by
          have hOld := fun h => roOrigin_lift_old (bs' := bs') (sec := sec) (dk := dk) P hInv.roOrigin hSubHyb h
            (hSndSub := hSendSub) (hCorrMono := fun _ p hm hc => ⟨p, by rw [hPrinEq]; exact hm, rfl, hc⟩)
          rw [hRoEq] at hF
          by_cases hId : isIdealSend = true
          · simp only [hId, ↓reduceIte] at hDrInfo; rw [hDrInfo] at hF; exact hOld hF
          · have hIdF : isIdealSend = false := Bool.eq_false_iff.mpr hId
            simp only [hId] at hDrInfo
            unfold evalHkdfOrRo at hDrInfo; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hDrInfo
            cases hOldF : bs.tr.mst.hyb.base.roCache.find? (fun (inp, _) => inp == secrets) with
            | some _ =>
              rw [hOldF, mem_support_pure_iff] at hDrInfo; injection hDrInfo with _ hRoC; subst hRoC
              exact hOld hF
            | none =>
              rw [hOldF, MonadAttach.mem_support_bind] at hDrInfo
              rcases hDrInfo with ⟨_, _, hEq⟩; rw [mem_support_pure_iff] at hEq
              injection hEq with _ hRoC; subst hRoC
              rw [List.find?_cons] at hF; dsimp only at hF
              cases hBeq : (secrets == sec)
              · rw [hBeq] at hF; exact hOld hF
              · have hSecEq := beq_iff_eq.mp hBeq; subst hSecEq
                refine Or.inr (Or.inl ⟨bs.tr.mst.hyb.base, u, uEntry, uEntry, bundle, kemCoins, ss,
                  sessEntry, s_ideal, initRec, hInv.validKS.1, hSubHyb.base_sub, hFU, rfl, ?_,
                  rfl, rfl, rfl, hViNew, ?_, by dsimp [bs']; simp [hIdF], hIdF⟩)
                · unfold koskBundleOk at hKosk; exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hKosk).1).2
                · unfold idealSessionSecrets; dsimp only [s_ideal, sessEntry, secrets]; rw [Option.map_map]; rfl
        hitSound := fun hNE => by
          rcases hInv.hitSound hNE with hA | hD | ⟨sr, hsr, hH⟩
          · exact Or.inl (hAb hA)
          · exact Or.inr (Or.inl (hMonoDh hD))
          · exact Or.inr (Or.inr ⟨sr, hsr, hMonoB2 sr.srcSlot hH⟩) },
        hSubHyb, hNonB2Sub, List.Sublist.refl _, List.Sublist.refl _, hAb, hMonoDh, hMonoB2⟩

/-! ### Step preservation for `recv` -/

private theorem authM5B2RecvSched_preserves_inv {S : Setup} (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (lazyB2 : Bool) (targetSrc : Option ℕ)
    (sampRk : ProbComp Bytes) (remT remRR remS remR : ℕ)
    (bs : AuthM5B2TraceState S) (hInv : AuthM5B2RunInv S b P (remT + 1) remRR remS (remR + 1) bs)
    (k : Fin S.N_id) (j : Fin S.N_recv) (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry)
    (opkPk? dh4? : Option Bytes) (ss : Bytes) (msg : PreKeyMsg)
    (rKem : _root_.SignalPqxdh.Security.RecvKemRecord)
    (hKosk : koskSenderOk P bs.tr.mst.hyb.base.principals bs.tr.mst.hyb.base.advKeys msg.hdr.ikAPk = true)
    (hValidResp : ValidAuthRespHandshake S P
      { bs.tr.mst.hyb with recvKemRecs := rKem :: bs.tr.mst.hyb.recvKemRecs }
      k j kEntry bEntry opkPk? dh4? ss rKem msg.hdr)
    (hIkLen : msg.hdr.ikAPk.length = 32)
    (finMst : AuthM5RecvScheduleRes S → AuthM5State S)
    (hFinSub : ∀ res, AuthHybridTraceSub
        { bs.tr.mst.hyb with recvKemRecs := rKem :: bs.tr.mst.hyb.recvKemRecs } (finMst res).hyb ∧
      (finMst res).hyb.base.principals = bs.tr.mst.hyb.base.principals ∧
      (finMst res).hyb.base.spkBundles = bs.tr.mst.hyb.base.spkBundles ∧
      (finMst res).hyb.base.advKeys = bs.tr.mst.hyb.base.advKeys ∧
      (finMst res).hyb.base.roCache = res.2.1 ∧
      (finMst res).hyb.idealSessions = bs.tr.mst.hyb.idealSessions ∧
      ValidAuthKeyStoresFull S P (finMst res).hyb.base)
    {schedRes : AuthM5B2RecvSchedRes S}
    (hSup : schedRes ∈ support (evalAuthM5B2RecvSchedule lazyB2 targetSrc sampRk P
      { bs with tr := { bs.tr with mst := { bs.tr.mst with hyb :=
          { bs.tr.mst.hyb with recvKemRecs := rKem :: bs.tr.mst.hyb.recvKemRecs } } } }
      k.val j.val kEntry bEntry opkPk?
      (recvHandshakeSecrets P kEntry bEntry dh4? ss msg.hdr) msg)) :
    let rRec : AuthRespRecord := { bKey := (k.val, j.val), ikAPk := msg.hdr.ikAPk, ekAPk := msg.hdr.ekAPk }
    AuthM5B2StepPost b P remT remRR remS remR bs
      { tr := { bs.tr with mst := finMst schedRes.1, respRecs := rRec :: bs.tr.respRecs }
        recvCount := bs.recvCount + 1
        nonB2RootKeys := schedRes.2.1
        b2SrcRecs := schedRes.2.2.1
        b2RootHitAtRec := schedRes.2.2.2
        b2SrcHitLatched := bs.b2SrcHitLatched } := by
  dsimp only
  set secrets := recvHandshakeSecrets P kEntry bEntry dh4? ss msg.hdr
  set rRec : AuthRespRecord := { bKey := (k.val, j.val), ikAPk := msg.hdr.ikAPk, ekAPk := msg.hdr.ekAPk }
  set bs' : AuthM5B2TraceState S := {
    tr := { bs.tr with mst := finMst schedRes.1, respRecs := rRec :: bs.tr.respRecs }
    recvCount := bs.recvCount + 1
    nonB2RootKeys := schedRes.2.1
    b2SrcRecs := schedRes.2.2.1
    b2RootHitAtRec := schedRes.2.2.2
    b2SrcHitLatched := bs.b2SrcHitLatched }
  rcases hFinSub schedRes.1 with ⟨hSubDec, hPrinEq, hSpkEq, hAdvEq, hRoEq, hIdealEq, hValidKS'⟩
  have hSubHyb : AuthHybridTraceSub bs.tr.mst.hyb bs'.tr.mst.hyb :=
    ⟨hSubDec.base_sub, hSubDec.initRecs_sub, (List.sublist_cons_self _ _).trans hSubDec.recvRecs_sub,
     hSubDec.idealSessions_sub⟩
  have hRespSub : bs.tr.respRecs.Sublist bs'.tr.respRecs := List.sublist_cons_self _ _
  have hDh1Sec : FgGapDh.extractDh1 secrets = P.x25519 bEntry.spkSk msg.hdr.ikAPk := by
    unfold secrets recvHandshakeSecrets
    exact extractDh1_buildSecrets (hP.toWellFormedPrimitivesδ.x25519_len bEntry.spkSk msg.hdr.ikAPk)
  have hAb := isAuthG3Abort_mono_of_extends P (authHybridExtends_of_traceSub P hSubHyb)
  have hMonoDh : badAuthM5Dh1StrongLatched P b.q_total bs.tr = true →
      badAuthM5Dh1StrongLatched P b.q_total bs'.tr = true :=
    badDh1_mono_of_nonCorrupt_inv hP hInv hValidKS' hSubHyb.base_sub
      (by rw [hAdvEq]; have := hInv.advKeyLen; omega) (by dsimp [bs']; have := hInv.advRoLen; omega)
      (by dsimp [bs']; have := hInv.sendRecsLen; omega)
      (by dsimp [bs']; have := hInv.respRecsLen; omega)
      (hRespSub := hRespSub) (hPrinSub := by rw [hPrinEq])
  have hLiftOldRo : ∀ sec dk,
      bs.tr.mst.hyb.base.roCache.find? (fun (s, _) => s == sec) = some (sec, dk) →
      bs.b2SrcRecs.Sublist bs'.b2SrcRecs →
      sec ∈ bs'.tr.advRoLog ∨ AuthM5SendRoOrigin S P bs' sec ∨ AuthM5NonB2RespOrigin S P bs' sec ∨
      (∃ sr ∈ bs'.b2SrcRecs, sr.secrets = sec ∧ sr.rkStar = dk.rootKey) := fun sec dk hF hSrcSub =>
    roOrigin_lift_old (bs' := bs') P hInv.roOrigin hSubHyb hF (hRspSub := hRespSub) (hSrcSub := hSrcSub)
      (hCorrMono := fun _ p hm hc => ⟨p, by rw [hPrinEq]; exact hm, rfl, hc⟩)
  have hLiftOldHit : bs.nonB2RootKeys.Sublist bs'.nonB2RootKeys → bs.b2SrcRecs.Sublist bs'.b2SrcRecs →
      (!bs.b2RootHitAtRec.isEmpty) = true →
      isAuthG3Abort P bs'.tr.mst.hyb = true ∨ badAuthM5Dh1StrongLatched P b.q_total bs'.tr = true ∨
      ∃ sr ∈ bs'.b2SrcRecs, badRootHitB2FromSrc sr.srcSlot bs' = true := fun hNBSub hSrcSub hNE => by
    rcases hInv.hitSound hNE with hA | hD | ⟨sr, hsr, hH⟩
    · exact Or.inl (hAb hA)
    · exact Or.inr (Or.inl (hMonoDh hD))
    · exact Or.inr (Or.inr ⟨sr, hSrcSub.subset hsr,
        badRootHitB2FromSrc_mono_nonCorrupt sr.srcSlot hPrinEq hNBSub hSrcSub (List.Sublist.refl _) hH⟩)
  have hFinish :
      bs.nonB2RootKeys.Sublist bs'.nonB2RootKeys →
      bs'.nonB2RootKeys.length ≤ bs.nonB2RootKeys.length + 1 →
      bs.b2SrcRecs.Sublist bs'.b2SrcRecs →
      (∀ sr ∈ bs'.b2SrcRecs, ValidB2SrcRec S P bs' sr) →
      (bs'.b2SrcRecs.map AuthM5B2SrcRec.srcSlot).Nodup →
      AuthM5B2RoOriginInv S P bs' →
      ((!bs'.b2RootHitAtRec.isEmpty) = true →
        isAuthG3Abort P bs'.tr.mst.hyb = true ∨ badAuthM5Dh1StrongLatched P b.q_total bs'.tr = true ∨
        ∃ sr ∈ bs'.b2SrcRecs, badRootHitB2FromSrc sr.srcSlot bs' = true) →
      AuthM5B2StepPost b P remT remRR remS remR bs bs' := fun hNBSub hNBLen hSrcSub hVSrcs hNodup hRoO hHitS =>
    ⟨{ validKS := hValidKS'
       validIdeal := validAllIdealAuthSessions_of_traceSub P hSubHyb hIdealEq hInv.validIdeal
       advRoLen := by dsimp [bs']; have := hInv.advRoLen; omega
       advKeyLen := by rw [hAdvEq]; have := hInv.advKeyLen; omega
       sendRecsLen := hInv.sendRecsLen
       respRecsLen := by dsimp [bs']; have := hInv.respRecsLen; omega
       recvCountLe := by dsimp [bs']; have := hInv.recvCountLe; omega
       nonB2Len := by have := hInv.nonB2Len; omega
       sendRecsSenders := fun rec hr => by rw [hPrinEq]; exact hInv.sendRecsSenders rec hr
       validB2Srcs := hVSrcs
       b2SrcNodup := hNodup
       b2LatchedLt := fun s hs => Nat.lt_succ_of_lt (hInv.b2LatchedLt s hs)
       roOrigin := hRoO
       hitSound := hHitS },
     hSubHyb, hNBSub, hSrcSub, List.Sublist.refl _, hAb, hMonoDh,
     fun slot => badRootHitB2FromSrc_mono_nonCorrupt slot hPrinEq hNBSub hSrcSub (List.Sublist.refl _)⟩
  unfold evalAuthM5B2RecvSchedule at hSup; dsimp only at hSup
  cases hMatch : bs.tr.mst.hyb.idealSessions.find?
      (matchIdealAuthHandshake P kEntry.ikAPk bEntry.spkPk opkPk? bEntry.pqspkPk msg.hdr) with
  | some s =>
    rw [hMatch] at hSup; dsimp only at hSup
    have hSame : schedRes.1.2.1 = bs.tr.mst.hyb.base.roCache ∧
        schedRes.2.1 = bs.nonB2RootKeys ∧ schedRes.2.2.1 = bs.b2SrcRecs ∧
        schedRes.2.2.2 = bs.b2RootHitAtRec := by
      split_ifs at hSup
      · rw [mem_support_pure_iff] at hSup; subst hSup; exact ⟨rfl, rfl, rfl, rfl⟩
      · simp only [MonadAttach.mem_support_bind, mem_support_pure_iff] at hSup
        rcases hSup with ⟨_, _, rfl⟩; exact ⟨rfl, rfl, rfl, rfl⟩
    rcases hSame with ⟨hRoS, hNbS, hSrcS, hHitS⟩
    refine hFinish (by dsimp [bs']; rw [hNbS]) (by dsimp [bs']; rw [hNbS]; omega)
      (by dsimp [bs']; rw [hSrcS])
      (fun sr hsr => validB2SrcRec_of_traceSub P hSubHyb hRespSub (Nat.le_succ _)
        (hInv.validB2Srcs sr (by dsimp [bs'] at hsr; rw [hSrcS] at hsr; exact hsr)))
      (by dsimp [bs']; rw [hSrcS]; exact hInv.b2SrcNodup)
      (fun sec dk hF => by rw [hRoEq, hRoS] at hF; exact hLiftOldRo sec dk hF (by dsimp [bs']; rw [hSrcS]))
      (fun hNE => hLiftOldHit (by dsimp [bs']; rw [hNbS]) (by dsimp [bs']; rw [hSrcS])
        (by dsimp [bs'] at hNE; rw [hHitS] at hNE; exact hNE))
  | none =>
    rw [hMatch] at hSup; dsimp only at hSup
    cases hB2 : (findHonestPrincipal P bs.tr.mst.hyb.base.principals msg.hdr.ikAPk).bind
        (fun (sIdx, sEntry) => if !sEntry.corrupted then some sIdx else none) with
    | none =>
      rw [hB2] at hSup; unfold evalAuthM5B2RecvNonB2 at hSup
      simp only [MonadAttach.mem_support_bind, mem_support_pure_iff] at hSup
      rcases hSup with ⟨⟨dk, roC⟩, hHkdf, ⟨⟨_, _⟩, _⟩, _, rfl⟩
      have hSenderCase :
          (∃ sk_a pk_a, (sk_a, pk_a) ∈ bs.tr.mst.hyb.base.advKeys ∧ P.pow8 msg.hdr.ikAPk = P.pow8 pk_a) ∨
          (∃ u_p pE, (u_p, pE) ∈ bs.tr.mst.hyb.base.principals ∧
            P.pow8 msg.hdr.ikAPk = P.pow8 pE.ikAPk ∧ pE.corrupted = true) := by
        cases hFP : findHonestPrincipal P bs.tr.mst.hyb.base.principals msg.hdr.ikAPk with
        | none =>
          unfold koskSenderOk at hKosk
          rcases Bool.or_eq_true_iff.mp hKosk with hHon | hAdv
          · exfalso; unfold isGameIdKey at hHon; rw [hFP] at hHon; cases hHon
          · rcases List.any_eq_true.mp hAdv with ⟨⟨sk_a, pk_a⟩, hM, hP'⟩
            exact Or.inl ⟨sk_a, pk_a, hM, beq_iff_eq.mp hP'⟩
        | some sp =>
          rcases sp with ⟨sIdx, sEntry⟩; rw [hFP] at hB2; dsimp only [Option.bind_some] at hB2
          have hCorr : sEntry.corrupted = true := by cases hC : sEntry.corrupted <;> simp_all
          have hFP' : bs.tr.mst.hyb.base.principals.find?
              (fun (_, e) => P.pow8 msg.hdr.ikAPk == P.pow8 e.ikAPk) = some (sIdx, sEntry) := hFP
          exact Or.inr ⟨sIdx, sEntry, List.mem_of_find?_eq_some hFP',
            beq_iff_eq.mp (List.find?_some (p := fun (x : Nat × PrincipalEntry) =>
              P.pow8 msg.hdr.ikAPk == P.pow8 x.2.ikAPk) hFP'), hCorr⟩
      refine hFinish (List.sublist_cons_self _ _) (by dsimp [bs']; simp) (List.Sublist.refl _)
        (fun sr hsr => validB2SrcRec_of_traceSub P hSubHyb hRespSub (Nat.le_succ _) (hInv.validB2Srcs sr hsr))
        hInv.b2SrcNodup (fun sec dk0 hF => by
          rw [hRoEq] at hF; unfold evalHkdfOrRo at hHkdf
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hHkdf
          cases hOld : bs.tr.mst.hyb.base.roCache.find? (fun (inp, _) => inp == secrets) with
          | some _ =>
            rw [hOld, mem_support_pure_iff] at hHkdf; injection hHkdf with _ hEqC; subst hEqC
            exact hLiftOldRo sec dk0 hF (List.Sublist.refl _)
          | none =>
            rw [hOld, MonadAttach.mem_support_bind] at hHkdf
            rcases hHkdf with ⟨_, _, hEq⟩; rw [mem_support_pure_iff] at hEq
            injection hEq with _ hEqC; subst hEqC; rw [List.find?_cons] at hF; dsimp only at hF
            cases hBeq : (secrets == sec)
            · rw [hBeq] at hF; exact hLiftOldRo sec dk0 hF (List.Sublist.refl _)
            · have hSecEq := beq_iff_eq.mp hBeq; subst hSecEq
              refine Or.inr (Or.inr (Or.inl ⟨rRec, bEntry, List.mem_cons_self ..,
                by rw [hSpkEq]; exact hValidResp.2.1, hIkLen, hDh1Sec, ?_⟩))
              rcases hSenderCase with ⟨sk_a, pk_a, hAdv, hPow⟩ | ⟨u_p, pE, hpMem, hPow, hCorr⟩
              · exact Or.inl ⟨sk_a, pk_a, by rw [hAdvEq]; exact hAdv, hPow⟩
              · exact Or.inr ⟨u_p, pE, by rw [hPrinEq]; exact hpMem, hPow, hCorr⟩)
        (fun hNE => hLiftOldHit (List.sublist_cons_self _ _) (List.Sublist.refl _) hNE)
    | some sIdx =>
      rw [hB2] at hSup; dsimp only at hSup
      cases hFP : findHonestPrincipal P bs.tr.mst.hyb.base.principals msg.hdr.ikAPk with
      | none => rw [hFP] at hB2; cases hB2
      | some spH =>
        rcases spH with ⟨sIdx0, sEntry⟩; rw [hFP] at hB2; dsimp only [Option.bind_some] at hB2
        have ⟨hNC, hIdxEq⟩ : (!sEntry.corrupted) = true ∧ sIdx0 = sIdx := by
          cases hC : sEntry.corrupted <;> simp_all
        subst hIdxEq
        have hFP' : bs.tr.mst.hyb.base.principals.find?
            (fun (_, e) => P.pow8 msg.hdr.ikAPk == P.pow8 e.ikAPk) = some (sIdx0, sEntry) := hFP
        have hsMem := List.mem_of_find?_eq_some hFP'
        have hPowS : P.pow8 msg.hdr.ikAPk = P.pow8 sEntry.ikAPk :=
          beq_iff_eq.mp (List.find?_some (p := fun (x : Nat × PrincipalEntry) =>
            P.pow8 msg.hdr.ikAPk == P.pow8 x.2.ikAPk) hFP')
        let mkOut (dk : DRKey) (roC : List (Bytes × DRKey)) (wasMiss : Bool)
            (rrc : List ((Bytes × Bytes) × (Bytes × Bytes))) : AuthM5B2RecvSchedRes S :=
          ((none, roC, rrc, bs.tr.mst.idealRootCache, bs.tr.mst.mkSaltCache), bs.nonB2RootKeys,
            (if wasMiss then
              { srcSlot := bs.recvCount, uIdx := sIdx0, bKey := (k.val, j.val),
                secrets := secrets, rkStar := dk.rootKey } :: bs.b2SrcRecs
             else bs.b2SrcRecs),
            (if bs.nonB2RootKeys.contains dk.rootKey then bs.recvCount :: bs.b2RootHitAtRec else bs.b2RootHitAtRec))
        have hExtractB2 : ∃ dk roC wasMiss rrc,
            (if wasMiss then bs.tr.mst.hyb.base.roCache.find? (fun (inp, _) => inp == secrets) = none ∧
               roC = (secrets, dk) :: bs.tr.mst.hyb.base.roCache
             else bs.tr.mst.hyb.base.roCache.find? (fun (inp, _) => inp == secrets) = some (secrets, dk) ∧
               roC = bs.tr.mst.hyb.base.roCache) ∧ schedRes = mkOut dk roC wasMiss rrc := by
          have hTail : ∀ dk roC wasMiss,
              schedRes ∈ support ((if lazyB2 = true then pure bs.tr.mst.hyb.base.rootRoCache
                else evalRootKdfOrRo true P bs.tr.mst.hyb.base.rootRoCache dk.rootKey
                  (P.x25519 bEntry.spkSk msg.ephAPk) >>= fun p => pure p.2) >>= fun rrc =>
                pure (mkOut dk roC wasMiss rrc)) → ∃ rrc, schedRes = mkOut dk roC wasMiss rrc := by
            intro dk roC wasMiss hT
            cases lazyB2
            · simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind,
                MonadAttach.mem_support_bind, mem_support_pure_iff] at hT
              rcases hT with ⟨p, _, hEq⟩; exact ⟨p.2, hEq⟩
            · simp only [↓reduceIte, pure_bind, mem_support_pure_iff] at hT; exact ⟨_, hT⟩
          cases hRoFind : bs.tr.mst.hyb.base.roCache.find? (fun (inp, _) => inp == secrets) with
          | some p0 =>
            rcases p0 with ⟨sec0, dk0⟩
            have hSec0Eq : sec0 = secrets :=
              beq_iff_eq.mp (List.find?_some (p := fun (x : Bytes × DRKey) => x.1 == secrets) hRoFind)
            subst hSec0Eq; rw [hRoFind] at hSup; dsimp only at hSup; rw [pure_bind] at hSup
            rcases hTail dk0 bs.tr.mst.hyb.base.roCache false
              (by cases lazyB2 <;> simpa only [↓reduceIte, Bool.false_eq_true, bind_assoc, pure_bind, mkOut] using hSup)
              with ⟨rrc, hEq⟩
            exact ⟨dk0, bs.tr.mst.hyb.base.roCache, false, rrc, ⟨rfl, rfl⟩, hEq⟩
          | none =>
            rw [hRoFind] at hSup; dsimp only at hSup
            have hMiss : ∃ dk0, schedRes ∈ support ((if lazyB2 = true then pure bs.tr.mst.hyb.base.rootRoCache
                else evalRootKdfOrRo true P bs.tr.mst.hyb.base.rootRoCache dk0.rootKey
                  (P.x25519 bEntry.spkSk msg.ephAPk) >>= fun p => pure p.2) >>= fun rrc =>
                pure (mkOut dk0 ((secrets, dk0) :: bs.tr.mst.hyb.base.roCache) true rrc)) := by
              by_cases hTgt : (targetSrc == some bs.recvCount) = true
              · simp only [hTgt, ↓reduceIte, pure_bind, MonadAttach.mem_support_bind] at hSup
                rcases hSup with ⟨rk, _, ck, _, pk, _, hSup⟩
                exact ⟨{ rootKey := rk, chainKey := ck, pqrKey := pk },
                  by cases lazyB2 <;> simpa only [↓reduceIte, Bool.false_eq_true, bind_assoc, pure_bind, mkOut] using hSup⟩
              · simp only [Bool.eq_false_iff.mpr hTgt, Bool.false_eq_true, ↓reduceIte, pure_bind,
                  MonadAttach.mem_support_bind] at hSup
                rcases hSup with ⟨dk0, _, hSup⟩
                exact ⟨dk0, by cases lazyB2 <;> simpa only [↓reduceIte, Bool.false_eq_true, bind_assoc, pure_bind, mkOut] using hSup⟩
            rcases hMiss with ⟨dk0, hM⟩; rcases hTail dk0 _ true hM with ⟨rrc, hEq⟩
            exact ⟨dk0, _, true, rrc, ⟨rfl, rfl⟩, hEq⟩
        rcases hExtractB2 with ⟨dk, roC, wasMiss, rrc, hRoInfo, hSchedEq⟩
        dsimp only [mkOut] at hSchedEq; subst hSchedEq
        set srcRec : AuthM5B2SrcRec :=
          { srcSlot := bs.recvCount, uIdx := sIdx0, bKey := (k.val, j.val),
            secrets := secrets, rkStar := dk.rootKey }
        have hSrcSub : bs.b2SrcRecs.Sublist bs'.b2SrcRecs := by
          dsimp [bs']; split_ifs; exact List.sublist_cons_self _ _; exact List.Sublist.refl _
        have hVSrcs' : ∀ sr ∈ bs'.b2SrcRecs, ValidB2SrcRec S P bs' sr := fun sr hsr => by
          dsimp [bs'] at hsr; split_ifs at hsr
          · rcases List.mem_cons.mp hsr with rfl | hTl
            · rcases validAuthRespHandshake_of_traceSub P hSubDec hValidResp with ⟨kE', hkSec, _, hr'⟩
              exact ⟨Nat.lt_succ_self _, sEntry, k, j, kE', bEntry, opkPk?, dh4?, ss, rKem,
                msg.hdr, rRec, rfl, by rw [hPrinEq]; exact hsMem, hPowS, hr',
                by dsimp only [secrets, recvHandshakeSecrets]; rw [hkSec],
                List.mem_cons_self .., rfl, rfl, rfl, hIkLen⟩
            · exact validB2SrcRec_of_traceSub P hSubHyb hRespSub (Nat.le_succ _) (hInv.validB2Srcs sr hTl)
          · exact validB2SrcRec_of_traceSub P hSubHyb hRespSub (Nat.le_succ _) (hInv.validB2Srcs sr hsr)
        have hNodup' : (bs'.b2SrcRecs.map AuthM5B2SrcRec.srcSlot).Nodup := by
          dsimp [bs']; split_ifs
          · rw [List.map_cons, List.nodup_cons]
            refine ⟨fun hIn => ?_, hInv.b2SrcNodup⟩
            rcases List.mem_map.mp hIn with ⟨sr0, hsr0, hEqSlot⟩
            have := (hInv.validB2Srcs sr0 hsr0).1; dsimp [srcRec] at hEqSlot; omega
          · exact hInv.b2SrcNodup
        cases wasMiss with
        | true =>
          rcases hRoInfo with ⟨_, rfl⟩
          refine hFinish (List.Sublist.refl _) (by dsimp [bs']; omega) hSrcSub hVSrcs' hNodup'
            (fun sec dk1 hF => by
              rw [hRoEq, List.find?_cons] at hF; dsimp only at hF
              cases hBeq : (secrets == sec)
              · rw [hBeq] at hF; exact hLiftOldRo sec dk1 hF hSrcSub
              · rw [hBeq] at hF; injection hF with hP; injection hP with _ hDk1; subst hDk1
                have hSecEq := beq_iff_eq.mp hBeq; subst hSecEq
                exact Or.inr (Or.inr (Or.inr ⟨srcRec, by dsimp [bs']; exact List.mem_cons_self .., rfl, rfl⟩)))
            (fun hNE => by
              dsimp [bs'] at hNE
              by_cases hC : bs.nonB2RootKeys.contains dk.rootKey = true
              · refine Or.inr (Or.inr ⟨srcRec, by dsimp [bs']; exact List.mem_cons_self .., ?_⟩)
                unfold badRootHitB2FromSrc
                refine Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr
                  ⟨srcRec, by dsimp [bs']; exact List.mem_cons_self .., ?_⟩))
                rw [find_principals_eq_some_of_mem hValidKS'.1.1 (by rw [hPrinEq]; exact hsMem)]
                simp [bs', srcRec, hNC, List.mem_of_elem_eq_true hC]
              · simp only [hC, Bool.false_eq_true, ↓reduceIte] at hNE
                exact hLiftOldHit (List.Sublist.refl _) hSrcSub hNE)
        | false =>
          rcases hRoInfo with ⟨hRoFind, rfl⟩
          refine hFinish (List.Sublist.refl _) (by dsimp [bs']; omega) hSrcSub hVSrcs' hNodup'
            (fun sec dk1 hF => by rw [hRoEq] at hF; exact hLiftOldRo sec dk1 hF hSrcSub)
            (fun hNE => by
              dsimp [bs'] at hNE
              by_cases hC : bs.nonB2RootKeys.contains dk.rootKey = true
              · rcases hInv.roOrigin secrets dk hRoFind with hInLog | hSendO | hNonB2O | ⟨sr, hsrMem, hsrSec, hsrRk⟩
                · exact Or.inr (Or.inl (hMonoDh (badDh1Strong_of_mem_advRoLog P hP b.q_total bs.tr hInv.validKS
                    (by have := hInv.advRoLen; omega) hsMem hNC hPowS hValidResp.2.1 hInLog hDh1Sec)))
                · rcases b2Recv_sendRoOrigin_imp_abort_or_badDh1 P hP b.q_total bs hInv.validKS
                    (by have : S.N_send_tot ≤ S.N_dh := by unfold Setup.N_dh; omega
                        have := hInv.sendRecsLen; omega) hValidResp hFP hNC hSendO with hAbDec | hDh
                  · exact Or.inl (isAuthG3Abort_mono_of_extends P (authHybridExtends_of_traceSub P hSubDec) hAbDec)
                  · exact Or.inr (Or.inl (hMonoDh hDh))
                · rcases b2Recv_nonB2RespOrigin_imp_abort_or_badDh1 P hP b.q_total bs hInv.validKS
                    (by have := hInv.advKeyLen; omega)
                    (by have : S.N_recv_tot ≤ S.N_sess_tot := by unfold Setup.N_sess_tot; omega
                        have := hInv.respRecsLen; omega)
                    hsMem hNC hPowS hIkLen hValidResp.2.1 hDh1Sec hNonB2O with hAb0 | hDh
                  · exact Or.inl (hAb hAb0)
                  · exact Or.inr (Or.inl (hMonoDh hDh))
                · rcases b2Recv_b2SrcOrigin_imp_abort_or_badDh1_or_same_sender P hP b.q_total bs hInv.validKS
                    (by have : S.N_recv_tot ≤ S.N_sess_tot := by unfold Setup.N_sess_tot; omega
                        have := hInv.respRecsLen; omega)
                    hsMem hNC hPowS hIkLen hValidResp.2.1 hDh1Sec (hInv.validB2Srcs sr hsrMem) hsrSec with
                    hAb0 | hDh | hSameU
                  · exact Or.inl (hAb hAb0)
                  · exact Or.inr (Or.inl (hMonoDh hDh))
                  · refine Or.inr (Or.inr ⟨sr, hSrcSub.subset hsrMem, ?_⟩)
                    unfold badRootHitB2FromSrc
                    refine Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr ⟨sr, hSrcSub.subset hsrMem, ?_⟩))
                    rw [hSameU, find_principals_eq_some_of_mem hValidKS'.1.1 (by rw [hPrinEq]; exact hsMem)]
                    simp [bs', hNC, hsrRk, List.mem_of_elem_eq_true hC]
              · simp only [hC, Bool.false_eq_true, ↓reduceIte] at hNE
                exact hLiftOldHit (List.Sublist.refl _) hSrcSub hNE)

private theorem authM5B2RecvStep_preserves_inv {S : Setup} (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (lazyB2 : Bool) (targetSrc : Option ℕ)
    (sampRk : ProbComp Bytes) (k : Fin S.N_id) (j : Fin S.N_recv)
    (slot : Fin S.N_opk ⊕ Fin S.N_no_opk) (msg : PreKeyMsg)
    (remT remRR remS remR : ℕ) (bs : AuthM5B2TraceState S)
    (hInv : AuthM5B2RunInv S b P (remT + 1) remRR remS (remR + 1) bs)
    {x : AuthResponse × AuthM5B2TraceState S}
    (hx : x ∈ support (authM5B2RecvStep lazyB2 targetSrc sampRk P k j slot msg bs)) :
    AuthM5B2StepPost b P remT remRR remS remR bs x.2 := by
  let respRecs' := if msg.hdr.ikAPk.length == 32 && msg.hdr.ekAPk.length == 32 then
    { bKey := (k.val, j.val), ikAPk := msg.hdr.ikAPk, ekAPk := msg.hdr.ekAPk } :: bs.tr.respRecs else bs.tr.respRecs
  let bsE : AuthM5B2TraceState S := { bs with tr := { bs.tr with respRecs := respRecs' }, recvCount := bs.recvCount + 1 }
  have hEarly : AuthM5B2StepPost b P remT remRR remS remR bs bsE := by
    have hRespSubE : bs.tr.respRecs.Sublist respRecs' := by
      dsimp only [respRecs']; split_ifs; exact List.sublist_cons_self _ _; exact List.Sublist.refl _
    have hRespLenE : respRecs'.length + remR ≤ S.N_recv_tot := by
      dsimp only [respRecs']; split_ifs <;> (have := hInv.respRecsLen; (try rw [List.length_cons]); omega)
    have hMonoDhE := badDh1_mono_of_nonCorrupt_inv (bs' := bsE) hP hInv hInv.validKS (AuthBaseTraceSub.refl _)
      (by dsimp only [bsE]; have := hInv.advKeyLen; omega) (by dsimp only [bsE]; have := hInv.advRoLen; omega)
      (by dsimp only [bsE]; have := hInv.sendRecsLen; omega) (by dsimp only [bsE]; omega) (hRespSub := hRespSubE)
    exact ⟨{ hInv with
              advRoLen := by dsimp [bsE]; have := hInv.advRoLen; omega
              advKeyLen := by dsimp [bsE]; have := hInv.advKeyLen; omega
              respRecsLen := hRespLenE
              recvCountLe := by dsimp [bsE]; have := hInv.recvCountLe; omega
              nonB2Len := by dsimp [bsE]; have := hInv.nonB2Len; omega
              validB2Srcs := fun sr hsr => validB2SrcRec_of_traceSub (bs1 := bs) (bs2 := bsE) P
                (AuthHybridTraceSub.refl _) hRespSubE (Nat.le_succ _) (hInv.validB2Srcs sr hsr)
              b2LatchedLt := fun s hs => Nat.lt_succ_of_lt (hInv.b2LatchedLt s hs)
              roOrigin := roOrigin_of_same_roCache (bs' := bsE) P hInv.roOrigin (AuthHybridTraceSub.refl _) rfl
                (hRspSub := hRespSubE)
              hitSound := fun hNE => by
                rcases hInv.hitSound hNE with hA | hD | hH
                · exact Or.inl hA
                · exact Or.inr (Or.inl (hMonoDhE hD))
                · exact Or.inr (Or.inr hH) },
      AuthHybridTraceSub.refl _, List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _,
      id, hMonoDhE, fun _ => id⟩
  have hIfEarly : ∀ (c : Bool) (m : ProbComp (AuthResponse × AuthM5B2TraceState S)),
      x ∈ support (if c then pure (.noneResp, bsE) else m) →
      AuthM5B2StepPost b P remT remRR remS remR bs x.2 ∨ (c = false ∧ x ∈ support m) := by
    intro c m h; cases c
    · exact Or.inr ⟨rfl, h⟩
    · simp only [↓reduceIte, mem_support_pure_iff] at h; rw [h]; exact Or.inl hEarly
  unfold authM5B2RecvStep at hx; dsimp only at hx
  rcases hIfEarly _ _ hx with h | ⟨h1F, hx⟩; · exact h
  have hHdrOk : msg.hdr.ikAPk.length = 32 ∧ msg.hdr.ekAPk.length = 32 := by
    simp only [Bool.not_eq_false', Bool.and_eq_true, beq_iff_eq] at h1F
    exact ⟨h1F.1.1.2, h1F.1.2⟩
  rcases hIfEarly _ _ hx with h | ⟨_, hx⟩; · exact h
  rcases hIfEarly _ _ hx with h | ⟨h3F, hx⟩; · exact h
  have hKosk : koskSenderOk P bs.tr.mst.hyb.base.principals bs.tr.mst.hyb.base.advKeys msg.hdr.ikAPk = true := by
    simpa only [Bool.not_eq_false'] using h3F
  cases hFK : bs.tr.mst.hyb.base.principals.find? (fun (idx, _) => idx == k.val) with
  | none => rw [hFK, mem_support_pure_iff] at hx; rw [hx]; exact hEarly
  | some pk =>
    rw [hFK] at hx
    cases hFB : bs.tr.mst.hyb.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)) with
    | none => rw [hFB, mem_support_pure_iff] at hx; rw [hx]; exact hEarly
    | some pb =>
      rw [hFB] at hx; dsimp only at hx
      rcases pk with ⟨kIdx, kEntry⟩; rcases pb with ⟨bIdx, bEntry⟩
      have hkEq : kIdx = k.val := beq_iff_eq.mp (List.find?_some (p := fun (x : Nat × PrincipalEntry) => x.1 == k.val) hFK)
      have hbEq : bIdx = (k.val, j.val) := beq_iff_eq.mp (List.find?_some (p := fun (x : (Nat × Nat) × SpkBundleEntry) => x.1 == (k.val, j.val)) hFB)
      subst hkEq; subst hbEq
      have hFinOpk : ∀ (o : Fin S.N_opk) (oE : OpkEntry) ut' rKem res,
          let hstDec := { bs.tr.mst.hyb with recvKemRecs := rKem :: bs.tr.mst.hyb.recvKemRecs }
          let fin := finishAuthM5RecvOPK false P k j o kEntry bEntry oE ut' msg hstDec res
          AuthHybridTraceSub hstDec fin.2.hyb ∧
          fin.2.hyb.base.principals = bs.tr.mst.hyb.base.principals ∧
          fin.2.hyb.base.spkBundles = bs.tr.mst.hyb.base.spkBundles ∧
          fin.2.hyb.base.advKeys = bs.tr.mst.hyb.base.advKeys ∧
          fin.2.hyb.base.roCache = res.2.1 ∧
          fin.2.hyb.idealSessions = bs.tr.mst.hyb.idealSessions ∧
          ValidAuthKeyStoresFull S P fin.2.hyb.base := by
        intro o oE ut' rKem ⟨res?, roC, rootRoC, _, _⟩
        dsimp only; unfold finishAuthM5RecvOPK; dsimp only
        cases res? with
        | none => exact ⟨authHybridTraceSub_of_roCaches _ roC rootRoC, rfl, rfl, rfl, rfl, rfl,
            validAuthKeyStoresFull_of_fields_eq hInv.validKS⟩
        | some _ =>
          let opkF : ((ℕ × ℕ × ℕ) × OpkEntry) → ((ℕ × ℕ × ℕ) × OpkEntry) := fun (idx, e) =>
            if idx == (k.val, j.val, o.val) then (idx, { e with consumed := true }) else (idx, e)
          have hMapCon : ∀ {α : Type} (g : ((ℕ × ℕ × ℕ) × OpkEntry) → α),
              (∀ idx e, g (idx, { e with consumed := true }) = g (idx, e)) →
              (bs.tr.mst.hyb.base.opkEntries.map opkF).map g = bs.tr.mst.hyb.base.opkEntries.map g := by
            intro _ g hg; rw [List.map_map]; congr 1; funext ⟨idx, e⟩; dsimp only [Function.comp, opkF]
            cases (idx == (k.val, j.val, o.val)) <;> simp only [Bool.false_eq_true, ↓reduceIte, hg]
          have hMemCon : ∀ {Q : ((ℕ × ℕ × ℕ) × OpkEntry) → Prop},
              (∀ idx e, Q (idx, e) → Q (idx, { e with consumed := true })) →
              (∀ e ∈ bs.tr.mst.hyb.base.opkEntries, Q e) →
              ∀ e ∈ bs.tr.mst.hyb.base.opkEntries.map opkF, Q e := by
            intro Q hQ hAll e he; rcases List.mem_map.mp he with ⟨⟨idx, oe⟩, hM, rfl⟩
            dsimp only [opkF]; split_ifs; exact hQ _ _ (hAll _ hM); exact hAll _ hM
          have hKS' : ValidAuthKeyStoresFull S P { bs.tr.mst.hyb.base with
              opkEntries := bs.tr.mst.hyb.base.opkEntries.map opkF,
              usedRecvOPK := (k.val, j.val, o.val) :: bs.tr.mst.hyb.base.usedRecvOPK,
              seenKyberBaseKeys := ut', roCache := roC, rootRoCache := rootRoC } := by
            rcases hInv.validKS with ⟨hKS, hVSI, hUsed⟩
            exact ⟨⟨hKS.1, hKS.2.1, ⟨hMemCon (fun _ _ h => h) hKS.2.2.1.1,
                by rw [hMapCon _ (fun _ _ => rfl)]; exact hKS.2.2.1.2⟩,
              hKS.2.2.2.1, hKS.2.2.2.2.1, hMemCon (fun _ _ h => h) hKS.2.2.2.2.2.1, hKS.2.2.2.2.2.2⟩,
              hVSI, hUsed⟩
          have hOpkMap := hMapCon (fun (idx, o0) => (idx, o0.opkSk, o0.opkPk)) (fun _ _ => rfl)
          have hSub0 : ∀ hasW sentO recO, AuthHybridTraceSub
              { bs.tr.mst.hyb with recvKemRecs := rKem :: bs.tr.mst.hyb.recvKemRecs }
              { bs.tr.mst.hyb with
                base := { bs.tr.mst.hyb.base with
                  hasWonAuth := hasW, opkEntries := bs.tr.mst.hyb.base.opkEntries.map opkF,
                  usedRecvOPK := (k.val, j.val, o.val) :: bs.tr.mst.hyb.base.usedRecvOPK,
                  seenKyberBaseKeys := ut', sentOPKEvents := sentO, recvdOPKEvents := recO,
                  roCache := roC, rootRoCache := rootRoC },
                recvKemRecs := rKem :: bs.tr.mst.hyb.recvKemRecs } := fun _ _ _ =>
            ⟨⟨List.Sublist.refl _, List.Sublist.refl _, by rw [hOpkMap], List.Sublist.refl _, List.Sublist.refl _⟩,
             List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _⟩
          cases findHonestPrincipal P bs.tr.mst.hyb.base.principals msg.hdr.ikAPk with
          | none => exact ⟨hSub0 _ _ _, rfl, rfl, rfl, rfl, rfl, hKS'⟩
          | some sp => dsimp only; cases (!sp.2.corrupted) <;>
              exact ⟨hSub0 _ _ _, rfl, rfl, rfl, rfl, rfl, validAuthKeyStoresFull_of_fields_eq hKS'⟩
      have hFinNoOpk : ∀ (l : Fin S.N_no_opk) ut' rKem res,
          let hstDec := { bs.tr.mst.hyb with recvKemRecs := rKem :: bs.tr.mst.hyb.recvKemRecs }
          let fin := finishAuthM5RecvNoOPK false P k j l kEntry bEntry ut' msg hstDec res
          AuthHybridTraceSub hstDec fin.2.hyb ∧
          fin.2.hyb.base.principals = bs.tr.mst.hyb.base.principals ∧
          fin.2.hyb.base.spkBundles = bs.tr.mst.hyb.base.spkBundles ∧
          fin.2.hyb.base.advKeys = bs.tr.mst.hyb.base.advKeys ∧
          fin.2.hyb.base.roCache = res.2.1 ∧
          fin.2.hyb.idealSessions = bs.tr.mst.hyb.idealSessions ∧
          ValidAuthKeyStoresFull S P fin.2.hyb.base := by
        intro l ut' rKem ⟨res?, roC, rootRoC, _, _⟩
        dsimp only; unfold finishAuthM5RecvNoOPK; dsimp only
        have hSubS : ∀ hasW usedN seenK sentN recN, AuthHybridTraceSub
            { bs.tr.mst.hyb with recvKemRecs := rKem :: bs.tr.mst.hyb.recvKemRecs }
            { bs.tr.mst.hyb with
              base := { bs.tr.mst.hyb.base with
                hasWonAuth := hasW, usedRecvNoOPK := usedN, seenKyberBaseKeys := seenK,
                sentNoOPKEvents := sentN, recvdNoOPKEvents := recN, roCache := roC, rootRoCache := rootRoC },
              recvKemRecs := rKem :: bs.tr.mst.hyb.recvKemRecs } := fun _ _ _ _ _ =>
          ⟨⟨List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _⟩,
           List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _⟩
        cases res? with
        | none => exact ⟨hSubS _ _ _ _ _, rfl, rfl, rfl, rfl, rfl, validAuthKeyStoresFull_of_fields_eq hInv.validKS⟩
        | some _ =>
          cases findHonestPrincipal P bs.tr.mst.hyb.base.principals msg.hdr.ikAPk with
          | none => exact ⟨hSubS _ _ _ _ _, rfl, rfl, rfl, rfl, rfl, validAuthKeyStoresFull_of_fields_eq hInv.validKS⟩
          | some sp => dsimp only; cases (!sp.2.corrupted) <;>
              exact ⟨hSubS _ _ _ _ _, rfl, rfl, rfl, rfl, rfl, validAuthKeyStoresFull_of_fields_eq hInv.validKS⟩
      have hAfterOpk : ∀ (opkPk? dh4? : Option Bytes)
          (finFn : List (ℕ × UInt32 × UInt32 × Bytes) → AuthHybridState S →
            AuthM5RecvScheduleRes S → AuthResponse × AuthM5State S),
          ((opkPk? = none ∧ dh4? = none) ∨
            ∃ o oEntry, ((k.val, j.val, o), oEntry) ∈ bs.tr.mst.hyb.base.opkEntries ∧
              opkPk? = some oEntry.opkPk ∧ dh4? = some (P.x25519 oEntry.opkSk msg.hdr.ekAPk)) →
          (∀ ut' rKem res,
            let hstDec := { bs.tr.mst.hyb with recvKemRecs := rKem :: bs.tr.mst.hyb.recvKemRecs }
            AuthHybridTraceSub hstDec (finFn ut' hstDec res).2.hyb ∧
            (finFn ut' hstDec res).2.hyb.base.principals = bs.tr.mst.hyb.base.principals ∧
            (finFn ut' hstDec res).2.hyb.base.spkBundles = bs.tr.mst.hyb.base.spkBundles ∧
            (finFn ut' hstDec res).2.hyb.base.advKeys = bs.tr.mst.hyb.base.advKeys ∧
            (finFn ut' hstDec res).2.hyb.base.roCache = res.2.1 ∧
            (finFn ut' hstDec res).2.hyb.idealSessions = bs.tr.mst.hyb.idealSessions ∧
            ValidAuthKeyStoresFull S P (finFn ut' hstDec res).2.hyb.base) →
          x ∈ support (do
            let (replayOk, usedTriples') :=
              checkAndMarkKyberBaseKeySeen bs.tr.mst.hyb.base.seenKyberBaseKeys k.val
                msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk
            if !replayOk || !P.isCanonical msg.hdr.ekAPk || !P.isCanonical msg.ephAPk then
              return (AuthResponse.noneResp, bsE)
            let some ss := P.kemDecaps bEntry.pqspkSk msg.hdr.kemCt | return (AuthResponse.noneResp, bsE)
            let rKem : _root_.SignalPqxdh.Security.RecvKemRecord :=
              { k := k.val, j := j.val, pqspkPk := bEntry.pqspkPk,
                pqspkSk := bEntry.pqspkSk, kemCt := msg.hdr.kemCt, kemSs := ss }
            let hstDec := { bs.tr.mst.hyb with recvKemRecs := rKem :: bs.tr.mst.hyb.recvKemRecs }
            let bsDec := { bs with tr := { bs.tr with mst := { bs.tr.mst with hyb := hstDec } } }
            let secrets := buildSecrets (P.x25519 bEntry.spkSk msg.hdr.ikAPk)
              (P.x25519 kEntry.secIKA0 msg.hdr.ekAPk) (P.x25519 bEntry.spkSk msg.hdr.ekAPk) dh4? ss
            let (schedRes, nonB2', b2Src', b2Hit') ←
              evalAuthM5B2RecvSchedule lazyB2 targetSrc sampRk P bsDec k.val j.val kEntry bEntry
                opkPk? secrets msg
            let (resp, mst') := finFn usedTriples' hstDec schedRes
            return (resp,
              { bs with
                tr := { bs.tr with mst := mst', respRecs := respRecs' }
                recvCount := bs.recvCount + 1
                nonB2RootKeys := nonB2'
                b2SrcRecs := b2Src'
                b2RootHitAtRec := b2Hit' })) →
          AuthM5B2StepPost b P remT remRR remS remR bs x.2 := by
        intro opkPk? dh4? finFn hOpkP hFinP hx'
        rcases hIfEarly _ _ hx' with h | ⟨h5F, hx'⟩; · exact h
        have hCanonEk : P.isCanonical msg.hdr.ekAPk = true := by
          simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at h5F; exact h5F.1.2
        cases hDec : P.kemDecaps bEntry.pqspkSk msg.hdr.kemCt with
        | none => rw [hDec, mem_support_pure_iff] at hx'; rw [hx']; exact hEarly
        | some ss =>
          rw [hDec] at hx'; dsimp only at hx'
          rw [MonadAttach.mem_support_bind] at hx'
          rcases hx' with ⟨schedRes, hSup, hPure⟩; rw [mem_support_pure_iff] at hPure; subst hPure
          set rKem : _root_.SignalPqxdh.Security.RecvKemRecord :=
            { k := k.val, j := j.val, pqspkPk := bEntry.pqspkPk, pqspkSk := bEntry.pqspkSk,
              kemCt := msg.hdr.kemCt, kemSs := ss }
          set ut' := (checkAndMarkKyberBaseKeySeen bs.tr.mst.hyb.base.seenKyberBaseKeys k.val
            msg.hdr.pqspkId msg.hdr.spkId msg.hdr.ekAPk).2
          set hstDec := { bs.tr.mst.hyb with recvKemRecs := rKem :: bs.tr.mst.hyb.recvKemRecs }
          have hRecCond : (msg.hdr.ikAPk.length == 32 && msg.hdr.ekAPk.length == 32) = true := by
            rw [hHdrOk.1, hHdrOk.2]; rfl
          dsimp only [respRecs']; simp only [hRecCond, ↓reduceIte]
          exact authM5B2RecvSched_preserves_inv b P hP lazyB2 targetSrc sampRk remT remRR remS remR
            bs hInv k j kEntry bEntry opkPk? dh4? ss msg rKem hKosk
            ⟨List.mem_of_find?_eq_some hFK, List.mem_of_find?_eq_some hFB, hHdrOk.1, hHdrOk.2,
             hCanonEk, hDec, List.mem_cons_self .., rfl, rfl, rfl, rfl, hOpkP⟩
            hHdrOk.1 (fun res => (finFn ut' hstDec res).2) (hFinP ut' rKem) hSup
      cases slot with
      | inl o =>
        dsimp only at hx
        cases hFO : bs.tr.mst.hyb.base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)) with
        | none => rw [hFO, mem_support_pure_iff] at hx; rw [hx]; exact hEarly
        | some po =>
          rw [hFO] at hx; dsimp only at hx
          by_cases hCons : po.2.consumed = true
          · simp only [hCons, ↓reduceIte, mem_support_pure_iff] at hx; rw [hx]; exact hEarly
          · simp only [Bool.eq_false_iff.mpr hCons, Bool.false_eq_true, ↓reduceIte] at hx
            have hoK : po.1 = (k.val, j.val, o.val) :=
              beq_iff_eq.mp (List.find?_some (p := fun (x : (Nat × Nat × Nat) × OpkEntry) => x.1 == (k.val, j.val, o.val)) hFO)
            exact hAfterOpk (some po.2.opkPk) (some (P.x25519 po.2.opkSk msg.hdr.ekAPk))
              (fun ut hstD sr => finishAuthM5RecvOPK false P k j o kEntry bEntry po.2 ut msg hstD sr)
              (Or.inr ⟨o.val, po.2, by rw [← hoK]; exact List.mem_of_find?_eq_some hFO, rfl, rfl⟩)
              (fun ut' rKem res => hFinOpk o po.2 ut' rKem res) hx
      | inr l =>
        dsimp only at hx
        exact hAfterOpk none none
          (fun ut hstD sr => finishAuthM5RecvNoOPK false P k j l kEntry bEntry ut msg hstD sr)
          (Or.inl ⟨rfl, rfl⟩) (fun ut' rKem res => hFinNoOpk l ut' rKem res) hx

/-! ### Full step & simulation preservation -/

theorem authM5B2StepCore_preserves_inv {S : Setup} (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (lazyB2 : Bool) (targetSrc : Option ℕ)
    (sampRk : ProbComp Bytes) (q : AuthQuery S) (remT remRR remS remR : ℕ)
    (bs : AuthM5B2TraceState S)
    (hInv : AuthM5B2RunInv S b P (remT + 1) remRR remS remR bs)
    (hRoRootPos : isAuthRoRootQuery (.inr q) → 0 < remRR)
    (hSendPos : isAuthSendQuery (.inr q) → 0 < remS)
    (hRecvPos : isAuthRecvQuery (.inr q) → 0 < remR)
    {x : AuthResponse × AuthM5B2TraceState S}
    (hx : x ∈ support (authM5B2StepCore lazyB2 targetSrc sampRk S P q bs)) :
    AuthM5B2StepPost b P remT
      (remRR - if isAuthRoRootQuery (.inr q) then 1 else 0)
      (remS - if isAuthSendQuery (.inr q) then 1 else 0)
      (remR - if isAuthRecvQuery (.inr q) then 1 else 0) bs x.2 := by
  have hUnch : ∀ (hRR : ¬isAuthRoRootQuery (.inr q)) (hS : ¬isAuthSendQuery (.inr q))
      (hR : ¬isAuthRecvQuery (.inr q)),
      AuthM5B2StepPost b P remT
        (remRR - if isAuthRoRootQuery (.inr q) then 1 else 0)
        (remS - if isAuthSendQuery (.inr q) then 1 else 0)
        (remR - if isAuthRecvQuery (.inr q) then 1 else 0) bs bs := by
    intro hRR hS hR; simp only [hRR, hS, hR, ↓reduceIte, Nat.sub_zero]
    exact authM5B2StepPost_refl (by omega) le_rfl le_rfl le_rfl hInv
  have hLiftSimple : ∀ (st' : AuthState S) (hKS' : ValidAuthKeyStoresFull S P st')
      (hSub : AuthHybridTraceSub bs.tr.mst.hyb { bs.tr.mst.hyb with base := st' })
      (hRo : st'.roCache = bs.tr.mst.hyb.base.roCache)
      (hAdvLen : st'.advKeys.length + remT ≤ b.q_total)
      (hPrinSub : bs.tr.mst.hyb.base.principals.Sublist st'.principals)
      (hB2Mono : ∀ slot, badRootHitB2FromSrc slot bs = true →
        badRootHitB2FromSrc slot { bs with tr := { bs.tr with
          mst := { bs.tr.mst with hyb := { bs.tr.mst.hyb with base := st' } } } } = true),
      AuthM5B2StepPost b P remT remRR remS remR bs
        { bs with tr := { bs.tr with
            mst := { bs.tr.mst with hyb := { bs.tr.mst.hyb with base := st' } } } } :=
    fun st' hKS' hSub hRo hAdvLen hPrinSub hB2Mono =>
      let bs' : AuthM5B2TraceState S :=
        { bs with tr := { bs.tr with
            mst := { bs.tr.mst with hyb := { bs.tr.mst.hyb with base := st' } } } }
      authM5B2RunInv_lift_simple b P remT remRR remS remR remRR (bs' := bs') hInv hKS' hSub
        (by dsimp only [bs']; have := hInv.advRoLen; omega) hAdvLen hInv.nonB2Len
        (roOrigin_of_same_roCache (bs' := bs') P hInv.roOrigin hSub hRo
          (hCorrMono := fun _ p hm hc => ⟨p, hPrinSub.subset hm, rfl, hc⟩))
        (badDh1_mono_of_nonCorrupt_inv (bs' := bs') hP hInv hKS' hSub.base_sub
          (by dsimp only [bs']; omega) (by dsimp only [bs']; have := hInv.advRoLen; omega)
          (by dsimp only [bs']; have := hInv.sendRecsLen; omega)
          (by dsimp only [bs']; have := hInv.respRecsLen; omega)
          (hPrinSub := hPrinSub))
        hB2Mono
  cases q with
  | sendOPK u i bundle m0 m1 | sendNoOPK u i bundle m0 m1 =>
    obtain ⟨remS', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by have := hSendPos trivial; omega : remS ≠ 0)
    simp only [isAuthRoRootQuery, isAuthSendQuery, isAuthRecvQuery, ↓reduceIte, Nat.sub_zero, Nat.succ_sub_one]
    unfold authM5B2StepCore at hx; dsimp only at hx
    split at hx
    · rw [mem_support_pure_iff] at hx; rw [hx]
      exact authM5B2StepPost_refl (by omega) le_rfl (by omega) le_rfl hInv
    · exact authM5B2SendStep_preserves_inv b P hP _ u bundle m0 m1 remT remRR remS' remR bs hInv
        (by first | exact Or.inl ⟨i, rfl⟩ | exact Or.inr ⟨i, rfl⟩) hx
  | recvOPK k j o msg =>
    obtain ⟨remR', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by have := hRecvPos trivial; omega : remR ≠ 0)
    simp only [isAuthRoRootQuery, isAuthSendQuery, isAuthRecvQuery, ↓reduceIte, Nat.sub_zero, Nat.succ_sub_one]
    exact authM5B2RecvStep_preserves_inv b P hP lazyB2 targetSrc sampRk k j (.inl o) msg remT remRR remS remR' bs hInv hx
  | recvNoOPK k j l msg =>
    obtain ⟨remR', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by have := hRecvPos trivial; omega : remR ≠ 0)
    simp only [isAuthRoRootQuery, isAuthSendQuery, isAuthRecvQuery, ↓reduceIte, Nat.sub_zero, Nat.succ_sub_one]
    exact authM5B2RecvStep_preserves_inv b P hP lazyB2 targetSrc sampRk k j (.inr l) msg remT remRR remS remR' bs hInv hx
  | roRootQuery rk dh =>
    obtain ⟨remRR', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by have := hRoRootPos trivial; omega : remRR ≠ 0)
    simp only [isAuthRoRootQuery, isAuthSendQuery, isAuthRecvQuery, ↓reduceIte, Nat.sub_zero, Nat.succ_sub_one]
    unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG at hx
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.not_true,
      StateT.run_bind, StateT.run_get, StateT.run_monadLift, monadLift_self, StateT.run_set,
      StateT.run_pure, pure_bind, bind_assoc, MonadAttach.mem_support_bind, mem_support_pure_iff] at hx
    rcases hx with ⟨⟨_, rrc'⟩, _, rfl⟩
    have hSub := authHybridTraceSub_of_roCaches bs.tr.mst.hyb bs.tr.mst.hyb.base.roCache rrc'
    have hNBSub : bs.nonB2RootKeys.Sublist (rk :: bs.nonB2RootKeys) := List.sublist_cons_self _ _
    exact authM5B2RunInv_lift_simple b P remT (remRR' + 1) remS remR remRR' hInv
      (validAuthKeyStoresFull_of_fields_eq hInv.validKS) hSub
      (by dsimp; have := hInv.advRoLen; omega) (by dsimp; have := hInv.advKeyLen; omega)
      (by dsimp; have := hInv.nonB2Len; omega)
      (roOrigin_of_same_roCache P hInv.roOrigin hSub rfl) id
      (fun slot => badRootHitB2FromSrc_mono_nonCorrupt (bs1 := bs) slot rfl hNBSub (List.Sublist.refl _) (List.Sublist.refl _))
      hNBSub
  | roQuery secrets =>
    simp only [isAuthRoRootQuery, isAuthSendQuery, isAuthRecvQuery, ↓reduceIte, Nat.sub_zero]
    unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG at hx
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.not_true,
      StateT.run_bind, StateT.run_get, StateT.run_monadLift, monadLift_self, StateT.run_set,
      StateT.run_pure, pure_bind, bind_assoc, MonadAttach.mem_support_bind, mem_support_pure_iff] at hx
    rcases hx with ⟨⟨_, roC'⟩, hHkdf, rfl⟩
    have hKS' : ValidAuthKeyStoresFull S P { bs.tr.mst.hyb.base with roCache := roC' } :=
      validAuthKeyStoresFull_of_fields_eq hInv.validKS
    have hSub := authHybridTraceSub_of_roCaches bs.tr.mst.hyb roC' bs.tr.mst.hyb.base.rootRoCache
    let bs' : AuthM5B2TraceState S :=
      { bs with tr := { bs.tr with
          mst := { bs.tr.mst with hyb := { bs.tr.mst.hyb with base := { bs.tr.mst.hyb.base with roCache := roC' } } },
          advRoLog := secrets :: bs.tr.advRoLog } }
    have hRoOrig' : AuthM5B2RoOriginInv S P bs' := fun sec dk0 hF => by
      have hOld := fun h => roOrigin_lift_old (bs' := bs') (sec := sec) (dk := dk0) P hInv.roOrigin hSub h
        (hAdvRoSub := List.sublist_cons_self _ _)
      dsimp only at hF; unfold evalHkdfOrRo at hHkdf
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hHkdf
      cases hOldF : bs.tr.mst.hyb.base.roCache.find? (fun (inp, _) => inp == secrets) with
      | some _ => rw [hOldF, mem_support_pure_iff] at hHkdf; injection hHkdf with _ hC; subst hC; exact hOld hF
      | none =>
        rw [hOldF, MonadAttach.mem_support_bind] at hHkdf
        rcases hHkdf with ⟨_, _, hEq⟩; rw [mem_support_pure_iff] at hEq
        injection hEq with _ hC; subst hC; rw [List.find?_cons] at hF; dsimp only at hF
        cases hBeq : (secrets == sec)
        · rw [hBeq] at hF; exact hOld hF
        · have hSecEq := beq_iff_eq.mp hBeq; subst hSecEq; exact Or.inl (List.mem_cons_self ..)
    exact authM5B2RunInv_lift_simple b P remT remRR remS remR remRR hInv hKS' hSub
      (by dsimp; have := hInv.advRoLen; omega)
      (by dsimp; have := hInv.advKeyLen; omega) hInv.nonB2Len hRoOrig'
      (badDh1_mono_of_nonCorrupt_inv hP hInv hKS' hSub.base_sub
        (by dsimp; have := hInv.advKeyLen; omega)
        (by dsimp; have := hInv.advRoLen; omega)
        (by dsimp; have := hInv.sendRecsLen; omega) (by dsimp; have := hInv.respRecsLen; omega)
        (hRoSub := List.sublist_cons_self _ _))
  | corruptIK u =>
    simp only [isAuthRoRootQuery, isAuthSendQuery, isAuthRecvQuery, ↓reduceIte, Nat.sub_zero]
    unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG at hx
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
      pure_bind, bind_assoc] at hx
    cases hFU : bs.tr.mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
    | none =>
      rw [hFU, StateT.run_pure, pure_bind, mem_support_pure_iff] at hx; rw [hx]; dsimp only
      exact authM5B2RunInv_lift_simple b P remT remRR remS remR remRR hInv hInv.validKS
        (AuthHybridTraceSub.refl _) (by dsimp; have := hInv.advRoLen; omega)
        (by dsimp; have := hInv.advKeyLen; omega) hInv.nonB2Len hInv.roOrigin
        (badDh1_mono_of_nonCorrupt_inv hP hInv hInv.validKS (AuthBaseTraceSub.refl _)
          (by dsimp; have := hInv.advKeyLen; omega) (by dsimp; have := hInv.advRoLen; omega)
          (by dsimp; have := hInv.sendRecsLen; omega) (by dsimp; have := hInv.respRecsLen; omega)
          (hLatchSub := by unfold latchDh1M5ForPrincipal; exact List.sublist_append_right _ _))
    | some pu =>
      rcases pu with ⟨uIdx0, uEntry⟩
      have huKey0 : uIdx0 = u.val := beq_iff_eq.mp (List.find?_some (p := fun (x : Nat × PrincipalEntry) => x.1 == u.val) hFU)
      subst huKey0; rw [hFU] at hx; dsimp only at hx
      simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, mem_support_pure_iff] at hx
      rw [hx]; dsimp only
      set principals' := bs.tr.mst.hyb.base.principals.map (fun (idx, e) =>
        if idx == u.val then (idx, { e with corrupted := true }) else (idx, e))
      have hPrinMap : principals'.map (fun (idx, e) => (idx, e.secIKA0, e.ikAPk)) =
          bs.tr.mst.hyb.base.principals.map (fun (idx, e) => (idx, e.secIKA0, e.ikAPk)) := by
        unfold principals'; rw [List.map_map]; congr 1; funext ⟨idx, e⟩; dsimp only [Function.comp]
        cases (idx == u.val) <;> simp only [Bool.false_eq_true, ↓reduceIte]
      have hSub : AuthHybridTraceSub bs.tr.mst.hyb
          { bs.tr.mst.hyb with base := { bs.tr.mst.hyb.base with principals := principals' } } :=
        ⟨⟨by rw [hPrinMap], List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _⟩,
         List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _⟩
      have hKS' : ValidAuthKeyStoresFull S P { bs.tr.mst.hyb.base with principals := principals' } := by
        rcases hInv.validKS with ⟨hKS, hVSI, hUsed⟩
        refine ⟨⟨⟨?_, ?_⟩, hKS.2.1, hKS.2.2.1, ?_, ?_, hKS.2.2.2.2.2.1, hKS.2.2.2.2.2.2⟩, hVSI, hUsed⟩
        · intro p hp; rcases List.mem_map.mp hp with ⟨⟨idx, e⟩, hm, heq⟩
          have := hKS.1.1 (idx, e) hm; dsimp only at heq
          by_cases hC : (idx == u.val) = true <;> (simp only [hC, Bool.false_eq_true, ↓reduceIte] at heq; rw [← heq]; exact this)
        · have hFst : principals'.map Prod.fst = bs.tr.mst.hyb.base.principals.map Prod.fst := by
            unfold principals'; rw [List.map_map]; congr 1; funext ⟨idx, e⟩; dsimp only [Function.comp]
            cases (idx == u.val) <;> simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hFst]; exact hKS.1.2
        · intro p hp; rcases List.mem_map.mp hp with ⟨⟨idx, e⟩, hm, heq⟩
          have := hKS.2.2.2.1 (idx, e) hm; dsimp only at heq
          by_cases hC : (idx == u.val) = true <;> (simp only [hC, Bool.false_eq_true, ↓reduceIte] at heq; rw [← heq]; exact this)
        · intro kb hkb; rcases hKS.2.2.2.2.1 kb hkb with ⟨h1, h2, ⟨kE, hkM⟩, h4⟩
          rcases hSub.base_sub.exists_prin hkM with ⟨kE', hkM', _, _⟩; exact ⟨h1, h2, ⟨kE', hkM'⟩, h4⟩
      exact authM5B2RunInv_lift_simple b P remT remRR remS remR remRR hInv hKS' hSub
        (by dsimp; have := hInv.advRoLen; omega) (by dsimp; have := hInv.advKeyLen; omega) hInv.nonB2Len
        (roOrigin_of_same_roCache P hInv.roOrigin hSub rfl (hCorrMono := fun u0 p1 hm hc => by
          by_cases hE : u0 = u.val
          · subst hE; exact ⟨{ p1 with corrupted := true }, List.mem_map.mpr ⟨(u.val, p1), hm, by simp⟩, rfl, rfl⟩
          · exact ⟨p1, List.mem_map.mpr ⟨(u0, p1), hm, by simp [beq_eq_false_iff_ne.mpr hE]⟩, rfl, hc⟩))
        (badAuthM5Dh1StrongLatched_mono_corruptIK P hP b.q_total u.val hInv.validKS hKS'
          (by have := hInv.advKeyLen; omega) (by have := hInv.advRoLen; omega)
          (by have : S.N_send_tot ≤ S.N_dh := (by unfold Setup.N_dh; omega); have := hInv.sendRecsLen; omega)
          (by have : S.N_recv_tot ≤ S.N_sess_tot := (by unfold Setup.N_sess_tot; omega); have := hInv.respRecsLen; omega)
          hInv.sendRecsSenders hSub.base_sub rfl rfl rfl rfl rfl rfl)
        (fun slot => badRootHitB2FromSrc_mono_corruptIK slot u.val uEntry hFU rfl rfl rfl rfl)
        (hLatSub := by split_ifs; exact List.sublist_append_right _ _; exact List.Sublist.refl _)
        (hLatLt := fun s hs => by
          dsimp only at hs; split_ifs at hs
          · rcases List.mem_append.mp hs with hL | hR
            · rcases List.mem_map.mp hL with ⟨sr, hsr, rfl⟩
              exact (hInv.validB2Srcs sr (List.mem_filter.mp hsr).1).1
            · exact hInv.b2LatchedLt s hR
          · exact hInv.b2LatchedLt s hs)
  | initPrin u =>
    unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG at hx
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
      pure_bind, bind_assoc] at hx
    by_cases h1 : (bs.tr.mst.hyb.base.principals.any (fun (idx, _) => idx == u.val)) = true
    · simp only [h1, ↓reduceIte, StateT.run_pure, pure_bind, mem_support_pure_iff] at hx
      rw [hx]; exact hUnch id id id
    · have h1F : (bs.tr.mst.hyb.base.principals.any (fun (idx, _) => idx == u.val)) = false := Bool.eq_false_iff.mpr h1
      simp only [h1F, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
        monadLift_self, StateT.run_set, StateT.run_pure, pure_bind, bind_assoc,
        MonadAttach.mem_support_bind, mem_support_pure_iff] at hx
      rcases hx with ⟨secIKA0, hSk, rfl⟩
      simp only [isAuthRoRootQuery, isAuthSendQuery, isAuthRecvQuery, ↓reduceIte, Nat.sub_zero]
      set entry : PrincipalEntry :=
        { secIKA0 := secIKA0, ikAPk := P.x25519Base secIKA0,
          secIKAsign := secIKA0, ikSignPk := P.x25519Base secIKA0, corrupted := false }
      have hSub : AuthHybridTraceSub bs.tr.mst.hyb
          { bs.tr.mst.hyb with base := { bs.tr.mst.hyb.base with principals := (u.val, entry) :: bs.tr.mst.hyb.base.principals } } :=
        ⟨⟨List.sublist_cons_self _ _, List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _⟩,
         List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _⟩
      have hKS' : ValidAuthKeyStoresFull S P
          { bs.tr.mst.hyb.base with principals := (u.val, entry) :: bs.tr.mst.hyb.base.principals } := by
        rcases hInv.validKS with ⟨hKS, hVSI, hUsed⟩
        refine ⟨⟨⟨fun p hp => by rcases List.mem_cons.mp hp with rfl | hTl; exact u.isLt; exact hKS.1.1 p hTl, ?_⟩,
          hKS.2.1, hKS.2.2.1,
          fun p hp => by rcases List.mem_cons.mp hp with rfl | hTl; exact ⟨length_of_mem_support_sampleScalar32 hSk, rfl⟩; exact hKS.2.2.2.1 p hTl,
          fun kb hkb => by rcases hKS.2.2.2.2.1 kb hkb with ⟨h1', h2', ⟨kE, hkM⟩, h4'⟩; exact ⟨h1', h2', ⟨kE, List.mem_cons_of_mem _ hkM⟩, h4'⟩,
          hKS.2.2.2.2.2.1, hKS.2.2.2.2.2.2⟩, hVSI, hUsed⟩
        rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hIn => ?_, hKS.1.2⟩
        rcases List.mem_map.mp hIn with ⟨p, hp, hEqP⟩
        have hA : bs.tr.mst.hyb.base.principals.any (fun (idx, _) => idx == u.val) = true :=
          List.any_eq_true.mpr ⟨p, hp, beq_iff_eq.mpr hEqP⟩
        rw [h1F] at hA; cases hA
      exact hLiftSimple _ hKS' hSub rfl (by dsimp only; have := hInv.advKeyLen; omega)
        (List.sublist_cons_self _ _)
        (fun slot => badRootHitB2FromSrc_mono_initPrin slot u.val entry h1F rfl rfl rfl rfl)
  | genSPK u j =>
    unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG at hx
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
      pure_bind, bind_assoc] at hx
    by_cases h1 : (bs.tr.mst.hyb.base.spkBundles.any (fun (k, _) => k == (u.val, j.val))) = true
    · simp only [h1, ↓reduceIte, StateT.run_pure, pure_bind, mem_support_pure_iff] at hx
      rw [hx]; exact hUnch id id id
    · have h1F : (bs.tr.mst.hyb.base.spkBundles.any (fun (k, _) => k == (u.val, j.val))) = false := Bool.eq_false_iff.mpr h1
      simp only [h1F, Bool.false_eq_true, ↓reduceIte] at hx
      cases hFU : bs.tr.mst.hyb.base.principals.find? (fun (idx, _) => idx == u.val) with
      | none => rw [hFU, StateT.run_pure, pure_bind, mem_support_pure_iff] at hx; rw [hx]; exact hUnch id id id
      | some pu =>
        rcases pu with ⟨uIdx0, uEntry⟩
        have huKey0 : uIdx0 = u.val := beq_iff_eq.mp (List.find?_some (p := fun (x : Nat × PrincipalEntry) => x.1 == u.val) hFU)
        subst huKey0; rw [hFU] at hx
        simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
          StateT.run_pure, pure_bind, bind_assoc, MonadAttach.mem_support_bind, mem_support_pure_iff] at hx
        rcases hx with ⟨spkSk, hSpk, rSpk, _, ⟨pqspkPk, pqspkSk⟩, hKem, rPq, _, rfl⟩
        simp only [isAuthRoRootQuery, isAuthSendQuery, isAuthRecvQuery, ↓reduceIte, Nat.sub_zero]
        set bEntry : SpkBundleEntry :=
          { spkSk := spkSk, spkPk := P.x25519Base spkSk,
            spkSig := P.sigSign uEntry.secIKAsign (encodeEC (P.x25519Base spkSk)) rSpk,
            pqspkSk := pqspkSk, pqspkPk := pqspkPk,
            pqspkSig := P.sigSign uEntry.secIKAsign (encodeKEM pqspkPk) rPq }
        have hSub : AuthHybridTraceSub bs.tr.mst.hyb
            { bs.tr.mst.hyb with base := { bs.tr.mst.hyb.base with spkBundles := ((u.val, j.val), bEntry) :: bs.tr.mst.hyb.base.spkBundles } } :=
          ⟨⟨List.Sublist.refl _, List.sublist_cons_self _ _, List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _⟩,
           List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _⟩
        have hKS' : ValidAuthKeyStoresFull S P
            { bs.tr.mst.hyb.base with spkBundles := ((u.val, j.val), bEntry) :: bs.tr.mst.hyb.base.spkBundles } := by
          rcases hInv.validKS with ⟨hKS, hVSI, hUsed⟩
          refine ⟨⟨hKS.1, (validSpkBundles_cons S u j bEntry bs.tr.mst.hyb.base.spkBundles hKS.2.1 h1F).1,
            hKS.2.2.1, hKS.2.2.2.1, fun kb hkb => by
              rcases List.mem_cons.mp hkb with rfl | hTl
              · refine ⟨length_of_mem_support_sampleScalar32 hSpk, rfl, ⟨uEntry, List.mem_of_find?_eq_some hFU⟩, ?_⟩
                unfold sampleKemKeyGen at hKem
                simp only [MonadAttach.mem_support_bind, mem_support_pure_iff] at hKem
                rcases hKem with ⟨seed, _, hEqK⟩
                exact ⟨seed, congrArg Prod.fst hEqK.symm, congrArg Prod.snd hEqK.symm⟩
              · exact hKS.2.2.2.2.1 kb hTl,
            hKS.2.2.2.2.2.1, hKS.2.2.2.2.2.2⟩, hVSI, hUsed⟩
        exact hLiftSimple _ hKS' hSub rfl (by dsimp only; have := hInv.advKeyLen; omega)
          (List.Sublist.refl _) (fun _ => id)
  | genOPK u j o =>
    unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG at hx
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
      pure_bind, bind_assoc] at hx
    by_cases h1 : (bs.tr.mst.hyb.base.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val))) = true
    · simp only [h1, ↓reduceIte, StateT.run_pure, pure_bind, mem_support_pure_iff] at hx
      rw [hx]; exact hUnch id id id
    · have h1F : (bs.tr.mst.hyb.base.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val))) = false := Bool.eq_false_iff.mpr h1
      simp only [h1F, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
        monadLift_self, StateT.run_set, StateT.run_pure, pure_bind, bind_assoc,
        MonadAttach.mem_support_bind, mem_support_pure_iff] at hx
      rcases hx with ⟨opkSk, hOpk, rfl⟩
      simp only [isAuthRoRootQuery, isAuthSendQuery, isAuthRecvQuery, ↓reduceIte, Nat.sub_zero]
      set oEntry : OpkEntry := { opkSk := opkSk, opkPk := P.x25519Base opkSk, consumed := false }
      have hSub : AuthHybridTraceSub bs.tr.mst.hyb
          { bs.tr.mst.hyb with base := { bs.tr.mst.hyb.base with opkEntries := ((u.val, j.val, o.val), oEntry) :: bs.tr.mst.hyb.base.opkEntries } } :=
        ⟨⟨List.Sublist.refl _, List.Sublist.refl _, List.sublist_cons_self _ _, List.Sublist.refl _, List.Sublist.refl _⟩,
         List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _⟩
      have hKS' : ValidAuthKeyStoresFull S P
          { bs.tr.mst.hyb.base with opkEntries := ((u.val, j.val, o.val), oEntry) :: bs.tr.mst.hyb.base.opkEntries } := by
        rcases hInv.validKS with ⟨hKS, hVSI, hUsed⟩
        refine ⟨⟨hKS.1, hKS.2.1, (validOpkEntries_cons S u j o oEntry bs.tr.mst.hyb.base.opkEntries hKS.2.2.1 h1F).1,
          hKS.2.2.2.1, hKS.2.2.2.2.1,
          fun ko hko => by rcases List.mem_cons.mp hko with rfl | hTl; exact ⟨length_of_mem_support_sampleScalar32 hOpk, rfl⟩; exact hKS.2.2.2.2.2.1 ko hTl,
          hKS.2.2.2.2.2.2⟩, hVSI, hUsed⟩
      exact hLiftSimple _ hKS' hSub rfl (by dsimp only; have := hInv.advKeyLen; omega)
        (List.Sublist.refl _) (fun _ => id)
  | registerKey sk =>
    unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG at hx
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
      pure_bind, bind_assoc] at hx
    cases hReg : registerAdvKey P bs.tr.mst.hyb.base.advKeys sk with
    | none => rw [hReg, StateT.run_pure, pure_bind, mem_support_pure_iff] at hx; rw [hx]; exact hUnch id id id
    | some p =>
      rcases p with ⟨pk, advKeys'⟩; rw [hReg] at hx; dsimp only at hx
      simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, mem_support_pure_iff] at hx
      rw [hx]; dsimp only
      simp only [isAuthRoRootQuery, isAuthSendQuery, isAuthRecvQuery, ↓reduceIte, Nat.sub_zero]
      have ⟨hSk32, hPkEq, hAdvEq⟩ : sk.length = 32 ∧ pk = P.x25519Base sk ∧ advKeys' = (sk, pk) :: bs.tr.mst.hyb.base.advKeys := by
        unfold registerAdvKey at hReg
        by_cases hL : (sk.length != 32) = true
        · simp only [hL, ↓reduceIte] at hReg; cases hReg
        · simp only [hL, Bool.false_eq_true, ↓reduceIte] at hReg
          injection hReg with hEq; injection hEq with h1 h2
          have hLF : (sk.length != 32) = false := Bool.eq_false_iff.mpr hL
          exact ⟨by simpa only [bne_eq_false_iff_eq] using hLF, h1.symm, by rw [← h1]; exact h2.symm⟩
      have hSub : AuthHybridTraceSub bs.tr.mst.hyb { bs.tr.mst.hyb with base := { bs.tr.mst.hyb.base with advKeys := advKeys' } } :=
        ⟨⟨List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _, by rw [hAdvEq]; exact List.sublist_cons_self _ _, List.Sublist.refl _⟩,
         List.Sublist.refl _, List.Sublist.refl _, List.Sublist.refl _⟩
      have hKS' : ValidAuthKeyStoresFull S P { bs.tr.mst.hyb.base with advKeys := advKeys' } := by
        rcases hInv.validKS with ⟨hKS, hVSI, hUsed⟩
        refine ⟨⟨hKS.1, hKS.2.1, hKS.2.2.1, hKS.2.2.2.1, hKS.2.2.2.2.1, hKS.2.2.2.2.2.1,
          fun kv hkv => by rw [hAdvEq] at hkv; rcases List.mem_cons.mp hkv with rfl | hTl; exact ⟨hSk32, hPkEq⟩; exact hKS.2.2.2.2.2.2 kv hTl⟩,
          hVSI, hUsed⟩
      exact hLiftSimple _ hKS' hSub rfl
        (by rw [hAdvEq]; have := hInv.advKeyLen; simp only [List.length_cons]; omega)
        (List.Sublist.refl _) (fun _ => id)
  | revealDhSecrets =>
    unfold authM5B2StepCore authM5Step pqxdhAuthImpl1KeyG at hx
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
      StateT.run_pure, pure_bind, mem_support_pure_iff] at hx
    rw [hx]; exact hUnch id id id

/-- Preservation of `AuthM5B2RunInv` across a full `simulateQ` execution of `pqxdhAuthM5B2ImplCore`. -/
theorem simulateQ_authM5B2ImplCore_preserves_inv {S : Setup} (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (lazyB2 : Bool) (targetSrc : Option ℕ)
    (sampRk : ProbComp Bytes) :
    ∀ {α : Type} (oa : OracleComp (unifSpec + authSpec S) α)
      (remT remRR remS remR : ℕ) (bs : AuthM5B2TraceState S),
      OracleComp.IsQueryBoundP oa (fun q => isGameQuery q = true) remT →
      OracleComp.IsQueryBoundP oa (isAuthRoRootQuery (S := S)) remRR →
      OracleComp.IsQueryBoundP oa (isAuthSendQuery (S := S)) remS →
      OracleComp.IsQueryBoundP oa (isAuthRecvQuery (S := S)) remR →
      AuthM5B2RunInv S b P remT remRR remS remR bs →
      ∀ y ∈ support ((simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
          (StateT (AuthM5B2TraceState S) ProbComp) +
        pqxdhAuthM5B2ImplCore lazyB2 targetSrc sampRk S P) oa).run bs),
      AuthM5B2RunInv S b P 0 0 0 0 y.2 ∧
      bs.nonB2RootKeys.Sublist y.2.nonB2RootKeys ∧
      (isAuthG3Abort P bs.tr.mst.hyb = true → isAuthG3Abort P y.2.tr.mst.hyb = true) ∧
      (badAuthM5Dh1StrongLatched P b.q_total bs.tr = true →
        badAuthM5Dh1StrongLatched P b.q_total y.2.tr = true) ∧
      (∀ srcSlot, badRootHitB2FromSrc srcSlot bs = true → badRootHitB2FromSrc srcSlot y.2 = true) := by
  intro α oa
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro remT remRR remS remR bs _ _ _ _ hInv y hy
    rw [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hy; rw [hy]
    have hP0 := authM5B2StepPost_refl (Nat.zero_le remT) (Nat.zero_le remRR) (Nat.zero_le remS) (Nat.zero_le remR) hInv
    exact ⟨hP0.1, hP0.2.2.1, hP0.2.2.2.2.2.1, hP0.2.2.2.2.2.2.1, hP0.2.2.2.2.2.2.2⟩
  | query_bind t mx ih =>
    intro remT remRR remS remR bs hT hRR hS hR hInv y hy
    rw [OracleComp.isQueryBoundP_query_bind_iff] at hT hRR hS hR
    rcases t with uq | gq
    · rw [simulateQ_run_query_inl, MonadAttach.mem_support_bind] at hy; rcases hy with ⟨u, _, hy'⟩
      have hT' := hT.2 u; have hRR' := hRR.2 u; have hS' := hS.2 u; have hR' := hR.2 u
      simp only [isGameQuery, isAuthRoRootQuery, isAuthSendQuery, isAuthRecvQuery,
        Bool.false_eq_true, ↓reduceIte] at hT' hRR' hS' hR'
      exact ih u remT remRR remS remR bs hT' hRR' hS' hR' hInv y hy'
    · rw [simulateQ_run_query_inr, MonadAttach.mem_support_bind] at hy
      rcases hy with ⟨⟨r, bs1⟩, hStep, hy'⟩
      obtain ⟨remT', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by have := hT.1.resolve_left (fun h => h rfl); omega : remT ≠ 0)
      rcases authM5B2StepCore_preserves_inv b P hP lazyB2 targetSrc sampRk gq remT' remRR remS remR
        bs hInv (fun h => hRR.1.resolve_left (fun hn => hn h))
        (fun h => hS.1.resolve_left (fun hn => hn h))
        (fun h => hR.1.resolve_left (fun hn => hn h)) hStep with ⟨hInv1, _, hNB1, _, _, hAb1, hDh1, hB21⟩
      have hSubIf : ∀ (Q : Prop) [Decidable Q] (n : ℕ), (n - if Q then 1 else 0) = if Q then n - 1 else n := by
        intro Q _ n; split_ifs <;> omega
      rw [hSubIf, hSubIf, hSubIf] at hInv1
      have hT' := hT.2 r; have hTG : isGameQuery (Sum.inr gq : Nat ⊕ AuthQuery S) = true := rfl
      simp only [hTG, ↓reduceIte, Nat.succ_sub_one] at hT'
      rcases ih r remT' _ _ _ bs1 hT' (hRR.2 r) (hS.2 r) (hR.2 r) hInv1 y hy' with
        ⟨hInvF, hNB2, hAb2, hDh2, hB22⟩
      exact ⟨hInvF, hNB1.trans hNB2, fun h => hAb2 (hAb1 h), fun h => hDh2 (hDh1 h),
        fun s h => hB22 s (hB21 s h)⟩

end Proofs.SignalPqxdh.Security
