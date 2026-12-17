/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.FgGapDhE -- proof-setup: allow-public-import
import ProofLib.Solvers
import VCVio.EvalDist.Monad.Basic
import Computational.Proofs.SpecLemmas.SignalPqxdh.Game

public section

open SignalPqxdh OracleSpec OracleComp MeasureTheory SignalPqxdh.Security
open scoped ENNReal

namespace Proofs.SignalPqxdh.Security.FgGapDh

open _root_.SignalPqxdh.Security.FgGapDh

theorem computeOptPosPure_left_len32_fgOptLeftRep (P : Primitives) (hWF : WellFormedPrimitivesδ P)
    (uSk ekASk ekAPk : Bytes) (hLen : ekASk.length = 32) (opkB? : Option (UInt32 × Bytes)) :
    FgOptLeftRep P uSk (computeOptPosPure P ekASk ekAPk (opkB?.map (fun (_, opkPk) => ([], opkPk))))
      (opkB?.map (fun (_, opkPk) => P.x25519 ekASk opkPk)) := by
  cases opkB? with
  | none => trivial
  | some p =>
    rcases p with ⟨_, opkPk⟩; dsimp only [Option.map, computeOptPosPure]
    rw [computeTwoSideOrPairPosPure_left_len32 P ekASk [] ekAPk opkPk hLen]
    exact ⟨hWF.x25519_len ekASk opkPk, Or.inl rfl⟩

theorem computeOptPosPure_nil_uSk_fgOptLeftRep (P : Primitives) (hWF : WellFormedPrimitivesδ P)
    (uSk : Bytes) (opkB? : Option (UInt32 × Bytes))
    (hopk : match opkB? with | none => True | some (_, opkPk) => onCurveKeyLocal P opkPk) :
    FgOptLeftRep P uSk (computeOptPosPure P [] (P.x25519Base uSk) (opkB?.map (fun (_, opkPk) => ([], opkPk))))
      (opkB?.map (fun (_, opkPk) => P.x25519 uSk opkPk)) := by
  cases opkB? with
  | none => trivial
  | some p =>
    rcases p with ⟨_, opkPk⟩; dsimp only [Option.map, computeOptPosPure, computeTwoSideOrPairPosPure_nil_nil]
    exact fgPosLeftRep_mkPair_left P hWF uSk opkPk hopk

@[expose] def FgSlotReps.ofDh1 (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P)
    (uSk vSk : Bytes) (huSk : uSk.length = 32) (hvSk : vSk.length = 32) : FgSlotReps P :=
  FgSlotReps.mkSide P hP vSk uSk vSk vSk hvSk huSk hvSk hvSk true true true true

theorem computeTwoSideOrPairPosPure_erasePrin_fgPosRightRep
    (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P) (uIdx : ℕ)
    (uSk : Bytes) (k : Nat) (kEntry : PrincipalEntry) (pk : Bytes)
    (hk : kEntry.secIKA0.length = 32 ∧ kEntry.ikAPk = P.x25519Base kEntry.secIKA0 ∧
      ((k == uIdx) = true → kEntry.secIKA0 = uSk))
    (hpk : onCurveKeyLocal P pk) :
    FgPosRightRep P uSk
      (computeTwoSideOrPairPosPure P [] (erasePrincipalEntryFg uIdx k kEntry).secIKA0 pk kEntry.ikAPk)
      (P.x25519 kEntry.secIKA0 pk) := by
  dsimp only [erasePrincipalEntryFg]
  by_cases hIdx : (k == uIdx) = true
  · have hSk := hk.2.2 hIdx
    simp only [hIdx, ↓reduceIte, computeTwoSideOrPairPosPure_nil_nil, hk.2.1, hSk]
    exact fgPosRightRep_mkPair_right P hP.toWellFormedPrimitivesδ uSk pk hpk
  · simp only [Bool.eq_false_iff.mpr hIdx, Bool.false_eq_true, ↓reduceIte,
      computeTwoSideOrPairPosPure_nil_right_len32 P kEntry.secIKA0 pk kEntry.ikAPk hk.1]
    exact fgPosRightRep_mkSecret P uSk _ (hP.x25519_len _ _)

@[expose] def deadDh1 {S : Setup} (uIdx : ℕ) (hst : KeyIndFgCutoffState S) : Bool :=
  match hst.base.principals.find? (fun (u, _) => u == uIdx) with
  | some (_, uEntry) => uEntry.corrupted
  | none => false

theorem deadDh1_eq_of_principals {S : Setup} (uIdx : ℕ) {hst1 hst2 : KeyIndFgCutoffState S}
    (hPrin : hst2.base.principals = hst1.base.principals) : deadDh1 uIdx hst2 = deadDh1 uIdx hst1 := by
  unfold deadDh1; rw [hPrin]

private theorem find?_map_corrupted (uIdx u : ℕ) (ps : List (Nat × PrincipalEntry)) :
    (ps.map (fun (idx, e) => if idx == u then (idx, { e with corrupted := true }) else (idx, e))).find?
      (fun (idx, _) => idx == uIdx) =
    (ps.find? (fun (idx, _) => idx == uIdx)).map
      (fun (idx, e) => if idx == u then (idx, { e with corrupted := true }) else (idx, e)) := by
  rw [List.find?_map]; congr 1; congr 1; funext ⟨_, _⟩; dsimp; split_ifs <;> rfl

theorem deadDh1_map_corrupted_of_ne {S : Setup} (uIdx u : ℕ) (hNe : (u == uIdx) = false)
    (hst : KeyIndFgCutoffState S) :
    deadDh1 uIdx { hst with base := { hst.base with principals := hst.base.principals.map (fun (idx, e) =>
        if idx == u then (idx, { e with corrupted := true }) else (idx, e)) } } = deadDh1 uIdx hst := by
  unfold deadDh1; dsimp only; rw [find?_map_corrupted]
  cases hF : hst.base.principals.find? (fun (idx, _) => idx == uIdx) with
  | none => rfl
  | some p =>
    rcases p with ⟨u0, _⟩
    have hu0 := beq_iff_eq.mp (List.find?_some (p := fun x : Nat × PrincipalEntry => x.1 == uIdx) hF)
    subst hu0; dsimp only [Option.map]
    rw [beq_eq_false_iff_ne.mpr (Ne.symm (beq_eq_false_iff_ne.mp hNe))]; rfl

theorem deadDh1_map_corrupted_eq_true_of_eq {S : Setup} (uIdx u : ℕ) (hEq : (u == uIdx) = true)
    (hst : KeyIndFgCutoffState S) (u0 : ℕ) (uEntry : PrincipalEntry)
    (hF : hst.base.principals.find? (fun (idx, _) => idx == u) = some (u0, uEntry)) :
    deadDh1 uIdx { hst with base := { hst.base with principals := hst.base.principals.map (fun (idx, e) =>
        if idx == u then (idx, { e with corrupted := true }) else (idx, e)) } } = true := by
  have huEq := beq_iff_eq.mp hEq; subst huEq
  unfold deadDh1; dsimp only; rw [find?_map_corrupted, hF]
  have hu0 : (u0 == u) = true := List.find?_some (p := fun x : Nat × PrincipalEntry => x.1 == u) hF
  dsimp only [Option.map]; rw [hu0]; rfl

@[expose] def deadDh1Full {S : Setup} (uIdx bIdx : ℕ) (hst : KeyIndFgCutoffState S) : Bool :=
  deadDh1 uIdx hst || spkTargetRevealed bIdx hst

theorem badKeyIndFgDh1At_eq_false_of_deadDh1Full {S : Setup} (P : Primitives)
    (maxLen uIdx bIdx : ℕ) (hst : KeyIndFgCutoffState S) (hDead : deadDh1Full uIdx bIdx hst = true) :
    badKeyIndFgDh1At P maxLen uIdx bIdx hst.base hst.advRoLog = false := by
  rcases Bool.or_eq_true_iff.mp hDead with hD | hR
  · unfold deadDh1 at hD; unfold badKeyIndFgDh1At
    cases hF1 : hst.base.principals.find? (fun (u, _) => u == uIdx) with
    | none => simp [hF1] at hD
    | some ue =>
      rcases ue with ⟨_, _⟩; simp only [hF1] at hD
      cases hst.base.spkBundles.find? (fun (k, _) => spkBundleFlatIdxVal S k == bIdx) with
      | none => rfl | some kb => rcases kb with ⟨_, _⟩; simp [hD]
  · exact badKeyIndFgDh1At_eq_false_of_spkTargetRevealed P maxLen uIdx bIdx hst hR

theorem pqxdhKeyIndFgPreImpl_preserves_deadDh1Full {S : Setup} (P : Primitives)
    (uIdx bIdx : ℕ) (uSk vSk : Bytes) (q : KeyIndQuery S) (hst : KeyIndFgCutoffState S)
    (hDead : deadDh1Full uIdx bIdx hst = true) :
    ∀ x ∈ support ((pqxdhKeyIndFgPreImpl true uIdx bIdx (some uSk) (some vSk) S P q).run hst),
      deadDh1Full uIdx bIdx x.2 = true := fun x hx => by
  unfold deadDh1Full at hDead ⊢
  rcases Bool.or_eq_true_iff.mp hDead with hD | hR
  swap; · exact Bool.or_eq_true_iff.mpr (Or.inr
    (pqxdhKeyIndFgPreImpl_preserves_spkTargetRevealed true uIdx bIdx (some uSk) (some vSk) P q hst hR x hx))
  refine Bool.or_eq_true_iff.mpr (Or.inl ?_)
  have hUnch : x.2.base.principals = hst.base.principals → deadDh1 uIdx x.2 = true :=
    fun hP => (deadDh1_eq_of_principals uIdx hP).trans hD
  unfold deadDh1 at hD
  cases hFP : hst.base.principals.find? (fun (u, _) => u == uIdx) with
  | none => simp [hFP] at hD
  | some p0 =>
    rcases p0 with ⟨u0, uEntry0⟩; simp only [hFP] at hD
    have hu0Eq := beq_iff_eq.mp (List.find?_some (p := fun x : Nat × PrincipalEntry => x.1 == uIdx) hFP)
    subst hu0Eq
    refine mem_support_pqxdhKeyIndFgPreImpl_elim true u0 bIdx (some uSk) (some vSk) P q hst x hx
      (fun hP _ _ _ => hUnch hP) (fun u _ _ hAny hB => ?_) (fun u u1 entry1 _ hFU hB => ?_)
      (fun _ _ _ _ _ _ _ hB => hUnch (by rw [hB])) (fun _ _ _ _ _ _ _ hB => hUnch (by rw [hB]))
      (fun _ _ _ hB => hUnch (by rw [hB])) (fun _ _ _ hP _ _ _ => hUnch hP)
      (fun _ _ _ _ _ hP _ _ _ => hUnch hP) (fun _ _ hB => hUnch (by rw [hB]))
    · have hNe : (u.val == u0) = false := by
        cases hEqB : (u.val == u0) with
        | false => rfl
        | true =>
          have hAnyT := List.any_eq_true (p := fun x : Nat × PrincipalEntry => x.1 == u.val) |>.mpr
            ⟨(u0, uEntry0), List.mem_of_find?_eq_some hFP, beq_iff_eq.mpr (beq_iff_eq.mp hEqB).symm⟩
          rw [hAny] at hAnyT; cases hAnyT
      unfold deadDh1; rw [hB]; dsimp only [List.find?]; rw [hNe, hFP]; exact hD
    · rw [deadDh1_eq_of_principals u0 (hst1 := { hst with base := { hst.base with
        principals := hst.base.principals.map (fun (idx, e) =>
          if idx == u.val then (idx, { e with corrupted := true }) else (idx, e)) } }) (by rw [hB])]
      by_cases hEqU : (u.val == u0) = true
      · exact deadDh1_map_corrupted_eq_true_of_eq u0 u.val hEqU hst u1 entry1 hFU
      · rw [deadDh1_map_corrupted_of_ne u0 u.val (Bool.eq_false_iff.mpr hEqU) hst]
        unfold deadDh1; rw [hFP]; exact hD

@[expose] def FgSimInvDh1 (S : Setup) (b : QueryBudget) (P : Primitives) (R : FgSlotReps P)
    (uIdx bIdx : ℕ) (uSk vSk : Bytes)
    (rem : ℕ) (hst : KeyIndFgCutoffState S) (st : FgKeyIndSimState S) : Prop :=
  st.base = eraseStateFg true uIdx bIdx hst.base ∧
  FgAdvEq P st.advRoLog hst.advRoLog st.advKeyPows hst.base.advKeys ∧
  FgCacheRel R b.q_total st.fgL st.rawRoCache hst.base.roCache ∧
  st.fgL.length + rem ≤ b.q_total ∧ hst.advRoLog.length + rem ≤ b.q_total ∧
  ValidKeyIndEcFg S hst.base ∧ spkTargetIsV bIdx (P.x25519Base vSk) hst = true ∧
  (∀ kv ∈ hst.base.principals, kv.2.secIKA0.length = 32 ∧ kv.2.ikAPk = P.x25519Base kv.2.secIKA0 ∧
    ((kv.1 == uIdx) = true → kv.2.secIKA0 = uSk)) ∧
  (∀ kv ∈ hst.base.spkBundles, kv.2.spkSk.length = 32 ∧ kv.2.spkPk = P.x25519Base kv.2.spkSk ∧
    ((spkBundleFlatIdxVal S kv.1 == bIdx) = true → kv.2.spkSk = vSk)) ∧
  (∀ kv ∈ hst.base.opkEntries, kv.2.opkSk.length = 32 ∧ kv.2.opkPk = P.x25519Base kv.2.opkSk) ∧
  (∀ s ∈ hst.base.sessions, s.ekASk.length = 32 ∧ s.hdr.ekAPk = P.x25519Base s.ekASk)

theorem fgSimInvDh1_empty (S : Setup) (b : QueryBudget) (P : Primitives)
    (R : FgSlotReps P) (uIdx bIdx : ℕ) (uSk vSk : Bytes) (secb : Bool) :
    FgSimInvDh1 S b P R uIdx bIdx uSk vSk b.q_total
      (KeyIndFgCutoffState.empty S secb) (FgKeyIndSimState.empty S secb) :=
  ⟨rfl, ⟨rfl, rfl, (fun _ h => nomatch h)⟩, ⟨Nat.zero_le _, rfl, List.Forall₂.nil⟩,
    by change 0 + b.q_total ≤ b.q_total; bound_solve, by simp [KeyIndFgCutoffState.empty],
    validKeyIndEcFg_empty S secb, rfl, (fun _ h => nomatch h), (fun _ h => nomatch h),
    (fun _ h => nomatch h), (fun _ h => nomatch h)⟩

theorem fgSimInvDh1_terminal_le (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (R : FgSlotReps P) (maxLen uIdx bIdx : ℕ)
    (uSk vSk : Bytes) (_a : Bool) (rem : ℕ) (hst : KeyIndFgCutoffState S) (st : FgKeyIndSimState S)
    (_hDead : deadDh1Full uIdx bIdx hst = false)
    (hInv : FgSimInvDh1 S b P R uIdx bIdx uSk vSk rem hst st) :
    𝒟[(pure (badKeyIndFgDh1At P maxLen uIdx bIdx hst.base hst.advRoLog) : ProbComp Bool)] {true} ≤
      𝒟[(pure (P.pow8 (pureExtractCdhFromSimState S P P.isValidDhTriple true b.q_total
          (P.x25519Base uSk) (P.x25519Base vSk) st) ==
        P.pow8 (P.x25519 uSk (P.x25519Base vSk))) : ProbComp Bool)] {true} := by
  by_cases hBad : badKeyIndFgDh1At P maxLen uIdx bIdx hst.base hst.advRoLog = true
  swap; · rw [Bool.eq_false_iff.mpr hBad]; simp
  rcases hInv with ⟨hBaseEq, hAdvEq, _, _, hAdvLen, _, _, hPrins, hSpks, _, _⟩
  have hBad' := hBad; unfold badKeyIndFgDh1At at hBad'
  cases hFP : hst.base.principals.find? (fun (u, _) => u == uIdx) with
  | none => rw [hFP] at hBad'; cases hBad'
  | some up =>
    rcases up with ⟨u0, uEntry⟩; rw [hFP] at hBad'
    cases hFB : hst.base.spkBundles.find? (fun (k, _) => spkBundleFlatIdxVal S k == bIdx) with
    | none => rw [hFB] at hBad'; cases hBad'
    | some kb =>
      rcases kb with ⟨k, bEntry⟩; rw [hFB] at hBad'; dsimp only at hBad'
      have hAny := (Bool.and_eq_true_iff.mp hBad').2
      have huEq := (hPrins (u0, uEntry) (List.mem_of_find?_eq_some hFP)).2.2
        (List.find?_some (p := fun x : Nat × PrincipalEntry => x.1 == uIdx) hFP)
      have hb := hSpks (k, bEntry) (List.mem_of_find?_eq_some hFB)
      have hbSkEq := hb.2.2 (List.find?_some (p := fun x : (Nat × Nat) × SpkBundleEntry => spkBundleFlatIdxVal S x.1 == bIdx) hFB)
      rw [huEq, hb.2.1, hbSkEq] at hAny
      have hSpkEq : st.base.spkBundles = eraseSpkBundlesFg S bIdx hst.base.spkBundles := by rw [hBaseEq]; rfl
      have hSessEq : st.base.sessions = hst.base.sessions := by rw [hBaseEq]; rfl
      have hRespEq : st.base.respSessions = hst.base.respSessions := by rw [hBaseEq]; rfl
      rw [hBad, pureExtractCdhFromSimState_dh1_wins_of_mem S P hP.toWellFormedPrimitivesδ b.q_total uSk vSk st (by
        rcases Bool.or_eq_true_iff.mp hAny with hAny12 | hAny3
        · rcases Bool.or_eq_true_iff.mp hAny12 with hAny1 | hAny2
          · rcases List.any_eq_true.mp hAny1 with ⟨sec, hSecTake, hSecEq⟩
            have hSecMemTake : sec ∈ st.advRoLog.take b.q_total := by
              rw [hAdvEq.1, List.take_of_length_le (by bound_solve)]; exact List.mem_of_mem_take hSecTake
            exact Or.inl (by rw [← beq_iff_eq.mp hSecEq]; exact List.mem_map_of_mem hSecMemTake)
          · rcases List.any_eq_true.mp hAny2 with ⟨s, hsTake, hsEq⟩
            exact Or.inr (Or.inl (by rw [hSessEq, hSpkEq, hAdvEq.2.1, ← beq_iff_eq.mp hsEq]; exact List.mem_map_of_mem hsTake))
        · rcases List.any_eq_true.mp hAny3 with ⟨r, hrTake, hrEq⟩
          exact Or.inr (Or.inr (by rw [hRespEq, hSpkEq, ← beq_iff_eq.mp hrEq]; exact List.mem_map_of_mem hrTake)))]

/-! ## Unified 4-case step coupling (`DH1`, `DH2`, `DH3`, `DH4`) -/

@[expose] def eraseOpkEntryCfg (S : Setup) (oIdx : ℕ) (k : ℕ × ℕ × ℕ) (e : OpkEntry) : OpkEntry :=
  if opkSlotFlatIdx S k == oIdx then { e with opkSk := [] } else e

@[expose] def eraseStateCfg {S : Setup} (ePrin eSpk eOpk eSess : Option ℕ) (st : KeyIndState S) : KeyIndState S :=
  { st with
    principals := ePrin.elim st.principals (erasePrincipalsFg · st.principals)
    spkBundles := eSpk.elim st.spkBundles (eraseSpkBundlesFg S · st.spkBundles)
    opkEntries := eOpk.elim st.opkEntries (fun idx => st.opkEntries.map (fun (k, e) => (k, eraseOpkEntryCfg S idx k e)))
    sessions   := eSess.elim st.sessions (eraseSessionsFg · st.sessions)
    roCache    := [] }

@[expose] def FgSimInvCfg (S : Setup) (b : QueryBudget) (P : Primitives) (R : FgSlotReps P)
    (ePrin eSpk eOpk eSess : Option ℕ) (prinSk spkSk opkSk sessSk : Bytes)
    (rem : ℕ) (hst : KeyIndFgCutoffState S) (st : FgKeyIndSimState S) : Prop :=
  st.base = eraseStateCfg ePrin eSpk eOpk eSess hst.base ∧
  FgAdvEq P st.advRoLog hst.advRoLog st.advKeyPows hst.base.advKeys ∧
  FgCacheRel R b.q_total st.fgL st.rawRoCache hst.base.roCache ∧
  st.fgL.length + rem ≤ b.q_total ∧ hst.advRoLog.length + rem ≤ b.q_total ∧
  ValidKeyIndEcFg S hst.base ∧
  (∀ kv ∈ hst.base.principals, kv.2.secIKA0.length = 32 ∧ kv.2.ikAPk = P.x25519Base kv.2.secIKA0 ∧
    (∀ idx, ePrin = some idx → (kv.1 == idx) = true → kv.2.secIKA0 = prinSk)) ∧
  (∀ kv ∈ hst.base.spkBundles, kv.2.spkSk.length = 32 ∧ kv.2.spkPk = P.x25519Base kv.2.spkSk ∧
    (∀ idx, eSpk = some idx → (spkBundleFlatIdxVal S kv.1 == idx) = true → kv.2.spkSk = spkSk)) ∧
  (∀ kv ∈ hst.base.opkEntries, kv.2.opkSk.length = 32 ∧ kv.2.opkPk = P.x25519Base kv.2.opkSk ∧
    (∀ idx, eOpk = some idx → (opkSlotFlatIdx S kv.1 == idx) = true → kv.2.opkSk = opkSk)) ∧
  (∀ s ∈ hst.base.sessions, s.ekASk.length = 32 ∧ s.hdr.ekAPk = P.x25519Base s.ekASk ∧
    (∀ idx, eSess = some idx → (initSessionSlotIdx s.sid == idx) = true → s.ekASk = sessSk))

theorem spkTargetIsV_of_inv {S : Setup} {P : Primitives} {bIdx : ℕ} {vSk : Bytes} {hst : KeyIndFgCutoffState S}
    (hSpks : ∀ kv ∈ hst.base.spkBundles, kv.2.spkSk.length = 32 ∧ kv.2.spkPk = P.x25519Base kv.2.spkSk ∧
      ((spkBundleFlatIdxVal S kv.1 == bIdx) = true → kv.2.spkSk = vSk)) :
    spkTargetIsV bIdx (P.x25519Base vSk) hst = true :=
  List.all_eq_true.mpr fun ⟨k, b⟩ hM => by
    by_cases hI : (spkBundleFlatIdxVal S k == bIdx) = true
    · simp only [hI, Bool.not_true, Bool.false_or, beq_iff_eq]
      rw [(hSpks (k, b) hM).2.1, (hSpks (k, b) hM).2.2 hI]
    · simp [Bool.eq_false_iff.mpr hI]

private theorem eraseOpkEntryCfg_opkPk (S : Setup) (oIdx : ℕ) (k : ℕ × ℕ × ℕ) (e : OpkEntry) :
    (eraseOpkEntryCfg S oIdx k e).opkPk = e.opkPk := by
  unfold eraseOpkEntryCfg; split_ifs <;> rfl

private theorem eraseOpkEntryCfg_consumed (S : Setup) (oIdx : ℕ) (k : ℕ × ℕ × ℕ) (e : OpkEntry) :
    (eraseOpkEntryCfg S oIdx k e).consumed = e.consumed := by
  unfold eraseOpkEntryCfg; split_ifs <;> rfl

theorem onCurveKeyLocal_spk_of_koskBundleOk (P : Primitives)
    (principals : List (Nat × PrincipalEntry)) (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (opkEntries : List ((Nat × Nat × Nat) × OpkEntry)) (advKeys : List (Bytes × Bytes))
    (bundle : PreKeyBundleInput)
    (hSpks : ∀ kv ∈ spkBundles, kv.2.spkSk.length = 32 ∧ kv.2.spkPk = P.x25519Base kv.2.spkSk)
    (hAdv : ∀ kv ∈ advKeys, kv.1.length = 32 ∧ kv.2 = P.x25519Base kv.1)
    (hKosk : koskBundleOk P principals spkBundles opkEntries advKeys bundle = true) :
    onCurveKeyLocal P bundle.spkB := by
  unfold koskBundleOk at hKosk
  rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hKosk).1).2 with hG | hR
  · rcases List.any_eq_true.mp hG with ⟨⟨i, b⟩, hM, hB⟩
    rcases hSpks (i, b) hM with ⟨hL, hPk⟩
    exact Or.inr ⟨b.spkSk, hL, by rw [← hPk, (beq_iff_eq.mp hB).symm]⟩
  · exact onCurveKeyLocal_of_isAdvRegistered P advKeys bundle.spkB hAdv hR

theorem evalDist_bind_preSim_optScalar (P : Primitives) (isTgt : Bool) (optSk : Option Bytes) (V : Bytes)
    (hOpt : ∀ s, optSk = some s → s.length = 32 ∧ V = P.x25519Base s)
    (hNone : optSk = none → isTgt = false)
    {f g : Bytes → ProbComp Bool}
    (hStep : ∀ rawSk sk, rawSk.length = 32 → sk.length = 32 →
      (if isTgt then V else P.x25519Base rawSk) = P.x25519Base sk →
      (if isTgt then [] else rawSk) = (if isTgt then [] else sk) →
      (∀ s, optSk = some s → isTgt = true → sk = s) →
      𝒟[f sk] {true} ≤ 𝒟[g rawSk] {true}) :
    𝒟[(match optSk with | some s => if isTgt then pure s else sampleScalar32 | none => sampleScalar32) >>= f] {true} ≤
      𝒟[sampleScalar32 >>= g] {true} := by
  cases optSk with
  | none =>
    have hF := hNone rfl; subst hF
    exact evalDist_bind_true_mono_of_support sampleScalar32 _ _ fun rawSk h =>
      hStep rawSk rawSk (length_of_mem_support_sampleScalar32 h) (length_of_mem_support_sampleScalar32 h) rfl rfl (fun _ h => nomatch h)
  | some s =>
    obtain ⟨hsLen, rfl⟩ := hOpt s rfl
    cases isTgt with
    | true =>
      simp only [↓reduceIte, pure_bind]; rw [← evalDist_sampleScalar32_const (f s)]
      exact evalDist_bind_true_mono_of_support sampleScalar32 _ _ fun rawSk h =>
        hStep rawSk s (length_of_mem_support_sampleScalar32 h) hsLen rfl rfl (fun _ h _ => Option.some.inj h ▸ rfl)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact evalDist_bind_true_mono_of_support sampleScalar32 _ _ fun rawSk h =>
        hStep rawSk rawSk (length_of_mem_support_sampleScalar32 h) (length_of_mem_support_sampleScalar32 h) rfl rfl (fun _ _ h => nomatch h)

theorem fgPreInitPrin_false_eq {S : Setup} (idx : ℕ) (opt : Option Bytes) (P : Primitives) (u : Fin S.N_id) :
    fgPreInitPrin false idx opt S P u = fgPreInitPrin false 0 none S P u := by
  unfold fgPreInitPrin; cases opt <;> simp

structure FgStepDeadHooks {S : Setup} (P : Primitives) (useDh1 : Bool) (targetIdx : ℕ)
    (ePrin eSpk eOpk : Option ℕ) (prinSk spkSk : Bytes)
    (Dead : KeyIndFgCutoffState S → Bool) (hst : KeyIndFgCutoffState S)
    (k1 : KeyIndResponse × KeyIndFgCutoffState S → ProbComp Bool) (tgtAlive : PreKeyBundleInput → Prop) : Prop where
  hDeadSpk : ∀ spks', (∀ kv ∈ spks', kv.2.spkSk.length = 32 ∧ kv.2.spkPk = P.x25519Base kv.2.spkSk ∧
    (∀ idx, eSpk = some idx → (spkBundleFlatIdxVal S kv.1 == idx) = true → kv.2.spkSk = spkSk)) →
    Dead { hst with base := { hst.base with spkBundles := spks' } } = false
  hDeadOpk : ∀ hst' : KeyIndFgCutoffState S,
    hst'.base.principals = hst.base.principals → hst'.base.spkBundles = hst.base.spkBundles →
    hst'.base.sessions = hst.base.sessions →
    (∀ idx, eOpk = some idx → hst'.base.opkEntries.map (fun (k, e) => (k, e.opkPk)) =
      hst.base.opkEntries.map (fun (k, e) => (k, e.opkPk))) → Dead hst' = false
  hDeadConsPrin : ∀ (u : Fin S.N_id) (e : PrincipalEntry),
    hst.base.principals.any (fun (i, _) => i == u.val) = false → e.corrupted = false →
    (∀ idx, ePrin = some idx → (u.val == idx) = true → e.ikAPk = P.x25519Base prinSk) →
    Dead { hst with base := { hst.base with principals := (u.val, e) :: hst.base.principals } } = false
  hDeadCorrupt : ∀ (u : Fin S.N_id) u0 entry,
    hst.base.principals.find? (fun (idx, _) => idx == u.val) = some (u0, entry) →
    let hst' : KeyIndFgCutoffState S := { hst with base := { hst.base with
      principals := hst.base.principals.map (fun (idx, e) =>
        if idx == u.val then (idx, { e with corrupted := true }) else (idx, e)) } }
    if ePrin == some u.val then ∀ r, 𝒟[k1 (r, hst')] {true} = 0 else Dead hst' = false
  hDeadRevSpk : ∀ (u : Fin S.N_id) (j : Fin S.N_recv) k0 bEntry,
    hst.base.spkBundles.find? (fun (idx, _) => idx == (u.val, j.val)) = some (k0, bEntry) →
    eSpk = some (spkBundleFlatIdx S u j) →
    ∀ r, 𝒟[k1 (r, { hst with base := { hst.base with
      spkBundles := hst.base.spkBundles.map (fun (idx, b) =>
        if idx == (u.val, j.val) then (idx, { b with revealed := true }) else (idx, b)) } })] {true} = 0
  hDeadMapSess : ∀ (sid : SessionId S) (f : KeyIndInitiatorEntry S → KeyIndInitiatorEntry S),
    (∀ s, (f s).sid = s.sid) → (∀ s, (f s).peerIkPk = s.peerIkPk) →
    (∀ s, (f s).peerSpkPk = s.peerSpkPk) → (∀ s, (f s).peerOpkPk? = s.peerOpkPk?) →
    Dead { hst with base := { hst.base with sessions := hst.base.sessions.map (fun s =>
      if s.sid == sid then f s else s) } } = false
  hDeadConsSess : ∀ (bundle : PreKeyBundleInput) (sid : SessionId S)
    (s : KeyIndInitiatorEntry S) (roCache' : List (Bytes × DRKey)),
    s.sid = sid → s.peerIkPk = bundle.ikB → s.peerSpkPk = bundle.spkB →
    s.peerOpkPk? = bundle.opkB?.map Prod.snd →
    let hst' : KeyIndFgCutoffState S := { hst with base := { hst.base with
      sessions := s :: hst.base.sessions, roCache := roCache' } }
    ((!useDh1 && (initSessionSlotIdx sid == targetIdx)) = true → ¬ tgtAlive bundle → ∀ r, 𝒟[k1 (r, hst')] {true} = 0) ∧
    (((!useDh1 && (initSessionSlotIdx sid == targetIdx)) = true → tgtAlive bundle) → Dead hst' = false)

private theorem fgAcceptCore_le {S : Setup} {b : QueryBudget} {P : Primitives} {R : FgSlotReps P}
    {hst : KeyIndFgCutoffState S} {st : FgKeyIndSimState S}
    {k1 : KeyIndResponse × KeyIndFgCutoffState S → ProbComp Bool}
    {k2 : KeyIndResponse × FgKeyIndSimState S → ProbComp Bool} {rem : ℕ}
    (hCache : FgCacheRel R b.q_total st.fgL st.rawRoCache hst.base.roCache)
    (hFgLen : st.fgL.length + (rem + 1) ≤ b.q_total) (hSessLen : hst.base.sessions.length ≤ S.N_dh)
    (hUnch : 𝒟[k1 (.noneResp, hst)] {true} ≤ 𝒟[k2 (.noneResp, st)] {true})
    (hSenderIsSome : ∀ ikAPk, (findHonestPrincipal P (st.base.principals.take S.N_dh) ikAPk).isSome =
      (findHonestPrincipal P hst.base.principals ikAPk).isSome)
    (hChooseEq : ∀ rInit, choosePartnerDrKeyRandPure P st.base.sessions rInit =
      choosePartnerDrKeyRandPure P hst.base.sessions rInit)
    (hdr : HandshakeHdr) (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry)
    (accIn : AcceptKeysInput) (opkSk? opkPk? : Option Bytes) (pos1 pos2 pos3 : FgPoS) (pos4? : Option FgPoS)
    (sid : SessionId S) (chkSim : Bool) (mkHst : List (Bytes × DRKey) → KeyIndState S) (mkSim : KeyIndState S)
    (hMkHstSess : ∀ rc, (mkHst rc).sessions = hst.base.sessions)
    (hAccSome : (Model.acceptKeys P accIn).isSome = (!chkSim && (P.kemDecaps bEntry.pqspkSk hdr.kemCt).isSome))
    (hTuple : ∀ ss, chkSim = false → P.kemDecaps bEntry.pqspkSk hdr.kemCt = some ss →
      FgTupleRel R pos1 pos2 pos3 pos4? (P.x25519 bEntry.spkSk hdr.ikAPk)
        (P.x25519 kEntry.secIKA0 hdr.ekAPk) (P.x25519 bEntry.spkSk hdr.ekAPk)
        (opkSk?.map (fun sk => P.x25519 sk hdr.ekAPk)) ss)
    (hStep : ∀ r rEntry roCache' fgL',
      FgCacheRel R b.q_total fgL' st.rawRoCache roCache' → fgL'.length + rem ≤ b.q_total →
      𝒟[k1 (r, { hst with base := { (mkHst roCache') with respSessions := rEntry :: (mkHst roCache').respSessions } })] {true} ≤
      𝒟[k2 (r, { st with base := { mkSim with respSessions := rEntry :: mkSim.respSessions }, fgL := fgL' })] {true}) :
    𝒟[((do
          let some _ := Model.acceptKeys P accIn | return KeyIndResponse.noneResp
          let some ss := P.kemDecaps bEntry.pqspkSk hdr.kemCt | return KeyIndResponse.noneResp
          let (drKey, roCache') ← liftM (evalHkdfOrRo true P hst.base.roCache
            (buildSecrets (P.x25519 bEntry.spkSk hdr.ikAPk) (P.x25519 kEntry.secIKA0 hdr.ekAPk)
              (P.x25519 bEntry.spkSk hdr.ekAPk) (opkSk?.map (fun sk => P.x25519 sk hdr.ekAPk)) ss))
          set (mkHst roCache')
          recordKeyIndResp S P {
            sid := sid, respIkPk := kEntry.ikAPk, spkPk := bEntry.spkPk,
            opkPk? := opkPk?, pqspkPk := bEntry.pqspkPk, hdr := hdr,
            senderHonest := (findHonestPrincipal P hst.base.principals hdr.ikAPk).isSome,
            drKeyReal := drKey, drKeyRand := drKey }
          match findHonestPrincipal P hst.base.principals hdr.ikAPk with
          | some _ => return KeyIndResponse.acceptFreshResp
          | none => return KeyIndResponse.drKeyResp drKey).run hst.base >>=
        fun x => k1 (x.1, { base := x.2, advRoLog := hst.advRoLog }))] {true} ≤
    𝒟[((do
          if chkSim then return (.noneResp, st)
          let some ss := P.kemDecaps bEntry.pqspkSk hdr.kemCt | return (.noneResp, st)
          let (drKey, fgL') ← fgPatchPure P.isValidDhTriple b.q_total pos1 pos2 pos3 pos4? ss st.fgL
          let senderHonestOpt := findHonestPrincipal P (st.base.principals.take S.N_dh) hdr.ikAPk
          let rInit : KeyIndRespEntry S := {
            sid := sid, respIkPk := kEntry.ikAPk, spkPk := bEntry.spkPk,
            opkPk? := opkPk?, pqspkPk := bEntry.pqspkPk, hdr := hdr,
            senderHonest := senderHonestOpt.isSome, drKeyReal := drKey, drKeyRand := drKey }
          let drKeyRand ← choosePartnerDrKeyRandPure P st.base.sessions rInit
          let st' : FgKeyIndSimState S := { st with
            base := { mkSim with respSessions := { rInit with drKeyRand := drKeyRand } :: mkSim.respSessions },
            fgL := fgL' }
          match senderHonestOpt with
          | some _ => return (.acceptFreshResp, st')
          | none => return (.drKeyResp drKey, st')) >>= k2)] {true} := by
  by_cases hChk : chkSim = true
  · have hAccNone : Model.acceptKeys P accIn = none := by
      rw [← Option.not_isSome_iff_eq_none, Bool.not_eq_true, hAccSome, hChk]; rfl
    simp only [hAccNone, hChk, ↓reduceIte, StateT.run_pure, pure_bind]; exact hUnch
  have hChkF := Bool.eq_false_iff.mpr hChk
  simp only [hChkF, Bool.false_eq_true, ↓reduceIte]
  cases hDec : P.kemDecaps bEntry.pqspkSk hdr.kemCt with
  | none =>
    have hAccNone : Model.acceptKeys P accIn = none := by
      rw [← Option.not_isSome_iff_eq_none, Bool.not_eq_true, hAccSome, hDec]; simp
    simp only [hAccNone, StateT.run_pure, pure_bind]; exact hUnch
  | some ss =>
    obtain ⟨_, hAccOut⟩ := Option.isSome_iff_exists.mp
      (by rw [hAccSome, hChkF, hDec]; rfl : (Model.acceptKeys P accIn).isSome = true)
    simp only [hAccOut, StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set, bind_assoc, pure_bind]
    refine fgPatchPure_bind_le R hCache hFgLen (hTuple ss hChkF hDec)
      fun drKey roCache' fgL' hCache' hFgLen' => ?_
    dsimp only; rw [hChooseEq, hSenderIsSome hdr.ikAPk,
      recordKeyIndResp_run_eq_choosePartnerDrKeyRandPure P _ _ (by rw [hMkHstSess]; exact hSessLen), hMkHstSess]
    simp only [bind_assoc, pure_bind]
    refine evalDist_bind_true_mono_of_support (choosePartnerDrKeyRandPure P hst.base.sessions _) _ _ fun _ _ => ?_
    have hSS := hSenderIsSome hdr.ikAPk
    cases h1 : findHonestPrincipal P hst.base.principals hdr.ikAPk <;>
      cases h2 : findHonestPrincipal P (st.base.principals.take S.N_dh) hdr.ikAPk <;>
      simp only [h1, h2, Option.isSome_none, Option.isSome_some, Bool.false_eq_true, Bool.true_eq_false] at hSS <;>
      simp only [StateT.run_pure, pure_bind] <;>
      simpa [hMkHstSess] using hStep _ _ roCache' fgL' hCache' hFgLen'

theorem invToSome {α : Type} {f : α → ℕ} {P1 P2 P3 : α → Prop} {k : ℕ} {l : List α}
    (h : ∀ x ∈ l, P1 x ∧ P2 x ∧ ((f x == k) = true → P3 x)) :
    ∀ x ∈ l, P1 x ∧ P2 x ∧ (∀ i, some k = some i → (f x == i) = true → P3 x) :=
  fun x hx => ⟨(h x hx).1, (h x hx).2.1, fun _ hi => by cases hi; exact (h x hx).2.2⟩

theorem invToNone {α : Type} {f : α → ℕ} {P1 P2 P3 : α → Prop} {l : List α}
    (h : ∀ x ∈ l, P1 x ∧ P2 x) :
    ∀ x ∈ l, P1 x ∧ P2 x ∧ (∀ i, (none : Option ℕ) = some i → (f x == i) = true → P3 x) :=
  fun x hx => ⟨(h x hx).1, (h x hx).2, fun _ hi => nomatch hi⟩

theorem invOfSome {α : Type} {f : α → ℕ} {P1 P2 P3 : α → Prop} {k : ℕ} {l : List α}
    (h : ∀ x ∈ l, P1 x ∧ P2 x ∧ (∀ i, some k = some i → (f x == i) = true → P3 x)) :
    ∀ x ∈ l, P1 x ∧ P2 x ∧ ((f x == k) = true → P3 x) :=
  fun x hx => ⟨(h x hx).1, (h x hx).2.1, (h x hx).2.2 k rfl⟩

theorem invOfNone {α : Type} {f : α → ℕ} {P1 P2 P3 : α → Prop} {o : Option ℕ} {l : List α}
    (h : ∀ x ∈ l, P1 x ∧ P2 x ∧ (∀ i, o = some i → (f x == i) = true → P3 x)) :
    ∀ x ∈ l, P1 x ∧ P2 x :=
  fun x hx => ⟨(h x hx).1, (h x hx).2.1⟩

theorem fgStepCoupling_cfg (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (R : FgSlotReps P)
    (useDh1 : Bool) (targetIdx bIdx : ℕ) (uSk : Bytes) (vSk? : Option Bytes) (V : Bytes)
    (ePrin eSpk eOpk eSess : Option ℕ) (prinSk spkSk opkSk sessSk : Bytes)
    (huSk : uSk.length = 32) (hPrinLen : ∀ idx, ePrin = some idx → prinSk.length = 32)
    (hSpkLen : ∀ vSk, vSk? = some vSk → vSk.length = 32)
    (hSessSync : useDh1 = false → eSess = some targetIdx ∧ sessSk = uSk)
    (hSpkSync : ∀ vSk, vSk? = some vSk → eSpk = some bIdx ∧ spkSk = vSk ∧ V = P.x25519Base vSk)
    (hNoSpk : vSk? = none → eSpk = none ∧ ∀ (u : Fin S.N_id) (j : Fin S.N_recv), (spkBundleFlatIdx S u j == bIdx) = false)
    (Dead : KeyIndFgCutoffState S → Bool) (q : KeyIndQuery S) (rem : ℕ)
    (hNoInitSess : (∀ u i bd, q = .initiateOPK u i bd → useDh1 = true → eSess = none) ∧
      (∀ u i bd, q = .initiateNoOPK u i bd → useDh1 = true → eSess = none))
    (hNoOpkGen : ∀ u j o, q = .genOPK u j o → eOpk = none)
    (hst : KeyIndFgCutoffState S) (st : FgKeyIndSimState S)
    (hDead : Dead hst = false)
    (hInv : FgSimInvCfg S b P R ePrin eSpk eOpk eSess prinSk spkSk opkSk sessSk (rem + 1) hst st)
    (preImpl : QueryImpl (keyIndSpec S) (StateT (KeyIndFgCutoffState S) ProbComp))
    (simStep : (q : KeyIndQuery S) → FgKeyIndSimState S → ProbComp (KeyIndResponse × FgKeyIndSimState S))
    (hPre : match q with
      | .initPrin u => preImpl (.initPrin u) = liftFgBase (fgPreInitPrin ePrin.isSome (ePrin.getD 0) (ePrin.map fun _ => prinSk) S P u)
      | _ => preImpl q = pqxdhKeyIndFgPreImpl useDh1 targetIdx bIdx (some uSk) vSk? S P q)
    (hSim : match q with
      | .initPrin u => simStep (.initPrin u) st = fgKeyIndStepPure P P.isValidDhTriple ePrin.isSome (ePrin.getD 0) bIdx S b.q_total (P.x25519Base prinSk) V (.initPrin u) st
      | .acceptOPK k j o hdr => simStep (.acceptOPK k j o hdr) st =
          fgRunAcceptOPKGen P P.isValidDhTriple S b.q_total eOpk.isNone
            (match eOpk with
             | none => fun oEntry ek => mkSecretPosPure P (P.x25519 oEntry.opkSk ek)
             | some _ => fun oEntry ek => computeTwoSideOrPairPosPure P [] oEntry.opkSk ek oEntry.opkPk)
            k j o hdr st
      | _ => simStep q st = fgKeyIndStepPure P P.isValidDhTriple useDh1 targetIdx bIdx S b.q_total (P.x25519Base uSk) V q st)
    (k1 : KeyIndResponse × KeyIndFgCutoffState S → ProbComp Bool)
    (k2 : KeyIndResponse × FgKeyIndSimState S → ProbComp Bool)
    (hCont : ∀ r hst' st', Dead hst' = false →
      FgSimInvCfg S b P R ePrin eSpk eOpk eSess prinSk spkSk opkSk sessSk rem hst' st' →
      𝒟[k1 (r, hst')] {true} ≤ 𝒟[k2 (r, st')] {true})
    (tgtAlive : PreKeyBundleInput → Prop)
    (hooks : FgStepDeadHooks P useDh1 targetIdx ePrin eSpk eOpk prinSk spkSk Dead hst k1 tgtAlive)
    (hInitPos1 : ∀ u0 uEntry (bundle : PreKeyBundleInput),
      (u0, uEntry) ∈ hst.base.principals →
      koskBundleOk P hst.base.principals hst.base.spkBundles hst.base.opkEntries hst.base.advKeys bundle = true →
      R.Rep1 (computeTwoSideOrPairPosPure P
        (ePrin.elim uEntry (erasePrincipalEntryFg · u0 uEntry)).secIKA0
        (lookupSpkSkTake S P (eSpk.elim hst.base.spkBundles (eraseSpkBundlesFg S · hst.base.spkBundles)) st.advKeyPows bundle.spkB)
        uEntry.ikAPk bundle.spkB) (P.x25519 uEntry.secIKA0 bundle.spkB))
    (hInitOpt : ∀ (ekASk ekAPk : Bytes) (opkB? : Option (UInt32 × Bytes)),
      ekASk.length = 32 →
      R.Rep4 (computeOptPosPure P ekASk ekAPk (opkB?.map (fun (_, opkPk) => ([], opkPk))))
        (opkB?.map (fun (_, opkPk) => P.x25519 ekASk opkPk)))
    (hInitTgtSlots : useDh1 = false → ∀ (bundle : PreKeyBundleInput),
      tgtAlive bundle →
      koskBundleOk P hst.base.principals hst.base.spkBundles hst.base.opkEntries hst.base.advKeys bundle = true →
      onCurveKeyLocal P bundle.ikB →
      (match bundle.opkB? with | none => True | some (_, opkPk) => onCurveKeyLocal P opkPk) →
      R.Rep2 (computeTwoSideOrPairPosPure P [] [] (P.x25519Base uSk) bundle.ikB) (P.x25519 uSk bundle.ikB) ∧
      R.Rep3 (computeTwoSideOrPairPosPure P [] [] (P.x25519Base uSk) bundle.spkB) (P.x25519 uSk bundle.spkB) ∧
      R.Rep4 (computeOptPosPure P [] (P.x25519Base uSk) (bundle.opkB?.map (fun (_, opkPk) => ([], opkPk))))
        (bundle.opkB?.map (fun (_, opkPk) => P.x25519 uSk opkPk)))
    (hAcceptSlots : ∀ (hdr : HandshakeHdr) k0 kEntry kb0 bEntry,
      (k0, kEntry) ∈ hst.base.principals → (kb0, bEntry) ∈ hst.base.spkBundles →
      onCurveKeyLocal P hdr.ikAPk → onCurveKeyLocal P hdr.ekAPk →
      R.Rep1 (computeTwoSideOrPairPosPure P [] (eSpk.elim bEntry (eraseSpkBundleEntryFg S · kb0 bEntry)).spkSk hdr.ikAPk bEntry.spkPk)
        (P.x25519 bEntry.spkSk hdr.ikAPk) ∧
      R.Rep2 (computeTwoSideOrPairPosPure P [] (ePrin.elim kEntry (erasePrincipalEntryFg · k0 kEntry)).secIKA0 hdr.ekAPk kEntry.ikAPk)
        (P.x25519 kEntry.secIKA0 hdr.ekAPk) ∧
      R.Rep3 (computeTwoSideOrPairPosPure P [] (eSpk.elim bEntry (eraseSpkBundleEntryFg S · kb0 bEntry)).spkSk hdr.ekAPk bEntry.spkPk)
        (P.x25519 bEntry.spkSk hdr.ekAPk))
    (hAcceptOpk4 : ∀ (hdr : HandshakeHdr) ko0 oEntry,
      (ko0, oEntry) ∈ hst.base.opkEntries → onCurveKeyLocal P hdr.ekAPk →
      R.Rep4 (some (match eOpk with
        | none => mkSecretPosPure P (P.x25519 oEntry.opkSk hdr.ekAPk)
        | some oIdx => computeTwoSideOrPairPosPure P [] (eraseOpkEntryCfg S oIdx ko0 oEntry).opkSk hdr.ekAPk oEntry.opkPk))
        (some (P.x25519 oEntry.opkSk hdr.ekAPk))) :
    𝒟[(preImpl q).run hst >>= k1] {true} ≤ 𝒟[simStep q st >>= k2] {true} := by
  rcases hInv with ⟨hBaseEq, hAdvEq, hCache, hFgLen, hAdvLen, hValidEc, hPrins, hSpks, hOpks, hSess⟩
  have hFg' : st.fgL.length + rem ≤ b.q_total := by bound_solve
  have hAdv' : hst.advRoLog.length + rem ≤ b.q_total := by bound_solve
  have hUnch : 𝒟[k1 (.noneResp, hst)] {true} ≤ 𝒟[k2 (.noneResp, st)] {true} :=
    hCont .noneResp hst st hDead ⟨hBaseEq, hAdvEq, hCache, hFg', hAdv', hValidEc, hPrins, hSpks, hOpks, hSess⟩
  have hLengths := validKeyIndEc_lengths_le_fg S P hst.base hValidEc
  let fPrin : ℕ → PrincipalEntry → PrincipalEntry := fun i e => ePrin.elim e (erasePrincipalEntryFg · i e)
  let fSpk : ℕ × ℕ → SpkBundleEntry → SpkBundleEntry := fun i b => eSpk.elim b (eraseSpkBundleEntryFg S · i b)
  let fOpk : ℕ × ℕ × ℕ → OpkEntry → OpkEntry := fun i e => eOpk.elim e (eraseOpkEntryCfg S · i e)
  let fSess : KeyIndInitiatorEntry S → KeyIndInitiatorEntry S := fun s => eSess.elim s (eraseSessionEntryFg · s)
  have hPrIk : ∀ i e, (fPrin i e).ikAPk = e.ikAPk := fun _ _ => by cases ePrin <;> simp [fPrin]
  have hSpPqSk : ∀ i b, (fSpk i b).pqspkSk = b.pqspkSk := fun _ _ => by cases eSpk <;> simp [fSpk]
  have hSpPk : ∀ i b, (fSpk i b).spkPk = b.spkPk := fun _ _ => by cases eSpk <;> simp [fSpk]
  have hSpPqPk : ∀ i b, (fSpk i b).pqspkPk = b.pqspkPk := fun _ _ => by cases eSpk <;> simp [fSpk]
  have hPrinFind : ∀ idx, st.base.principals.find? (fun (i, _) => i == idx) =
      (hst.base.principals.find? (fun (i, _) => i == idx)).map (fun (i, e) => (i, fPrin i e)) := fun idx => by
    rw [hBaseEq]; cases ePrin with
    | none => simp [eraseStateCfg, fPrin]
    | some k => simpa [eraseStateCfg, fPrin] using find?_idx_erasePrincipalsFg k idx hst.base.principals
  have hSpkFind : ∀ idx, st.base.spkBundles.find? (fun (i, _) => i == idx) =
      (hst.base.spkBundles.find? (fun (i, _) => i == idx)).map (fun (i, b) => (i, fSpk i b)) := fun idx => by
    rw [hBaseEq]; cases eSpk with
    | none => simp [eraseStateCfg, fSpk]
    | some k => simpa [eraseStateCfg, fSpk] using find?_idx_eraseSpkBundlesFg S k idx hst.base.spkBundles
  have hOpkFind : ∀ idx, st.base.opkEntries.find? (fun (i, _) => i == idx) =
      (hst.base.opkEntries.find? (fun (i, _) => i == idx)).map (fun (i, e) => (i, fOpk i e)) := fun idx => by
    rw [hBaseEq]; cases eOpk with
    | none => simp [eraseStateCfg, fOpk]
    | some k => simp [eraseStateCfg, fOpk, List.find?_map]
  have hSessFind : ∀ sid, st.base.sessions.find? (fun e => e.sid == sid) =
      (hst.base.sessions.find? (fun e => e.sid == sid)).map fSess := fun sid => by
    rw [hBaseEq]; cases eSess with
    | none => simp [eraseStateCfg, fSess]
    | some k => simpa [eraseStateCfg, fSess] using find?_sid_eraseSessionsFg k sid hst.base.sessions
  have hTakePrin : st.base.principals.take S.N_dh = ePrin.elim hst.base.principals (erasePrincipalsFg · hst.base.principals) := by
    rw [hBaseEq]; cases ePrin with
    | none => exact List.take_of_length_le hLengths.1
    | some k => exact List.take_of_length_le (by dsimp [eraseStateCfg]; rw [erasePrincipalsFg_length]; exact hLengths.1)
  have hRespEq : st.base.respSessions = hst.base.respSessions := by rw [hBaseEq]; rfl
  have hSecbEq : st.base.secb = hst.base.secb := by rw [hBaseEq]; rfl
  have hKyberEq : st.base.seenKyberBaseKeys = hst.base.seenKyberBaseKeys := by rw [hBaseEq]; rfl
  have hKoskSenderEq : ∀ ikAPk, koskSenderOkTake S P st.base.principals st.advKeyPows ikAPk =
      koskSenderOk P hst.base.principals hst.base.advKeys ikAPk := fun ikAPk => by
    rw [hBaseEq]; cases ePrin with
    | none => exact koskSenderOkTake_eq_koskSenderOk S P _ _ _ ikAPk hLengths.1 hAdvEq.2.1
    | some k => exact koskSenderOkTake_erasePrincipalsFg_eq S P k _ _ _ ikAPk hLengths.1 hAdvEq.2.1
  have hSenderIsSome : ∀ ikAPk, (findHonestPrincipal P (st.base.principals.take S.N_dh) ikAPk).isSome =
      (findHonestPrincipal P hst.base.principals ikAPk).isSome := fun ikAPk => by
    rw [hTakePrin]; cases ePrin with | none => rfl | some k => exact findHonestPrincipal_erasePrincipalsFg_isSome P k hst.base.principals ikAPk
  have hChooseEq : ∀ rInit, choosePartnerDrKeyRandPure P st.base.sessions rInit =
      choosePartnerDrKeyRandPure P hst.base.sessions rInit := fun rInit => by
    rw [hBaseEq]; cases eSess with | none => rfl | some k => exact choosePartnerDrKeyRandPure_eraseSessionsFg P k hst.base.sessions rInit
  have hInitCall (sid : SessionId S) (hSend : IsSendSessionId S sid) (u : Fin S.N_id)
      (bundle : PreKeyBundleInput) (hESess : useDh1 = true → eSess = none) :
      𝒟[(do let x ← (fgPreInitiate useDh1 targetIdx (some uSk) S P sid u bundle).run hst.base
            k1 (x.1, { base := x.2, advRoLog := hst.advRoLog }))] {true} ≤
        𝒟[fgRunInitiatePure P P.isValidDhTriple useDh1 targetIdx S b.q_total
            (P.x25519Base uSk) sid u bundle st >>= k2] {true} := by
    have hAnyEq : st.base.sessions.any (fun e => e.sid == sid) = hst.base.sessions.any (fun e => e.sid == sid) := by
      rw [hBaseEq]; cases eSess with | none => rfl | some k => exact any_sid_eraseSessionsFg k sid hst.base.sessions
    have hKoskEq : koskBundleOkTake S P st.base.principals st.base.spkBundles st.base.opkEntries st.advKeyPows bundle =
        koskBundleOk P hst.base.principals hst.base.spkBundles hst.base.opkEntries hst.base.advKeys bundle := by
      have hOpk : ∀ pr sp, koskBundleOkTake S P pr sp st.base.opkEntries st.advKeyPows bundle =
          koskBundleOkTake S P pr sp hst.base.opkEntries st.advKeyPows bundle := fun pr sp => by
        rw [hBaseEq]; cases eOpk with
        | none => rfl
        | some _ =>
          unfold koskBundleOkTake eraseStateCfg; dsimp only [Option.elim_some]
          cases bundle.opkB? with | none => rfl | some _ => simp [← List.map_take, List.any_map, Function.comp_def, eraseOpkEntryCfg_opkPk]
      rw [hOpk, hBaseEq]; cases ePrin <;> cases eSpk <;> dsimp only [eraseStateCfg, Option.elim_none, Option.elim_some]
      · exact koskBundleOkTake_eq_of_le S P _ _ _ _ _ _ hLengths.1 hLengths.2.1 hLengths.2.2.1 hAdvEq.2.1
      · exact koskBundleOkTake_eraseSpk_eq S P _ _ _ _ _ _ _ hLengths.1 hLengths.2.1 hLengths.2.2.1 hAdvEq.2.1
      · rw [koskBundleOkTake_eq_of_le S P _ _ _ _ _ _ (by rw [erasePrincipalsFg_length]; exact hLengths.1) hLengths.2.1 hLengths.2.2.1 hAdvEq.2.1]
        unfold koskBundleOk; rw [isGameIdKey_erasePrincipalsFg]
      · exact koskBundleOkTake_erasePrin_eraseSpk_eq S P _ _ _ _ _ _ _ _ hLengths.1 hLengths.2.1 hLengths.2.2.1 hAdvEq.2.1
    have hProvEq : checkBundleProvenanceTake S P st.base.principals st.base.spkBundles st.base.opkEntries bundle =
        checkBundleProvenance P hst.base.principals hst.base.spkBundles hst.base.opkEntries bundle := by
      have hOpk : ∀ pr sp, checkBundleProvenanceTake S P pr sp st.base.opkEntries bundle =
          checkBundleProvenanceTake S P pr sp hst.base.opkEntries bundle := fun pr sp => by
        rw [hBaseEq]; cases eOpk with
        | none => rfl
        | some _ =>
          unfold checkBundleProvenanceTake eraseStateCfg; dsimp only [Option.elim_some]
          cases findHonestPrincipal P (pr.take S.N_dh) bundle.ikB with
          | none => rfl
          | some _ => cases bundle.opkB? with | none => rfl | some _ => simp [← List.map_take, List.any_map, Function.comp_def, eraseOpkEntryCfg_opkPk]
      rw [hOpk, hBaseEq]; cases ePrin <;> cases eSpk <;> dsimp only [eraseStateCfg, Option.elim_none, Option.elim_some]
      · exact checkBundleProvenanceTake_eq_of_le S P _ _ _ _ hLengths.1 hLengths.2.1 hLengths.2.2.1
      · rw [checkBundleProvenanceTake_eq_of_le S P _ _ _ _ hLengths.1 (by rw [eraseSpkBundlesFg_length]; exact hLengths.2.1) hLengths.2.2.1, checkBundleProvenance_eraseSpkBundlesFg]
      · rw [checkBundleProvenanceTake_eq_of_le S P _ _ _ _ (by rw [erasePrincipalsFg_length]; exact hLengths.1) hLengths.2.1 hLengths.2.2.1, checkBundleProvenance_erasePrincipalsFg]
      · rw [checkBundleProvenanceTake_eq_of_le S P _ _ _ _ (by rw [erasePrincipalsFg_length]; exact hLengths.1)
          (by rw [eraseSpkBundlesFg_length]; exact hLengths.2.1) hLengths.2.2.1,
          checkBundleProvenance_erasePrincipalsFg, checkBundleProvenance_eraseSpkBundlesFg]
    have hSigPkEq : resolveSigPk P (st.base.principals.take S.N_dh) bundle.ikB = resolveSigPk P hst.base.principals bundle.ikB := by
      rw [hTakePrin]; cases ePrin <;> simp
    have hHonPeerEq : isHonestUncorruptedPeer P (st.base.principals.take S.N_dh) bundle.ikB = isHonestUncorruptedPeer P hst.base.principals bundle.ikB := by
      rw [hTakePrin]; cases ePrin <;> simp
    have hFindPeerEq : findHonestPrincipal P (st.base.principals.take S.N_dh) bundle.ikB =
        (findHonestPrincipal P hst.base.principals bundle.ikB).map (fun (idx, e) => (idx, fPrin idx e)) := by
      rw [hTakePrin]; cases ePrin with | none => simp [fPrin] | some k => simpa [fPrin] using findHonestPrincipal_erasePrincipalsFg P k hst.base.principals bundle.ikB
    unfold fgPreInitiate fgRunInitiatePure
    simp only [StateT.run_bind, StateT.run_get, hAnyEq, hPrinFind u.val, hKoskEq, hProvEq,
      hSigPkEq, hHonPeerEq, hFindPeerEq, pure_bind]
    cases hAny : hst.base.sessions.any (fun e => e.sid == sid)
    swap; · simp only [↓reduceIte, StateT.run_pure, pure_bind]; exact hUnch
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hValidSess' : ValidSessionIds S (sid :: (sessPksKeyInd S hst.base).map Prod.fst) :=
      (validSessionIds_cons S sid _ hSend hValidEc.2.2.2.1 (by simp [sessPksKeyInd, List.any_map, Function.comp_def, hAny])).1
    cases hFU : hst.base.principals.find? (fun (idx, _) => idx == u.val) with
    | none => dsimp only [Option.map]; simp only [StateT.run_pure, pure_bind]; exact hUnch
    | some pu =>
      rcases pu with ⟨u0, uEntry⟩
      simp only [Option.map_some, hPrIk]
      by_cases hKosk : (!koskBundleOk P hst.base.principals hst.base.spkBundles hst.base.opkEntries hst.base.advKeys bundle) = true
      · simp only [hKosk, ↓reduceIte, StateT.run_pure, pure_bind]; exact hUnch
      simp only [hKosk, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind]
      have hKoskT := of_not_not_eq_true hKosk
      refine evalDist_bind_preSim_optScalar P (!useDh1 && (initSessionSlotIdx sid == targetIdx)) (some uSk) (P.x25519Base uSk)
        (fun _ h => by cases h; exact ⟨huSk, rfl⟩) (fun h => nomatch h) fun _ ekASk _ hEkLen hPkEq hSimEq hEqU => ?_
      refine evalDist_bind_true_mono_of_support sampleCoins32 _ _ fun kemCoins _ => ?_
      set isTgt := !useDh1 && (initSessionSlotIdx sid == targetIdx)
      by_cases hSig : (!(P.sigVerify (resolveSigPk P hst.base.principals bundle.ikB) (encodeEC bundle.spkB) bundle.spkSig &&
           P.sigVerify (resolveSigPk P hst.base.principals bundle.ikB) (encodeKEM bundle.pqspkB) bundle.pqspkSig)) = true
      · simp only [hSig, ↓reduceIte, StateT.run_pure, pure_bind]; exact hUnch
      simp only [hSig, Bool.false_eq_true, ↓reduceIte]
      cases hEnc : P.kemEncaps bundle.pqspkB kemCoins with
      | none => simp only [StateT.run_pure, pure_bind]; exact hUnch
      | some sc =>
        rcases sc with ⟨ss, kemCt⟩
        simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set, bind_assoc, pure_bind, hPkEq, hSimEq]
        by_cases hAlive : isTgt = true → tgtAlive bundle
        · have hPos1 : R.Rep1 (computeTwoSideOrPairPosPure P (fPrin u0 uEntry).secIKA0
              (lookupSpkSkTake S P st.base.spkBundles st.advKeyPows bundle.spkB) uEntry.ikAPk bundle.spkB)
              (P.x25519 uEntry.secIKA0 bundle.spkB) := by
            rw [show st.base.spkBundles = eSpk.elim hst.base.spkBundles (eraseSpkBundlesFg S · hst.base.spkBundles) by rw [hBaseEq]; rfl]
            exact hInitPos1 u0 uEntry bundle (List.mem_of_find?_eq_some hFU) hKoskT
          have hSlots234 :
              R.Rep2 (computeTwoSideOrPairPosPure P (if isTgt = true then [] else ekASk) [] (P.x25519Base ekASk) bundle.ikB) (P.x25519 ekASk bundle.ikB) ∧
              R.Rep3 (computeTwoSideOrPairPosPure P (if isTgt = true then [] else ekASk) [] (P.x25519Base ekASk) bundle.spkB) (P.x25519 ekASk bundle.spkB) ∧
              R.Rep4 (computeOptPosPure P (if isTgt = true then [] else ekASk) (P.x25519Base ekASk) (bundle.opkB?.map (fun (_, opkPk) => ([], opkPk))))
                (bundle.opkB?.map (fun (_, opkPk) => P.x25519 ekASk opkPk)) := by
            cases hT : isTgt with
            | true =>
              have hUseF : useDh1 = false := by cases useDh1 <;> simp [isTgt] at hT ⊢
              have hBOn := onCurveKeyLocal_of_koskBundleOk P hst.base.principals hst.base.spkBundles
                hst.base.opkEntries hst.base.advKeys bundle (invOfNone hPrins) (invOfNone hOpks) hAdvEq.2.2 hKosk
              have hEqEk := hEqU uSk rfl hT; subst hEqEk
              simpa [hT] using hInitTgtSlots hUseF bundle (hAlive hT) hKoskT hBOn.1 hBOn.2
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact ⟨by rw [computeTwoSideOrPairPosPure_left_len32 P ekASk [] _ _ hEkLen]; exact R.sec2 _ (hP.toWellFormedPrimitivesδ.x25519_len _ _),
                by rw [computeTwoSideOrPairPosPure_left_len32 P ekASk [] _ _ hEkLen]; exact R.sec3 _ (hP.toWellFormedPrimitivesδ.x25519_len _ _),
                hInitOpt ekASk (P.x25519Base ekASk) bundle.opkB? hEkLen⟩
          refine fgPatchPure_bind_le R hCache hFgLen
            ⟨hPos1, hSlots234.1, hSlots234.2.1, hSlots234.2.2, (hP.toWellFormedPrimitivesδ.kemEncaps_len _ _ _ _ hEnc).1⟩
            fun _ roCache' fgL' hCache' hFgLen' => ?_
          rw [show ∀ x, chooseInitPartnerDrKeyRandPure P st.base.respSessions x =
              chooseInitPartnerDrKeyRandPure P hst.base.respSessions x from fun _ => by rw [hRespEq],
            chooseInitPartnerDrKeyRand_eq_pure P hst.base.respSessions _ _ (validKeyIndEc_resp_length_le_fg S hst.base hValidEc)]
          refine evalDist_bind_true_mono_of_support (chooseInitPartnerDrKeyRandPure P hst.base.respSessions _) _ _ fun _ _ => ?_
          cases findHonestPrincipal P hst.base.principals bundle.ikB <;>
          · simp only [Option.map, StateT.run_pure, pure_bind]
            refine hCont _ _ _ ((hooks.hDeadConsSess bundle sid _ roCache' rfl rfl rfl rfl).2 hAlive)
              ⟨?_, hAdvEq, hCache', hFgLen', hAdv',
                ⟨hValidEc.1, hValidEc.2.1, hValidEc.2.2.1, by simpa [sessPksKeyInd] using hValidSess', hValidEc.2.2.2.2⟩,
                hPrins, hSpks, hOpks, fun s hs => (List.mem_cons.mp hs).elim (fun h => h ▸ ⟨hEkLen, rfl, fun idx hES hI => by
                  cases useDh1 with
                  | true => rw [hESess rfl] at hES; cases hES
                  | false => obtain ⟨hE, hSk⟩ := hSessSync rfl; rw [hE] at hES; cases hES; rw [hEqU uSk rfl (by simp [isTgt, hI]), hSk]⟩) (hSess s)⟩
            rw [hBaseEq]; cases useDh1 with
            | true => rw [hESess rfl]; simp [eraseStateCfg, isTgt]
            | false =>
              obtain ⟨hE, _⟩ := hSessSync rfl; rw [hE]
              by_cases hI : initSessionSlotIdx sid = targetIdx <;>
                simp [eraseStateCfg, eraseSessionsFg, eraseSessionEntryFg, isTgt, hI]
        · have hTgtT : isTgt = true := Classical.byContradiction fun hT => hAlive fun h => absurd h hT
          have hNotAl : ¬ tgtAlive bundle := fun h => hAlive fun _ => h
          refine le_trans (le_of_eq ?_) zero_le
          refine evalDist_bind_true_eq_zero_of_support _ _ fun ⟨_, roCache'⟩ _ =>
            evalDist_bind_true_eq_zero_of_support _ _ fun _ _ => ?_
          cases findHonestPrincipal P hst.base.principals bundle.ikB <;>
            (simp only [Option.map, StateT.run_pure, pure_bind]
             exact (hooks.hDeadConsSess bundle sid _ roCache' rfl rfl rfl rfl).1 hTgtT hNotAl _)
  have hUnchP : ∀ {r}, r = .noneResp → 𝒟[(pure r : StateT _ ProbComp _).run hst.base >>= fun x =>
      k1 (x.1, { base := x.2, advRoLog := hst.advRoLog })] {true} ≤ 𝒟[(pure (.noneResp, st) : ProbComp _) >>= k2] {true} :=
    fun h => by subst h; simpa [StateT.run_pure] using hUnch
  cases q with
  | initPrin u =>
    rw [hPre, hSim]
    have hPrinAny : st.base.principals.any (fun (idx, _) => idx == u.val) = hst.base.principals.any (fun (idx, _) => idx == u.val) := by
      rw [hBaseEq]; cases ePrin <;> simp [eraseStateCfg]
    unfold fgPreInitPrin liftFgBase fgKeyIndStepPure
    simp only [StateT_run_mk, StateT.run_bind, StateT.run_get, hPrinAny, bind_assoc, pure_bind]
    cases hAny : hst.base.principals.any (fun (idx, _) => idx == u.val)
    swap; · simp only [↓reduceIte, StateT.run_pure, pure_bind]; exact hUnch
    simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift, monadLift_self,
      StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]
    refine evalDist_bind_preSim_optScalar P (ePrin.isSome && (u.val == ePrin.getD 0)) (ePrin.map fun _ => prinSk) (P.x25519Base prinSk)
      (fun s h => by cases ePrin with | none => cases h | some idx => simp at h; subst h; exact ⟨hPrinLen idx rfl, rfl⟩)
      (fun h => by cases ePrin with | none => rfl | some _ => cases h)
      fun _ sk _ hSkLen hPkEq hSimEq hEqU => ?_
    refine evalDist_bind_true_mono_of_support sampleScalar32 _ _ fun sigSk _ => ?_
    rw [hPkEq, hSimEq]
    have hTgtSk : ∀ idx, ePrin = some idx → (u.val == idx) = true → sk = prinSk := fun idx hE hI => by
      subst hE; exact hEqU prinSk rfl (by simp [hI])
    refine hCont _ _ _ (hooks.hDeadConsPrin u _ hAny rfl fun idx hE hI => by dsimp only; rw [hTgtSk idx hE hI])
      ⟨?_, hAdvEq, hCache, hFg', hAdv',
        ⟨(validPrincipals_cons S u _ hst.base.principals hValidEc.1 hAny).1, hValidEc.2.1, hValidEc.2.2.1, hValidEc.2.2.2⟩,
        fun kv hkv => (List.mem_cons.mp hkv).elim (fun h => h ▸ ⟨hSkLen, rfl, hTgtSk⟩) (hPrins kv), hSpks, hOpks, hSess⟩
    rw [hBaseEq]; cases ePrin with
    | none => simp [eraseStateCfg]
    | some idx => by_cases hI : u.val = idx <;> simp [eraseStateCfg, erasePrincipalsFg, erasePrincipalEntryFg, hI]
  | corruptIK u =>
    rw [hPre, hSim]
    unfold pqxdhKeyIndFgPreImpl pqxdhKeyIndFgImpl pqxdhKeyIndImpl liftFgBase fgKeyIndStepPure
    simp only [StateT_run_mk, StateT.run_bind, StateT.run_get, hPrinFind u.val, bind_assoc, pure_bind]
    cases hF : hst.base.principals.find? (fun (idx, _) => idx == u.val) with
    | none => dsimp only [Option.map]; simp only [StateT.run_pure, pure_bind]; exact hUnch
    | some p =>
      rcases p with ⟨u0, entry⟩; dsimp only [Option.map]
      simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
      have hDC := hooks.hDeadCorrupt u u0 entry hF
      by_cases hTgt : (ePrin == some u.val) = true
      · simp only [hTgt, ↓reduceIte] at hDC; rw [hDC]; exact zero_le
      · have hTgtF := Bool.eq_false_iff.mpr hTgt
        simp only [hTgtF, Bool.false_eq_true, ↓reduceIte] at hDC
        have hu0 := beq_iff_eq.mp (List.find?_some (p := fun x : Nat × PrincipalEntry => x.1 == u.val) hF)
        have hErEq : fPrin u0 entry = entry := by
          cases ePrin with
          | none => rfl
          | some k =>
            dsimp only at hu0; subst hu0; unfold fPrin erasePrincipalEntryFg; dsimp only [Option.elim_some]
            have hNe : (u.val == k) = false := by
              cases hEq : (u.val == k) with
              | false => rfl | true => simp [beq_iff_eq.mp hEq] at hTgtF
            simp [hNe]
        rw [hErEq]
        refine hCont (.corrResp entry.secIKA0 entry.secIKAsign) _ _ hDC
          ⟨?_, hAdvEq, hCache, hFg', hAdv',
            ⟨(validPrincipals_map_corrupted S P u.val hst.base.principals hValidEc.1).1, hValidEc.2.1, hValidEc.2.2.1, hValidEc.2.2.2⟩,
            fun kv hkv => by
              rcases List.mem_map.mp hkv with ⟨⟨idx, e⟩, heMem, hEq⟩
              by_cases hIdx : idx == u.val <;> simp only [hIdx, ↓reduceIte, Bool.false_eq_true] at hEq <;> (subst hEq; exact hPrins (idx, e) heMem),
            hSpks, hOpks, hSess⟩
        rw [hBaseEq]; cases ePrin with | none => rfl | some k => dsimp [eraseStateCfg]; rw [corrupt_map_erasePrincipalsFg]
  | genSPK u j =>
    rw [hPre, hSim]
    have hSpkAny : st.base.spkBundles.any (fun (k, _) => k == (u.val, j.val)) = hst.base.spkBundles.any (fun (k, _) => k == (u.val, j.val)) := by
      rw [hBaseEq]; cases eSpk <;> simp [eraseStateCfg]
    unfold pqxdhKeyIndFgPreImpl fgPreGenSPK liftFgBase fgKeyIndStepPure
    simp only [StateT_run_mk, StateT.run_bind, StateT.run_get, hSpkAny, hPrinFind u.val, bind_assoc, pure_bind]
    cases hAny : hst.base.spkBundles.any (fun (k, _) => k == (u.val, j.val))
    swap; · simp only [↓reduceIte, StateT.run_pure, pure_bind]; exact hUnch
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hst.base.principals.find? (fun (idx, _) => idx == u.val) with
    | none => dsimp only [Option.map]; simp only [StateT.run_pure, pure_bind]; exact hUnch
    | some p =>
      rcases p with ⟨u0, uEntry⟩; dsimp only [Option.map]
      have hSignEq : (fPrin u0 uEntry).secIKAsign = uEntry.secIKAsign := by cases ePrin <;> simp [fPrin]
      simp only [hPrIk, hSignEq, StateT.run_bind, StateT.run_monadLift, monadLift_self,
        StateT.run_set, StateT.run_pure, sampleKemKeyGen, bind_assoc, pure_bind]
      refine evalDist_bind_preSim_optScalar P (spkBundleFlatIdx S u j == bIdx) vSk? V
        (fun v h => ⟨hSpkLen v h, (hSpkSync v h).2.2⟩) (fun h => (hNoSpk h).2 u j) fun _ spkSk0 _ hLen hPkEq hSimEq hEqV => ?_
      refine evalDist_bind_true_mono_of_support sampleRandom64 _ _ fun rSpk _ =>
        evalDist_bind_true_mono_of_support sampleRandom64 _ _ fun seedKem _ =>
        evalDist_bind_true_mono_of_support sampleRandom64 _ _ fun rPq _ => ?_
      rw [hPkEq, hSimEq]
      have hTgtSk : ∀ idx, eSpk = some idx → (spkBundleFlatIdxVal S (u.val, j.val) == idx) = true → spkSk0 = spkSk := fun idx hE hI => by
        cases hV : vSk? with
        | none => rw [(hNoSpk hV).1] at hE; cases hE
        | some v => obtain ⟨hES, hSk, _⟩ := hSpkSync v hV; rw [hES] at hE; cases hE; rw [hEqV v hV hI, hSk]
      have hSpks' : ∀ {bE : SpkBundleEntry}, bE.spkSk = spkSk0 → bE.spkPk = P.x25519Base spkSk0 →
          ∀ kv ∈ ((u.val, j.val), bE) :: hst.base.spkBundles,
          kv.2.spkSk.length = 32 ∧ kv.2.spkPk = P.x25519Base kv.2.spkSk ∧
          (∀ idx, eSpk = some idx → (spkBundleFlatIdxVal S kv.1 == idx) = true → kv.2.spkSk = spkSk) :=
        fun h1 h2 kv hkv => (List.mem_cons.mp hkv).elim (fun h => h ▸ ⟨h1 ▸ hLen, h1 ▸ h2, fun idx hE hI => h1 ▸ hTgtSk idx hE hI⟩) (hSpks kv)
      refine hCont _ _ _ (hooks.hDeadSpk _ (hSpks' rfl rfl))
        ⟨?_, hAdvEq, hCache, hFg', hAdv',
          ⟨hValidEc.1, (validSpkBundles_cons S u j _ hst.base.spkBundles hValidEc.2.1 hAny).1, hValidEc.2.2.1, hValidEc.2.2.2⟩,
          hPrins, hSpks' rfl rfl, hOpks, hSess⟩
      rw [hBaseEq]; cases vSk? with
      | none => obtain ⟨hEN, hNe⟩ := hNoSpk rfl; rw [hEN]; simp [eraseStateCfg, hNe u j]
      | some vSk =>
        obtain ⟨hES, _, _⟩ := hSpkSync vSk rfl; rw [hES]
        by_cases hI : spkBundleFlatIdx S u j = bIdx <;>
          simp [eraseStateCfg, eraseSpkBundlesFg, eraseSpkBundleEntryFg, show spkBundleFlatIdxVal S (u.val, j.val) = spkBundleFlatIdx S u j from rfl, hI]
  | genOPK u j o =>
    rw [hPre, hSim]
    have hOpkNone := hNoOpkGen u j o rfl; subst hOpkNone
    have hOpkEq : st.base.opkEntries = hst.base.opkEntries := by rw [hBaseEq]; rfl
    unfold pqxdhKeyIndFgPreImpl pqxdhKeyIndFgImpl pqxdhKeyIndImpl liftFgBase fgKeyIndStepPure
    simp only [StateT_run_mk, StateT.run_bind, StateT.run_get, hOpkEq, bind_assoc, pure_bind]
    cases hAny : hst.base.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val))
    swap; · simp only [↓reduceIte, StateT.run_pure, pure_bind]; exact hUnch
    simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift, monadLift_self,
      StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]
    exact evalDist_bind_true_mono_of_support sampleScalar32 _ _ fun opkSk0 hOpk =>
      hCont _ _ _ (hooks.hDeadOpk _ rfl rfl rfl fun _ h => nomatch h)
        ⟨by rw [hBaseEq]; rfl, hAdvEq, hCache, hFg', hAdv',
          ⟨hValidEc.1, hValidEc.2.1, (validOpkEntries_cons S u j o _ hst.base.opkEntries hValidEc.2.2.1 hAny).1, hValidEc.2.2.2⟩,
          hPrins, hSpks, fun kv hkv => (List.mem_cons.mp hkv).elim (fun h => h ▸ ⟨length_of_mem_support_sampleScalar32 hOpk, rfl, fun _ hE => nomatch hE⟩) (hOpks kv), hSess⟩
  | initiateOPK u i bundle =>
    rw [hPre, hSim]
    unfold pqxdhKeyIndFgPreImpl liftFgBase fgKeyIndStepPure
    simp only [StateT_run_mk, StateT.run_bind, StateT.run_get, bind_assoc, pure_bind]
    cases bundle.opkB?.isNone
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hInitCall (.sendOPK u i) trivial u bundle (hNoInitSess.1 u i bundle rfl)
    · simp only [↓reduceIte, StateT.run_pure, pure_bind]; exact hUnch
  | initiateNoOPK u i bundle =>
    rw [hPre, hSim]
    unfold pqxdhKeyIndFgPreImpl liftFgBase fgKeyIndStepPure
    simp only [StateT_run_mk, StateT.run_bind, StateT.run_get, bind_assoc, pure_bind]
    cases bundle.opkB?.isSome
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hInitCall (.sendNoOPK u i) trivial u bundle (hNoInitSess.2 u i bundle rfl)
    · simp only [↓reduceIte, StateT.run_pure, pure_bind]; exact hUnch
  | acceptOPK k j o hdr =>
    rw [hPre, hSim]
    have hUsedEq : st.base.usedRecvOPK = hst.base.usedRecvOPK := by rw [hBaseEq]; rfl
    unfold pqxdhKeyIndFgPreImpl pqxdhKeyIndFgImpl pqxdhKeyIndImpl liftFgBase fgRunAcceptOPKGen
    simp only [StateT_run_mk, StateT.run_bind, StateT.run_get, hUsedEq, hPrinFind k.val, hOpkFind (k.val, j.val, o.val),
      hKyberEq, hKoskSenderEq hdr.ikAPk, hSpkFind (k.val, j.val), bind_assoc, pure_bind]
    cases hHdr : (hdr.spkId == UInt32.ofNat j.val && hdr.pqspkId == UInt32.ofNat j.val &&
      hdr.opkId? == some (UInt32.ofNat o.val) && hdr.ikAPk.length == 32 && hdr.ekAPk.length == 32)
    · exact hUnchP rfl
    cases hUsed : hst.base.usedRecvOPK.contains (k.val, j.val, o.val)
    swap; · exact hUnchP rfl
    cases hKosk : koskSenderOk P hst.base.principals hst.base.advKeys hdr.ikAPk
    · exact hUnchP rfl
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hHdrT := hHdr; simp only [Bool.and_eq_true, beq_iff_eq] at hHdrT
    cases hFK : hst.base.principals.find? (fun (idx, _) => idx == k.val); · exact hUnchP rfl
    rename_i pk; rcases pk with ⟨k0, kEntry⟩; dsimp only [Option.map]
    cases hFB : hst.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)); · exact hUnchP rfl
    rename_i pb; rcases pb with ⟨kb0, bEntry⟩; dsimp only [Option.map]
    cases hFO : hst.base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)); · exact hUnchP rfl
    rename_i po; rcases po with ⟨ko0, oEntry⟩; dsimp only [Option.map]
    have hOpkCons : (fOpk ko0 oEntry).consumed = oEntry.consumed := by cases eOpk <;> simp [fOpk, eraseOpkEntryCfg_consumed]
    have hOpkPk : (fOpk ko0 oEntry).opkPk = oEntry.opkPk := by cases eOpk <;> simp [fOpk, eraseOpkEntryCfg_opkPk]
    simp only [hOpkCons, hOpkPk, hPrIk, hSpPqSk, hSpPk, hSpPqPk]
    cases oEntry.consumed; swap; · exact hUnchP rfl
    simp only [Bool.false_eq_true, ↓reduceIte]
    set replay := checkAndMarkKyberBaseKeySeen hst.base.seenKyberBaseKeys k.val hdr.pqspkId hdr.spkId hdr.ekAPk
    let chkBase : Bool := replay.1 && P.isCanonical hdr.ekAPk &&
      P.x25519 (List.replicate 32 0) hdr.ikAPk != List.replicate 32 0 &&
      P.x25519 (List.replicate 32 0) hdr.ekAPk != List.replicate 32 0
    let chkSim : Bool := if eOpk.isNone then !(chkBase && P.x25519 (fOpk ko0 oEntry).opkSk hdr.ekAPk != List.replicate 32 0) else !chkBase
    have hAccSome : (Model.acceptKeys P {
        ikBSk := kEntry.secIKA0, ikBPk := kEntry.ikAPk, spkBSk := bEntry.spkSk, spkBPk := bEntry.spkPk,
        opkBSk? := some oEntry.opkSk, pqspkBSk := bEntry.pqspkSk, pqspkBPk := bEntry.pqspkPk,
        trustedPeer := true, replayOk := replay.1, hdr := hdr }).isSome =
        (!chkSim && (P.kemDecaps bEntry.pqspkSk hdr.kemCt).isSome) := by
      have h0 := acceptKeys_isSome_aux P hP kEntry.secIKA0 kEntry.ikAPk bEntry.spkSk bEntry.spkPk
        bEntry.pqspkSk bEntry.pqspkPk (some oEntry.opkSk) replay.1 hdr (by rw [hHdrT.1.1.2]; trivial) hHdrT.1.2 hHdrT.2
      simp only [Option.map_some, dhOptNonZero] at h0
      cases eOpk with
      | none => simpa [chkSim, chkBase, fOpk] using h0
      | some _ =>
        have hDup : ∀ a b c d : Bool, (a && b && c && d && d) = (a && b && c && d) := by decide
        rw [bne_x25519_zero_eq P hP.toWellFormedPrimitivesδ oEntry.opkSk hdr.ekAPk hHdrT.2, hDup] at h0
        simpa [chkSim, chkBase] using h0
    refine fgAcceptCore_le hCache hFgLen hLengths.2.2.2 hUnch hSenderIsSome hChooseEq
      hdr kEntry bEntry _ (some oEntry.opkSk) (some oEntry.opkPk) _ _ _ (some _) (.recvOPK k j o) chkSim
      (fun rc => { hst.base with
        opkEntries := hst.base.opkEntries.map (fun (idx, e) => if idx == (k.val, j.val, o.val) then (idx, { e with consumed := true }) else (idx, e)),
        usedRecvOPK := (k.val, j.val, o.val) :: hst.base.usedRecvOPK, seenKyberBaseKeys := replay.2, roCache := rc })
      { st.base with
        opkEntries := st.base.opkEntries.map (fun (idx, e) => if idx == (k.val, j.val, o.val) then (idx, { e with consumed := true }) else (idx, e)),
        usedRecvOPK := (k.val, j.val, o.val) :: hst.base.usedRecvOPK, seenKyberBaseKeys := replay.2 }
      (fun _ => rfl) hAccSome
      (fun ss hChkF hDec => by
        have hCan : P.isCanonical hdr.ekAPk = true := by
          cases eOpk <;> simp only [chkSim, chkBase, Option.isNone_none, Option.isNone_some, ↓reduceIte, Bool.false_eq_true, Bool.not_eq_false', Bool.and_eq_true] at hChkF
          · exact hChkF.1.1.1.2
          · exact hChkF.1.1.2
        rcases hAcceptSlots hdr k0 kEntry kb0 bEntry (List.mem_of_find?_eq_some hFK) (List.mem_of_find?_eq_some hFB)
          (onCurveKeyLocal_of_koskSenderOk P hst.base.principals hst.base.advKeys hdr.ikAPk (invOfNone hPrins) hAdvEq.2.2 (by simp [hKosk]))
          (Or.inl hCan) with ⟨h1, h2, h3⟩
        have h4 := hAcceptOpk4 hdr ko0 oEntry (List.mem_of_find?_eq_some hFO) (Or.inl hCan)
        exact ⟨h1, h2, h3, by cases eOpk <;> simpa [fOpk, eraseOpkEntryCfg_opkPk] using h4, hP.toWellFormedPrimitivesδ.kemDecaps_len _ _ _ hDec⟩)
      (fun r _ _ _ hCache' hFgLen' =>
        hCont r _ _ (hooks.hDeadOpk _ rfl rfl rfl fun _ _ => by
            dsimp only; rw [List.map_map]; exact List.map_congr_left fun ⟨_, _⟩ _ => by dsimp [Function.comp_def]; split_ifs <;> rfl)
          ⟨?_, hAdvEq, hCache', hFgLen', hAdv',
            validKeyIndEcFg_acceptOPK k j o hValidEc
              (validOpkEntries_map_consumed S P (k.val, j.val, o.val) hst.base.opkEntries hValidEc.2.2.1).1 (by rw [hUsed]; decide),
            hPrins, hSpks, fun kv hkv => by
              rcases List.mem_map.mp hkv with ⟨⟨idx, e⟩, heMem, hEq⟩
              by_cases hIdx : idx == (k.val, j.val, o.val) <;> simp only [hIdx, ↓reduceIte, Bool.false_eq_true] at hEq <;> (subst hEq; exact hOpks (idx, e) heMem),
            hSess⟩)
    rw [hBaseEq]; cases eOpk with
    | none => rfl
    | some oIdx =>
      simp only [eraseStateCfg, Option.elim_some, KeyIndState.mk.injEq, and_true, true_and]
      rw [List.map_map, List.map_map]
      exact List.map_congr_left fun ⟨_, _⟩ _ => by dsimp [Function.comp_def, eraseOpkEntryCfg]; cond_solve!
  | acceptNoOPK k j l hdr =>
    rw [hPre, hSim]
    have hUsedEq : st.base.usedRecvNoOPK = hst.base.usedRecvNoOPK := by rw [hBaseEq]; rfl
    unfold pqxdhKeyIndFgPreImpl pqxdhKeyIndFgImpl pqxdhKeyIndImpl liftFgBase fgKeyIndStepPure fgRunAcceptNoOPKPure
    simp only [StateT_run_mk, StateT.run_bind, StateT.run_get, hUsedEq, hPrinFind k.val, hKyberEq,
      hKoskSenderEq hdr.ikAPk, hSpkFind (k.val, j.val), bind_assoc, pure_bind]
    cases hHdr : (hdr.spkId == UInt32.ofNat j.val && hdr.pqspkId == UInt32.ofNat j.val &&
      hdr.opkId? == none && hdr.ikAPk.length == 32 && hdr.ekAPk.length == 32)
    · exact hUnchP rfl
    cases hUsed : hst.base.usedRecvNoOPK.contains (k.val, j.val, l.val)
    swap; · exact hUnchP rfl
    cases hKosk : koskSenderOk P hst.base.principals hst.base.advKeys hdr.ikAPk
    · exact hUnchP rfl
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hHdrT := hHdr; simp only [Bool.and_eq_true, beq_iff_eq] at hHdrT
    cases hFK : hst.base.principals.find? (fun (idx, _) => idx == k.val); · exact hUnchP rfl
    rename_i pk; rcases pk with ⟨k0, kEntry⟩; dsimp only [Option.map]
    cases hFB : hst.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)); · exact hUnchP rfl
    rename_i pb; rcases pb with ⟨kb0, bEntry⟩; dsimp only [Option.map]
    simp only [hPrIk, hSpPqSk, hSpPk, hSpPqPk]
    set replay := checkAndMarkKyberBaseKeySeen hst.base.seenKyberBaseKeys k.val hdr.pqspkId hdr.spkId hdr.ekAPk
    have hAccSome := acceptKeys_isSome_aux P hP kEntry.secIKA0 kEntry.ikAPk bEntry.spkSk
      bEntry.spkPk bEntry.pqspkSk bEntry.pqspkPk none replay.1 hdr (by rw [hHdrT.1.1.2]; trivial) hHdrT.1.2 hHdrT.2
    simp only [Option.map_none, dhOptNonZero, Bool.and_true] at hAccSome
    refine fgAcceptCore_le hCache hFgLen hLengths.2.2.2 hUnch hSenderIsSome hChooseEq
      hdr kEntry bEntry _ none none _ _ _ none (.recvNoOPK k j l)
      (!(replay.1 && P.isCanonical hdr.ekAPk &&
        P.x25519 (List.replicate 32 0) hdr.ikAPk != List.replicate 32 0 &&
        P.x25519 (List.replicate 32 0) hdr.ekAPk != List.replicate 32 0))
      (fun rc => { hst.base with usedRecvNoOPK := (k.val, j.val, l.val) :: hst.base.usedRecvNoOPK, seenKyberBaseKeys := replay.2, roCache := rc })
      { st.base with usedRecvNoOPK := (k.val, j.val, l.val) :: hst.base.usedRecvNoOPK, seenKyberBaseKeys := replay.2 }
      (fun _ => rfl) (by simpa only [Bool.not_not] using hAccSome)
      (fun ss hChkF hDec => by
        rcases hAcceptSlots hdr k0 kEntry kb0 bEntry (List.mem_of_find?_eq_some hFK) (List.mem_of_find?_eq_some hFB)
          (onCurveKeyLocal_of_koskSenderOk P hst.base.principals hst.base.advKeys hdr.ikAPk (invOfNone hPrins) hAdvEq.2.2 (by simp [hKosk]))
          (Or.inl (by simp only [Bool.not_eq_false', Bool.and_eq_true] at hChkF; exact hChkF.1.1.2)) with ⟨h1, h2, h3⟩
        exact ⟨h1, h2, h3, R.sec4 none (fun _ h => nomatch h), hP.toWellFormedPrimitivesδ.kemDecaps_len _ _ _ hDec⟩)
      (fun r _ _ _ hCache' hFgLen' =>
        hCont r _ _ (hooks.hDeadOpk _ rfl rfl rfl fun _ _ => rfl)
          ⟨by rw [hBaseEq]; rfl, hAdvEq, hCache', hFgLen', hAdv',
            ⟨hValidEc.1, hValidEc.2.1, hValidEc.2.2.1, hValidEc.2.2.2.1, hValidEc.2.2.2.2.1,
              validUsedRecvNoOpk_cons S k j l hst.base.usedRecvNoOPK hValidEc.2.2.2.2.2.1 hUsed,
              by have := hValidEc.2.2.2.2.2.2; simp only [List.length_cons]; bound_solve⟩,
            hPrins, hSpks, hOpks, hSess⟩)
  | testSession sid =>
    rw [hPre, hSim]
    have hFreshEq : isKeyIndSessionTestable st.base sid = isKeyIndSessionTestable hst.base sid := by
      rw [hBaseEq]; cases eSess with
      | none => rfl
      | some idx =>
        unfold isKeyIndSessionTestable eraseStateCfg; simp only [Option.elim_some, find?_sid_eraseSessionsFg]
        cases hst.base.sessions.find? (fun e => e.sid == sid) <;> simp
    unfold pqxdhKeyIndFgPreImpl pqxdhKeyIndFgImpl pqxdhKeyIndImpl liftFgBase fgKeyIndStepPure
    simp only [StateT_run_mk, StateT.run_bind, StateT.run_get, hFreshEq, hSessFind sid, hRespEq, hSecbEq, bind_assoc, pure_bind]
    cases isKeyIndSessionTestable hst.base sid
    · simp only [Bool.not_false, ↓reduceIte, StateT.run_pure, pure_bind]; exact hUnch
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases hst.base.sessions.find? (fun e => e.sid == sid) with
    | some e =>
      have hR1 : (fSess e).drKeyReal = e.drKeyReal := by cases eSess <;> simp [fSess]
      have hR2 : (fSess e).drKeyRand = e.drKeyRand := by cases eSess <;> simp [fSess]
      dsimp only [Option.map]; simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, hR1, hR2]
      refine hCont _ _ _ (hooks.hDeadMapSess sid (fun s => { s with tested := true }) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
        ⟨by rw [hBaseEq]; cases eSess with | none => rfl | some k => dsimp [eraseStateCfg]; rw [test_map_eraseSessionsFg],
          hAdvEq, hCache, hFg', hAdv', validKeyIndEc_map_tested sid hValidEc, hPrins, hSpks, hOpks,
          fun s hs => by rcases List.mem_map.mp hs with ⟨s0, hs0, rfl⟩; cases s0.sid == sid <;> exact hSess s0 hs0⟩
    | none =>
      dsimp only [Option.map]
      cases hst.base.respSessions.find? (fun r => r.sid == sid) with
      | none => simp only [StateT.run_pure, pure_bind]; exact hUnch
      | some _ =>
        simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
        exact hCont _ _ _ (hooks.hDeadOpk _ rfl rfl rfl fun _ _ => rfl)
          ⟨by rw [hBaseEq]; rfl, hAdvEq, hCache, hFg', hAdv',
            validKeyIndEc_of_fields_eq hValidEc rfl rfl rfl rfl, hPrins, hSpks, hOpks, hSess⟩
  | revealSessionKey sid =>
    rw [hPre, hSim]
    unfold pqxdhKeyIndFgPreImpl pqxdhKeyIndFgImpl pqxdhKeyIndImpl liftFgBase fgKeyIndStepPure
    simp only [StateT_run_mk, StateT.run_bind, StateT.run_get, hSessFind sid, hRespEq, bind_assoc, pure_bind]
    cases hst.base.sessions.find? (fun e => e.sid == sid) with
    | some e =>
      have hT : (fSess e).tested = e.tested := by cases eSess <;> simp [fSess]
      have hR : (fSess e).drKeyReal = e.drKeyReal := by cases eSess <;> simp [fSess]
      dsimp only [Option.map]; simp only [hT, hR]
      cases e.tested
      · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
        exact hCont _ _ _ (hooks.hDeadMapSess sid (fun s => { s with revealed := true }) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
          ⟨by rw [hBaseEq]; cases eSess with | none => rfl | some k => dsimp [eraseStateCfg]; rw [reveal_map_eraseSessionsFg],
            hAdvEq, hCache, hFg', hAdv', validKeyIndEc_map_revealed sid hValidEc, hPrins, hSpks, hOpks,
            fun s hs => by rcases List.mem_map.mp hs with ⟨s0, hs0, rfl⟩; cases s0.sid == sid <;> exact hSess s0 hs0⟩
      · simp only [↓reduceIte, StateT.run_pure, pure_bind]; exact hUnch
    | none =>
      dsimp only [Option.map]
      cases hst.base.respSessions.find? (fun r => r.sid == sid) with
      | none => simp only [StateT.run_pure, pure_bind]; exact hUnch
      | some r =>
        dsimp only; cases r.tested
        · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
          exact hCont _ _ _ (hooks.hDeadOpk _ rfl rfl rfl fun _ _ => rfl)
            ⟨by rw [hBaseEq]; rfl, hAdvEq, hCache, hFg', hAdv',
              validKeyIndEc_of_fields_eq hValidEc rfl rfl rfl rfl, hPrins, hSpks, hOpks, hSess⟩
        · simp only [↓reduceIte, StateT.run_pure, pure_bind]; exact hUnch
  | roQuery secrets =>
    rw [hPre, hSim]
    unfold pqxdhKeyIndFgPreImpl pqxdhKeyIndFgImpl pqxdhKeyIndImpl fgKeyIndStepPure fgRoQueryPure
    simp only [StateT_run_mk, StateT.run_bind, StateT.run_get, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]
    have hRoDone : ∀ dk roCache' rawRoCache' fgL',
        FgCacheRel R b.q_total fgL' rawRoCache' roCache' → fgL'.length + rem ≤ b.q_total →
        𝒟[k1 (.drKeyResp dk, { base := { hst.base with roCache := roCache' }, advRoLog := secrets :: hst.advRoLog })] {true} ≤
          𝒟[k2 (.drKeyResp dk, { st with rawRoCache := rawRoCache', fgL := fgL', advRoLog := secrets :: st.advRoLog })] {true} :=
      fun dk _ _ _ hCache' hFgLen' =>
        hCont (.drKeyResp dk) _ _ (hooks.hDeadOpk _ rfl rfl rfl fun _ _ => rfl)
          ⟨hBaseEq, ⟨by dsimp; rw [hAdvEq.1], hAdvEq.2⟩, hCache', hFgLen', by dsimp [List.length_cons]; bound_solve,
            hValidEc, hPrins, hSpks, hOpks, hSess⟩
    cases hParse : parseRoSecrets secrets with
    | none =>
      rcases hCache with ⟨hLen, hRaw, hForall⟩
      have hFiltFind : st.rawRoCache.find? (fun (s, _) => s == secrets) = hst.base.roCache.find? (fun (s, _) => s == secrets) :=
        hRaw ▸ find?_filter_eq_find?_of_imp _ _ _ fun ⟨s, _⟩ hs => by dsimp only at hs ⊢; rw [beq_iff_eq.mp hs, hParse]; rfl
      unfold evalHkdfOrRo; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hFiltFind]
      cases hst.base.roCache.find? (fun (s, _) => s == secrets) with
      | some p =>
        rcases p with ⟨_, dk⟩; simp only [pure_bind]
        exact hRoDone dk hst.base.roCache st.rawRoCache st.fgL ⟨hLen, hRaw, hForall⟩ hFg'
      | none =>
        simp only [bind_assoc, pure_bind]
        exact evalDist_bind_true_mono_of_support sampleDRKey96 _ _ fun dk _ =>
          hRoDone dk _ _ st.fgL ⟨hLen, by rw [hRaw, List.filter_cons_of_pos (by simp [hParse])],
            by rw [List.filter_cons_of_neg (by simp [hParse])]; exact hForall⟩ hFg'
    | some tup =>
      rcases tup with ⟨dh1, dh2, dh3, dh4?, ss⟩
      rcases buildSecrets_of_parseRoSecrets hParse with ⟨hSecEq, h1, h2, h3, h4, hss⟩
      dsimp only; simp only [bind_assoc, pure_bind]; subst hSecEq
      exact fgPatchPure_bind_le R hCache hFgLen ⟨R.sec1 dh1 h1, R.sec2 dh2 h2, R.sec3 dh3 h3, R.sec4 dh4? h4, hss⟩
        fun dk roCache' fgL' hCache' hFgLen' => hRoDone dk roCache' st.rawRoCache fgL' hCache' hFgLen'
  | revealDhSecrets =>
    rw [hPre, hSim]
    unfold pqxdhKeyIndFgPreImpl pqxdhKeyIndFgImpl pqxdhKeyIndImpl liftFgBase fgKeyIndStepPure
    simp only [StateT_run_mk, StateT.run_bind, StateT.run_get, ↓reduceIte, StateT.run_pure, pure_bind]; exact hUnch
  | registerKey sk =>
    rw [hPre, hSim]
    unfold pqxdhKeyIndFgPreImpl pqxdhKeyIndFgImpl pqxdhKeyIndImpl registerAdvKey liftFgBase fgKeyIndStepPure
    simp only [StateT_run_mk, StateT.run_bind, StateT.run_get, bind_assoc, pure_bind]
    by_cases hLen : (sk.length != 32) = true
    · simp only [hLen, ↓reduceIte, StateT.run_pure, pure_bind]; exact hUnch
    · simp only [hLen, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
      have hSkLen32 : sk.length = 32 := by cases hEq : (sk.length == 32) with | false => simp [bne, hEq] at hLen | true => exact beq_iff_eq.mp hEq
      exact hCont _ _ _ (hooks.hDeadOpk _ rfl rfl rfl fun _ _ => rfl)
        ⟨by rw [hBaseEq]; rfl, fgAdvEq_registerKey hSkLen32 hAdvEq, hCache, hFg', hAdv',
          validKeyIndEc_of_fields_eq hValidEc rfl rfl rfl rfl, hPrins, hSpks, hOpks, hSess⟩
  | revealSpkSk u j =>
    rw [hPre, hSim]
    unfold pqxdhKeyIndFgPreImpl pqxdhKeyIndFgImpl pqxdhKeyIndImpl liftFgBase fgKeyIndStepPure
    simp only [StateT_run_mk, StateT.run_bind, StateT.run_get, hSpkFind (u.val, j.val), bind_assoc, pure_bind]
    cases hFB : hst.base.spkBundles.find? (fun (idx, _) => idx == (u.val, j.val)) with
    | none => dsimp only [Option.map]; simp only [StateT.run_pure, pure_bind]; exact hUnch
    | some kb =>
      rcases kb with ⟨k0, bEntry⟩; dsimp only [Option.map]
      simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
      by_cases hTgt : eSpk = some (spkBundleFlatIdx S u j)
      · rw [hooks.hDeadRevSpk u j k0 bEntry hFB hTgt]; exact zero_le
      · have hErEq : fSpk k0 bEntry = bEntry := by
          cases eSpk with
          | none => rfl
          | some k =>
            have hk0 := List.find?_some (p := fun x : (Nat × Nat) × SpkBundleEntry => x.1 == (u.val, j.val)) hFB
            have hNe : (spkBundleFlatIdx S u j == k) = false := by
              cases hEq : (spkBundleFlatIdx S u j == k) with
              | false => rfl | true => exact absurd (by rw [beq_iff_eq.mp hEq]) hTgt
            exact eraseSpkBundleEntryFg_eq_self_of_ne S k u j hNe k0 bEntry hk0
        rw [hErEq]
        have hSpks' : ∀ kv ∈ hst.base.spkBundles.map (fun (idx, b) =>
            if idx == (u.val, j.val) then (idx, { b with revealed := true }) else (idx, b)),
            kv.2.spkSk.length = 32 ∧ kv.2.spkPk = P.x25519Base kv.2.spkSk ∧
            (∀ idx, eSpk = some idx → (spkBundleFlatIdxVal S kv.1 == idx) = true → kv.2.spkSk = spkSk) := fun kv hkv => by
          rcases List.mem_map.mp hkv with ⟨⟨idx, b0⟩, hMem0, hEq0⟩
          dsimp only at hEq0; split_ifs at hEq0 <;> subst hEq0 <;> exact hSpks (idx, b0) hMem0
        refine hCont (.spkSkResp bEntry.spkSk) _ _ (hooks.hDeadSpk _ hSpks')
          ⟨?_, hAdvEq, hCache, hFg', hAdv',
            ⟨hValidEc.1, (validSpkBundles_map_revealed S P (u.val, j.val) hst.base.spkBundles hValidEc.2.1).1, hValidEc.2.2⟩,
            hPrins, hSpks', hOpks, hSess⟩
        rw [hBaseEq]; cases eSpk with | none => rfl | some k => dsimp [eraseStateCfg]; rw [eraseSpkBundlesFg_map_revealed]

theorem fgStepCoupling_dh3 (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (sIdx bIdx : ℕ)
    (uSk vSk : Bytes) (huSk : uSk.length = 32) (hvSk : vSk.length = 32)
    (q : KeyIndQuery S) (rem : ℕ) (hst : KeyIndFgCutoffState S) (st : FgKeyIndSimState S)
    (hDeadFull : deadDh3Full P sIdx bIdx (P.x25519Base vSk) hst = false)
    (hInv : FgSimInvDh3 S b P hP sIdx bIdx uSk vSk huSk hvSk (rem + 1) hst st)
    (k1 : KeyIndResponse × KeyIndFgCutoffState S → ProbComp Bool)
    (k2 : KeyIndResponse × FgKeyIndSimState S → ProbComp Bool)
    (hContFull : ∀ r hst' st', deadDh3Full P sIdx bIdx (P.x25519Base vSk) hst' = false →
      FgSimInvDh3 S b P hP sIdx bIdx uSk vSk huSk hvSk rem hst' st' →
      𝒟[k1 (r, hst')] {true} ≤ 𝒟[k2 (r, st')] {true})
    (hDeadContFull : ∀ r hst', deadDh3Full P sIdx bIdx (P.x25519Base vSk) hst' = true →
      𝒟[k1 (r, hst')] {true} = 0) :
    𝒟[(pqxdhKeyIndFgPreImpl false sIdx bIdx (some uSk) (some vSk) S P q).run hst >>= k1] {true} ≤
      𝒟[(fgKeyIndSimImpl P P.isValidDhTriple false sIdx bIdx S b.q_total
          (P.x25519Base uSk) (P.x25519Base vSk) q).run st >>= k2] {true} := by
  let R := FgSlotReps.ofDh3 P hP uSk vSk huSk hvSk
  simp only [fgKeyIndSimImpl, StateT_run_mk, simulateQ_gapDhFullImpl_fgKeyIndStep]
  have hDead : deadDh3 P sIdx bIdx (P.x25519Base vSk) hst = false := (Bool.or_eq_false_iff.mp hDeadFull).1
  rcases hInv with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  refine fgStepCoupling_cfg S b P hP R false sIdx bIdx uSk (some vSk) (P.x25519Base vSk)
    none (some bIdx) none (some sIdx) [] vSk [] uSk huSk (fun _ h => nomatch h) (fun _ h => by cases h; exact hvSk)
    (fun _ => ⟨rfl, rfl⟩) (fun _ h => by cases h; exact ⟨rfl, rfl, rfl⟩) (fun h => nomatch h)
    (deadDh3 P sIdx bIdx (P.x25519Base vSk)) q rem
    ⟨(fun _ _ _ _ h => nomatch h), (fun _ _ _ _ h => nomatch h)⟩ (fun _ _ _ _ => rfl) hst st hDead
    ⟨h1, h2, h3, h4, h5, h6, invToNone h8, invToSome h9, invToNone h10, invToSome h11⟩
    _ _ (by cases q with | initPrin u => exact congrArg liftFgBase (fgPreInitPrin_false_eq sIdx (some uSk) P u) | _ => rfl)
    (by cases q <;> rfl) k1 k2
    (fun r hst' st' hD3 ⟨a1, a2, a3, a4, a5, a6, a8, a9, a10, a11⟩ => by
      by_cases hRev : spkTargetRevealed bIdx hst' = true
      · rw [hDeadContFull r hst' (by unfold deadDh3Full; simp [hRev])]; exact zero_le
      · exact hContFull r hst' st' (by unfold deadDh3Full; simp [hD3, Bool.eq_false_iff.mpr hRev])
          ⟨a1, a2, a3, a4, a5, a6, spkTargetIsV_of_inv (invOfSome a9),
            invOfNone a8, invOfSome a9, invOfNone a10, invOfSome a11⟩)
    (fun bundle => P.pow8 bundle.spkB = P.pow8 (P.x25519Base vSk))
    ⟨fun spks' hSpks' => by
        unfold deadDh3 at hDead ⊢; rw [spkTargetIsV_of_inv (hst := { hst with base := { hst.base with spkBundles := spks' } })
          (fun kv hkv => ⟨(hSpks' kv hkv).1, (hSpks' kv hkv).2.1, (hSpks' kv hkv).2.2 bIdx rfl⟩)]
        rw [h7] at hDead; exact hDead,
     fun _ _ hSpkEq hSessEq _ => by rw [deadDh3_eq_of_spk_sess P sIdx bIdx _ hSpkEq (by rw [hSessEq])]; exact hDead,
     fun _ _ _ _ _ => by rw [deadDh3_eq_of_spk_sess P sIdx bIdx _ rfl rfl]; exact hDead,
     fun _ _ _ _ => by dsimp only; rw [deadDh3_eq_of_spk_sess P sIdx bIdx _ rfl rfl]; exact hDead,
     fun u j k0 bEntry hFB hEq r => hDeadContFull r _ (Bool.or_eq_true_iff.mpr (Or.inr
       (spkTargetRevealed_map_revealed_of_eq bIdx u j (by cases hEq; simp) hst h6.2.1 k0 bEntry hFB))),
     fun sid f hSid _ hSpk _ => by rw [deadDh3_map_sessions P sIdx bIdx _ sid f hSid hSpk]; exact hDead,
     fun bundle sid s roCache' hs1 _ hs3 _ =>
       ⟨fun hTgt hNe r => hDeadContFull r _ (by
           have hI : (initSessionSlotIdx sid == sIdx) = true := by simpa using hTgt
           unfold deadDh3Full deadDh3; unfold spkTargetIsV at h7 ⊢; simp [h7, hs1, hI, hs3, hNe]),
        fun hAl => by
           by_cases hI : (initSessionSlotIdx sid == sIdx) = true
           · unfold deadDh3; unfold spkTargetIsV at h7 ⊢; simp [h7, hs1, hI, hs3, hAl (by simpa using hI)]
           · unfold deadDh3 spkTargetIsV; dsimp only [List.find?]; rw [hs1, Bool.eq_false_iff.mpr hI]; exact hDead⟩⟩
    (fun u0 uEntry bundle huMem _ => by
      dsimp only [Option.elim_none, Option.elim_some]
      rw [computeTwoSideOrPairPosPure_left_len32 P uEntry.secIKA0 _ uEntry.ikAPk bundle.spkB (h8 (u0, uEntry) huMem).1]
      exact R.sec1 _ (hP.toWellFormedPrimitivesδ.x25519_len _ _))
    (fun ekASk ekAPk opkB? hEkLen => computeOptPosPure_left_len32_fgOptLeftRep P hP.toWellFormedPrimitivesδ uSk ekASk ekAPk hEkLen opkB?)
    (fun _ bundle hPow _ hIkOn hOpkOn =>
      ⟨fgPosLeftRep_mkPair_left P hP.toWellFormedPrimitivesδ uSk bundle.ikB hIkOn,
       fgPosRightRep_mkPair_left_of_pow8 P hP.toWellFormedPrimitivesδ uSk vSk bundle.spkB huSk hvSk (hP.pow8_base_len bundle.spkB vSk hPow) hPow,
       computeOptPosPure_nil_uSk_fgOptLeftRep P hP.toWellFormedPrimitivesδ uSk bundle.opkB? hOpkOn⟩)
    (fun hdr k0 kEntry kb0 bEntry hkMem hbMem hIkOn hEkOn =>
      ⟨computeTwoSideOrPairPosPure_eraseSpk_fgPosRightRep P hP S bIdx vSk kb0 bEntry hdr.ikAPk (h9 (kb0, bEntry) hbMem) hIkOn,
       by dsimp only [Option.elim_none]
          rw [computeTwoSideOrPairPosPure_nil_right_len32 P kEntry.secIKA0 hdr.ekAPk kEntry.ikAPk (h8 (k0, kEntry) hkMem).1]
          exact R.sec2 _ (hP.toWellFormedPrimitivesδ.x25519_len _ _),
       computeTwoSideOrPairPosPure_eraseSpk_fgPosRightRep P hP S bIdx vSk kb0 bEntry hdr.ekAPk (h9 (kb0, bEntry) hbMem) hEkOn⟩)
    (fun _ _ _ _ _ => R.sec4 (some _) fun _ hd => by cases hd; exact hP.toWellFormedPrimitivesδ.x25519_len _ _)

theorem prob_badKeyIndFgDh3At_le_gapDh (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (A : BoundedAdv (KeyIndAdversary S) b)
    (sIdx : ℕ) (hsIdx : sIdx ∈ Finset.range S.N_send_tot)
    (bIdx : ℕ) (_hbIdx : bIdx ∈ Finset.range S.N_spk_tot) :
    (𝒟[runKeyIndFgSim S P A.1 >>= fun x =>
        pure (badKeyIndFgDh3At P b.q_ro sIdx bIdx x.2.2.base x.2.2.advRoLog)] {true}).toReal ≤
      GapDH P P.isValidDhTriple P.pow8 (fgKeyIndGapDhAdvAt false sIdx bIdx S b A) := by
  unfold GapDH; refine ENNReal.toReal_mono (MeasureTheory.measure_ne_top _ _) ?_
  rw [← evalDist_runKeyIndFgSim_eq_preSample_dh3 sIdx bIdx P A.1, gapDhExp_fgKeyIndGapDhAdvAt_eq]
  refine evalDist_bind_true_mono_of_support sampleScalar32 _ _ fun uSk huSk =>
    evalDist_bind_true_mono_of_support sampleScalar32 _ _ fun vSk hvSk =>
    evalDist_bind_true_mono_of_support ($ᵗ Bool) _ _ fun secb _ =>
      evalDist_simulateQ_le_of_step_or_dead
        (deadDh3Full P sIdx bIdx (P.x25519Base vSk))
        (FgSimInvDh3 S b P hP sIdx bIdx uSk vSk (length_of_mem_support_sampleScalar32 huSk) (length_of_mem_support_sampleScalar32 hvSk))
        (pqxdhKeyIndFgPreImpl false sIdx bIdx (some uSk) (some vSk) S P)
        (fgKeyIndSimImpl P P.isValidDhTriple false sIdx bIdx S b.q_total (P.x25519Base uSk) (P.x25519Base vSk))
        (fun q s1 hD x hx => pqxdhKeyIndFgPreImpl_preserves_deadDh3Full P sIdx bIdx (Finset.mem_range.mp hsIdx) uSk vSk q s1 hD x hx)
        (fun q rem s1 s2 hDF hInv k1 k2 hCont hDeadCont =>
          fgStepCoupling_dh3 S b P hP sIdx bIdx uSk vSk _ _ q rem s1 s2 hDF hInv k1 k2 hCont hDeadCont)
        _ _ (fun _ s1 hD => by simp [badKeyIndFgDh3At_eq_false_of_deadDh3Full P b.q_ro sIdx bIdx (P.x25519Base vSk) s1 hD])
        (fun a rem s1 s2 hDF hInv => fgSimInvDh3_terminal_le S b P hP b.q_ro sIdx bIdx uSk vSk _ _ a rem s1 s2 hDF hInv)
        A.1.run b.q_total (QueryBounded.keyInd_total A.2)
        (KeyIndFgCutoffState.empty S secb) (FgKeyIndSimState.empty S secb)
        (fgSimInvDh3_empty S b P hP sIdx bIdx uSk vSk _ _ secb)

end Proofs.SignalPqxdh.Security.FgGapDh
