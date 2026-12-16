/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.FgGapDhOpkPre -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.FgGapDhE -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.FgGapDhOpk -- proof-setup: allow-public-import
import VCVio.EvalDist.Monad.Basic
public import Computational.Proofs.SignalPqxdh.Security.FgGapDhD -- proof-setup: allow-public-import
import ProofLib.Solvers

/-!
# Case D (`DH4`) State Erasure, Invariant, and Terminal Win

Defines the Case D simulator projection `eraseStateFgOpk`, the per-index bad event
`badKeyIndFgDh4At` with its sticky death predicate `deadDh4`, and the coupling invariant
`FgSimInvDh4`.
-/

public section

set_option autoImplicit false

open SignalPqxdh OracleSpec OracleComp MeasureTheory SignalPqxdh.Security
open scoped ENNReal

namespace Proofs.SignalPqxdh.Security.FgGapDh.Opk

open Proofs.SignalPqxdh.Security.FgGapDh

@[expose] def eraseOpkEntryFg (S : Setup) (oIdx : ℕ) (k : ℕ × ℕ × ℕ) (e : OpkEntry) : OpkEntry :=
  if opkSlotFlatIdx S k == oIdx then { e with opkSk := [] } else e

@[expose] def eraseOpkEntriesFg (S : Setup) (oIdx : ℕ)
    (opkEntries : List ((ℕ × ℕ × ℕ) × OpkEntry)) : List ((ℕ × ℕ × ℕ) × OpkEntry) :=
  opkEntries.map (fun (k, e) => (k, eraseOpkEntryFg S oIdx k e))

/-- Simulator view of a `KeyInd` state in Case D. -/
@[expose] def eraseStateFgOpk {S : Setup} (sIdx oIdx : ℕ) (st : KeyIndState S) : KeyIndState S :=
  { st with opkEntries := eraseOpkEntriesFg S oIdx st.opkEntries
            sessions   := eraseSessionsFg sIdx st.sessions
            roCache    := [] }

theorem any_idx_eraseOpkEntriesFg (S : Setup) (oIdx : ℕ) (k0 : ℕ × ℕ × ℕ)
    (opkEntries : List ((ℕ × ℕ × ℕ) × OpkEntry)) :
    (eraseOpkEntriesFg S oIdx opkEntries).any (fun (k, _) => k == k0) =
      opkEntries.any (fun (k, _) => k == k0) := by
  simp [eraseOpkEntriesFg, List.any_map, Function.comp_def]

theorem find?_idx_eraseOpkEntriesFg (S : Setup) (oIdx : ℕ) (k0 : ℕ × ℕ × ℕ)
    (opkEntries : List ((ℕ × ℕ × ℕ) × OpkEntry)) :
    (eraseOpkEntriesFg S oIdx opkEntries).find? (fun (k, _) => k == k0) =
      (opkEntries.find? (fun (k, _) => k == k0)).map (fun (k, e) =>
        (k, eraseOpkEntryFg S oIdx k e)) := by
  simp [eraseOpkEntriesFg, List.find?_map]

@[expose] def FgSlotReps.ofDh4 (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P)
    (uSk vSk : Bytes) (huSk : uSk.length = 32) (hvSk : vSk.length = 32) : FgSlotReps P :=
  FgSlotReps.mkSide P hP vSk uSk uSk vSk hvSk huSk huSk hvSk true false false true

@[expose] def opkTargetIsV {S : Setup} (oIdx : ℕ) (V : Bytes) (hst : KeyIndFgCutoffState S) : Bool :=
  hst.base.opkEntries.all (fun (k, e) => !(opkSlotFlatIdx S k == oIdx) || (e.opkPk == V))

/-- Sticky Case D death: target initiator session exists and its peer OPK ≠ `some V` mod `pow8`. -/
@[expose] def deadDh4 {S : Setup} (P : Primitives) (sIdx oIdx : ℕ) (V : Bytes)
    (hst : KeyIndFgCutoffState S) : Bool :=
  opkTargetIsV oIdx V hst &&
  match hst.base.sessions.find? (fun s => initSessionSlotIdx s.sid == sIdx) with
  | some s => s.peerOpkPk?.map P.pow8 != some (P.pow8 V)
  | none   => false

/-- Case D (`DH4 = CDH(ek_U*, opk_V*)`) bad event at `(sIdx, oIdx)`. -/
@[expose] def badKeyIndFgDh4At {S : Setup} (P : Primitives) (maxLen sIdx oIdx : ℕ)
    (st : KeyIndState S) (advRoLog : List Bytes) : Bool :=
  match st.sessions.find? (fun s => initSessionSlotIdx s.sid == sIdx),
        st.opkEntries.find? (fun (k, _) => opkSlotFlatIdx S k == oIdx) with
  | some s, some (_, oEntry) =>
    s.fresh &&
    (s.peerOpkPk?.map P.pow8 == some (P.pow8 oEntry.opkPk)) &&
    (advRoLog.take maxLen).any (fun sec => extractDh4 sec == P.x25519 s.ekASk oEntry.opkPk)
  | _, _ => false

theorem badKeyIndFgDh4At_eq_false_of_deadDh4 {S : Setup} (P : Primitives)
    (maxLen sIdx oIdx : ℕ) (V : Bytes) (hst : KeyIndFgCutoffState S)
    (hDead : deadDh4 P sIdx oIdx V hst = true) :
    badKeyIndFgDh4At P maxLen sIdx oIdx hst.base hst.advRoLog = false := by
  unfold deadDh4 opkTargetIsV at hDead
  rcases Bool.and_eq_true_iff.mp hDead with ⟨hAll, hSess⟩
  unfold badKeyIndFgDh4At
  cases hF1 : hst.base.sessions.find? (fun s => initSessionSlotIdx s.sid == sIdx) with
  | none => rfl
  | some s =>
    rw [hF1] at hSess
    cases hF2 : hst.base.opkEntries.find? (fun (k, _) => opkSlotFlatIdx S k == oIdx) with
    | none => rfl
    | some ko =>
      rcases ko with ⟨k, oEntry⟩; dsimp only
      have hItem := List.all_eq_true.mp hAll (k, oEntry) (List.mem_of_find?_eq_some hF2)
      have hIdx : (opkSlotFlatIdx S k == oIdx) = true :=
        List.find?_some (p := fun x : (Nat × Nat × Nat) × OpkEntry => opkSlotFlatIdx S x.1 == oIdx) hF2
      simp only [hIdx, Bool.not_true, Bool.false_or, beq_iff_eq] at hItem
      rw [hItem]; simp [show (s.peerOpkPk?.map P.pow8 == some (P.pow8 V)) = false by simpa [bne] using hSess]

theorem opkTargetIsV_consume (S : Setup) (oIdx : ℕ) (V : Bytes) (key : ℕ × ℕ × ℕ)
    (opkEntries : List ((ℕ × ℕ × ℕ) × OpkEntry)) :
    (opkEntries.map (fun (idx, e) =>
      if idx == key then (idx, { e with consumed := true }) else (idx, e))).all
        (fun (k, e) => !(opkSlotFlatIdx S k == oIdx) || (e.opkPk == V)) =
    opkEntries.all (fun (k, e) => !(opkSlotFlatIdx S k == oIdx) || (e.opkPk == V)) := by
  rw [List.all_map]; congr 1; funext ⟨idx, e⟩
  dsimp only [Function.comp_apply]; by_cases h : idx = key <;> simp [h]

theorem deadDh4_eq_of_opk_sess {S : Setup} (P : Primitives) (sIdx oIdx : ℕ) (V : Bytes)
    {hst1 hst2 : KeyIndFgCutoffState S}
    (hOpk : hst2.base.opkEntries = hst1.base.opkEntries)
    (hSess : (hst2.base.sessions.find? (fun s => initSessionSlotIdx s.sid == sIdx)).map
        KeyIndInitiatorEntry.peerOpkPk? =
      (hst1.base.sessions.find? (fun s => initSessionSlotIdx s.sid == sIdx)).map
        KeyIndInitiatorEntry.peerOpkPk?) :
    deadDh4 P sIdx oIdx V hst2 = deadDh4 P sIdx oIdx V hst1 := by
  unfold deadDh4 opkTargetIsV; rw [hOpk]; congr 1
  cases h1 : hst1.base.sessions.find? (fun s => initSessionSlotIdx s.sid == sIdx) <;>
    cases h2 : hst2.base.sessions.find? (fun s => initSessionSlotIdx s.sid == sIdx) <;>
    simp_all

theorem pqxdhKeyIndFgPreImplOpk_preserves_deadDh4 {S : Setup} (P : Primitives)
    (sIdx oIdx : ℕ) (hsIdx : sIdx < S.N_send_tot) (uSk vSk : Bytes)
    (q : KeyIndQuery S) (hst : KeyIndFgCutoffState S)
    (hDead : deadDh4 P sIdx oIdx (P.x25519Base vSk) hst = true) :
    ∀ x ∈ support ((pqxdhKeyIndFgPreImplOpk sIdx oIdx (some uSk) (some vSk) S P q).run hst),
      deadDh4 P sIdx oIdx (P.x25519Base vSk) x.2 = true := by
  have hUnch : ∀ x : KeyIndResponse × KeyIndFgCutoffState S,
      x.2.base.opkEntries = hst.base.opkEntries → x.2.base.sessions = hst.base.sessions →
      deadDh4 P sIdx oIdx (P.x25519Base vSk) x.2 = true := fun x hO hSe => by
    unfold deadDh4 opkTargetIsV at hDead ⊢; rw [hO, hSe]; exact hDead
  unfold deadDh4 at hDead; rcases Bool.and_eq_true_iff.mp hDead with ⟨hAll, hSessF⟩
  cases hFS : hst.base.sessions.find? (fun s => initSessionSlotIdx s.sid == sIdx) with
  | none => rw [hFS] at hSessF; cases hSessF
  | some s0 =>
    rw [hFS] at hSessF
    have hFired : hasFiredSess S sIdx hst :=
      List.any_eq_true.mpr ⟨s0, List.mem_of_find?_eq_some hFS,
        List.find?_some (p := fun s : KeyIndInitiatorEntry S => initSessionSlotIdx s.sid == sIdx) hFS⟩
    cases q
    case genOPK u j o =>
      intro x hx; unfold pqxdhKeyIndFgPreImplOpk fgPreGenOPK at hx
      have hb := (mem_support_liftFgBase _ hst x hx).1
      simp only [StateT.run_bind, StateT.run_get, pure_bind] at hb; revert hb
      unfold deadDh4; unfold opkTargetIsV at hAll ⊢
      cases hst.base.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val))
      · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
          monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind,
          MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff]
        rintro ⟨opkSk, hSk, hEq⟩; rw [(Prod.mk.inj hEq).2]; dsimp only
        rw [List.all_cons, hAll, Bool.and_true, hFS, hSessF, Bool.and_true]
        by_cases hSlot : (opkFlatIdx S u j o == oIdx) = true
        · simp only [hSlot, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hSk; subst hSk
          simp [show (opkSlotFlatIdx S (u.val, j.val, o.val) == oIdx) = true from hSlot]
        · simp [show (opkSlotFlatIdx S (u.val, j.val, o.val) == oIdx) = false from Bool.eq_false_iff.mpr hSlot]
      · simp only [↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff]
        intro hEq; rw [(Prod.mk.inj hEq).2, hFS]; exact Bool.and_eq_true_iff.mpr ⟨hAll, hSessF⟩
    all_goals
      intro x hx
      refine mem_support_pqxdhKeyIndFgPreImpl_elim false sIdx (noSpkIdx S) (some uSk) none P _ hst x hx
        (fun _ _ hO hSe => hUnch x hO hSe) (fun _ _ _ _ hB => hUnch x (by rw [hB]) (by rw [hB]))
        (fun _ _ _ _ _ hB => hUnch x (by rw [hB]) (by rw [hB]))
        (fun _ _ _ _ _ _ _ hB => hUnch x (by rw [hB]) (by rw [hB]))
        (fun _ _ _ _ hEq _ _ _ => by cases hEq)
        (fun s _ hAnyF hB => ?_) (fun k j o _ _ hSe hO => ?_)
        (fun f hSid _ _ hPeer _ _ hO hSe => ?_) (fun _ _ hB => hUnch x (by rw [hB]) (by rw [hB]))
      · by_cases hSlot : (initSessionSlotIdx s.sid == sIdx) = true
        · have hAny := sessions_any_of_hasFiredSess sIdx hst hFired s.sid hSlot (beq_iff_eq.mp hSlot ▸ hsIdx)
          rw [hAnyF] at hAny; cases hAny
        · unfold deadDh4; unfold opkTargetIsV at hAll ⊢
          rw [hB]; simp [hAll, Bool.eq_false_iff.mpr hSlot, hFS, hSessF]
      · unfold deadDh4; unfold opkTargetIsV at hAll ⊢
        rw [hO, opkTargetIsV_consume, hSe, hFS]; exact Bool.and_eq_true_iff.mpr ⟨hAll, hSessF⟩
      · unfold deadDh4; unfold opkTargetIsV at hAll ⊢
        rw [hO, hSe, List.find?_map]; simp only [Function.comp_def, hSid]; rw [hFS]
        dsimp only [Option.map_some]; rw [hPeer s0]; exact Bool.and_eq_true_iff.mpr ⟨hAll, hSessF⟩

@[expose] def FgSimInvDh4 (S : Setup) (b : QueryBudget) (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P)
    (sIdx oIdx : ℕ) (uSk vSk : Bytes) (huSk : uSk.length = 32) (hvSk : vSk.length = 32)
    (rem : ℕ) (hst : KeyIndFgCutoffState S) (st : FgKeyIndSimState S) : Prop :=
  st.base = eraseStateFgOpk sIdx oIdx hst.base ∧
  FgAdvEq P st.advRoLog hst.advRoLog st.advKeyPows hst.base.advKeys ∧
  FgCacheRel (FgSlotReps.ofDh4 P hP uSk vSk huSk hvSk) b.q_total
    st.fgL st.rawRoCache hst.base.roCache ∧
  st.fgL.length + rem ≤ b.q_total ∧ hst.advRoLog.length + rem ≤ b.q_total ∧
  ValidKeyIndEcFg S hst.base ∧ opkTargetIsV oIdx (P.x25519Base vSk) hst = true ∧
  (∀ kv ∈ hst.base.principals, kv.2.secIKA0.length = 32 ∧ kv.2.ikAPk = P.x25519Base kv.2.secIKA0) ∧
  (∀ kv ∈ hst.base.spkBundles, kv.2.spkSk.length = 32 ∧ kv.2.spkPk = P.x25519Base kv.2.spkSk) ∧
  (∀ kv ∈ hst.base.opkEntries,
    kv.2.opkSk.length = 32 ∧ kv.2.opkPk = P.x25519Base kv.2.opkSk ∧
    ((opkSlotFlatIdx S kv.1 == oIdx) = true → kv.2.opkSk = vSk)) ∧
  (∀ s ∈ hst.base.sessions,
    s.ekASk.length = 32 ∧ s.hdr.ekAPk = P.x25519Base s.ekASk ∧
    ((initSessionSlotIdx s.sid == sIdx) = true → s.ekASk = uSk))

theorem fgSimInvDh4_empty (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (sIdx oIdx : ℕ)
    (uSk vSk : Bytes) (huSk : uSk.length = 32) (hvSk : vSk.length = 32) (secb : Bool) :
    FgSimInvDh4 S b P hP sIdx oIdx uSk vSk huSk hvSk b.q_total
      (KeyIndFgCutoffState.empty S secb) (FgKeyIndSimState.empty S secb) :=
  ⟨rfl, ⟨rfl, rfl, fun _ h => False.elim (List.not_mem_nil h)⟩, ⟨Nat.zero_le _, rfl, .nil⟩,
   by change 0 + b.q_total ≤ b.q_total; bound_solve, by simp [KeyIndFgCutoffState.empty],
   validKeyIndEcFg_empty S secb, rfl,
   fun _ h => False.elim (List.not_mem_nil h), fun _ h => False.elim (List.not_mem_nil h),
   fun _ h => False.elim (List.not_mem_nil h), fun _ h => False.elim (List.not_mem_nil h)⟩

theorem fgSimInvDh4_terminal_le (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (maxLen sIdx oIdx : ℕ)
    (uSk vSk : Bytes) (huSk : uSk.length = 32) (hvSk : vSk.length = 32)
    (_a : Bool) (rem : ℕ) (hst : KeyIndFgCutoffState S) (st : FgKeyIndSimState S)
    (_hDead : deadDh4 P sIdx oIdx (P.x25519Base vSk) hst = false)
    (hInv : FgSimInvDh4 S b P hP sIdx oIdx uSk vSk huSk hvSk rem hst st) :
    𝒟[(pure (badKeyIndFgDh4At P maxLen sIdx oIdx hst.base hst.advRoLog) : ProbComp Bool)] {true} ≤
      𝒟[(pure (P.pow8 (pureExtractCdh4FromAdvRoLog P.isValidDhTriple b.q_total
          (P.x25519Base uSk) (P.x25519Base vSk) st.advRoLog) ==
        P.pow8 (P.x25519 uSk (P.x25519Base vSk))) : ProbComp Bool)] {true} := by
  by_cases hBad : badKeyIndFgDh4At P maxLen sIdx oIdx hst.base hst.advRoLog = true
  · rcases hInv with ⟨_, hAdvEq, _, _, hAdvLen, _, _, _, _, hOpks, hSess⟩
    have hBad' := hBad; unfold badKeyIndFgDh4At at hBad'
    cases hFS : hst.base.sessions.find? (fun s => initSessionSlotIdx s.sid == sIdx) with
    | none => simp [hFS] at hBad'
    | some s =>
      rw [hFS] at hBad'
      cases hFO : hst.base.opkEntries.find? (fun (k, _) => opkSlotFlatIdx S k == oIdx) with
      | none => simp [hFO] at hBad'
      | some ko =>
        rcases ko with ⟨k, oEntry⟩; rw [hFO] at hBad'; dsimp only at hBad'
        rcases Bool.and_eq_true_iff.mp hBad' with ⟨_, hAny⟩
        have hsEq := (hSess s (List.mem_of_find?_eq_some hFS)).2.2
          (List.find?_some (p := fun s : KeyIndInitiatorEntry S => initSessionSlotIdx s.sid == sIdx) hFS)
        have hOInfo := hOpks (k, oEntry) (List.mem_of_find?_eq_some hFO)
        have hoPkEq : oEntry.opkPk = P.x25519Base vSk := by
          rw [hOInfo.2.1, hOInfo.2.2 (List.find?_some (p := fun x : (Nat × Nat × Nat) × OpkEntry => opkSlotFlatIdx S x.1 == oIdx) hFO)]
        rw [hsEq, hoPkEq] at hAny
        rcases List.any_eq_true.mp hAny with ⟨sec, hSecTake, hSecEq⟩
        have hSecMemTake : sec ∈ st.advRoLog.take b.q_total := by
          rw [hAdvEq.1, List.take_of_length_le (by bound_solve)]; exact List.mem_of_mem_take hSecTake
        rw [hBad, pureExtractCdh4FromAdvRoLog_wins_of_mem P hP.toWellFormedPrimitivesδ
          b.q_total uSk vSk st.advRoLog ⟨sec, hSecMemTake, beq_iff_eq.mp hSecEq⟩]
  · rw [Bool.eq_false_iff.mpr hBad]; simp

end Proofs.SignalPqxdh.Security.FgGapDh.Opk
