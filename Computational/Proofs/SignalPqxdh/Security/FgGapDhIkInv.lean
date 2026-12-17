/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.FgGapDhF -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.FgGapDhIk -- proof-setup: allow-public-import
import VCVio.EvalDist.Monad.Basic
import ProofLib.Solvers

/-!
# Case B (`DH2`) State Erasure, Invariant, and Terminal Win

Defines the Case B simulator projection `eraseStateFgIk`, the per-index bad event
`badKeyIndFgDh2At` with its sticky death predicate `deadDh2`, and the coupling invariant
`FgSimInvDh2`.
-/

public section

set_option autoImplicit false

open SignalPqxdh OracleSpec OracleComp MeasureTheory SignalPqxdh.Security
open scoped ENNReal

namespace Proofs.SignalPqxdh.Security.FgGapDh.Ik

open Proofs.SignalPqxdh.Security.FgGapDh

@[expose] def pqxdhKeyIndFgPreImplIk (targetIdx targetPrinIdx : ℕ)
    (optUsk optVsk : Option Bytes) (S : Setup) (P : Primitives) :
    QueryImpl (keyIndSpec S) (StateT (KeyIndFgCutoffState S) ProbComp)
  | .initPrin u => pqxdhKeyIndFgPreImpl true targetPrinIdx (noSpkIdx S) optVsk none S P (.initPrin u)
  | q => pqxdhKeyIndFgPreImpl false targetIdx (noSpkIdx S) optUsk none S P q

/-- Simulator view of a `KeyInd` state in Case B. -/
@[expose] def eraseStateFgIk {S : Setup} (sIdx kIdx : ℕ) (st : KeyIndState S) : KeyIndState S :=
  { st with principals := erasePrincipalsFg kIdx st.principals
            sessions   := eraseSessionsFg sIdx st.sessions
            roCache    := [] }

@[expose] def FgSlotReps.ofDh2 (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P)
    (uSk vSk : Bytes) (huSk : uSk.length = 32) (hvSk : vSk.length = 32) : FgSlotReps P :=
  FgSlotReps.mkSide P hP uSk vSk uSk uSk huSk hvSk huSk huSk false true false false

/-- Case B (`DH2 = CDH(ek_U*, ik_V*)`) bad event at `(sIdx, kIdx)`. -/
@[expose] def badKeyIndFgDh2At {S : Setup} (P : Primitives) (maxLen sIdx kIdx : ℕ)
    (st : KeyIndState S) (advRoLog : List Bytes) : Bool :=
  match st.sessions.find? (fun s => initSessionSlotIdx s.sid == sIdx),
        st.principals.find? (fun (u, _) => u == kIdx) with
  | some s, some (_, kEntry) =>
    s.fresh && !kEntry.corrupted &&
    (P.pow8 s.peerIkPk == P.pow8 kEntry.ikAPk) &&
    (advRoLog.take maxLen).any (fun sec => extractDh2 sec == P.x25519 s.ekASk kEntry.ikAPk)
  | _, _ => false

@[expose] def prinTargetIsV {S : Setup} (kIdx : ℕ) (V : Bytes) (hst : KeyIndFgCutoffState S) : Bool :=
  hst.base.principals.all (fun (k, e) => !(k == kIdx) || (e.ikAPk == V))

@[expose] def sessDeadIk {S : Setup} (P : Primitives) (sIdx : ℕ) (V : Bytes)
    (hst : KeyIndFgCutoffState S) : Bool :=
  match hst.base.sessions.find? (fun s => initSessionSlotIdx s.sid == sIdx) with
  | some s => P.pow8 s.peerIkPk != P.pow8 V
  | none   => false

/-- Sticky Case B death: target principal corrupted, or target initiator session has peer IK ≠ `V`. -/
@[expose] def deadDh2 {S : Setup} (P : Primitives) (sIdx kIdx : ℕ) (V : Bytes)
    (hst : KeyIndFgCutoffState S) : Bool :=
  prinTargetIsV kIdx V hst && (deadDh1 kIdx hst || sessDeadIk P sIdx V hst)

theorem badKeyIndFgDh2At_eq_false_of_deadDh2 {S : Setup} (P : Primitives)
    (maxLen sIdx kIdx : ℕ) (V : Bytes) (hst : KeyIndFgCutoffState S)
    (hDead : deadDh2 P sIdx kIdx V hst = true) :
    badKeyIndFgDh2At P maxLen sIdx kIdx hst.base hst.advRoLog = false := by
  unfold deadDh2 prinTargetIsV at hDead
  rcases Bool.and_eq_true_iff.mp hDead with ⟨hAll, hOr⟩
  unfold badKeyIndFgDh2At
  cases hF1 : hst.base.sessions.find? (fun s => initSessionSlotIdx s.sid == sIdx) with
  | none => rfl
  | some s =>
    cases hF2 : hst.base.principals.find? (fun (u, _) => u == kIdx) with
    | none => rfl
    | some ke =>
      rcases ke with ⟨k, kEntry⟩; dsimp only
      have hItem := List.all_eq_true.mp hAll (k, kEntry) (List.mem_of_find?_eq_some hF2)
      have hIdx : (k == kIdx) = true :=
        List.find?_some (p := fun x : Nat × PrincipalEntry => x.1 == kIdx) hF2
      simp only [hIdx, Bool.not_true, Bool.false_or, beq_iff_eq] at hItem
      rcases Bool.or_eq_true_iff.mp hOr with hD1 | hSD
      · unfold deadDh1 at hD1; rw [hF2] at hD1; simp [hD1]
      · unfold sessDeadIk at hSD; rw [hF1] at hSD; rw [hItem]
        simp [show (P.pow8 s.peerIkPk == P.pow8 V) = false by simpa [bne] using hSD]

theorem sessDeadIk_eq_of_sess {S : Setup} (P : Primitives) (sIdx : ℕ) (V : Bytes)
    {hst1 hst2 : KeyIndFgCutoffState S}
    (hSess : (hst2.base.sessions.find? (fun s => initSessionSlotIdx s.sid == sIdx)).map
        KeyIndInitiatorEntry.peerIkPk =
      (hst1.base.sessions.find? (fun s => initSessionSlotIdx s.sid == sIdx)).map
        KeyIndInitiatorEntry.peerIkPk) :
    sessDeadIk P sIdx V hst2 = sessDeadIk P sIdx V hst1 := by
  unfold sessDeadIk
  cases h1 : hst1.base.sessions.find? (fun s => initSessionSlotIdx s.sid == sIdx) <;>
    cases h2 : hst2.base.sessions.find? (fun s => initSessionSlotIdx s.sid == sIdx) <;>
    simp_all

theorem deadDh2_eq_of_prin_sess {S : Setup} (P : Primitives) (sIdx kIdx : ℕ) (V : Bytes)
    {hst1 hst2 : KeyIndFgCutoffState S}
    (hPrin : hst2.base.principals = hst1.base.principals)
    (hSess : (hst2.base.sessions.find? (fun s => initSessionSlotIdx s.sid == sIdx)).map
        KeyIndInitiatorEntry.peerIkPk =
      (hst1.base.sessions.find? (fun s => initSessionSlotIdx s.sid == sIdx)).map
        KeyIndInitiatorEntry.peerIkPk) :
    deadDh2 P sIdx kIdx V hst2 = deadDh2 P sIdx kIdx V hst1 := by
  unfold deadDh2
  rw [show prinTargetIsV kIdx V hst2 = prinTargetIsV kIdx V hst1 by unfold prinTargetIsV; rw [hPrin],
    deadDh1_eq_of_principals kIdx hPrin, sessDeadIk_eq_of_sess P sIdx V hSess]

theorem deadDh1_mono_map_corrupted {S : Setup} (kIdx u : ℕ)
    {hst1 hst2 : KeyIndFgCutoffState S}
    (hPrin : hst2.base.principals = hst1.base.principals.map (fun (idx, e) =>
        if idx == u then (idx, { e with corrupted := true }) else (idx, e)))
    (hD : deadDh1 kIdx hst1 = true) :
    deadDh1 kIdx hst2 = true := by
  rw [deadDh1_eq_of_principals kIdx (hst1 := { hst1 with base := { hst1.base with
      principals := hst1.base.principals.map (fun (idx, e) =>
        if idx == u then (idx, { e with corrupted := true }) else (idx, e)) } }) hPrin]
  by_cases hEqU : (u == kIdx) = true
  · cases hFP : hst1.base.principals.find? (fun (idx, _) => idx == kIdx) with
    | none => unfold deadDh1 at hD; rw [hFP] at hD; cases hD
    | some p =>
      rcases p with ⟨u1, e1⟩
      exact deadDh1_map_corrupted_eq_true_of_eq kIdx u hEqU hst1 u1 e1 (by rw [beq_iff_eq.mp hEqU]; exact hFP)
  · rw [deadDh1_map_corrupted_of_ne kIdx u (Bool.eq_false_iff.mpr hEqU) hst1]; exact hD

theorem prinTargetIsV_map_corrupted {S : Setup} (kIdx u : ℕ) (V : Bytes)
    {hst1 hst2 : KeyIndFgCutoffState S}
    (hPrin : hst2.base.principals = hst1.base.principals.map (fun (idx, e) =>
        if idx == u then (idx, { e with corrupted := true }) else (idx, e))) :
    prinTargetIsV kIdx V hst2 = prinTargetIsV kIdx V hst1 := by
  unfold prinTargetIsV; rw [hPrin, List.all_map]; congr 1
  funext ⟨idx, e⟩; dsimp only [Function.comp_apply]; by_cases h : idx = u <;> simp [h]

theorem pqxdhKeyIndFgPreImpl_preserves_deadDh2 {S : Setup} (P : Primitives)
    (sIdx kIdx : ℕ) (hsIdx : sIdx < S.N_send_tot) (uSk : Bytes) (V : Bytes)
    (q : KeyIndQuery S) (hq : ∀ u, q ≠ .initPrin u) (hst : KeyIndFgCutoffState S)
    (hDead : deadDh2 P sIdx kIdx V hst = true) :
    ∀ x ∈ support ((pqxdhKeyIndFgPreImpl false sIdx (noSpkIdx S) (some uSk) none S P q).run hst),
      deadDh2 P sIdx kIdx V x.2 = true := by
  have hUnch : ∀ x : KeyIndResponse × KeyIndFgCutoffState S,
      x.2.base.principals = hst.base.principals → x.2.base.sessions = hst.base.sessions →
      deadDh2 P sIdx kIdx V x.2 = true := fun x hP hSe => by
    rw [deadDh2_eq_of_prin_sess P sIdx kIdx V hP (by rw [hSe])]; exact hDead
  intro x hx
  refine mem_support_pqxdhKeyIndFgPreImpl_elim false sIdx (noSpkIdx S) (some uSk) none P q hst x hx
    (fun hP _ _ hSe => hUnch x hP hSe) (fun u _ hEq _ _ => absurd hEq (hq u))
    (fun u _ _ _ _ hB => by
      unfold deadDh2 at hDead ⊢; rcases Bool.and_eq_true_iff.mp hDead with ⟨hT, hOr⟩
      rw [prinTargetIsV_map_corrupted kIdx u.val V (hst1 := hst) (by rw [hB]), hT, Bool.true_and,
        sessDeadIk_eq_of_sess P sIdx V (hst1 := hst) (hst2 := x.2) (by rw [hB])]
      rcases Bool.or_eq_true_iff.mp hOr with h1 | h2
      · rw [deadDh1_mono_map_corrupted kIdx u.val (hst1 := hst) (by rw [hB]) h1]; rfl
      · simp [h2])
    (fun _ _ _ _ _ _ _ hB => hUnch x (by rw [hB]) (by rw [hB]))
    (fun _ _ _ _ _ _ _ hB => hUnch x (by rw [hB]) (by rw [hB]))
    (fun e _ hNotAny hB => by
      unfold deadDh2 at hDead ⊢; rcases Bool.and_eq_true_iff.mp hDead with ⟨hT, hOr⟩
      rw [show prinTargetIsV kIdx V x.2 = prinTargetIsV kIdx V hst by unfold prinTargetIsV; rw [hB],
        hT, Bool.true_and, deadDh1_eq_of_principals kIdx (hst1 := hst) (by rw [hB])]
      rcases Bool.or_eq_true_iff.mp hOr with h1 | h2
      · rw [h1]; rfl
      · unfold sessDeadIk at h2 ⊢
        cases hFS : hst.base.sessions.find? (fun s => initSessionSlotIdx s.sid == sIdx) with
        | none => rw [hFS] at h2; cases h2
        | some s0 =>
          rw [hFS] at h2
          have hFired : hasFiredSess S sIdx hst := List.any_eq_true.mpr
            ⟨s0, List.mem_of_find?_eq_some hFS, List.find?_some (p := fun s : KeyIndInitiatorEntry S => initSessionSlotIdx s.sid == sIdx) hFS⟩
          have hSlotF : (initSessionSlotIdx e.sid == sIdx) = false := by
            cases hSl : (initSessionSlotIdx e.sid == sIdx)
            · rfl
            · have hAny := sessions_any_of_hasFiredSess sIdx hst hFired e.sid hSl (beq_iff_eq.mp hSl ▸ hsIdx)
              rw [hNotAny] at hAny; cases hAny
          rw [hB]; dsimp only [List.find?]; rw [hSlotF, hFS]; simp [h2])
    (fun _ _ _ hP _ hSe _ => hUnch x hP hSe)
    (fun f hfSid hfPeer _ _ hP _ _ hSe => by
      rw [deadDh2_eq_of_prin_sess P sIdx kIdx V hP]
      · exact hDead
      · rw [hSe, List.find?_map]; simp only [Function.comp_def, hfSid, Option.map_map]
        exact congrArg (Option.map · _) (funext fun s => by simp [hfPeer]))
    (fun _ _ hB => hUnch x (by rw [hB]) (by rw [hB]))

theorem pqxdhKeyIndFgPreImplIk_preserves_deadDh2 {S : Setup} (P : Primitives)
    (sIdx kIdx : ℕ) (hsIdx : sIdx < S.N_send_tot) (uSk vSk : Bytes)
    (q : KeyIndQuery S) (hst : KeyIndFgCutoffState S)
    (hDead : deadDh2 P sIdx kIdx (P.x25519Base vSk) hst = true) :
    ∀ x ∈ support ((pqxdhKeyIndFgPreImplIk sIdx kIdx (some uSk) (some vSk) S P q).run hst),
      deadDh2 P sIdx kIdx (P.x25519Base vSk) x.2 = true := by
  cases q
  case initPrin u =>
    intro x hx; unfold pqxdhKeyIndFgPreImplIk pqxdhKeyIndFgPreImpl fgPreInitPrin at hx
    have hb := (mem_support_liftFgBase _ hst x hx).1
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hb
    revert hb; cases hAny : hst.base.principals.any (fun (idx, _) => idx == u.val)
    · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
        monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind,
        MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff]
      rintro ⟨sec, hSec, _, _, hEq⟩; have hB := (Prod.mk.inj hEq).2
      unfold deadDh2 at hDead ⊢; rcases Bool.and_eq_true_iff.mp hDead with ⟨hT, hOr⟩
      have hT' : prinTargetIsV kIdx (P.x25519Base vSk) x.2 = true := by
        unfold prinTargetIsV at hT ⊢; rw [hB]; dsimp only; rw [List.all_cons, hT, Bool.and_true]
        by_cases hU : (u.val == kIdx) = true
        · simp only [hU, Bool.true_and, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hSec; subst hSec; simp
        · simp [hU]
      rw [hT', Bool.true_and, sessDeadIk_eq_of_sess P sIdx _ (hst1 := hst) (hst2 := x.2) (by rw [hB])]
      rcases Bool.or_eq_true_iff.mp hOr with h1 | h2
      · unfold deadDh1 at h1 ⊢
        cases hFP : hst.base.principals.find? (fun (idx, _) => idx == kIdx) with
        | none => rw [hFP] at h1; cases h1
        | some p0 =>
          rcases p0 with ⟨u0, e0⟩
          have hu0Eq : u0 = kIdx := beq_iff_eq.mp (List.find?_some (p := fun x : Nat × PrincipalEntry => x.1 == kIdx) hFP)
          have hNe : (u.val == kIdx) = false := by
            cases hEqB : (u.val == kIdx)
            · rfl
            · have hAnyT := List.any_eq_true (p := fun x : Nat × PrincipalEntry => x.1 == u.val) |>.mpr
                ⟨(u0, e0), List.mem_of_find?_eq_some hFP, by simp [hu0Eq, beq_iff_eq.mp hEqB]⟩
              rw [hAny] at hAnyT; cases hAnyT
          rw [hB]; dsimp only [List.find?]; rw [hNe, hFP]; rw [hFP] at h1; simp [h1]
      · simp [h2]
    · simp only [↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff]
      intro hEq; have hB := (Prod.mk.inj hEq).2
      rw [deadDh2_eq_of_prin_sess P sIdx kIdx _ (hst1 := hst) (hst2 := x.2) (by rw [hB]) (by rw [hB])]; exact hDead
  all_goals exact pqxdhKeyIndFgPreImpl_preserves_deadDh2 P sIdx kIdx hsIdx uSk _ _ (fun _ h => by cases h) hst hDead

@[expose] def FgSimInvDh2 (S : Setup) (b : QueryBudget) (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P)
    (sIdx kIdx : ℕ) (uSk vSk : Bytes) (huSk : uSk.length = 32) (hvSk : vSk.length = 32)
    (rem : ℕ) (hst : KeyIndFgCutoffState S) (st : FgKeyIndSimState S) : Prop :=
  st.base = eraseStateFgIk sIdx kIdx hst.base ∧
  FgAdvEq P st.advRoLog hst.advRoLog st.advKeyPows hst.base.advKeys ∧
  FgCacheRel (FgSlotReps.ofDh2 P hP uSk vSk huSk hvSk) b.q_total
    st.fgL st.rawRoCache hst.base.roCache ∧
  st.fgL.length + rem ≤ b.q_total ∧ hst.advRoLog.length + rem ≤ b.q_total ∧
  ValidKeyIndEcFg S hst.base ∧ prinTargetIsV kIdx (P.x25519Base vSk) hst = true ∧
  (∀ kv ∈ hst.base.principals,
    kv.2.secIKA0.length = 32 ∧ kv.2.ikAPk = P.x25519Base kv.2.secIKA0 ∧
    ((kv.1 == kIdx) = true → kv.2.secIKA0 = vSk)) ∧
  (∀ kv ∈ hst.base.spkBundles, kv.2.spkSk.length = 32 ∧ kv.2.spkPk = P.x25519Base kv.2.spkSk) ∧
  (∀ kv ∈ hst.base.opkEntries, kv.2.opkSk.length = 32 ∧ kv.2.opkPk = P.x25519Base kv.2.opkSk) ∧
  (∀ s ∈ hst.base.sessions,
    s.ekASk.length = 32 ∧ s.hdr.ekAPk = P.x25519Base s.ekASk ∧
    ((initSessionSlotIdx s.sid == sIdx) = true → s.ekASk = uSk))

theorem fgSimInvDh2_empty (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (sIdx kIdx : ℕ)
    (uSk vSk : Bytes) (huSk : uSk.length = 32) (hvSk : vSk.length = 32) (secb : Bool) :
    FgSimInvDh2 S b P hP sIdx kIdx uSk vSk huSk hvSk b.q_total
      (KeyIndFgCutoffState.empty S secb) (FgKeyIndSimState.empty S secb) :=
  ⟨rfl, ⟨rfl, rfl, fun _ h => False.elim (List.not_mem_nil h)⟩, ⟨Nat.zero_le _, rfl, .nil⟩,
   by change 0 + b.q_total ≤ b.q_total; bound_solve, by simp [KeyIndFgCutoffState.empty],
   validKeyIndEcFg_empty S secb, rfl,
   fun _ h => False.elim (List.not_mem_nil h), fun _ h => False.elim (List.not_mem_nil h),
   fun _ h => False.elim (List.not_mem_nil h), fun _ h => False.elim (List.not_mem_nil h)⟩

theorem fgSimInvDh2_terminal_le (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (maxLen sIdx kIdx : ℕ)
    (uSk vSk : Bytes) (huSk : uSk.length = 32) (hvSk : vSk.length = 32)
    (_a : Bool) (rem : ℕ) (hst : KeyIndFgCutoffState S) (st : FgKeyIndSimState S)
    (_hDead : deadDh2 P sIdx kIdx (P.x25519Base vSk) hst = false)
    (hInv : FgSimInvDh2 S b P hP sIdx kIdx uSk vSk huSk hvSk rem hst st) :
    𝒟[(pure (badKeyIndFgDh2At P maxLen sIdx kIdx hst.base hst.advRoLog) : ProbComp Bool)] {true} ≤
      𝒟[(pure (P.pow8 (pureExtractCdh2FromAdvRoLog P.isValidDhTriple b.q_total
          (P.x25519Base uSk) (P.x25519Base vSk) st.advRoLog) ==
        P.pow8 (P.x25519 uSk (P.x25519Base vSk))) : ProbComp Bool)] {true} := by
  by_cases hBad : badKeyIndFgDh2At P maxLen sIdx kIdx hst.base hst.advRoLog = true
  · rcases hInv with ⟨_, hAdvEq, _, _, hAdvLen, _, _, hPrins, _, _, hSess⟩
    have hBad' := hBad; unfold badKeyIndFgDh2At at hBad'
    cases hFS : hst.base.sessions.find? (fun s => initSessionSlotIdx s.sid == sIdx) with
    | none => simp [hFS] at hBad'
    | some s =>
      rw [hFS] at hBad'
      cases hFP : hst.base.principals.find? (fun (u, _) => u == kIdx) with
      | none => simp [hFP] at hBad'
      | some kp =>
        rcases kp with ⟨k, kEntry⟩; rw [hFP] at hBad'; dsimp only at hBad'
        rcases Bool.and_eq_true_iff.mp hBad' with ⟨_, hAny⟩
        have hsEq := (hSess s (List.mem_of_find?_eq_some hFS)).2.2
          (List.find?_some (p := fun s : KeyIndInitiatorEntry S => initSessionSlotIdx s.sid == sIdx) hFS)
        have hPInfo := hPrins (k, kEntry) (List.mem_of_find?_eq_some hFP)
        have hkPkEq : kEntry.ikAPk = P.x25519Base vSk := by
          rw [hPInfo.2.1, hPInfo.2.2 (List.find?_some (p := fun x : Nat × PrincipalEntry => x.1 == kIdx) hFP)]
        rw [hsEq, hkPkEq] at hAny
        rcases List.any_eq_true.mp hAny with ⟨sec, hSecTake, hSecEq⟩
        have hSecMemTake : sec ∈ st.advRoLog.take b.q_total := by
          rw [hAdvEq.1, List.take_of_length_le (by bound_solve)]; exact List.mem_of_mem_take hSecTake
        rw [hBad, pureExtractCdh2FromAdvRoLog_wins_of_mem P hP.toWellFormedPrimitivesδ
          b.q_total uSk vSk st.advRoLog ⟨sec, hSecMemTake, beq_iff_eq.mp hSecEq⟩]
  · rw [Bool.eq_false_iff.mpr hBad]; simp

end Proofs.SignalPqxdh.Security.FgGapDh.Ik
