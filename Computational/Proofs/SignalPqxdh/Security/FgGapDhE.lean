/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.FgGapDhD -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.WellFormedDelta
import ProofLib.Solvers
import VCVio.EvalDist.Monad.Basic

public section

open SignalPqxdh OracleSpec OracleComp MeasureTheory SignalPqxdh.Security
open scoped ENNReal

namespace Proofs.SignalPqxdh.Security.FgGapDh

open _root_.SignalPqxdh.Security.FgGapDh

theorem pqxdhKeyIndFgPreImpl_preserves_spkTargetRevealed {S : Setup} (useDh1 : Bool)
    (targetIdx bIdx : ℕ) (optUsk optVsk : Option Bytes) (P : Primitives)
    (q : KeyIndQuery S) (hst : KeyIndFgCutoffState S)
    (hRev : spkTargetRevealed bIdx hst = true) :
    ∀ x ∈ support ((pqxdhKeyIndFgPreImpl useDh1 targetIdx bIdx optUsk optVsk S P q).run hst),
      spkTargetRevealed bIdx x.2 = true := by
  intro x hx
  rcases Bool.and_eq_true_iff.mp hRev with ⟨hDec, hAll⟩
  have hFired : hasFiredSpk S bIdx hst := of_decide_eq_true hDec
  have hFired' :=
    (pqxdhKeyIndFgPreImpl_preserves_hasFired useDh1 targetIdx bIdx optUsk optVsk P q hst x hx).1 bIdx hFired
  unfold spkTargetRevealed; rw [decide_eq_true hFired', Bool.true_and]
  have hUnch : x.2.base.spkBundles = hst.base.spkBundles → _ := fun hSpk => hSpk ▸ hAll
  refine mem_support_pqxdhKeyIndFgPreImpl_elim useDh1 targetIdx bIdx optUsk optVsk P q hst x hx
    (fun _ hS _ _ => hUnch hS) (fun _ _ _ _ hB => hUnch (by rw [hB]))
    (fun _ _ _ _ _ hB => hUnch (by rw [hB])) (fun u j _ _ hAny _ _ hB => ?_)
    (fun _ _ _ _ _ _ _ hB => hUnch (by rw [hB])) (fun _ _ _ hB => hUnch (by rw [hB]))
    (fun _ _ _ _ hS _ _ => hUnch hS) (fun _ _ _ _ _ _ hS _ _ => hUnch hS) (fun u j hB => ?_)
  · rw [hB]; dsimp only; rw [List.all_cons, hAll, Bool.and_true]
    by_cases hSlot : (spkBundleFlatIdx S u j == bIdx) = true
    · have hAnyT := spkBundles_any_of_hasFiredSpk S bIdx hst hFired u j hSlot
      rw [hAny] at hAnyT; cases hAnyT
    · simp [show (spkBundleFlatIdxVal S (u.val, j.val) == bIdx) = false from Bool.eq_false_iff.mpr hSlot]
  · rw [hB]; dsimp only; rw [List.all_map, List.all_eq_true]
    rintro ⟨k, b⟩ hMem; dsimp only [Function.comp_apply]
    split_ifs; · simp
    · exact List.all_eq_true.mp hAll (k, b) hMem

theorem spkTargetRevealed_map_revealed_of_eq {S : Setup} (bIdx : ℕ)
    (u : Fin S.N_id) (j : Fin S.N_recv) (hTgt : (spkBundleFlatIdx S u j == bIdx) = true)
    (hst : KeyIndFgCutoffState S) (hValidSpk : ValidSpkBundles S hst.base.spkBundles)
    (k0 : Nat × Nat) (bEntry : SpkBundleEntry)
    (hFB : hst.base.spkBundles.find? (fun (idx, _) => idx == (u.val, j.val)) = some (k0, bEntry)) :
    spkTargetRevealed bIdx
      { hst with base := { hst.base with spkBundles := hst.base.spkBundles.map (fun (idx, b) =>
          if idx == (u.val, j.val) then (idx, { b with revealed := true }) else (idx, b)) } } = true := by
  unfold spkTargetRevealed; dsimp only
  have hMem0 := List.mem_of_find?_eq_some hFB
  have hEq0 : (k0 == (u.val, j.val)) = true :=
    List.find?_some (p := fun x : (Nat × Nat) × SpkBundleEntry => x.1 == (u.val, j.val)) hFB
  have hFired' : hasFiredSpk S bIdx
      { hst with base := { hst.base with spkBundles := hst.base.spkBundles.map (fun (idx, b) =>
          if idx == (u.val, j.val) then (idx, { b with revealed := true }) else (idx, b)) } } :=
    ⟨u, j, beq_iff_eq.mp hTgt, by
      dsimp only; rw [List.any_map, List.any_eq_true]
      exact ⟨(k0, bEntry), hMem0, by dsimp; split_ifs; exact hEq0⟩⟩
  rw [decide_eq_true hFired', Bool.true_and, List.all_map, List.all_eq_true]
  rintro ⟨k, b⟩ hMem; dsimp only [Function.comp_apply]
  by_cases hk : (k == (u.val, j.val)) = true
  · simp [hk]
  simp only [hk, Bool.false_eq_true, ↓reduceIte]
  have hNotFlat : (spkBundleFlatIdxVal S k == bIdx) = false := by
    cases hFlat : spkBundleFlatIdxVal S k == bIdx
    · rfl
    · exact absurd (beq_iff_eq.mpr (spkSlotFlatIdx_inj S (hValidSpk.1 (k, b) hMem).2 j.isLt
        (show spkSlotFlatIdx S k = spkSlotFlatIdx S (u.val, j.val) from
          (beq_iff_eq.mp hFlat).trans (beq_iff_eq.mp hTgt).symm))) hk
  simp [hNotFlat]

theorem eraseSpkBundlesFg_map_revealed (S : Setup) (bIdx : ℕ) (u : Fin S.N_id) (j : Fin S.N_recv)
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry)) :
    (eraseSpkBundlesFg S bIdx spkBundles).map (fun (idx, b) =>
      if idx == (u.val, j.val) then (idx, { b with revealed := true }) else (idx, b)) =
    eraseSpkBundlesFg S bIdx (spkBundles.map (fun (idx, b) =>
      if idx == (u.val, j.val) then (idx, { b with revealed := true }) else (idx, b))) := by
  unfold eraseSpkBundlesFg eraseSpkBundleEntryFg; rw [List.map_map, List.map_map]
  congr 1; funext ⟨_, _⟩; dsimp only [Function.comp_apply]; cond_solve!

theorem eraseSpkBundleEntryFg_eq_self_of_ne (S : Setup) (bIdx : ℕ)
    (u : Fin S.N_id) (j : Fin S.N_recv) (hTgtF : (spkBundleFlatIdx S u j == bIdx) = false)
    (k0 : Nat × Nat) (bEntry : SpkBundleEntry) (hk0 : (k0 == (u.val, j.val)) = true) :
    eraseSpkBundleEntryFg S bIdx k0 bEntry = bEntry := by
  unfold eraseSpkBundleEntryFg
  rw [show spkBundleFlatIdxVal S k0 = spkBundleFlatIdx S u j by rw [beq_iff_eq.mp hk0]; rfl, hTgtF]; rfl

@[expose] def deadDh3Full {S : Setup} (P : Primitives) (sIdx bIdx : ℕ) (V : Bytes)
    (hst : KeyIndFgCutoffState S) : Bool :=
  deadDh3 P sIdx bIdx V hst || spkTargetRevealed bIdx hst

theorem badKeyIndFgDh3At_eq_false_of_deadDh3Full {S : Setup} (P : Primitives)
    (maxLen sIdx bIdx : ℕ) (V : Bytes) (hst : KeyIndFgCutoffState S)
    (hDead : deadDh3Full P sIdx bIdx V hst = true) :
    badKeyIndFgDh3At P maxLen sIdx bIdx hst.base hst.advRoLog = false :=
  (Bool.or_eq_true_iff.mp hDead).elim
    (badKeyIndFgDh3At_eq_false_of_deadDh3 P maxLen sIdx bIdx V hst)
    (badKeyIndFgDh3At_eq_false_of_spkTargetRevealed P maxLen sIdx bIdx hst)

theorem pqxdhKeyIndFgPreImpl_preserves_deadDh3Full {S : Setup} (P : Primitives)
    (sIdx bIdx : ℕ) (hsIdx : sIdx < S.N_send_tot) (uSk vSk : Bytes)
    (q : KeyIndQuery S) (hst : KeyIndFgCutoffState S)
    (hDead : deadDh3Full P sIdx bIdx (P.x25519Base vSk) hst = true) :
    ∀ x ∈ support ((pqxdhKeyIndFgPreImpl false sIdx bIdx (some uSk) (some vSk) S P q).run hst),
      deadDh3Full P sIdx bIdx (P.x25519Base vSk) x.2 = true := fun x hx =>
  Bool.or_eq_true_iff.mpr <| (Bool.or_eq_true_iff.mp hDead).elim
    (fun hD => Or.inl (pqxdhKeyIndFgPreImpl_preserves_deadDh3 P sIdx bIdx hsIdx uSk vSk q hst hD x hx))
    (fun hR => Or.inr (pqxdhKeyIndFgPreImpl_preserves_spkTargetRevealed false sIdx bIdx (some uSk) (some vSk) P q hst hR x hx))

theorem evalDist_sampleScalar32_const (m : ProbComp Bool) :
    𝒟[do let _ ← sampleScalar32; m] {true} = 𝒟[m] {true} := by simp

theorem recordKeyIndResp_run_eq_choosePartnerDrKeyRandPure {S : Setup} (P : Primitives)
    (r : KeyIndRespEntry S) (st : KeyIndState S) (hLen : st.sessions.length ≤ S.N_dh) :
    (recordKeyIndResp S P r).run st =
      (do
        let drKeyRand ← choosePartnerDrKeyRandPure P st.sessions r
        return ((), { st with respSessions := { r with drKeyRand := drKeyRand } :: st.respSessions })) := by
  unfold recordKeyIndResp choosePartnerDrKeyRandPure
  rw [List.take_of_length_le hLen]; simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases st.sessions.find? (fun s => keyIndPartner P s r) <;> simp

theorem bne_x25519_zero_eq (P : Primitives) (hWF : WellFormedPrimitivesδ P)
    (sk pk : Bytes) (hpk : pk.length = 32) :
    (P.x25519 sk pk != List.replicate 32 0) =
      (P.x25519 (List.replicate 32 0) pk != List.replicate 32 0) := by
  apply Bool.eq_iff_iff.mpr; simp only [bne_iff_ne, ne_eq, not_iff_not]
  exact WellFormedPrimitivesδ.x25519_zero_iff_any P hWF sk (List.replicate 32 0) pk hpk

theorem acceptKeys_isSome_aux (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P)
    (ikBSk ikBPk spkBSk spkBPk pqspkBSk pqspkBPk : Bytes) (opkBSk? : Option Bytes)
    (replayOk : Bool) (hdr : HandshakeHdr)
    (hMatch : match hdr.opkId?, opkBSk? with | some _, some _ => True | none, none => True | _, _ => False)
    (hIkLen : hdr.ikAPk.length = 32) (hEkLen : hdr.ekAPk.length = 32) :
    (Model.acceptKeys P {
      ikBSk := ikBSk, ikBPk := ikBPk, spkBSk := spkBSk, spkBPk := spkBPk,
      opkBSk? := opkBSk?, pqspkBSk := pqspkBSk, pqspkBPk := pqspkBPk,
      trustedPeer := true, replayOk := replayOk, hdr := hdr }).isSome =
    ((replayOk && P.isCanonical hdr.ekAPk &&
      P.x25519 (List.replicate 32 0) hdr.ikAPk != List.replicate 32 0 &&
      P.x25519 (List.replicate 32 0) hdr.ekAPk != List.replicate 32 0 &&
      dhOptNonZero (opkBSk?.map (fun opkSk => P.x25519 opkSk hdr.ekAPk))) &&
     (P.kemDecaps pqspkBSk hdr.kemCt).isSome) := by
  have hWF := hP.toWellFormedPrimitivesδ; unfold Model.acceptKeys
  have hIkLenB : (hdr.ikAPk.length == 32) = true := beq_iff_eq.mpr hIkLen
  have hEkLenB : (hdr.ekAPk.length == 32) = true := beq_iff_eq.mpr hEkLen
  have hZ1 := bne_x25519_zero_eq P hWF spkBSk hdr.ikAPk hIkLen
  have hZ2 := bne_x25519_zero_eq P hWF ikBSk hdr.ekAPk hEkLen
  have hZ3 := bne_x25519_zero_eq P hWF spkBSk hdr.ekAPk hEkLen
  by_cases hCt : hdr.kemCt.length = kyberCtLen
  · rcases hO1 : hdr.opkId? with _ | opkId <;> rcases hO2 : opkBSk? with _ | opkSk <;> simp only [hO1, hO2] at hMatch
    · simp only [hIkLenB, hEkLenB, beq_iff_eq.mpr hCt, hZ1, hZ2, hZ3, Option.map_none, dhOptNonZero, Bool.and_true]
      generalize P.isCanonical hdr.ekAPk = b1; generalize (P.x25519 (List.replicate 32 0) hdr.ikAPk != List.replicate 32 0) = b2
      generalize (P.x25519 (List.replicate 32 0) hdr.ekAPk != List.replicate 32 0) = b3
      cases replayOk <;> cases b1 <;> cases b2 <;> cases b3 <;> cases P.kemDecaps pqspkBSk hdr.kemCt <;> simp
    · simp only [hIkLenB, hEkLenB, beq_iff_eq.mpr hCt, hZ1, hZ2, hZ3, Option.map_some]
      generalize P.isCanonical hdr.ekAPk = b1; generalize (P.x25519 (List.replicate 32 0) hdr.ikAPk != List.replicate 32 0) = b2
      generalize (P.x25519 (List.replicate 32 0) hdr.ekAPk != List.replicate 32 0) = b3
      cases hb4 : dhOptNonZero (some (P.x25519 opkSk hdr.ekAPk)) <;>
        cases replayOk <;> cases b1 <;> cases b2 <;> cases b3 <;> cases P.kemDecaps pqspkBSk hdr.kemCt <;> simp [hb4, guard]
  · rcases hO1 : hdr.opkId? with _ | opkId <;> rcases hO2 : opkBSk? with _ | opkSk <;> simp only [hO1, hO2] at hMatch <;>
      simp [hIkLenB, hEkLenB, beq_eq_false_iff_ne.mpr hCt, hP.kemDecaps_len_reject pqspkBSk hdr.kemCt hCt, guard]

@[expose] def FgAdvEq (P : Primitives) (stLog hstLog : List Bytes)
    (advKeyPows advKeys : List (Bytes × Bytes)) : Prop :=
  stLog = hstLog ∧ advKeyPows = advKeys.map (fun (sk, pk) => (sk, P.pow8 pk)) ∧
  (∀ kv ∈ advKeys, kv.1.length = 32 ∧ kv.2 = P.x25519Base kv.1)

@[expose] def FgSimInvDh3 (S : Setup) (b : QueryBudget) (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P)
    (sIdx bIdx : ℕ) (uSk vSk : Bytes) (huSk : uSk.length = 32) (hvSk : vSk.length = 32)
    (rem : ℕ) (hst : KeyIndFgCutoffState S) (st : FgKeyIndSimState S) : Prop :=
  st.base = eraseStateFg false sIdx bIdx hst.base ∧
  FgAdvEq P st.advRoLog hst.advRoLog st.advKeyPows hst.base.advKeys ∧
  FgCacheRel (FgSlotReps.ofDh3 P hP uSk vSk huSk hvSk) b.q_total st.fgL st.rawRoCache hst.base.roCache ∧
  st.fgL.length + rem ≤ b.q_total ∧ hst.advRoLog.length + rem ≤ b.q_total ∧
  ValidKeyIndEcFg S hst.base ∧ spkTargetIsV bIdx (P.x25519Base vSk) hst = true ∧
  (∀ kv ∈ hst.base.principals, kv.2.secIKA0.length = 32 ∧ kv.2.ikAPk = P.x25519Base kv.2.secIKA0) ∧
  (∀ kv ∈ hst.base.spkBundles, kv.2.spkSk.length = 32 ∧ kv.2.spkPk = P.x25519Base kv.2.spkSk ∧
    ((spkBundleFlatIdxVal S kv.1 == bIdx) = true → kv.2.spkSk = vSk)) ∧
  (∀ kv ∈ hst.base.opkEntries, kv.2.opkSk.length = 32 ∧ kv.2.opkPk = P.x25519Base kv.2.opkSk) ∧
  (∀ s ∈ hst.base.sessions, s.ekASk.length = 32 ∧ s.hdr.ekAPk = P.x25519Base s.ekASk ∧
    ((initSessionSlotIdx s.sid == sIdx) = true → s.ekASk = uSk))

theorem fgSimInvDh3_empty (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (sIdx bIdx : ℕ)
    (uSk vSk : Bytes) (huSk : uSk.length = 32) (hvSk : vSk.length = 32) (secb : Bool) :
    FgSimInvDh3 S b P hP sIdx bIdx uSk vSk huSk hvSk b.q_total
      (KeyIndFgCutoffState.empty S secb) (FgKeyIndSimState.empty S secb) :=
  ⟨rfl, ⟨rfl, rfl, (fun _ h => nomatch h)⟩, ⟨Nat.zero_le _, rfl, List.Forall₂.nil⟩,
    by change 0 + b.q_total ≤ b.q_total; bound_solve, by simp [KeyIndFgCutoffState.empty],
    validKeyIndEcFg_empty S secb, rfl, (fun _ h => nomatch h), (fun _ h => nomatch h),
    (fun _ h => nomatch h), (fun _ h => nomatch h)⟩

theorem fgSimInvDh3_terminal_le (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (maxLen sIdx bIdx : ℕ)
    (uSk vSk : Bytes) (huSk : uSk.length = 32) (hvSk : vSk.length = 32)
    (_a : Bool) (rem : ℕ) (hst : KeyIndFgCutoffState S) (st : FgKeyIndSimState S)
    (_hDead : deadDh3Full P sIdx bIdx (P.x25519Base vSk) hst = false)
    (hInv : FgSimInvDh3 S b P hP sIdx bIdx uSk vSk huSk hvSk rem hst st) :
    𝒟[(pure (badKeyIndFgDh3At P maxLen sIdx bIdx hst.base hst.advRoLog) : ProbComp Bool)] {true} ≤
      𝒟[(pure (P.pow8 (pureExtractCdhFromAdvRoLog P.isValidDhTriple false b.q_total
          (P.x25519Base uSk) (P.x25519Base vSk) st.advRoLog) ==
        P.pow8 (P.x25519 uSk (P.x25519Base vSk))) : ProbComp Bool)] {true} := by
  by_cases hBad : badKeyIndFgDh3At P maxLen sIdx bIdx hst.base hst.advRoLog = true
  swap; · rw [Bool.eq_false_iff.mpr hBad]; simp
  rcases hInv with ⟨_, hAdvEq, _, _, hAdvLen, _, _, _, hSpks, _, hSess⟩
  have hBad' := hBad; unfold badKeyIndFgDh3At at hBad'
  cases hFS : hst.base.sessions.find? (fun s => initSessionSlotIdx s.sid == sIdx) with
  | none => rw [hFS] at hBad'; cases hBad'
  | some s =>
    rw [hFS] at hBad'
    cases hFB : hst.base.spkBundles.find? (fun (k, _) => spkBundleFlatIdxVal S k == bIdx) with
    | none => rw [hFB] at hBad'; cases hBad'
    | some kb =>
      rcases kb with ⟨k, bEntry⟩; rw [hFB] at hBad'; dsimp only at hBad'
      have hAny := (Bool.and_eq_true_iff.mp hBad').2
      have hsEq := (hSess s (List.mem_of_find?_eq_some hFS)).2.2
        (List.find?_some (p := fun s : KeyIndInitiatorEntry S => initSessionSlotIdx s.sid == sIdx) hFS)
      have hb := hSpks (k, bEntry) (List.mem_of_find?_eq_some hFB)
      have hbSkEq := hb.2.2 (List.find?_some (p := fun x : (Nat × Nat) × SpkBundleEntry => spkBundleFlatIdxVal S x.1 == bIdx) hFB)
      rw [hsEq, hb.2.1, hbSkEq] at hAny
      rcases List.any_eq_true.mp hAny with ⟨sec, hSecTake, hSecEq⟩
      have hSecMemTake : sec ∈ st.advRoLog.take b.q_total := by
        rw [hAdvEq.1, List.take_of_length_le (by bound_solve)]; exact List.mem_of_mem_take hSecTake
      rw [hBad, pureExtractCdhFromAdvRoLog_wins_of_mem P hP.toWellFormedPrimitivesδ
        false b.q_total uSk vSk st.advRoLog ⟨sec, hSecMemTake, beq_iff_eq.mp hSecEq⟩]

theorem length_of_mem_support_sampleScalar32 {x : Bytes} (hx : x ∈ support sampleScalar32) :
    x.length = 32 := by
  unfold sampleScalar32 sampleBytes32 at hx
  simp only [support_map, Set.mem_image] at hx; rcases hx with ⟨w, _, rfl⟩; simp [word256ToBytes]

theorem validKeyIndEc_of_fields_eq {S : Setup} {st1 st2 : KeyIndState S}
    (hV : ValidKeyIndEcFg S st1) (hP : st2.principals = st1.principals)
    (hS : st2.spkBundles = st1.spkBundles) (hO : st2.opkEntries = st1.opkEntries)
    (hSess : st2.sessions.map KeyIndInitiatorEntry.sid = st1.sessions.map KeyIndInitiatorEntry.sid)
    (hUsedOpk : st2.usedRecvOPK = st1.usedRecvOPK := by rfl)
    (hUsedNoOpk : st2.usedRecvNoOPK = st1.usedRecvNoOPK := by rfl)
    (hRespLen : st2.respSessions.length = st1.respSessions.length := by simp) :
    ValidKeyIndEcFg S st2 := by
  unfold ValidKeyIndEcFg ValidKeyIndRespFg sessPksKeyInd at hV ⊢; simp only [List.map_map] at hV ⊢
  change ValidPrincipals S st2.principals ∧ ValidSpkBundles S st2.spkBundles ∧
    ValidOpkEntries S st2.opkEntries ∧ ValidSessionIds S (st2.sessions.map KeyIndInitiatorEntry.sid) ∧
    (ValidUsedRecvOpk S st2.usedRecvOPK ∧ ValidUsedRecvNoOpk S st2.usedRecvNoOPK ∧
     st2.respSessions.length ≤ st2.usedRecvOPK.length + st2.usedRecvNoOPK.length)
  rw [hP, hS, hO, hSess, hUsedOpk, hUsedNoOpk, hRespLen]; exact hV

theorem validKeyIndEcFg_acceptOPK {S : Setup} {st1 st2 : KeyIndState S}
    (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk)
    (hV : ValidKeyIndEcFg S st1) (hValidOpk' : ValidOpkEntries S st2.opkEntries)
    (hFresh : ¬(st1.usedRecvOPK.contains (k.val, j.val, o.val) = true))
    (hP : st2.principals = st1.principals := by rfl) (hS : st2.spkBundles = st1.spkBundles := by rfl)
    (hSess : st2.sessions = st1.sessions := by rfl)
    (hUsedOpk : st2.usedRecvOPK = (k.val, j.val, o.val) :: st1.usedRecvOPK := by rfl)
    (hUsedNoOpk : st2.usedRecvNoOPK = st1.usedRecvNoOPK := by rfl)
    (hRespLen : st2.respSessions.length = st1.respSessions.length + 1 := by rfl) :
    ValidKeyIndEcFg S st2 :=
  ⟨hP ▸ hV.1, hS ▸ hV.2.1, hValidOpk', by unfold sessPksKeyInd; rw [hSess]; exact hV.2.2.2.1,
    hUsedOpk ▸ validUsedRecvOpk_cons S k j o st1.usedRecvOPK hV.2.2.2.2.1 (Bool.eq_false_iff.mpr hFresh),
    hUsedNoOpk ▸ hV.2.2.2.2.2.1, by rw [hRespLen, hUsedOpk, hUsedNoOpk, List.length_cons]; have := hV.2.2.2.2.2.2; bound_solve⟩

theorem isEmpty_false_of_length_eq_32 {xs : Bytes} (h : xs.length = 32) : xs.isEmpty = false := by
  cases xs with | nil => cases h | cons _ _ => rfl

@[simp] theorem computeTwoSideOrPairPosPure_left_len32 (P : Primitives) (sk1 sk2 pk1 pk2 : Bytes)
    (h1 : sk1.length = 32) :
    computeTwoSideOrPairPosPure P sk1 sk2 pk1 pk2 = mkSecretPosPure P (P.x25519 sk1 pk2) := by
  unfold computeTwoSideOrPairPosPure; simp [isEmpty_false_of_length_eq_32 h1]

@[simp] theorem computeTwoSideOrPairPosPure_nil_right_len32 (P : Primitives) (sk2 pk1 pk2 : Bytes)
    (h2 : sk2.length = 32) :
    computeTwoSideOrPairPosPure P [] sk2 pk1 pk2 = mkSecretPosPure P (P.x25519 sk2 pk1) := by
  unfold computeTwoSideOrPairPosPure; simp [isEmpty_false_of_length_eq_32 h2]

@[simp] theorem computeTwoSideOrPairPosPure_nil_nil (P : Primitives) (pk1 pk2 : Bytes) :
    computeTwoSideOrPairPosPure P [] [] pk1 pk2 = mkPairPosPure P pk1 pk2 := rfl

theorem onCurveKeyLocal_of_isAdvRegistered (P : Primitives)
    (advKeys : List (Bytes × Bytes)) (pk : Bytes)
    (hAdv : ∀ kv ∈ advKeys, kv.1.length = 32 ∧ kv.2 = P.x25519Base kv.1)
    (hReg : isAdvRegistered P advKeys pk = true) : onCurveKeyLocal P pk := by
  rcases List.any_eq_true.mp hReg with ⟨⟨sk, pk0⟩, hMem, hBeq⟩
  rcases hAdv (sk, pk0) hMem with ⟨hLen, hPk0⟩
  exact Or.inr ⟨sk, hLen, by rw [← hPk0, (beq_iff_eq.mp hBeq).symm]⟩

theorem onCurveKeyLocal_of_koskSenderOk (P : Primitives)
    (principals : List (Nat × PrincipalEntry)) (advKeys : List (Bytes × Bytes)) (ikAPk : Bytes)
    (hPrins : ∀ kv ∈ principals, kv.2.secIKA0.length = 32 ∧ kv.2.ikAPk = P.x25519Base kv.2.secIKA0)
    (hAdv : ∀ kv ∈ advKeys, kv.1.length = 32 ∧ kv.2 = P.x25519Base kv.1)
    (hNotKosk : (!koskSenderOk P principals advKeys ikAPk) = true → False) :
    onCurveKeyLocal P ikAPk := by
  have hKosk : koskSenderOk P principals advKeys ikAPk = true := by
    cases h : koskSenderOk P principals advKeys ikAPk with
    | false => exact (hNotKosk (by simp [h])).elim | true => rfl
  rcases (Bool.or_eq_true _ _).mp hKosk with hGame | hReg
  · rcases List.find?_isSome.mp hGame with ⟨⟨u0, e⟩, hMem, hBeq⟩
    rcases hPrins (u0, e) hMem with ⟨hLen, hPk0⟩
    exact Or.inr ⟨e.secIKA0, hLen, by rw [← hPk0, beq_iff_eq.mp hBeq]⟩
  · exact onCurveKeyLocal_of_isAdvRegistered P advKeys ikAPk hAdv hReg

theorem onCurveKeyLocal_of_koskBundleOk (P : Primitives)
    (principals : List (Nat × PrincipalEntry)) (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (opkEntries : List ((Nat × Nat × Nat) × OpkEntry)) (advKeys : List (Bytes × Bytes))
    (bundle : PreKeyBundleInput)
    (hPrins : ∀ kv ∈ principals, kv.2.secIKA0.length = 32 ∧ kv.2.ikAPk = P.x25519Base kv.2.secIKA0)
    (hOpks : ∀ kv ∈ opkEntries, kv.2.opkSk.length = 32 ∧ kv.2.opkPk = P.x25519Base kv.2.opkSk)
    (hAdv : ∀ kv ∈ advKeys, kv.1.length = 32 ∧ kv.2 = P.x25519Base kv.1)
    (hNotKosk : (!koskBundleOk P principals spkBundles opkEntries advKeys bundle) = true → False) :
    onCurveKeyLocal P bundle.ikB ∧
    (match bundle.opkB? with | none => True | some (_, opkPk) => onCurveKeyLocal P opkPk) := by
  have hKosk : koskBundleOk P principals spkBundles opkEntries advKeys bundle = true := by
    cases h : koskBundleOk P principals spkBundles opkEntries advKeys bundle with
    | false => exact (hNotKosk (by simp [h])).elim | true => rfl
  rcases (Bool.and_eq_true _ _).mp hKosk with ⟨h12, h3⟩
  refine ⟨onCurveKeyLocal_of_koskSenderOk P principals advKeys bundle.ikB hPrins hAdv
    (by simp [koskSenderOk, ((Bool.and_eq_true _ _).mp h12).1]), ?_⟩
  cases hopk : bundle.opkB? with
  | none => trivial
  | some p =>
    rcases p with ⟨_, opkPk⟩; rw [hopk] at h3
    rcases (Bool.or_eq_true _ _).mp h3 with hGame | hReg
    · rcases List.any_eq_true.mp hGame with ⟨⟨idx0, e⟩, hMem, hBeq⟩
      rcases hOpks (idx0, e) hMem with ⟨hLen, hPk0⟩
      exact Or.inr ⟨e.opkSk, hLen, by rw [← hPk0, (beq_iff_eq.mp hBeq).symm]⟩
    · exact onCurveKeyLocal_of_isAdvRegistered P advKeys opkPk hAdv hReg

theorem computeTwoSideOrPairPosPure_eraseSpk_fgPosRightRep
    (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P) (S : Setup) (bIdx : ℕ)
    (vSk : Bytes) (k : Nat × Nat) (bEntry : SpkBundleEntry) (pk : Bytes)
    (hb : bEntry.spkSk.length = 32 ∧ bEntry.spkPk = P.x25519Base bEntry.spkSk ∧
      ((spkBundleFlatIdxVal S k == bIdx) = true → bEntry.spkSk = vSk))
    (hpk : onCurveKeyLocal P pk) :
    FgPosRightRep P vSk
      (computeTwoSideOrPairPosPure P [] (eraseSpkBundleEntryFg S bIdx k bEntry).spkSk pk bEntry.spkPk)
      (P.x25519 bEntry.spkSk pk) := by
  dsimp only [eraseSpkBundleEntryFg]
  by_cases hIdx : (spkBundleFlatIdxVal S k == bIdx) = true
  · have hSk := hb.2.2 hIdx
    simp only [hIdx, ↓reduceIte, computeTwoSideOrPairPosPure_nil_nil, hb.2.1, hSk]
    exact fgPosRightRep_mkPair_right P hP.toWellFormedPrimitivesδ vSk pk hpk
  · simp only [Bool.eq_false_iff.mpr hIdx, Bool.false_eq_true, ↓reduceIte,
      computeTwoSideOrPairPosPure_nil_right_len32 P bEntry.spkSk pk bEntry.spkPk hb.1]
    exact fgPosRightRep_mkSecret P vSk _ (hP.x25519_len _ _)

theorem deadDh3_eq_of_spk_sess {S : Setup} (P : Primitives) (sIdx bIdx : ℕ) (V : Bytes)
    {hst1 hst2 : KeyIndFgCutoffState S} (hSpk : hst2.base.spkBundles = hst1.base.spkBundles)
    (hSess : (hst2.base.sessions.find? (fun s => initSessionSlotIdx s.sid == sIdx)).map KeyIndInitiatorEntry.peerSpkPk =
      (hst1.base.sessions.find? (fun s => initSessionSlotIdx s.sid == sIdx)).map KeyIndInitiatorEntry.peerSpkPk) :
    deadDh3 P sIdx bIdx V hst2 = deadDh3 P sIdx bIdx V hst1 := by
  unfold deadDh3 spkTargetIsV; rw [hSpk]; congr 1
  cases h1 : hst1.base.sessions.find? (fun s => initSessionSlotIdx s.sid == sIdx) <;>
    cases h2 : hst2.base.sessions.find? (fun s => initSessionSlotIdx s.sid == sIdx) <;> simp_all

theorem deadDh3_map_sessions {S : Setup} (P : Primitives) (sIdx bIdx : ℕ) (V : Bytes)
    (sid : SessionId S) (f : KeyIndInitiatorEntry S → KeyIndInitiatorEntry S)
    (hSid : ∀ s, (f s).sid = s.sid) (hSpk : ∀ s, (f s).peerSpkPk = s.peerSpkPk)
    (hst : KeyIndFgCutoffState S) :
    deadDh3 P sIdx bIdx V
      { hst with base := { hst.base with sessions := hst.base.sessions.map (fun s =>
          if s.sid == sid then f s else s) } } = deadDh3 P sIdx bIdx V hst := by
  unfold deadDh3 spkTargetIsV
  have hF : (hst.base.sessions.map (fun s => if s.sid == sid then f s else s)).find?
        (fun s => initSessionSlotIdx s.sid == sIdx) =
      (hst.base.sessions.find? (fun s => initSessionSlotIdx s.sid == sIdx)).map
        (fun s => if s.sid == sid then f s else s) := by
    rw [List.find?_map]; congr 1; congr 1; funext s; dsimp only [Function.comp_def]
    cases s.sid == sid <;> simp [hSid]
  rw [hF]; cases hst.base.sessions.find? (fun s => initSessionSlotIdx s.sid == sIdx) with
  | none => rfl | some s => dsimp only [Option.map]; cases s.sid == sid <;> simp [hSpk]

theorem fgPatchPure_bind_le {P : Primitives} (R : FgSlotReps P)
    {maxLen rem : ℕ} {fgL : List FgPatchEntry} {rawRoCache roCache : List (Bytes × DRKey)}
    {pos1 pos2 pos3 : FgPoS} {pos4? : Option FgPoS}
    {dh1 dh2 dh3 : Bytes} {dh4? : Option Bytes} {ss : Bytes}
    {k1 : DRKey × List (Bytes × DRKey) → ProbComp Bool}
    {k2 : DRKey × List FgPatchEntry → ProbComp Bool}
    (hCache : FgCacheRel R maxLen fgL rawRoCache roCache)
    (hFgLen : fgL.length + (rem + 1) ≤ maxLen)
    (hT : FgTupleRel R pos1 pos2 pos3 pos4? dh1 dh2 dh3 dh4? ss)
    (hStep : ∀ dk roCache' fgL',
      FgCacheRel R maxLen fgL' rawRoCache roCache' → fgL'.length + rem ≤ maxLen →
      𝒟[k1 (dk, roCache')] {true} ≤ 𝒟[k2 (dk, fgL')] {true}) :
    𝒟[evalHkdfOrRo true P roCache (buildSecrets dh1 dh2 dh3 dh4? ss) >>= k1] {true} ≤
      𝒟[fgPatchPure P.isValidDhTriple maxLen pos1 pos2 pos3 pos4? ss fgL >>= k2] {true} := by
  rcases fgPatchPure_eq_or_sample R hCache hT with ⟨dk, hEval, hFg⟩ | ⟨hEval, hFg, hStepCache⟩
  · rw [hEval, hFg, pure_bind, pure_bind]; exact hStep dk roCache fgL hCache (by bound_solve)
  · rw [hEval, hFg, bind_assoc, bind_assoc]
    refine evalDist_bind_true_mono_of_support sampleDRKey96 _ _ fun dk _ => ?_
    rw [pure_bind, pure_bind]
    exact hStep dk _ _ (hStepCache dk (by bound_solve)) (by simp [List.length_cons]; bound_solve)

theorem fgAdvEq_registerKey {P : Primitives} {advRoLogSim advRoLog : List Bytes}
    {advKeyPows advKeys : List (Bytes × Bytes)} {sk : Bytes} (hSkLen32 : sk.length = 32)
    (hAdvEq : FgAdvEq P advRoLogSim advRoLog advKeyPows advKeys) :
    FgAdvEq P advRoLogSim advRoLog
      ((sk, P.pow8 (P.x25519Base sk)) :: advKeyPows) ((sk, P.x25519Base sk) :: advKeys) :=
  ⟨hAdvEq.1, by rw [List.map_cons, hAdvEq.2.1],
    fun kv hkv => (List.mem_cons.mp hkv).elim (fun h => h ▸ ⟨hSkLen32, rfl⟩) (hAdvEq.2.2 kv)⟩

private theorem validKeyIndEc_map_sessions {S : Setup} {st : KeyIndState S}
    (sid : SessionId S) (f : KeyIndInitiatorEntry S → KeyIndInitiatorEntry S)
    (hSid : ∀ s, (f s).sid = s.sid) (h : ValidKeyIndEcFg S st) :
    ValidKeyIndEcFg S { st with sessions := st.sessions.map (fun s => if s.sid == sid then f s else s) } := by
  refine validKeyIndEc_of_fields_eq h rfl rfl rfl ?_
  rw [List.map_map]; exact List.map_congr_left fun s _ => by dsimp; cases s.sid == sid <;> simp [hSid]

theorem validKeyIndEc_map_tested {S : Setup} {st : KeyIndState S} (sid : SessionId S) (h : ValidKeyIndEcFg S st) :
    ValidKeyIndEcFg S { st with sessions := st.sessions.map (fun s => if s.sid == sid then { s with tested := true } else s) } :=
  validKeyIndEc_map_sessions sid (fun s => { s with tested := true }) (fun _ => rfl) h

theorem validKeyIndEc_map_revealed {S : Setup} {st : KeyIndState S} (sid : SessionId S) (h : ValidKeyIndEcFg S st) :
    ValidKeyIndEcFg S { st with sessions := st.sessions.map (fun s => if s.sid == sid then { s with revealed := true } else s) } :=
  validKeyIndEc_map_sessions sid (fun s => { s with revealed := true }) (fun _ => rfl) h

theorem of_not_not_eq_true {b : Bool} (h : ¬((!b) = true)) : b = true := by cases b <;> simp_all

theorem isAdvRegisteredPows_map_eq (P : Primitives) (advKeys : List (Bytes × Bytes)) (pk : Bytes) :
    isAdvRegisteredPows (advKeys.map (fun (sk, pk') => (sk, P.pow8 pk'))) (P.pow8 pk) =
      isAdvRegistered P advKeys pk := by
  unfold isAdvRegisteredPows isAdvRegistered; simp only [List.any_map, Function.comp_def]
  congr 1; funext ⟨_, _⟩; exact BEq.comm

@[simp] theorem isGameIdKey_erasePrincipalsFg (P : Primitives) (uIdx : ℕ)
    (principals : List (Nat × PrincipalEntry)) (pk : Bytes) :
    isGameIdKey P (erasePrincipalsFg uIdx principals) pk = isGameIdKey P principals pk :=
  findHonestPrincipal_erasePrincipalsFg_isSome P uIdx principals pk

@[simp] theorem isGameSpk_eraseSpkBundlesFg (P : Primitives) (S : Setup) (bIdx : ℕ)
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry)) (pk : Bytes) :
    isGameSpk P (eraseSpkBundlesFg S bIdx spkBundles) pk = isGameSpk P spkBundles pk := by
  simp [isGameSpk, eraseSpkBundlesFg, List.any_map, Function.comp_def]

theorem koskSenderOkTake_eq_koskSenderOk (S : Setup) (P : Primitives)
    (principals : List (Nat × PrincipalEntry)) (advKeyPows advKeys : List (Bytes × Bytes)) (ikAPk : Bytes)
    (hP : principals.length ≤ S.N_dh) (hAdvPows : advKeyPows = advKeys.map (fun (sk, pk) => (sk, P.pow8 pk))) :
    koskSenderOkTake S P principals advKeyPows ikAPk = koskSenderOk P principals advKeys ikAPk := by
  unfold koskSenderOkTake koskSenderOk isGameIdKey; rw [List.take_of_length_le hP, hAdvPows, isAdvRegisteredPows_map_eq]

theorem koskSenderOkTake_erasePrincipalsFg_eq (S : Setup) (P : Primitives) (uIdx : ℕ)
    (principals : List (Nat × PrincipalEntry)) (advKeyPows advKeys : List (Bytes × Bytes)) (ikAPk : Bytes)
    (hP : principals.length ≤ S.N_dh) (hAdvPows : advKeyPows = advKeys.map (fun (sk, pk) => (sk, P.pow8 pk))) :
    koskSenderOkTake S P (erasePrincipalsFg uIdx principals) advKeyPows ikAPk = koskSenderOk P principals advKeys ikAPk := by
  rw [koskSenderOkTake_eq_koskSenderOk S P _ advKeyPows advKeys ikAPk (by rw [erasePrincipalsFg_length]; exact hP) hAdvPows]
  unfold koskSenderOk; rw [isGameIdKey_erasePrincipalsFg]

theorem koskBundleOkTake_eq_of_le (S : Setup) (P : Primitives)
    (principals : List (Nat × PrincipalEntry)) (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (opkEntries : List ((Nat × Nat × Nat) × OpkEntry)) (advKeyPows advKeys : List (Bytes × Bytes))
    (bundle : PreKeyBundleInput) (hP : principals.length ≤ S.N_dh) (hS : spkBundles.length ≤ S.N_dh)
    (hO : opkEntries.length ≤ S.N_dh) (hAdvPows : advKeyPows = advKeys.map (fun (sk, pk) => (sk, P.pow8 pk))) :
    koskBundleOkTake S P principals spkBundles opkEntries advKeyPows bundle =
      koskBundleOk P principals spkBundles opkEntries advKeys bundle := by
  unfold koskBundleOkTake koskBundleOk isGameIdKey isGameSpk isGameOpk
  rw [List.take_of_length_le hP, List.take_of_length_le hS, List.take_of_length_le hO, hAdvPows]
  simp only [isAdvRegisteredPows_map_eq]; cases bundle.opkB? with | none => rfl | some p => rcases p with ⟨_, _⟩; rfl

theorem koskBundleOkTake_eraseSpk_eq (S : Setup) (P : Primitives) (bIdx : ℕ)
    (principals : List (Nat × PrincipalEntry)) (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (opkEntries : List ((Nat × Nat × Nat) × OpkEntry)) (advKeyPows advKeys : List (Bytes × Bytes))
    (bundle : PreKeyBundleInput) (hP : principals.length ≤ S.N_dh) (hS : spkBundles.length ≤ S.N_dh)
    (hO : opkEntries.length ≤ S.N_dh) (hAdvPows : advKeyPows = advKeys.map (fun (sk, pk) => (sk, P.pow8 pk))) :
    koskBundleOkTake S P principals (eraseSpkBundlesFg S bIdx spkBundles) opkEntries advKeyPows bundle =
      koskBundleOk P principals spkBundles opkEntries advKeys bundle := by
  rw [koskBundleOkTake_eq_of_le S P principals _ opkEntries advKeyPows advKeys bundle hP
    (by rw [eraseSpkBundlesFg_length]; exact hS) hO hAdvPows]
  unfold koskBundleOk; rw [isGameSpk_eraseSpkBundlesFg]

theorem koskBundleOkTake_erasePrin_eraseSpk_eq (S : Setup) (P : Primitives) (uIdx bIdx : ℕ)
    (principals : List (Nat × PrincipalEntry)) (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (opkEntries : List ((Nat × Nat × Nat) × OpkEntry)) (advKeyPows advKeys : List (Bytes × Bytes))
    (bundle : PreKeyBundleInput) (hP : principals.length ≤ S.N_dh) (hS : spkBundles.length ≤ S.N_dh)
    (hO : opkEntries.length ≤ S.N_dh) (hAdvPows : advKeyPows = advKeys.map (fun (sk, pk) => (sk, P.pow8 pk))) :
    koskBundleOkTake S P (erasePrincipalsFg uIdx principals) (eraseSpkBundlesFg S bIdx spkBundles)
      opkEntries advKeyPows bundle = koskBundleOk P principals spkBundles opkEntries advKeys bundle := by
  rw [koskBundleOkTake_eraseSpk_eq S P bIdx _ spkBundles opkEntries advKeyPows advKeys bundle
    (by rw [erasePrincipalsFg_length]; exact hP) hS hO hAdvPows]
  unfold koskBundleOk; rw [isGameIdKey_erasePrincipalsFg]

theorem computeOptPosPure_left_len32_fgOptRightRep (P : Primitives)
    (hP : WellFormedPrimitivesδ P) (vSk ekASk ekAPk : Bytes)
    (hLen : ekASk.length = 32) (opkB? : Option (UInt32 × Bytes)) :
    FgOptRightRep P vSk (computeOptPosPure P ekASk ekAPk (opkB?.map (fun (_, opkPk) => ([], opkPk))))
      (opkB?.map (fun (_, opkPk) => P.x25519 ekASk opkPk)) := by
  cases opkB? with
  | none => trivial
  | some p =>
    rcases p with ⟨_, opkPk⟩; dsimp only [Option.map, computeOptPosPure]
    rw [computeTwoSideOrPairPosPure_left_len32 P ekASk [] ekAPk opkPk hLen]
    exact ⟨hP.x25519_len _ _, Or.inl rfl⟩

theorem lookupSpkSkTake_optErase_dichotomy (S : Setup) (P : Primitives)
    (eSpk : Option ℕ) (vSk : Bytes)
    (spkBundles : List ((Nat × Nat) × SpkBundleEntry))
    (advKeyPows advKeys : List (Bytes × Bytes)) (pk : Bytes)
    (hSpks : ∀ kv ∈ spkBundles, kv.2.spkSk.length = 32 ∧ kv.2.spkPk = P.x25519Base kv.2.spkSk ∧
      (∀ bIdx, eSpk = some bIdx → (spkBundleFlatIdxVal S kv.1 == bIdx) = true → kv.2.spkSk = vSk))
    (hS : spkBundles.length ≤ S.N_dh)
    (hAdvPows : advKeyPows = advKeys.map (fun (sk, pk') => (sk, P.pow8 pk')))
    (hAdvSkLen : ∀ kv ∈ advKeys, kv.1.length = 32 ∧ kv.2 = P.x25519Base kv.1)
    (hSpkReg : (isGameSpk P spkBundles pk || isAdvRegistered P advKeys pk) = true) :
    let spkBSk := lookupSpkSkTake S P (eSpk.elim spkBundles (eraseSpkBundlesFg S · spkBundles)) advKeyPows pk
    (spkBSk = [] ∧ eSpk.isSome = true ∧ vSk.length = 32 ∧ P.pow8 pk = P.pow8 (P.x25519Base vSk)) ∨
    (spkBSk.length = 32 ∧ P.pow8 pk = P.pow8 (P.x25519Base spkBSk)) := by
  dsimp only; unfold lookupSpkSkTake; dsimp only
  have hTake : (eSpk.elim spkBundles (eraseSpkBundlesFg S · spkBundles)).take S.N_dh =
      eSpk.elim spkBundles (eraseSpkBundlesFg S · spkBundles) :=
    List.take_of_length_le (by cases eSpk <;> simp [hS])
  have hFind : (eSpk.elim spkBundles (eraseSpkBundlesFg S · spkBundles)).find?
        (fun (_, b) => P.pow8 b.spkPk == P.pow8 pk) =
      (spkBundles.find? (fun (_, b) => P.pow8 b.spkPk == P.pow8 pk)).map
        (fun (k, b) => (k, eSpk.elim b (eraseSpkBundleEntryFg S · k b))) := by
    cases eSpk <;> simp [eraseSpkBundlesFg, List.find?_map]
  rw [hTake, hFind]
  cases hFB : spkBundles.find? (fun (_, b) => P.pow8 b.spkPk == P.pow8 pk) with
  | some kb =>
    rcases kb with ⟨k, bEntry⟩; dsimp only [Option.map]
    have hbPow := beq_iff_eq.mp (List.find?_some (p := fun x : (Nat × Nat) × SpkBundleEntry => P.pow8 x.2.spkPk == P.pow8 pk) hFB)
    rcases hSpks (k, bEntry) (List.mem_of_find?_eq_some hFB) with ⟨hbLen, hbPk, hbTgt⟩
    cases eSpk with
    | none => dsimp only [Option.elim_none]; exact Or.inr ⟨hbLen, by rw [← hbPow, hbPk]⟩
    | some bIdx =>
      dsimp only [Option.elim_some, eraseSpkBundleEntryFg]
      by_cases hB : (spkBundleFlatIdxVal S k == bIdx) = true
      · simp only [hB, ↓reduceIte]
        exact Or.inl ⟨trivial, rfl, hbTgt bIdx rfl hB ▸ hbLen, by rw [← hbPow, hbPk, hbTgt bIdx rfl hB]⟩
      · simp only [Bool.eq_false_iff.mpr hB, Bool.false_eq_true, ↓reduceIte]
        exact Or.inr ⟨hbLen, by rw [← hbPow, hbPk]⟩
  | none =>
    dsimp only [Option.map]
    have hGameSpkF : isGameSpk P spkBundles pk = false :=
      List.any_eq_false.mpr fun x hx => List.find?_eq_none.mp hFB x hx
    rw [hGameSpkF, Bool.false_or] at hSpkReg
    have hAdvPowsReg : isAdvRegisteredPows advKeyPows (P.pow8 pk) = true := by
      rw [hAdvPows, isAdvRegisteredPows_map_eq]; exact hSpkReg
    cases hFA : advKeyPows.find? (fun (_, wPk) => wPk == P.pow8 pk) with
    | none =>
      rcases List.any_eq_true.mp hAdvPowsReg with ⟨x, hxM, hxP⟩
      exact (List.find?_eq_none.mp hFA x hxM hxP).elim
    | some sp =>
      rcases sp with ⟨sk, wPk⟩; dsimp only
      have hPowEq := beq_iff_eq.mp (List.find?_some (p := fun x : Bytes × Bytes => x.2 == P.pow8 pk) hFA)
      have hspMem := List.mem_of_find?_eq_some hFA; rw [hAdvPows, List.mem_map] at hspMem
      rcases hspMem with ⟨⟨sk0, pk0⟩, hkvMem, hPairEq⟩
      injection hPairEq with hskEq hpow0Eq; subst hskEq
      rcases hAdvSkLen (sk0, pk0) hkvMem with ⟨hLen0, hPk0⟩
      exact Or.inr ⟨hLen0, by rw [← hPowEq, ← hpow0Eq]; dsimp only at hPk0 ⊢; rw [hPk0]⟩

end Proofs.SignalPqxdh.Security.FgGapDh
