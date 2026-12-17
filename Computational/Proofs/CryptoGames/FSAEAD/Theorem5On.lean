/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.FSAEAD.AeadRedBound -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.FSAEAD.HybridLazy -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.FSAEAD.Theorem5Start -- proof-setup: allow-public-import
import Computational.Proofs.CryptoGames.FSAEAD.Theorem5
import Computational.Proofs.CryptoGames.FSAEAD.Theorem5Final
public import Computational.Proofs.CryptoGames.FSAEAD.FSAEADProofDefs
import Computational.Proofs.CryptoGames.FSAEAD.HybridOT

/-!
# ACD19 Theorem 5 with Restricted AEAD Correctness

**Checked by Lean.**

Proves the two-stage FS-AEAD bound `theorem5With_on_multi` for `fromAEADPRG` when AEAD decryption
correctness holds only on associated data satisfying `ok` (`AEADScheme.CorrectOn`), combining
`slotCount maxSkip q` chain-PRG hops at `t = 0` with one multi-slot OT-CCA reduction per chain.

**DEV-FS18 (libsignal): AEAD correctness only on some ADs.** Because libsignal's protobuf wire codec
round-trips only bounded-length public headers, correctness is assumed only on ADs satisfying `ok`
for adversaries whose encryption queries satisfy `FSAEAD.EncADsOk ok A`.
-/

public section

open OracleComp OracleSpec ENNReal

namespace CryptoGames.FSAEAD.Thm5On

open CryptoGames.FSAEAD.Thm5 CryptoGames.FSAEAD.Thm5.Ends

variable {CK MK AD M C : Type}

local notation "St" => HSt CK MK AD M C
local notation "HS" => HState CK MK AD M C
local notation "SP" => StateT (HSt CK MK AD M C) ProbComp
local notation "noOps" => (none : Option (SpecialOps AD M C ProbComp))
local notation "RState" => FSAEAD.State (RatchetSenderState CK) (RatchetReceiverState CK MK) AD M (ℕ × C)
local notation "GameM" => StateT RState ProbComp
local notation "AdvComp" => AdversaryComp (RatchetSenderState CK) (RatchetReceiverState CK MK) AD M (ℕ × C)
local notation "badAD" => encBadAD (SS := RatchetSenderState CK) (RS := RatchetReceiverState CK MK) (Msg := M) (C := ℕ × C)

/-- Every in-transit record carries associated data satisfying `ok`. -/
def InTransitOk (ok : AD → Bool) (st : HS) : Prop :=
  ∀ r ∈ st.inTransit, ok r.ad = true

theorem inTransitOk_hInit (ok : AD → Bool) (b : Bool) (sl : Slot CK MK) :
    InTransitOk ok (hInit (CK := CK) (MK := MK) (AD := AD) (M := M) (C := C) b sl).1 := by
  intro r hr; simp [hInit] at hr

private theorem inTransitOk_removeFromTransit {ok : AD → Bool} {st : HS}
    (hok : InTransitOk ok st) (i : ℕ) : InTransitOk ok (st.removeFromTransit i) := by
  intro r hr; simp only [HState.removeFromTransit, List.mem_filter] at hr; exact hok r hr.1

section Steps

variable [SampleableType MK] [SampleableType CK]
  [DecidableEq AD] [DecidableEq M] [DecidableEq C]
  (ideal : ℕ × AD → ProbComp C)
  (ae : AEADScheme MK (ℕ × AD) M C) (G : ℕ → PRGScheme CK (CK × MK)) (maxSkip : ℕ)

theorem pure_eq_iff {α : Type} {x y : α} : (pure x : ProbComp α) = pure y ↔ x = y :=
  ⟨fun h => by simpa using (show x ∈ support (pure y : ProbComp α) by rw [← h]; simp), fun h => h ▸ rfl⟩

private theorem pure_snd_eq {α β : Type} {a u : α} {b s' : β}
    (h : (pure (a, b) : ProbComp (α × β)) = pure (u, s')) : b = s' :=
  (Prod.ext_iff.mp (pure_eq_iff.mp h)).2

omit [DecidableEq AD] [DecidableEq M] [DecidableEq C] in
theorem inTransitOk_of_transmitH {ok : AD → Bool} {k : CK} {s s' : St} {q : AD × M} {u : Option (ℕ × C)}
    (hs : WFSeed G k s) (hok : InTransitOk ok s.1) (hq : ok q.1 = true)
    (hM : (transmitHWith ideal ae G (hp 0 0 false) (DG G) noOps q).run s = pure (u, s')) :
    InTransitOk ok s'.1 := by
  rw [transmitH_run_of_wfSeed ideal ae G false hs q] at hM; split_ifs at hM
  · exact pure_snd_eq hM ▸ hok
  · rw [← pure_snd_eq hM]; intro r hr; rcases List.mem_cons.mp hr with rfl | hr; exacts [hq, hok r hr]

omit [DecidableEq AD] [DecidableEq M] [DecidableEq C] in
private theorem inTransitOk_of_challengeH {ok : AD → Bool} {k : CK} {s s' : St} {q : AD × M × M} {u : Option (ℕ × C)}
    (hs : WFSeed G k s) (hok : InTransitOk ok s.1) (hq : ok q.1 = true)
    (hM : (challengeHWith ideal ae G (hp 0 0 false) (DG G) noOps q).run s = pure (u, s')) :
    InTransitOk ok s'.1 := by
  rw [challengeH_run_of_wfSeed ideal ae G false hs q] at hM; split at hM
  · exact pure_snd_eq hM ▸ hok
  · rw [← pure_snd_eq hM]; intro r hr; rcases List.mem_cons.mp hr with rfl | hr; exacts [hq, hok r hr]

omit [SampleableType MK] [DecidableEq AD] [DecidableEq M] [DecidableEq C] in
theorem inTransitOk_of_corruptSenderH {ok : AD → Bool} {k : CK} {stR : RState} {s s' : St}
    {q : Unit} {u : Option (RatchetSenderState CK)} (hsync : SyncRM ae G k stR s)
    (hok : InTransitOk ok s.1) (hM : (corruptSenderH G (hp 0 0 false) q : SP _).run s = pure (u, s')) :
    InTransitOk ok s'.1 := by
  unfold corruptSenderH at hM
  simp only [StateT.run_bind, getH_run, pure_bind, hp_la, Bool.false_eq_true, ↓reduceIte] at hM
  split_ifs at hM
  · simp only [StateT.run_pure] at hM; exact pure_snd_eq hM ▸ hok
  · simp only [StateT.run_bind, senderKey_run_of_wfSeed G hsync.wf_seed hsync.wf_state.keys_eq_sent_of_uncorr
      hsync.wf_state.corr_inv, pure_bind, modifyH_run, StateT.run_pure] at hM
    exact pure_snd_eq hM ▸ hok

omit [SampleableType MK] [DecidableEq AD] [DecidableEq M] [DecidableEq C] in
private theorem inTransitOk_of_corruptReceiverH {ok : AD → Bool} {k : CK} {stR : RState} {s s' : St}
    {q : Unit} {u : Option (RatchetSenderState CK × RatchetReceiverState CK MK)}
    (hsync : SyncRM ae G k stR s) (hok : InTransitOk ok s.1)
    (hM : (corruptReceiverH G (hp 0 0 false) q : SP _).run s = pure (u, s')) :
    InTransitOk ok s'.1 := by
  unfold corruptReceiverH at hM
  simp only [StateT.run_bind, getH_run, pure_bind, hp_la, Bool.false_eq_true, ↓reduceIte] at hM
  split_ifs at hM
  · simp only [StateT.run_pure] at hM; exact pure_snd_eq hM ▸ hok
  · simp only [StateT.run_bind, senderKey_run_of_wfSeed G hsync.wf_seed hsync.wf_state.keys_eq_sent_of_uncorr
      hsync.wf_state.corr_inv, pure_bind, getH_run, modifyH_run, StateT.run_pure] at hM
    exact pure_snd_eq hM ▸ hok

theorem deliver_syncRM_on {ok : AD → Bool} (hae : ae.CorrectOn fun ia => ok ia.2)
    {k : CK} {stR : RState} {sM : St}
    (hsync : SyncRM ae G k stR sM) (hok : InTransitOk ok sM.1) (q : AD × (ℕ × C)) :
    ∃ u stR' sM',
      (deliverImpl (fromAEADPRG ae G maxSkip) q).run stR = pure (u, stR') ∧
      (deliverH ae G maxSkip (hp 0 0 false) (DG G) noOps q).run sM = pure (u, sM') ∧
      SyncRM ae G k stR' sM' ∧ InTransitOk ok sM'.1 ∧
      sM'.1.senderCorruptedAt = sM.1.senderCorruptedAt ∧ sM'.1.ended = sM.1.ended := by
  rcases q with ⟨a, i, e⟩
  rcases hsync.wf_state with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  rw [deliverH_run_of_wfSeed ae G maxSkip (hp 0 0 false) (DG G) hsync.wf_seed h7 h1 a i e]
  have hstR := hsync.stR_eq; subst hstR
  cases hend : sM.1.ended
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hfind : sM.1.inTransit.find? (fun r => r.ad == a && r.ct == (i, e)) with
    | none =>
      exact ⟨none, _, sM, by simp [deliverImpl, FSAEAD.deliver, mkRState, hend, hfind], rfl, hsync, hok, rfl, hend⟩
    | some r =>
      have hr_mem := List.mem_of_find?_eq_some hfind
      have hr_pred := List.find?_some hfind; simp only [Bool.and_eq_true, beq_iff_eq] at hr_pred
      rcases h7 r hr_mem with ⟨_, hisent, hct⟩
      have hidx : r.idx = i := (congrArg Prod.fst (hr_pred.2.symm.trans hct)).symm
      have he_eq : e = ae.enc (keyAt G k (i - 1)) (i, a) r.msg := by
        simpa [hidx, hr_pred.1] using congrArg Prod.snd (hr_pred.2.symm.trans hct)
      have hdec : ae.dec (keyAt G k (i - 1)) (i, a) e = some r.msg :=
        he_eq ▸ hae (keyAt G k (i - 1)) (i, a) r.msg (hr_pred.1 ▸ hok r hr_mem)
      have hdelR : (deliverImpl (fromAEADPRG ae G maxSkip) (a, i, e)).run (mkRState G k sM.1) =
          pure (let stR := mkRState G k sM.1
            let mustBeCorrect := !stR.isCompromised r.idx && decide (r.idx ≤ stR.receiverIdx + maxSkip + 1)
            match (fromAEADPRG ae G maxSkip).receive stR.receiverState a (i, e) with
            | none => (some .rejected, { stR with win := stR.win || mustBeCorrect })
            | some (stB', i', m') =>
              (some (.accepted i' (if stR.challengesInTransit.contains r.idx then none else some m')),
                State.removeFromTransit
                  { stR with
                    receiverState := stB', receiverIdx := max stR.receiverIdx i',
                    win := stR.win || (mustBeCorrect && (i' != r.idx || m' != r.msg)) } r.idx)) := by
        have hEnd : (mkRState G k sM.1).ended = false := hend
        have hFind : (mkRState G k sM.1).inTransit.find? (fun x => x.ad == a && x.ct == (i, e)) = some r := hfind
        simp only [deliverImpl, modifyGet_run, FSAEAD.deliver, beq_nat_prod_eq, hEnd, Bool.false_eq_true, ↓reduceIte, hFind]
        cases (fromAEADPRG ae G maxSkip).receive (mkRState G k sM.1).receiverState a (i, e) <;> rfl
      by_cases hcont : i ∈ sM.1.skipped
      · simp only [hcont, ↓reduceIte]
        have hmax : max sM.1.receiverIdx i = sM.1.receiverIdx := Nat.max_eq_left (le_of_lt (h6 i hcont).2)
        refine ⟨_, _, _, ?_, rfl, ⟨wfSeed_modifyH G hsync.wf_seed rfl,
          hidx ▸ wfState_accept_contains ae G hsync.wf_state hcont (sM.1.win || false) sM.1.ended sM.1.lf,
          rfl⟩, inTransitOk_removeFromTransit hok r.idx, rfl, hend⟩
        rw [hdelR]; simp [mkRState, receive_real_of_contains ae G maxSkip k _ _ a i e hcont, hdec, hidx,
          HState.removeFromTransit, State.removeFromTransit, hmax]
      · simp only [hcont, ↓reduceIte]
        by_cases hout : i ≤ sM.1.receiverIdx ∨ maxSkip < i - sM.1.receiverIdx - 1
        · simp only [hout, ↓reduceIte]
          refine ⟨_, _, _, ?_, rfl, ⟨wfSeed_modifyH G hsync.wf_seed rfl, ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, rfl⟩,
            hok, rfl, hend⟩
          rw [hdelR]; simp [mkRState, receive_real_of_out_of_window ae G maxSkip k _ _ a i e hcont hout]; rfl
        · simp only [hout, ↓reduceIte]
          have hlt : sM.1.receiverIdx < i := by omega
          have hmax : max sM.1.receiverIdx i = i := Nat.max_eq_right (le_of_lt hlt)
          refine ⟨_, _, _, ?_, rfl, ⟨wfSeed_modifyH G hsync.wf_seed rfl, ?_, rfl⟩,
            inTransitOk_removeFromTransit hok r.idx, rfl, hend⟩
          · rw [hdelR]; simp [mkRState, receive_real_of_in_window ae G maxSkip k _ _ a i e hcont hout, hdec, hidx,
              HState.removeFromTransit, State.removeFromTransit, hmax]
          · rw [hidx]
            simpa [← hsync.wf_seed.keys_eq] using wfState_accept_in_window ae G hsync.wf_state
              (n := sM.1.keys.length) hlt le_rfl (by omega)
              (fun huncorr => ⟨h3 huncorr, hidx ▸ hisent⟩) (sM.1.win || false) sM.1.ended sM.1.lf
  · exact ⟨none, _, sM, by simp [deliverImpl, FSAEAD.deliver, mkRState, hend], by simp, hsync, hok, rfl, hend⟩

omit [DecidableEq M] in
theorem inTransitOk_of_injectH_not_lookahead {ok : AD → Bool} {k : CK} {stR : RState} {sM sM' : St}
    {q : AD × (ℕ × C)} {u : Option (ReceiveResult M)}
    (hsync : SyncRM ae G k stR sM) (hok : InTransitOk ok sM.1)
    (hlook : sM.1.ended = false →
      (sM.1.inTransit.any (fun r => r.ad == q.1 && r.ct == q.2)) = false →
      q.2.1 ∉ sM.1.skipped →
      ¬ (q.2.1 ≤ sM.1.receiverIdx ∨ maxSkip < q.2.1 - sM.1.receiverIdx - 1) →
      sM.1.senderCorruptedAt = none → q.2.1 ≤ sM.1.lastSentIdx)
    (hM : (injectH ae G maxSkip (hp 0 0 false) (DG G) noOps q).run sM = pure (u, sM')) :
    InTransitOk ok sM'.1 := by
  rcases q with ⟨a, i, e⟩
  have hcomp : sM.1.ended = false → (sM.1.inTransit.any (fun r => r.ad == a && r.ct == (i, e))) = false →
      i ∉ sM.1.skipped → ¬ (i ≤ sM.1.receiverIdx ∨ maxSkip < i - sM.1.receiverIdx - 1) →
      sM.1.lastSentIdx < i → sM.1.isCompromised i = true := fun hend hany hcont hout hlt =>
    isCompromised_of_corr_lt_sent ae G hsync.wf_state hlt (by
      cases h : sM.1.senderCorruptedAt with
      | none => have := hlook hend hany hcont hout h; dsimp only at this; omega
      | some _ => rfl)
  rw [injectH_run_of_wfSeed_not_lookahead ae G maxSkip false hsync.wf_seed
    hsync.wf_state.skipped_bounds hsync.wf_state.rcv_le_keys
    (fun j hj => isCompromised_of_wfState_lt ae G hsync.wf_state (le_of_lt (hsync.wf_state.skipped_bounds j hj).2))
    a i e hcomp] at hM
  split_ifs at hM <;> first
    | exact pure_snd_eq hM ▸ hok
    | (dsimp only at hM; cases hdec : ae.dec (keyAt G k (i - 1)) (i, a) e <;> simp only [hdec] at hM
       · exact pure_snd_eq hM ▸ hok
       · exact pure_snd_eq hM ▸ inTransitOk_removeFromTransit hok i)

omit [DecidableEq M] in
theorem inTransitOk_of_injectH_lookahead_none {ok : AD → Bool} {sM sM' : St}
    (a : AD) (i : ℕ) (e : C) {u : Option (ReceiveResult M)}
    (hok : InTransitOk ok sM.1) (hend : sM.1.ended = false)
    (hany : (sM.1.inTransit.any (fun r => r.ad == a && r.ct == (i, e))) = false)
    (hcont : i ∉ sM.1.skipped)
    (hout : ¬ (i ≤ sM.1.receiverIdx ∨ maxSkip < i - sM.1.receiverIdx - 1))
    (hlt : sM.1.lastSentIdx < i) (huncorr : sM.1.senderCorruptedAt = none)
    (hM : (injectH ae G maxSkip (hp 0 0 false) (DG G) noOps (a, i, e)).run sM = pure (u, sM')) :
    InTransitOk ok sM'.1 := by
  have hM0 : (injectH ae G maxSkip (hp 0 0 false) (DG G) noOps (a, i, e)).run sM = pure (some .rejected, sM) := by
    unfold injectH
    simp only [StateT.run_bind, getH_run, pure_bind, hend, hany, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      receiveH_none_run_of_lookahead_reject ae G maxSkip (hp 0 0 false) (DG G) a i e hcont hout
        ⟨⟨rfl, hlt⟩, by simp [HState.isCompromised, huncorr]⟩, StateT.run_pure]
  rw [hM0] at hM; exact pure_snd_eq hM ▸ hok

private theorem simulateQ_run_of_syncRM_corrupted_or_ended_on {ok : AD → Bool}
    (hae : ae.CorrectOn fun ia => ok ia.2) {α β : Type} (oa : AdvComp α)
    (hoa : oa.IsQueryBoundP (fun t => badAD ok t = true) 0)
    {k : CK} {stR : RState} {sM : St} (fR : α × RState → ProbComp β) (fM : α × St → ProbComp β)
    (hf : ∀ a stR' sM', SyncRM ae G k stR' sM' → fR (a, stR') = fM (a, sM'))
    (hsync : SyncRM ae G k stR sM) (hok : InTransitOk ok sM.1)
    (hce : sM.1.senderCorruptedAt.isSome = true ∨ sM.1.ended = true) :
    ((simulateQ (implR ae G maxSkip) oa).run stR >>= fR) =
      ((simulateQ (implH ideal ae G maxSkip false) oa).run sM >>= fM) := by
  induction oa using OracleComp.inductionOn generalizing stR sM with
  | pure a => simp only [simulateQ_pure, StateT.run_pure, pure_bind]; exact hf a stR sM hsync
  | query_bind t cont ih =>
    rw [isQueryBoundP_query_bind_iff] at hoa
    have hnp : ¬ (badAD ok t = true) := hoa.1.resolve_right (Nat.lt_irrefl 0)
    have hcont : ∀ u, (cont u).IsQueryBoundP (fun t => badAD ok t = true) 0 := fun u => by simpa [hnp] using hoa.2 u
    have hce_tr : ∀ {sM' : St}, sM'.1.senderCorruptedAt = sM.1.senderCorruptedAt → sM'.1.ended = sM.1.ended →
        sM'.1.senderCorruptedAt.isSome = true ∨ sM'.1.ended = true := fun hca hend => by
      rcases hce with h | h <;> [left; right] <;> simpa [hca, hend] using h
    simp only [simulateQ_query_bind]
    rcases t with n | (((((q | q) | q) | q) | q) | q)
    · exact state_bind_eq_of_liftM (query (spec := unifSpec) n) fun u => ih u (hcont u) hsync hok hce
    · rcases transmit_syncRM ideal ae G maxSkip hsync q with ⟨u, stR', sM', hR, hM, hsync', hca, hend⟩
      exact state_bind_eq_of_pure hR hM (ih u (hcont u) hsync'
        (inTransitOk_of_transmitH ideal ae G hsync.wf_seed hok (by simpa [encBadAD] using hnp) hM) (hce_tr hca hend))
    · rcases challenge_syncRM ideal ae G maxSkip hsync q with ⟨u, stR', sM', hR, hM, hsync', hca, hend⟩
      exact state_bind_eq_of_pure hR hM (ih u (hcont u) hsync'
        (inTransitOk_of_challengeH ideal ae G hsync.wf_seed hok (by simpa [encBadAD] using hnp) hM) (hce_tr hca hend))
    · rcases corruptSender_syncRM ae G hsync q with ⟨u, stR', sM', hR, hM, hsync', hce'⟩
      exact state_bind_eq_of_pure hR hM (ih u (hcont u) hsync' (inTransitOk_of_corruptSenderH ae G hsync hok hM) hce')
    · rcases corruptReceiver_syncRM ae G hsync q with ⟨u, stR', sM', hR, hM, hsync', hce', _⟩
      exact state_bind_eq_of_pure hR hM (ih u (hcont u) hsync' (inTransitOk_of_corruptReceiverH ae G hsync hok hM) (hce' hce))
    · rcases deliver_syncRM_on ae G maxSkip hae hsync hok q with ⟨u, stR', sM', hR, hM, hsync', hok', hca, hend⟩
      exact state_bind_eq_of_pure hR hM (ih u (hcont u) hsync' hok' (hce_tr hca hend))
    · have hlook : sM.1.ended = false → (sM.1.inTransit.any (fun r => r.ad == q.1 && r.ct == q.2)) = false →
          q.2.1 ∉ sM.1.skipped → ¬ (q.2.1 ≤ sM.1.receiverIdx ∨ maxSkip < q.2.1 - sM.1.receiverIdx - 1) →
          sM.1.senderCorruptedAt = none → q.2.1 ≤ sM.1.lastSentIdx := fun hend _ _ _ huncorr => by
        rcases hce with h | h <;> simp [huncorr, hend] at h
      rcases inject_syncRM_of_not_lookahead ae G maxSkip hsync q hlook with ⟨u, stR', sM', hR, hM, hsync', hca, hend, _, _⟩
      exact state_bind_eq_of_pure hR hM (ih u (hcont u) hsync'
        (inTransitOk_of_injectH_not_lookahead ae G maxSkip hsync hok hlook hM) (hce_tr hca hend))

theorem deliver_syncRML_on {ok : AD → Bool} (hae : ae.CorrectOn fun ia => ok ia.2)
    {k : CK} {stR : RState} {sM sL : St}
    (hsync : SyncRML ae G k stR sM sL) (hok : InTransitOk ok sM.1) (q : AD × (ℕ × C)) :
    ∃ u stR' sM' sL',
      (deliverImpl (fromAEADPRG ae G maxSkip) q).run stR = pure (u, stR') ∧
      (deliverH ae G maxSkip (hp 0 0 false) (DG G) noOps q).run sM = pure (u, sM') ∧
      (deliverH ae G maxSkip (hp 0 0 true) (DG G) noOps q).run sL = pure (u, sL') ∧
      SyncRML ae G k stR' sM' sL' ∧ InTransitOk ok sM'.1 := by
  rcases deliver_syncRM_on ae G maxSkip hae hsync.syncRM hok q with
    ⟨u, stR', sM', hR, hM, hsyncRM', hok', hca, hend⟩
  have hL_and_keys :
      (deliverH ae G maxSkip (hp 0 0 true) (DG G) noOps q).run sL =
        pure (u, ({ sM'.1 with keys := sL.1.keys }, sL.2)) ∧ sM'.1.keys = sM.1.keys := by
    rcases q with ⟨a, i, e⟩
    let K := sL.1.keys; have hsL1 : sL.1 = { sM.1 with keys := K } := hsync.sL_eq
    have hM' := hM
    rw [deliverH_run_of_wfSeed ae G maxSkip (hp 0 0 false) (DG G) hsync.syncRM.wf_seed
      hsync.syncRM.wf_state.inTransit_valid hsync.syncRM.wf_state.sent_le_keys a i e] at hM'
    rw [deliverH_run_of_wfSeed ae G maxSkip (hp 0 0 true) (DG G) hsync.wf_seedL
      (hsL1 ▸ hsync.syncRM.wf_state.inTransit_valid)
      (hsL1 ▸ hsync.syncRM.wf_state.sent_le_keys.trans hsync.keys_le) a i e]
    have hcomp_eq : ∀ idx, ({ sM.1 with keys := K } : HS).isCompromised idx = sM.1.isCompromised idx := fun _ => rfl
    have hsL_pair : sL = ({ sM.1 with keys := K }, sL.2) := Prod.ext hsL1 rfl
    simp only [hsL1, hcomp_eq]
    cases hend0 : sM.1.ended <;> simp only [hend0, Bool.false_eq_true, ↓reduceIte] at hM' ⊢
    · cases hfind : sM.1.inTransit.find? (fun r => r.ad == a && r.ct == (i, e)) <;> simp only [hfind] at hM' ⊢
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (pure_eq_iff.mp hM'); exact ⟨by rw [← hsL_pair], rfl⟩
      · split_ifs at hM' ⊢ <;>
        · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (pure_eq_iff.mp hM')
          exact ⟨by simp only [HState.removeFromTransit], rfl⟩
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (pure_eq_iff.mp hM'); exact ⟨by rw [← hsL_pair], rfl⟩
  exact ⟨u, stR', sM', ({ sM'.1 with keys := sL.1.keys }, sL.2), hR, hM, hL_and_keys.1,
    ⟨hsyncRM', wfSeed_modifyH G hsync.wf_seedL rfl, rfl, hL_and_keys.2 ▸ hsync.keys_le,
      hca ▸ hsync.uncorr, hend ▸ hsync.not_ended⟩, hok'⟩

theorem closeBy_simulateQ_of_syncRML_on {ok : AD → Bool} (hae : ae.CorrectOn fun ia => ok ia.2)
    {α : Type} {k : CK} (oa : AdvComp α)
    (hoa : oa.IsQueryBoundP (fun t => badAD ok t = true) 0)
    (fR : α × RState → ProbComp Bool) (fM fL : α × St → ProbComp Bool)
    (hfRM : ∀ a stR sM, SyncRM ae G k stR sM → fR (a, stR) = fM (a, sM))
    (hfL : ∀ z : α × St, z.2.1.lf = true → 𝒟[fL z] = 𝒟[(pure true : ProbComp Bool)]) :
    ∀ {stR : RState} {sM sL : St}, SyncRML ae G k stR sM sL → InTransitOk ok sM.1 →
      CloseBy
        ((simulateQ (implR ae G maxSkip) oa).run stR >>= fR)
        ((simulateQ (implH ideal ae G maxSkip false) oa).run sM >>= fM)
        ((simulateQ (implH ideal ae G maxSkip true) oa).run sL >>= fL) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro stR sM sL hsync _
    simp only [simulateQ_pure, StateT.run_pure, pure_bind]; exact closeBy_of_eq (hfRM a stR sM hsync.syncRM)
  | query_bind t r ih =>
    intro stR sM sL hsync hok
    rw [isQueryBoundP_query_bind_iff] at hoa
    have hnp : ¬ (badAD ok t = true) := hoa.1.resolve_right (Nat.lt_irrefl 0)
    have hcont : ∀ u, (r u).IsQueryBoundP (fun t => badAD ok t = true) 0 := fun u => by simpa [hnp] using hoa.2 u
    rw [simulateQ_query_bind, simulateQ_query_bind, simulateQ_query_bind]
    rcases t with n | (((((q | q) | q) | q) | q) | q)
    · exact closeBy_state_bind_of_liftM (query (spec := unifSpec) n) fun u => ih u (hcont u) hsync hok
    · rcases transmit_syncRML ideal ae G maxSkip hsync q with ⟨u, stR', sM', sL', hR, hM, hL, hsync'⟩
      exact closeBy_state_bind_of_pure hR hM hL (ih u (hcont u) hsync'
        (inTransitOk_of_transmitH ideal ae G hsync.syncRM.wf_seed hok (by simpa [encBadAD] using hnp) hM))
    · rcases challenge_syncRML ideal ae G maxSkip hsync q with ⟨u, stR', sM', sL', hR, hM, hL, hsync'⟩
      exact closeBy_state_bind_of_pure hR hM hL (ih u (hcont u) hsync'
        (inTransitOk_of_challengeH ideal ae G hsync.syncRM.wf_seed hok (by simpa [encBadAD] using hnp) hM))
    · rcases corruptSender_syncRM ae G hsync.syncRM q with ⟨u, stR', sM', hR, hM, hsyncRM', hcorr'⟩
      exact closeBy_of_eq (state_bind_eq_of_pure hR hM
        (simulateQ_run_of_syncRM_corrupted_or_ended_on ideal ae G maxSkip hae (r u) (hcont u) fR fM hfRM
          hsyncRM' (inTransitOk_of_corruptSenderH ae G hsync.syncRM hok hM) hcorr'))
    · rcases corruptReceiver_syncRML ae G hsync q with
        ⟨u, stR', sM', sL', hR, hM, hL, hsync'⟩ | ⟨u, stR', sM', hR, hM, hsyncRM', hcorr'⟩
      · exact closeBy_state_bind_of_pure hR hM hL (ih u (hcont u) hsync'
          (inTransitOk_of_corruptReceiverH ae G hsync.syncRM hok hM))
      · exact closeBy_of_eq (state_bind_eq_of_pure hR hM
          (simulateQ_run_of_syncRM_corrupted_or_ended_on ideal ae G maxSkip hae (r u) (hcont u) fR fM hfRM
            hsyncRM' (inTransitOk_of_corruptReceiverH ae G hsync.syncRM hok hM) hcorr'))
    · rcases deliver_syncRML_on ae G maxSkip hae hsync hok q with ⟨u, stR', sM', sL', hR, hM, hL, hsync', hok'⟩
      exact closeBy_state_bind_of_pure hR hM hL (ih u (hcont u) hsync' hok')
    · rcases q with ⟨a, i, e⟩
      by_cases hcond : sM.1.ended = false ∧ (sM.1.inTransit.any (fun r => r.ad == a && r.ct == (i, e))) = false ∧
          i ∉ sM.1.skipped ∧ ¬ (i ≤ sM.1.receiverIdx ∨ maxSkip < i - sM.1.receiverIdx - 1) ∧ sM.1.lastSentIdx < i
      · rcases hcond with ⟨hend, hany, hcont_sk, hout, hlt⟩
        cases hdec : ae.dec (keyAt G k (i - 1)) (i, a) e with
        | none =>
          rcases inject_syncRML_of_lookahead_none ae G maxSkip hsync a i e hend hany hcont_sk hout hlt hdec with
            ⟨u, stR', sM', sL', hR, hM, hL, hsync'⟩
          exact closeBy_state_bind_of_pure hR hM hL (ih u (hcont u) hsync'
            (inTransitOk_of_injectH_lookahead_none ae G maxSkip a i e hok hend hany hcont_sk hout hlt hsync.uncorr hM))
        | some msg =>
          rcases injectL_lookahead_some ae G maxSkip hsync a i e msg hend hany hcont_sk hout hlt hdec with
            ⟨u, sL', hL, hendL', hlfL'⟩
          refine closeBy_of_evalDist_eq_one ?_
          change 𝒟[((injectH ae G maxSkip (hp 0 0 true) (DG G) noOps (a, (i, e)) >>=
            fun u => simulateQ (implH ideal ae G maxSkip true) (r u)).run sL) >>= fL] {true} = 1
          rw [StateT.run_bind, hL, pure_bind]
          exact evalDist_runL_eq_one_of_ended_lf ideal ae G maxSkip (hp 0 0 true) (DG G) (r u) fL hfL hendL' hlfL'
      · have hlook : sM.1.ended = false → (sM.1.inTransit.any (fun r => r.ad == a && r.ct == (i, e))) = false →
            i ∉ sM.1.skipped → ¬ (i ≤ sM.1.receiverIdx ∨ maxSkip < i - sM.1.receiverIdx - 1) →
            sM.1.senderCorruptedAt = none → i ≤ sM.1.lastSentIdx :=
          fun hend hany hcont_sk hout _ => by by_contra hlt; exact hcond ⟨hend, hany, hcont_sk, hout, Nat.lt_of_not_le hlt⟩
        rcases inject_syncRML_of_not_lookahead ae G maxSkip hsync (a, i, e) hlook with
          ⟨u, stR', sM', sL', hR, hM, hL, hsync'⟩
        exact closeBy_state_bind_of_pure hR hM hL (ih u (hcont u) hsync'
          (inTransitOk_of_injectH_not_lookahead ae G maxSkip hsync.syncRM hok hlook hM))

private theorem start_on (A : RatchetAdversary CK MK AD M C) (ok : AD → Bool)
    (hae : ae.CorrectOn fun ia => ok ia.2) (hA : EncADsOk ok A) :
    advantage (fromAEADPRG ae G maxSkip) A ≤
      2 * ENNReal.absDiff (𝒟[hybridA ideal ae G maxSkip 0 false A] {true}) (1 / 2) +
        2 * 𝒟[hybridA ideal ae G maxSkip 0 true A] {true} := by
  have hcb := (closeBy_bind ($ᵗ Bool) fun b => closeBy_bind ($ᵗ CK) fun k =>
    closeBy_simulateQ_of_syncRML_on ideal ae G maxSkip hae A hA
      (fun z => pure ((z.2.b == z.1) || z.2.win)) (fun z => pure (hOut false z)) (fun z => pure (hOut true z))
      (fun _ _ _ hsync => by rw [hsync.stR_eq]; rfl) (fun _ hlf => by simp [hOut, hlf])
      (syncRML_init ae G maxSkip k b) (inTransitOk_hInit ok b (.seed k))) {true}
  rw [← game_evalDist_eq ae G maxSkip A, ← hybA_zero_evalDist ideal ae G maxSkip false A,
    ← hybA_zero_evalDist ideal ae G maxSkip true A] at hcb
  have htri : ENNReal.absDiff (𝒟[game (fromAEADPRG ae G maxSkip) A] {true}) (1 / 2) ≤
      ENNReal.absDiff (𝒟[hybridA ideal ae G maxSkip 0 false A] {true}) (1 / 2) +
        𝒟[hybridA ideal ae G maxSkip 0 true A] {true} :=
    ((ENNReal.absDiff_triangle _ (𝒟[hybridA ideal ae G maxSkip 0 false A] {true}) _).trans
      (add_le_add (ENNReal.absDiff_le_iff.mpr hcb) le_rfl)).trans (le_of_eq (add_comm _ _))
  unfold advantage
  rw [MeasureTheory.Measure.boolBias_eq_two_mul_absDiff_half_of_isProbabilityMeasure, ← mul_add]; gcongr

end Steps

end CryptoGames.FSAEAD.Thm5On

namespace CryptoGames.FSAEAD.Thm5

open MeasureTheory CryptoGames.Lazy

variable {CK MK AD M C : Type} [SampleableType MK] [SampleableType CK]
  [DecidableEq AD] [DecidableEq M] [DecidableEq C]

local notation "St" => HSt CK MK AD M C
local notation "HS" => HState CK MK AD M C
local notation "SP" => StateT (HSt CK MK AD M C) ProbComp
local notation "noOps" => (none : Option (SpecialOps AD M C ProbComp))
local notation "GameDom" =>
  OracleSpec.Domain (unifSpec + spec (RatchetSenderState CK) (RatchetReceiverState CK MK) AD M (ℕ × C))
local notation "AdvComp" =>
  AdversaryComp (RatchetSenderState CK) (RatchetReceiverState CK MK) AD M (ℕ × C)

/-! ## Generic hybrid oracle skeleton and relational functor -/

section GenericImpl

set_option linter.unusedSectionVars false

private structure HImplOps (CK MK AD M C : Type) (m : Type → Type) where
  get : m (HState CK MK AD M C)
  mod : (HState CK MK AD M C → HState CK MK AD M C) → m Unit
  coin : (n : ℕ) → m (Fin (n + 1))
  gen : ℕ → m Unit
  sk : m CK
  enc : ℕ → AD → M → m C
  dec : Option M → ℕ → AD → C → m (Option M)
  la : Bool

private def mkReceive {m : Type → Type} [Monad m] (maxSkip : ℕ) (O : HImplOps CK MK AD M C m)
    (hint : Option M) (a : AD) (c : ℕ × C) : m (Option (ℕ × M)) := do
  let (i, e) := c; let st ← O.get
  if st.skipped.contains i then
    match ← O.dec hint i a e with
    | some msg => O.mod (fun st => { st with skipped := st.skipped.filter (· != i) }); pure (some (i, msg))
    | none => pure none
  else if i ≤ st.receiverIdx ∨ maxSkip < i - st.receiverIdx - 1 then pure none
  else if !O.la && st.lastSentIdx < i && !st.isCompromised i then pure none
  else do
    O.gen i
    match ← O.dec hint i a e with
    | some msg => O.mod (fun st' => { st' with skipped := newSkipped st.receiverIdx i ++ st'.skipped }); pure (some (i, msg))
    | none => pure none

private def mkImpl {m : Type → Type} [Monad m] (G : ℕ → PRGScheme CK (CK × MK)) (maxSkip : ℕ)
    (O : HImplOps CK MK AD M C m) :
    QueryImpl (unifSpec + spec (RatchetSenderState CK) (RatchetReceiverState CK MK) AD M (ℕ × C)) m
  | .inl n => O.coin n
  | .inr (.inl (.inl (.inl (.inl (.inl q))))) => do
    let st ← O.get; if st.ended then pure none else do
    let i := st.lastSentIdx + 1; O.gen i; let e ← O.enc i q.1 q.2
    O.mod fun st => { st with lastSentIdx := i, inTransit := ⟨i, q.1, q.2, (i, e)⟩ :: st.inTransit }
    pure (some (i, e))
  | .inr (.inl (.inl (.inl (.inl (.inr q))))) => do
    let st ← O.get; if st.ended || st.senderCorruptedAt.isSome then pure none else do
    let i := st.lastSentIdx + 1; let msg := if st.b then q.2.2 else q.2.1; O.gen i; let e ← O.enc i q.1 msg
    O.mod fun st => { st with lastSentIdx := i, inTransit := ⟨i, q.1, msg, (i, e)⟩ :: st.inTransit,
                              challengesInTransit := i :: st.challengesInTransit }
    pure (some (i, e))
  | .inr (.inl (.inl (.inl (.inr _)))) => do
    let st ← O.get; if st.ended then pure none else if O.la then do O.mod (fun st => { st with ended := true }); pure none else do
    let w ← O.sk
    O.mod fun st' => { st' with senderCorruptedAt := some (st.senderCorruptedAt.getD st.lastSentIdx),
                                corrKey := some (st.corrKey.getD w) }
    pure (some ⟨w, st.lastSentIdx⟩)
  | .inr (.inl (.inl (.inr _))) => do
    let st ← O.get
    if st.ended || !st.challengesInTransit.isEmpty || st.inTransit.any (fun r => !st.isCompromised r.idx) then pure none
    else if O.la then do O.mod (fun st => { st with ended := true }); pure none else do
    let wA ← O.sk; let st ← O.get
    let wB := match st.senderCorruptedAt, st.corrKey with | some c, some w => chainFrom G c w (st.receiverIdx - c) | _, _ => wA
    let D := (st.skipped.filter st.isCompromised).filterMap fun i => (st.keys[i - 1]?).map (i, ·)
    O.mod fun st => { st with ended := true }
    pure (some (⟨wA, st.lastSentIdx⟩, ⟨wB, st.receiverIdx, D⟩))
  | .inr (.inl (.inr q)) => do
    let st ← O.get; if st.ended then pure none else
    match st.inTransit.find? (fun r => r.ad == q.1 && r.ct == q.2) with
    | none => pure none
    | some r =>
      let mustBeCorrect := !st.isCompromised r.idx && decide (r.idx ≤ st.receiverIdx + maxSkip + 1)
      match ← mkReceive maxSkip O (some r.msg) q.1 q.2 with
      | none => O.mod (fun st' => { st' with win := st'.win || mustBeCorrect }); pure (some .rejected)
      | some (i', m') =>
        let incorrect := mustBeCorrect && (i' != r.idx || m' != r.msg)
        let out := if st.challengesInTransit.contains r.idx then none else some m'
        O.mod fun st' => ({ st' with receiverIdx := max st'.receiverIdx i', win := st'.win || incorrect }).removeFromTransit r.idx
        pure (some (.accepted i' out))
  | .inr (.inr q) => do
    let st ← O.get; if st.ended || st.inTransit.any (fun r => r.ad == q.1 && r.ct == q.2) then pure none else
    match ← mkReceive maxSkip O none q.1 q.2 with
    | none => pure (some .rejected)
    | some (i', m') =>
      let forged := !st.isCompromised i'; let lfNow := forged && decide (st.lastSentIdx < i')
      O.mod fun st' =>
        ({ st' with
           receiverIdx := max st'.receiverIdx i', win := st'.win || forged,
           lf := st'.lf || lfNow, ended := st'.ended || (O.la && lfNow) }).removeFromTransit i'
      pure (some (.accepted i' (some m')))

private structure HImplRel {m₁ m₂ : Type → Type} [Monad m₁] [Monad m₂]
    (O₁ : HImplOps CK MK AD M C m₁) (O₂ : HImplOps CK MK AD M C m₂)
    (R : ∀ {α : Type}, m₁ α → m₂ α → Prop) : Prop where
  hla : O₁.la = O₂.la
  hpure : ∀ {α} (a : α), R (pure a) (pure a)
  hbind : ∀ {α β} {x₁ : m₁ α} {x₂ : m₂ α} {k₁ : α → m₁ β} {k₂ : α → m₂ β},
    R x₁ x₂ → (∀ a, R (k₁ a) (k₂ a)) → R (x₁ >>= k₁) (x₂ >>= k₂)
  hgetBind : ∀ {α} {k₁ : HState CK MK AD M C → m₁ α} {k₂ : HState CK MK AD M C → m₂ α},
    (∀ st, R (k₁ st) (k₂ st)) → R (O₁.get >>= k₁) (O₂.get >>= k₂)
  hmod : ∀ g : HState CK MK AD M C → HState CK MK AD M C, (∀ h, (g h).keys = h.keys) → R (O₁.mod g) (O₂.mod g)
  hcoin : ∀ n, R (O₁.coin n) (O₂.coin n)
  hgen : ∀ i, R (O₁.gen i) (O₂.gen i)
  hsk : R O₁.sk O₂.sk
  henc : ∀ i a msg, R (O₁.enc i a msg) (O₂.enc i a msg)
  hdec : ∀ hint i a e, R (O₁.dec hint i a e) (O₂.dec hint i a e)

private theorem HImplRel.mkImpl {m₁ m₂ : Type → Type} [Monad m₁] [Monad m₂]
    {O₁ : HImplOps CK MK AD M C m₁} {O₂ : HImplOps CK MK AD M C m₂}
    {R : ∀ {α : Type}, m₁ α → m₂ α → Prop} (h : HImplRel O₁ O₂ R)
    (G : ℕ → PRGScheme CK (CK × MK)) (maxSkip : ℕ) (t : GameDom) :
    R (Thm5.mkImpl G maxSkip O₁ t) (Thm5.mkImpl G maxSkip O₂ t) := by
  have hite : ∀ {α} {c : Prop} [Decidable c] {t₁ e₁ : m₁ α} {t₂ e₂ : m₂ α},
      (c → R t₁ t₂) → (¬ c → R e₁ e₂) → R (if c then t₁ else e₁) (if c then t₂ else e₂) := by
    intro _ c _ _ _ _ _ ht he; by_cases hc : c <;> simp only [hc, ite_true, ite_false]; exacts [ht hc, he hc]
  have hmp : ∀ {α} (a : α) (g : HS → HS), (∀ st, (g st).keys = st.keys) →
      R (O₁.mod g >>= fun _ => pure a) (O₂.mod g >>= fun _ => pure a) :=
    fun a g hg => h.hbind (h.hmod g hg) fun _ => h.hpure a
  have hrec : ∀ hint a c, R (mkReceive maxSkip O₁ hint a c) (mkReceive maxSkip O₂ hint a c) := by
    intro hint a ⟨i, e⟩; unfold mkReceive; rw [h.hla]
    refine h.hgetBind fun st => hite (fun _ => h.hbind (h.hdec hint i a e) fun r => ?_) fun _ =>
      hite (fun _ => h.hpure _) fun _ => hite (fun _ => h.hpure _) fun _ =>
        h.hbind (h.hgen i) fun _ => h.hbind (h.hdec hint i a e) fun r => ?_
    all_goals cases r with | none => exact h.hpure _ | some _ => exact hmp _ _ fun _ => rfl
  rcases t with n | (((((q | q) | u) | u) | q) | q)
  · exact h.hcoin n
  · exact h.hgetBind fun _ => hite (fun _ => h.hpure _) fun _ =>
      h.hbind (h.hgen _) fun _ => h.hbind (h.henc _ _ _) fun _ => hmp _ _ fun _ => rfl
  · exact h.hgetBind fun _ => hite (fun _ => h.hpure _) fun _ =>
      h.hbind (h.hgen _) fun _ => h.hbind (h.henc _ _ _) fun _ => hmp _ _ fun _ => rfl
  · dsimp only [Thm5.mkImpl]; rw [h.hla]
    exact h.hgetBind fun _ => hite (fun _ => h.hpure _) fun _ =>
      hite (fun _ => hmp _ _ fun _ => rfl) fun _ => h.hbind h.hsk fun _ => hmp _ _ fun _ => rfl
  · dsimp only [Thm5.mkImpl]; rw [h.hla]
    exact h.hgetBind fun _ => hite (fun _ => h.hpure _) fun _ =>
      hite (fun _ => hmp _ _ fun _ => rfl) fun _ => h.hbind h.hsk fun _ => h.hgetBind fun _ => hmp _ _ fun _ => rfl
  · refine h.hgetBind fun st => hite (fun _ => h.hpure _) fun _ => ?_
    cases st.inTransit.find? (fun r => r.ad == q.1 && r.ct == q.2) with
    | none => exact h.hpure _
    | some r => refine h.hbind (hrec (some r.msg) q.1 q.2) fun res => ?_; cases res <;> exact hmp _ _ fun _ => rfl
  · dsimp only [Thm5.mkImpl]; rw [h.hla]
    refine h.hgetBind fun _ => hite (fun _ => h.hpure _) fun _ => h.hbind (hrec none q.1 q.2) fun res => ?_
    cases res with | none => exact h.hpure _ | some _ => exact hmp _ _ fun _ => rfl

private def opsWith {m : Type → Type} [Monad m] [MonadLiftT ProbComp m]
    (ideal : ℕ × AD → ProbComp C) (ae : AEADScheme MK (ℕ × AD) M C)
    (G : ℕ → PRGScheme CK (CK × MK)) (P : Params) (D : ℕ → ProbComp (CK × MK))
    (ops : Option (SpecialOps AD M C m)) : HImplOps CK MK AD M C (StateT (HSt CK MK AD M C) m) where
  get := getH; mod := modifyH; coin := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (HSt CK MK AD M C) m)
  gen := genUpTo G P D; sk := senderKey G; enc := encIdxWith ideal ae P ops; dec := decIdx ae P ops; la := P.la

private def opsMulti {m : Type → Type} [Monad m] [MonadLiftT ProbComp m]
    (ideal : ℕ × AD → ProbComp C) (ae : AEADScheme MK (ℕ × AD) M C)
    (G : ℕ → PRGScheme CK (CK × MK)) (P : Params) (mSlot : ℕ) (D : ℕ → ProbComp (CK × MK))
    (ops : Option (SpecialOps AD M C m)) : HImplOps CK MK AD M C (StateT (HSt CK MK AD M C) m) where
  get := getH; mod := modifyH; coin := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (HSt CK MK AD M C) m)
  gen := genUpTo G P D; sk := senderKey G
  enc := multiEncIdxWith ideal ae (P.t.getD 0) mSlot ops; dec := multiDecIdx ae (P.t.getD 0) mSlot ops; la := P.la

private theorem implWith_eq_mkImpl {m : Type → Type} [Monad m] [MonadLiftT ProbComp m]
    (ideal : ℕ × AD → ProbComp C) (ae : AEADScheme MK (ℕ × AD) M C)
    (G : ℕ → PRGScheme CK (CK × MK)) (maxSkip : ℕ) (P : Params) (D : ℕ → ProbComp (CK × MK))
    (ops : Option (SpecialOps AD M C m)) (t : GameDom) :
    implWith ideal ae G maxSkip P D ops t = mkImpl G maxSkip (opsWith ideal ae G P D ops) t := by
  rcases t with n | (((((q | q) | u) | u) | q) | q) <;> rfl

private theorem multiImplWith_eq_mkImpl {m : Type → Type} [Monad m] [MonadLiftT ProbComp m]
    (ideal : ℕ × AD → ProbComp C) (ae : AEADScheme MK (ℕ × AD) M C)
    (G : ℕ → PRGScheme CK (CK × MK)) (maxSkip : ℕ) (P : Params) (mSlot : ℕ)
    (D : ℕ → ProbComp (CK × MK)) (ops : Option (SpecialOps AD M C m)) (t : GameDom) :
    multiImplWith ideal ae G maxSkip P mSlot D ops t = mkImpl G maxSkip (opsMulti ideal ae G P mSlot D ops) t := by
  rcases t with n | (((((q | q) | u) | u) | q) | q) <;> rfl

end GenericImpl

/-! ## Cumulative chain-PRG hops at `t = 0` -/

section Stage1PRG

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable (ideal : ℕ × AD → ProbComp C)
  (ae : AEADScheme MK (ℕ × AD) M C) (G : ℕ → PRGScheme CK (CK × MK)) (maxSkip : ℕ)

private theorem rc_genStep_L2_gen (k t₀ : ℕ) (la : Bool) :
    RC (seedFill (k + 1)) (genStep G (hp (k + 1) t₀ la) (DG G) : SP Unit) (genStep G (hp k t₀ la) DU) := by
  refine ⟨?_, comm_genStep_seed G _ (k + 1) le_rfl⟩
  rintro ⟨h, sl⟩
  cases sl with
  | seed w => simp only [fillSt, fillOut, seedFill, genStep_run_seed, map_pure, pure_bind]; exact DEq.refl _
  | mat pos mt =>
    by_cases hlt : h.keys.length < pos
    · simp only [fillSt, fillOut, seedFill, genStep_run_mat_lt _ _ _ _ _ _ hlt, map_pure,
        pure_bind, map_eq_bind_pure_comp, bind_assoc, Function.comp_apply]; exact DEq.refl _
    · simp only [fillSt, fillOut, seedFill, genStep_run_mat_ge _ _ _ _ _ _ hlt, map_pure, pure_bind]; exact DEq.refl _
  | unknown =>
    by_cases hg : k + 1 ≤ h.keys.length
    · simp only [fillSt, fillOut, seedFill, hg, ite_true, genStep_run_seed,
        map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind]; exact DEq.refl _
    · by_cases hk : h.keys.length < k
      · have h1 : h.keys.length < (hp k t₀ la).j := by simp [hp]; omega
        have h2 : h.keys.length < (hp (k + 1) t₀ la).j := by simp [hp]; omega
        have h3 : ¬ k + 1 ≤ h.keys.length + 1 := by omega
        simp only [fillSt, fillOut, seedFill, hg, ite_false, genStep_run_unknown_lt _ _ _ _ h1,
          genStep_run_unknown_lt _ _ _ _ h2, map_pure, pure_bind, map_eq_bind_pure_comp,
          bind_assoc, Function.comp_apply, List.length_append, List.length_singleton, h3]; exact DEq.refl _
      · have h1 : ¬ h.keys.length < (hp k t₀ la).j := by simp [hp]; omega
        have h2 : h.keys.length < (hp (k + 1) t₀ la).j := by simp [hp]; omega
        have h3 : k + 1 ≤ h.keys.length + 1 := by omega
        simp only [fillSt, fillOut, seedFill, hg, ite_false, genStep_run_unknown_lt _ _ _ _ h2,
          genStep_run_unknown_ge _ _ _ _ h1, map_pure, pure_bind, map_eq_bind_pure_comp,
          bind_assoc, Function.comp_apply, List.length_append, List.length_singleton, h3, ite_true, DU]
        exact DEq.swap _ _ _

private theorem out_L2_gen (F : Bool → HS → Bool) (A : RatchetAdversary CK MK AD M C) (k t₀ : ℕ) (la b : Bool) :
    DEq ((fun z => F z.1 z.2.1) <$> (simulateQ (implWith ideal ae G maxSkip (hp k t₀ la) DU noOps) A).run (hInit b .unknown))
      ((fun z => F z.1 z.2.1) <$> (simulateQ (implWith ideal ae G maxSkip (hp (k + 1) t₀ la) (DG G) noOps) A).run (hInit b .unknown)) := by
  have hI := seedFill_idem (CK := CK) (MK := MK) (AD := AD) (M := M) (C := C) (k + 1)
  have hK : ∀ h h' : HS, h.keys.length = h'.keys.length →
      seedFill (CK := CK) (MK := MK) (AD := AD) (M := M) (C := C) (k + 1) h = seedFill (k + 1) h' := by
    intro h h' hl; funext sl; cases sl <;> simp [seedFill, hl]
  have hrel : HImplRel (opsWith ideal ae G (hp (k + 1) t₀ la) (DG G) noOps)
      (opsWith ideal ae G (hp k t₀ la) DU noOps) (RC (seedFill (k + 1))) :=
    { hla := rfl, hpure := RC.pure hI, hbind := RC.bind, hgetBind := RC.bind (rc_getH hI),
      hmod := fun g hg => rc_modifyH hI hK g (fun h => congrArg List.length (hg h)),
      hcoin := fun _ => rc_sampleH hI _,
      hgen := fun i => RC.bind (rc_getH hI) fun st => by
        induction (i - st.keys.length) with | zero => exact RC.pure hI () | succ _ ih => exact RC.bind (rc_genStep_L2_gen G k t₀ la) fun _ => ih,
      hsk := rc_senderKey_L2 G k hI hK,
      henc := fun i a msg => by
        unfold opsWith encIdxWith; refine RC.bind (rc_getH hI) fun st => ?_; rw [kind_hp la k (k + 1) t₀ st i]; split
        · exact rc_sampleH hI _
        · next h => cases h
        · split; exacts [RC.pure hI _, rc_sampleH hI _]
      hdec := fun hint i a e => by
        cases hint with | some _ => exact RC.pure hI _ | none =>
          unfold opsWith decIdx; refine RC.bind (rc_getH hI) fun st => ?_; rw [kind_hp la k (k + 1) t₀ st i]; split
          · exact RC.pure hI _
          · next h => cases h
          · exact RC.pure hI _ }
  have hstep : ∀ t, RC (seedFill (k + 1)) (implWith ideal ae G maxSkip (hp (k + 1) t₀ la) (DG G) noOps t)
      (implWith ideal ae G maxSkip (hp k t₀ la) DU noOps t) := fun t => by
    rw [implWith_eq_mkImpl, implWith_eq_mkImpl]; exact hrel.mkImpl G maxSkip t
  have hr := Rel.simulateQ hI (fun t => (hstep t).1) (fun t => (hstep t).2) A (hInit b .unknown)
  have h0 : fillSt (seedFill (k + 1)) (hInit (CK := CK) (MK := MK) (AD := AD) (M := M) (C := C)
      b .unknown) = pure (hInit b .unknown) := by simp [fillSt, seedFill, hInit]
  rw [h0, pure_bind, pure_bind] at hr
  exact (DEq.map hr _).trans (map_fillOut (fill := seedFill (k + 1)) F _)

private def EqKnown {α : Type} (m₁ m₂ : SP α) : Prop :=
  ∀ (β : Type) (s : St) (g₁ g₂ : α × St → ProbComp β),
    s.2 ≠ .unknown → (∀ z : α × St, z.2.2 ≠ .unknown → g₁ z = g₂ z) → (m₁.run s >>= g₁) = (m₂.run s >>= g₂)

private theorem EqKnown.pure {α : Type} (a : α) : EqKnown (pure a : SP α) (pure a) := fun _ _ _ _ hs hg => by
  simp only [StateT.run_pure, pure_bind]; exact hg _ hs

private theorem EqKnown.bind {α γ : Type} {m₁ m₂ : SP α} {k₁ k₂ : α → SP γ}
    (hm : EqKnown m₁ m₂) (hk : ∀ a, EqKnown (k₁ a) (k₂ a)) : EqKnown (m₁ >>= k₁) (m₂ >>= k₂) :=
  fun β s g₁ g₂ hs hg => by
    simp only [StateT.run_bind, bind_assoc]; exact hm β s _ _ hs fun ⟨a, s'⟩ hs' => hk a β s' g₁ g₂ hs' hg

private theorem eqKnown_simulateQ (P : Params) (D₁ D₂ : ℕ → ProbComp (CK × MK)) {α : Type} (oa : AdvComp α) :
    EqKnown (simulateQ (implWith ideal ae G maxSkip P D₁ noOps) oa)
      (simulateQ (implWith ideal ae G maxSkip P D₂ noOps) oa) := by
  have hget : EqKnown (getH : SP HS) getH := fun _ _ _ _ hs hg => by simp only [getH_run, pure_bind]; exact hg _ hs
  have hsam : ∀ {γ} (p : ProbComp γ), EqKnown (sampleH p : SP γ) (sampleH p) := fun p _ _ _ _ hs hg => by
    simp only [sampleH_run, map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind]
    exact bind_congr fun _ => hg _ hs
  have hstep : EqKnown (genStep G P D₁ : SP Unit) (genStep G P D₂) := fun _ ⟨h, sl⟩ _ _ hs hg => by
    cases sl with
    | seed _ => simp only [genStep_run_seed, pure_bind]; exact hg _ (by simp)
    | mat pos _ =>
      by_cases hlt : h.keys.length < pos
      · simp only [genStep_run_mat_lt _ _ _ _ _ _ hlt, bind_assoc, pure_bind]; exact bind_congr fun _ => hg _ (by simp)
      · simp only [genStep_run_mat_ge _ _ _ _ _ _ hlt, pure_bind]; exact hg _ (by simp)
    | unknown => exact absurd rfl hs
  have hrel : HImplRel (opsWith ideal ae G P D₁ noOps) (opsWith ideal ae G P D₂ noOps) EqKnown :=
    { hla := rfl, hpure := EqKnown.pure, hbind := EqKnown.bind, hgetBind := EqKnown.bind hget,
      hmod := fun g _ _ _ _ _ hs hg => by simp only [opsWith, modifyH_run, pure_bind]; exact hg _ hs,
      hcoin := fun _ => hsam _,
      hgen := fun i => EqKnown.bind hget fun st => by
        induction (i - st.keys.length) with | zero => exact EqKnown.pure () | succ _ ih => exact EqKnown.bind hstep fun _ => ih,
      hsk := by
        unfold opsWith senderKey; refine EqKnown.bind hget fun _ => ?_; split; · exact EqKnown.pure _
        intro _ ⟨_, sl⟩ _ _ hs hg; cases sl with
        | seed _ => simp only [reveal_run_seed, pure_bind]; exact hg _ (by simp)
        | mat _ _ => simp only [reveal_run_mat, bind_assoc, pure_bind]; exact bind_congr fun _ => hg _ (by simp)
        | unknown => exact absurd rfl hs
      henc := fun i a msg => by
        unfold opsWith encIdxWith; refine EqKnown.bind hget fun _ => ?_; split
        · exact hsam _
        · next h => cases h
        · split; exacts [EqKnown.pure _, hsam _]
      hdec := fun hint i a e => by
        cases hint with | some _ => exact EqKnown.pure _ | none =>
          unfold opsWith decIdx; refine EqKnown.bind hget fun _ => ?_; split
          · exact EqKnown.pure _
          · next h => cases h
          · exact EqKnown.pure _ }
  induction oa using OracleComp.inductionOn with
  | pure a => simp only [simulateQ_pure]; exact EqKnown.pure a
  | query_bind t _ ih =>
    simp only [simulateQ_query_bind]; refine EqKnown.bind ?_ ih
    rw [implWith_eq_mkImpl, implWith_eq_mkImpl]; exact hrel.mkImpl G maxSkip t

private theorem out_fill (F : Bool → HS → Bool) (A : RatchetAdversary CK MK AD M C)
    (P : Params) (D : ℕ → ProbComp (CK × MK)) {fill : HS → Slot CK MK → ProbComp (Slot CK MK)} (hI : Idem fill)
    (hK : ∀ h h' : HS, h.keys.length = h'.keys.length → fill h = fill h')
    (hGen : Comm fill (genStep G P D : SP Unit)) (hRev : Comm fill (reveal : SP CK)) (s : St) :
    DEq ((fun z => F z.1 z.2.1) <$> (fillSt fill s >>= (simulateQ (implWith ideal ae G maxSkip P D noOps) A).run))
      ((fun z => F z.1 z.2.1) <$> (simulateQ (implWith ideal ae G maxSkip P D noOps) A).run s) :=
  (map_fillOut (fill := fill) F _).symm.trans
    ((DEq.map (Comm.simulateQ hI (comm_impl ideal ae G maxSkip P D hI hK hGen hRev) A s) _).trans
      (map_fillOut (fill := fill) F _))

theorem hybZero_eq_prgReal_out (F : Bool → HS → Bool) (A : RatchetAdversary CK MK AD M C) (j : ℕ) :
    𝒟[($ᵗ Bool : ProbComp Bool) >>= fun b =>
        (simulateQ (implWith ideal ae G maxSkip (hp (j / 2) 0 (isLookaheadHop j)) (DG G) noOps) A).run
          (hInit b .unknown) >>= fun z => pure (F z.1 z.2.1)] =
      𝒟[(G (j / 2)).prgRealExperiment fun mt =>
        ($ᵗ Bool : ProbComp Bool) >>= fun b =>
          (simulateQ (implWith ideal ae G maxSkip (hp (j / 2) 0 (isLookaheadHop j)) (DG G) noOps) A).run
            (hInit b (.mat (j / 2) mt)) >>= fun z => pure (F z.1 z.2.1)] := by
  refine DEq.evalDist_eq ?_; unfold PRGScheme.prgRealExperiment
  refine DEq.symm ((DEq.swap _ _ _).trans (DEq.bind_right _ fun b => ?_))
  set P := hp (j / 2) 0 (isLookaheadHop j)
  have h := out_fill ideal ae G maxSkip F A P (DG G) (matFill_idem (j / 2) (DG G)) (matFill_keys _ _)
    (comm_genStep_mat G P (DG G)) (comm_reveal_mat (j / 2) (DG G)) (hInit b .unknown)
  simpa only [fillSt, matFill, hInit, DG, List.length_nil, Nat.max_zero, map_eq_bind_pure_comp,
    bind_assoc, Function.comp_def, Function.comp_apply, pure_bind] using h

theorem prgIdeal_eq_hybZero_succ_out (F : Bool → HS → Bool) (A : RatchetAdversary CK MK AD M C) (j : ℕ) :
    𝒟[PRGScheme.prgIdealExperiment fun mt =>
        ($ᵗ Bool : ProbComp Bool) >>= fun b =>
          (simulateQ (implWith ideal ae G maxSkip (hp (j / 2) 0 (isLookaheadHop j)) (DG G) noOps) A).run
            (hInit b (.mat (j / 2) mt)) >>= fun z => pure (F z.1 z.2.1)] =
      𝒟[($ᵗ Bool : ProbComp Bool) >>= fun b =>
        (simulateQ (implWith ideal ae G maxSkip (hp (j / 2 + 1) 0 (isLookaheadHop j)) (DG G) noOps) A).run
          (hInit b .unknown) >>= fun z => pure (F z.1 z.2.1)] := by
  refine DEq.evalDist_eq ?_; unfold PRGScheme.prgIdealExperiment
  set k := j / 2; set la := isLookaheadHop j; set P := hp k 0 la
  have heq : ∀ mt,
      (($ᵗ Bool : ProbComp Bool) >>= fun b =>
        (simulateQ (implWith ideal ae G maxSkip P (DG G) noOps) A).run (hInit b (.mat k mt)) >>= fun z => pure (F z.1 z.2.1)) =
      (($ᵗ Bool : ProbComp Bool) >>= fun b =>
        (simulateQ (implWith ideal ae G maxSkip P DU noOps) A).run (hInit b (.mat k mt)) >>= fun z => pure (F z.1 z.2.1)) := fun mt =>
    bind_congr fun b => eqKnown_simulateQ ideal ae G maxSkip P (DG G) DU A Bool (hInit b (.mat k mt)) _ _
      (by simp [hInit]) (fun _ _ => rfl)
  simp only [heq]
  refine (DEq.swap _ _ _).trans (DEq.bind_right _ fun b => ?_)
  have hfill := out_fill ideal ae G maxSkip F A P DU (matFill_idem k DU) (matFill_keys _ _)
    (comm_genStep_mat G P DU) (comm_reveal_mat k DU) (hInit b .unknown)
  have hprod : ($ᵗ (CK × MK) : ProbComp (CK × MK)) = (do let w ← $ᵗ CK; let K ← $ᵗ MK; pure (w, K)) := by
    simp only [uniformSample, SampleableType.selectElem, seq_eq_bind_map, map_eq_bind_pure_comp,
      bind_assoc, pure_bind, Function.comp_apply]; rfl
  have hfill' : DEq
      (($ᵗ (CK × MK)) >>= fun x =>
        (fun z => F z.1 z.2.1) <$> (simulateQ (implWith ideal ae G maxSkip P DU noOps) A).run (hInit b (.mat k x)))
      ((fun z => F z.1 z.2.1) <$> (simulateQ (implWith ideal ae G maxSkip P DU noOps) A).run (hInit b .unknown)) := by
    refine DEq.trans ?_ hfill; rw [hprod]
    simp only [fillSt, matFill, hInit, DU, List.length_nil, Nat.max_zero, map_eq_bind_pure_comp,
      bind_assoc, Function.comp_apply, pure_bind]; exact DEq.refl _
  simpa only [map_eq_bind_pure_comp, Function.comp_def, Function.comp_apply] using
    hfill'.trans (out_L2_gen ideal ae G maxSkip F A k 0 la b)

theorem hybZero_eq_prgReal (A : RatchetAdversary CK MK AD M C) (j : ℕ) :
    𝒟[hRunWith ideal ae G maxSkip (hp (j / 2) 0 (isLookaheadHop j)) (DG G) noOps A .unknown] =
      𝒟[(G (j / 2)).prgRealExperiment (cumulativeChainPrgReduction ideal ae G maxSkip j A)] :=
  hybZero_eq_prgReal_out ideal ae G maxSkip (fun a h => if isLookaheadHop j then h.lf else (h.b == a || h.win)) A j

theorem prgIdeal_eq_hybZero_succ (A : RatchetAdversary CK MK AD M C) (j : ℕ) :
    𝒟[PRGScheme.prgIdealExperiment (cumulativeChainPrgReduction ideal ae G maxSkip j A)] =
      𝒟[hRunWith ideal ae G maxSkip (hp (j / 2 + 1) 0 (isLookaheadHop j)) (DG G) noOps A .unknown] :=
  prgIdeal_eq_hybZero_succ_out ideal ae G maxSkip (fun a h => if isLookaheadHop j then h.lf else (h.b == a || h.win)) A j

private theorem chain_prg_zero_le (A : RatchetAdversary CK MK AD M C) (la : Bool) (N : ℕ) :
    𝒟[hybridA ideal ae G maxSkip 0 la A].boolDist
      𝒟[hRunWith ideal ae G maxSkip (hp N 0 la) (DG G) noOps A .unknown] ≤
      ∑ k ∈ Finset.range N,
        (G ((2 * k + la.toNat) / 2)).prgAdvantage
          (cumulativeChainPrgReduction ideal ae G maxSkip (2 * k + la.toNat) A) := by
  unfold hybridA
  refine (Measure.boolDist_le_sum_range (fun k => 𝒟[hRunWith ideal ae G maxSkip (hp k 0 la) (DG G) noOps A .unknown]) N).trans
    (Finset.sum_le_sum fun k _ => ?_)
  have h1 : (2 * k + la.toNat) / 2 = k := by cases la <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
  have h2 : isLookaheadHop (2 * k + la.toNat) = la := by cases la <;> simp [isLookaheadHop, Nat.add_mod]
  simpa only [h1, h2] using
    show 𝒟[hRunWith ideal ae G maxSkip (hp ((2 * k + la.toNat) / 2) 0 (isLookaheadHop (2 * k + la.toNat))) (DG G) noOps A .unknown].boolDist
        𝒟[hRunWith ideal ae G maxSkip (hp ((2 * k + la.toNat) / 2 + 1) 0 (isLookaheadHop (2 * k + la.toNat))) (DG G) noOps A .unknown] ≤
        (G ((2 * k + la.toNat) / 2)).prgAdvantage (cumulativeChainPrgReduction ideal ae G maxSkip (2 * k + la.toNat) A) by
      rw [hybZero_eq_prgReal ideal ae G maxSkip A _, ← prgIdeal_eq_hybZero_succ ideal ae G maxSkip A _, PRGScheme.prgAdvantage]

end Stage1PRG

/-! ## Multi-slot OT-CCA reduction -/

section MultiSlotOTCCA

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

variable (ideal : (ℕ × AD) → ProbComp C)
  (ae : AEADScheme MK (ℕ × AD) M C)
  (G : ℕ → PRGScheme CK (CK × MK))
  (maxSkip : ℕ)

local notation "SO" => StateT (HSt CK MK AD M C) (OracleComp (IndexedOtccaSpec AD M C))
local notation "OSt" => IndexedOtccaState MK AD C
local notation "JSt" => HSt CK MK AD M C × (ℕ → IndexedOtccaState MK AD C)
local notation "HStK" => HSt CK MK AD M C × Option (List MK)
local notation "SPK" => StateT (HSt CK MK AD M C × Option (List MK)) ProbComp
local notation "otOps" => some (otOpsWith ideal)

@[expose] def slotLiftOtcca {S : Type}
    (impl : QueryImpl (IndexedOtccaSpec AD M C) (StateT S ProbComp)) :
    QueryImpl (AEADScheme.otccaSpec (ℕ × AD) M C) (StateT (ℕ → S) ProbComp)
  | .inl (h, msg) => StateT.mk fun σ => do
      let (r, s') ← (impl (.inr (.inl (h, msg)))).run (σ h.1)
      pure (r, Function.update σ h.1 s')
  | .inr (h, e) => StateT.mk fun σ => do
      let (r, s') ← (impl (.inr (.inr (h, e)))).run (σ h.1)
      pure (r, Function.update σ h.1 s')

/-- Lifts a single-slot `IndexedOtccaSpec` implementation to `ℕ → S` by dispatching on the header index. -/
@[expose] def slotLift {S : Type}
    (impl : QueryImpl (IndexedOtccaSpec AD M C) (StateT S ProbComp)) :
    QueryImpl (IndexedOtccaSpec AD M C) (StateT (ℕ → S) ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (ℕ → S) ProbComp) + slotLiftOtcca impl

@[simp] theorem length_mem_support_sampleKeys {n : ℕ} {ks : List MK}
    (h : ks ∈ support (sampleKeys (MK := MK) n)) : ks.length = n := by
  induction n generalizing ks with
  | zero => simp only [sampleKeys, support_pure, Set.mem_singleton_iff] at h; subst h; rfl
  | succ n ih =>
    simp only [sampleKeys, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h
    obtain ⟨_, -, ks', hks', rfl⟩ := h; simp [ih hks']

@[simp] theorem initOStM_b (b : Bool) (K₀ : MK) (ks : List MK) (i : ℕ) :
    (initOStM (AD := AD) (C := C) b K₀ ks i).b = b := rfl

@[simp] theorem initOStM_chal (b : Bool) (K₀ : MK) (ks : List MK) (i : ℕ) :
    (initOStM (AD := AD) (C := C) b K₀ ks i).chal = none := rfl

theorem update_initOStM (b : Bool) (K₀ : MK) (ks : List MK) (k : ℕ) (key : MK) (hk : k < ks.length) :
    Function.update (initOStM (AD := AD) (C := C) b K₀ ks) (k + 1) ⟨key, b, none⟩ =
      initOStM b K₀ (ks.set k key) := by
  ext i : 1
  by_cases hi : i = k + 1
  · subst hi; simp [initOStM, hk]
  · rw [Function.update_of_ne hi]
    by_cases h0 : i = 0
    · subst h0; simp [initOStM]
    · simp [initOStM, h0, List.getElem?_set_ne (show k ≠ i - 1 by omega)]

theorem sampleKeys_set_deq {α : Type} {n k : ℕ} (hk : k < n) (f : List MK → ProbComp α) :
    DEq ($ᵗ MK >>= fun key => sampleKeys n >>= fun ks => f (ks.set k key)) (sampleKeys n >>= f) := by
  induction n generalizing k f with
  | zero => omega
  | succ n ih =>
    simp only [sampleKeys, bind_assoc, pure_bind]
    cases k with
    | zero => simp only [List.set_cons_zero]; exact DEq.bind_right ($ᵗ MK) fun _ => DEq.bind_const ($ᵗ MK) _
    | succ k =>
      simp only [List.set_cons_succ]
      exact (DEq.swap ($ᵗ MK) ($ᵗ MK) _).trans (DEq.bind_right ($ᵗ MK) fun K => ih (by omega) fun ks => f (K :: ks))

/-- Multi-slot OT-CCA experiment with hidden bit `b` and `N` pre-sampled slot keys. -/
@[expose] def multiOtBranch (b : Bool) (N : ℕ) (B : AEADScheme.OTCCAAdversary (ℕ × AD) M C) :
    ProbComp Bool := do
  let K₀ ← $ᵗ MK
  let ks ← sampleKeys N
  Prod.fst <$> (simulateQ (slotLift (otImpl ideal ae)) B).run (initOStM b K₀ ks)

private def YM {α : Type} (y : SO α) (σ : JSt) : ProbComp (α × JSt) :=
  (fun r => (r.1.1, (r.1.2, r.2))) <$> (simulateQ (slotLift (otImpl ideal ae)) (y.run σ.1)).run σ.2

local notation "YM'" => YM ideal ae

@[simp] private theorem YM_pure {α : Type} (a : α) (σ : JSt) : YM' (pure a : SO α) σ = pure (a, σ) := by simp [YM]
private theorem YM_bind {α β : Type} (y : SO α) (h : α → SO β) (σ : JSt) :
    YM' (y >>= h) σ = YM' y σ >>= fun r => YM' (h r.1) r.2 := by
  simp [YM, StateT.run_bind, simulateQ_bind, map_bind, bind_map_left]
@[simp] private theorem YM_getH (σ : JSt) : YM' (getH : SO HS) σ = pure (σ.1.1, σ) := by simp [YM, getH, onH]
@[simp] private theorem YM_modifyH (g : HS → HS) (σ : JSt) :
    YM' (modifyH g : SO Unit) σ = pure ((), ((g σ.1.1, σ.1.2), σ.2)) := by simp [YM, modifyH, onH]
@[simp] private theorem YM_sampleH {α : Type} (p : ProbComp α) (σ : JSt) :
    YM' (sampleH p : SO α) σ = (fun a => (a, σ)) <$> p := by
  simp [YM, sampleH, slotLift, QueryImpl.simulateQ_add_liftM_left, simulateQ_liftTarget]
private theorem YM_lift {α : Type} (o : OracleComp (IndexedOtccaSpec AD M C) α) (σ : JSt) :
    YM' (liftM o : SO α) σ =
      (fun r => (r.1, (σ.1, r.2))) <$> (simulateQ (slotLift (otImpl ideal ae)) o).run σ.2 := by simp [YM]

private def JM {S : Type} (f : JSt → S) {α : Type} (P : JSt → Prop) (x : StateT S ProbComp α)
    (y : SO α) (Q : α → JSt → Prop) : Prop :=
  ∀ σ, P σ → DEq (x.run (f σ)) ((fun r => (r.1, f r.2)) <$> YM' y σ) ∧ ∀ r ∈ support (YM' y σ), Q r.1 r.2

local notation "JM'" => JM ideal ae

section JMCombinators

variable {ideal ae} {S : Type} {f : HSt CK MK AD M C × (ℕ → IndexedOtccaState MK AD C) → S}

private theorem JM.bind {α β : Type} {P : JSt → Prop} {Q : α → JSt → Prop} {R : β → JSt → Prop}
    {x : StateT S ProbComp α} {y : SO α} {g : α → StateT S ProbComp β} {h : α → SO β}
    (hxy : JM' f P x y Q) (hgh : ∀ a, JM' f (Q a) (g a) (h a) R) : JM' f P (x >>= g) (y >>= h) R := fun σ hP => by
  obtain ⟨h1, h2⟩ := hxy σ hP; rw [YM_bind]
  refine ⟨?_, fun r hr => ?_⟩
  · rw [StateT.run_bind]
    refine (DEq.bind_left h1 _).trans ?_
    rw [bind_map_left, map_bind]; exact DEq.bind_right_supp _ fun r hr => (hgh r.1 r.2 (h2 r hr)).1
  · rw [mem_support_bind_iff] at hr; obtain ⟨r', hr', hr⟩ := hr; exact (hgh r'.1 r'.2 (h2 r' hr')).2 r hr

private theorem JM.pure {α : Type} {P : JSt → Prop} {Q : α → JSt → Prop} (a : α) (h : ∀ σ, P σ → Q a σ) :
    JM' f P (pure a : StateT S ProbComp α) (pure a : SO α) Q := fun σ hP => by
  simp only [YM_pure, StateT.run_pure, map_pure]; exact ⟨DEq.refl _, by simpa using h σ hP⟩

private theorem JM.mono {α : Type} {P P' : JSt → Prop} {Q Q' : α → JSt → Prop} {x : StateT S ProbComp α} {y : SO α}
    (hj : JM' f P x y Q) (hP : ∀ σ, P' σ → P σ) (hQ : ∀ a σ, Q a σ → Q' a σ) : JM' f P' x y Q' :=
  fun σ h => ⟨(hj σ (hP σ h)).1, fun r hr => hQ _ _ ((hj σ (hP σ h)).2 r hr)⟩

private theorem JM.ofExact {α : Type} {P : JSt → Prop} {Q : α → JSt → Prop} {x : StateT S ProbComp α} {y : SO α}
    (h : ∀ σ, P σ → JM' f (· = σ) x y Q) : JM' f P x y Q := fun σ hP => h σ hP σ rfl

private theorem JM.ite {α : Type} {P : JSt → Prop} {Q : α → JSt → Prop}
    (c : Prop) {d₁ d₂ : Decidable c} {a₁ b₁ : StateT S ProbComp α} {a₂ b₂ : SO α}
    (h₁ : c → JM' f P a₁ a₂ Q) (h₂ : ¬c → JM' f P b₁ b₂ Q) : JM' f P (@ite _ c d₁ a₁ b₁) (@ite _ c d₂ a₂ b₂) Q := by
  by_cases hc : c <;> simp only [hc, ite_true, ite_false]; exacts [h₁ hc, h₂ hc]

private theorem JM.simulateQ {ι : Type} {spec : OracleSpec ι} {I : JSt → Prop}
    {implL : QueryImpl spec (StateT S ProbComp)} {implR : QueryImpl spec SO}
    (himpl : ∀ t, JM' f I (implL t) (implR t) fun _ => I) {α : Type} (oa : OracleComp spec α) :
    JM' f I (simulateQ implL oa) (simulateQ implR oa) fun _ => I := by
  induction oa using OracleComp.inductionOn with
  | pure a => simpa only [simulateQ_pure] using JM.pure (ideal := ideal) (ae := ae) (f := f) (P := I) (Q := fun _ => I) a fun _ h => h
  | query_bind t _ ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
    exact JM.bind (himpl t) ih

end JMCombinators

section JMOnHSt

variable {ideal ae} {f : HSt CK MK AD M C × (ℕ → IndexedOtccaState MK AD C) → HSt CK MK AD M C}

private theorem JM.readEq {α : Type} {P : JSt → Prop} {Q : α → JSt → Prop} {g : HS → SP α} {h : HS → SO α}
    (hf : ∀ σ, P σ → (f σ).1 = σ.1.1) (hgh : ∀ st, JM' f P (g st) (h st) Q) :
    JM' f P (getH >>= g) (getH >>= h) Q := fun σ hP => by
  rw [YM_bind, YM_getH, pure_bind, StateT.run_bind, getH_run, pure_bind, hf σ hP]; exact hgh σ.1.1 σ hP

private theorem JM.modify {P : JSt → Prop} {Q : Unit → JSt → Prop} (gL gR : HS → HS)
    (hf : ∀ σ, P σ → f ((gR σ.1.1, σ.1.2), σ.2) = (gL (f σ).1, (f σ).2))
    (hQ : ∀ σ, P σ → Q () ((gR σ.1.1, σ.1.2), σ.2)) : JM' f P (modifyH gL : SP Unit) (modifyH gR : SO Unit) Q := fun σ hP => by
  simp only [YM_modifyH, modifyH_run, map_pure, hf σ hP]; exact ⟨DEq.refl _, by simpa using hQ σ hP⟩

private theorem JM.sample {α : Type} {P : JSt → Prop} {Q : α → JSt → Prop}
    (p : ProbComp α) (hQ : ∀ σ a, P σ → Q a σ) : JM' f P (sampleH p : SP α) (sampleH p : SO α) Q := fun σ hP => by
  simp only [YM_sampleH, sampleH_run, Functor.map_map]
  refine ⟨DEq.refl _, fun r hr => ?_⟩; rw [support_map] at hr; obtain ⟨a, -, rfl⟩ := hr; exact hQ σ a hP

end JMOnHSt

/-! ### Multi-slot ideal world (`b = true`) -/

private theorem kind_hp_cases (N t : ℕ) (la : Bool) (st : HS) (i : ℕ) :
    kind (hp N t la) noOps st i = if i ≤ t ∧ st.isCompromised i = false then .ideal else .real := by
  simp [kind, hp, Bool.and_eq_true]

private theorem multiKind_cases {m : Type → Type} (N : ℕ) (o : SpecialOps AD M C m) (st : HS) (i : ℕ) :
    multiKind 0 N (some o) st i =
      if st.isCompromised i = true then .real else if i = 0 then .ideal else if i ≤ N then .special else .real := by
  unfold multiKind
  by_cases h0 : i = 0
  · subst h0; by_cases hc : st.isCompromised 0 = true <;> simp [hc]
  · by_cases hc : st.isCompromised i = true <;> by_cases hN : i ≤ N <;>
      simp [hc, h0, hN, show ¬ i ≤ 0 by omega]

private def IdIM (σ : JSt) : Prop := ∀ i, (σ.2 i).b = true

private theorem jm_impl_ideal (N : ℕ) (la : Bool) (t : GameDom) :
    JM' Prod.fst IdIM (implWith ideal ae G maxSkip (hp N N la) (DG G) noOps t)
      (multiImplWith ideal ae G maxSkip (hp N 0 la) N (DG G) otOps t) fun _ => IdIM := by
  have hpure : ∀ {α} (a : α), JM' Prod.fst IdIM (pure a : SP α) (pure a : SO α) fun _ => IdIM :=
    fun a => JM.pure a fun _ h => h
  have hsam : ∀ {α} (p : ProbComp α), JM' Prod.fst IdIM (sampleH p : SP α) (sampleH p : SO α) fun _ => IdIM :=
    fun p => JM.sample p fun _ _ h => h
  have hgenStep : JM' Prod.fst IdIM (genStep G (hp N N la) (DG G) : SP Unit)
      (genStep G (hp N 0 la) (DG G) : SO Unit) fun _ => IdIM := by
    rintro ⟨⟨h, sl⟩, σ⟩ hb
    cases sl with
    | seed _ => simp [YM, genStep]; exact ⟨DEq.refl _, hb⟩
    | mat pos _ =>
      by_cases hlt : h.keys.length < pos <;>
        simp [YM, genStep, hlt, QueryImpl.simulateQ_add_liftM_left, simulateQ_liftTarget, slotLift] <;>
        exact ⟨DEq.refl _, by intros; subst_vars; exact hb⟩
    | unknown =>
      by_cases hlt : h.keys.length < N <;>
        simp [YM, genStep, hp, hlt, QueryImpl.simulateQ_add_liftM_left, simulateQ_liftTarget, slotLift] <;>
        exact ⟨DEq.refl _, by intros; subst_vars; exact hb⟩
  have hupd_b : ∀ (σ : ℕ → OSt) (i : ℕ) (x : OSt), (∀ j, (σ j).b = true) → x.b = true →
      ∀ j, (Function.update σ i x j).b = true := by
    intro σ i x hb hx j; by_cases hj : j = i; · subst hj; simp [hx]
    · simp [Function.update_of_ne hj]; exact hb j
  have henc_ot : ∀ (h : ℕ × AD) (msg : M),
      JM' Prod.fst IdIM (sampleH (ideal h) : SP C) (liftM ((otOpsWith ideal).enc h msg) : SO C) fun _ => IdIM := by
    rintro h msg ⟨s, σ⟩ hb; have hbi : (σ h.1).b = true := hb h.1; rw [YM_lift]
    rcases hslot : σ h.1 with ⟨key, b, chal⟩; rw [hslot] at hbi; dsimp only at hbi; subst hbi
    cases chal <;>
      simp [otOpsWith, slotLift, slotLiftOtcca, otImpl, hslot, AEADScheme.otccaEncryptAdIdeal,
        QueryImpl.simulateQ_add_liftM_left, simulateQ_liftTarget] <;>
      exact ⟨DEq.refl _, fun _ _ => hupd_b σ h.1 _ hb rfl⟩
  have hdec_ot : ∀ (h : ℕ × AD) (e : C),
      JM' Prod.fst IdIM (pure none : SP (Option M)) (liftM ((otOpsWith ideal).dec h e) : SO (Option M)) fun _ => IdIM := by
    rintro h e ⟨s, σ⟩ hb; have hbi : (σ h.1).b = true := hb h.1
    simp [YM_lift, otOpsWith, slotLift, slotLiftOtcca, otImpl, AEADScheme.otccaDecrypt, hbi]; exact ⟨DEq.refl _, hb⟩
  have hrel : HImplRel (opsWith ideal ae G (hp N N la) (DG G) noOps)
      (opsMulti ideal ae G (hp N 0 la) N (DG G) otOps) (fun x y => JM' Prod.fst IdIM x y fun _ => IdIM) :=
    { hla := rfl, hpure := hpure, hbind := JM.bind, hgetBind := JM.readEq fun _ _ => rfl,
      hmod := fun g _ => JM.modify g g (fun _ _ => rfl) fun _ h => h, hcoin := fun _ => hsam _,
      hgen := fun i => JM.readEq (fun _ _ => rfl) fun st => by
        induction (i - st.keys.length) with | zero => exact hpure () | succ _ ih => exact JM.bind hgenStep fun _ => ih,
      hsk := by
        unfold opsWith opsMulti senderKey; refine JM.readEq (fun _ _ => rfl) fun _ => ?_; split; · exact hpure _
        rintro ⟨⟨_, sl⟩, _⟩ hb
        cases sl <;> simp [YM, reveal, QueryImpl.simulateQ_add_liftM_left, simulateQ_liftTarget, slotLift] <;>
          exact ⟨DEq.refl _, by intros; subst_vars; exact hb⟩
      henc := fun i a msg => by
        unfold opsWith opsMulti encIdxWith multiEncIdxWith
        refine JM.readEq (fun _ _ => rfl) fun st => ?_
        rw [kind_hp_cases]; simp only [hp, Option.getD_some, multiKind_cases]
        by_cases hc : st.isCompromised i = true
        · simp only [hc, eq_self, Bool.true_eq_false, and_false, ↓reduceIte]
          cases st.keys[i - 1]? <;> [exact hsam _; exact hpure _]
        · simp only [Bool.not_eq_true] at hc
          by_cases hiN : i ≤ N
          · by_cases hi0 : i = 0
            · subst hi0; simp only [hc, eq_self, Nat.zero_le, Bool.false_eq_true, and_self, ↓reduceIte]; exact hsam _
            · simp only [hc, hiN, hi0, eq_self, Bool.false_eq_true, and_self, ↓reduceIte]; exact henc_ot (i, a) msg
          · have hi0 : i ≠ 0 := by omega
            simp only [hc, hiN, hi0, eq_self, Bool.false_eq_true, false_and, ↓reduceIte]
            cases st.keys[i - 1]? <;> [exact hsam _; exact hpure _]
      hdec := fun hint i a e => by
        cases hint with | some _ => exact hpure _ | none =>
          unfold opsWith opsMulti decIdx multiDecIdx
          refine JM.readEq (fun _ _ => rfl) fun st => ?_
          rw [kind_hp_cases]; simp only [hp, Option.getD_some, multiKind_cases]
          by_cases hc : st.isCompromised i = true
          · simp only [hc, eq_self, Bool.true_eq_false, and_false, ↓reduceIte]; exact hpure _
          · simp only [Bool.not_eq_true] at hc
            by_cases hiN : i ≤ N
            · by_cases hi0 : i = 0
              · subst hi0; simp only [hc, eq_self, Nat.zero_le, Bool.false_eq_true, and_self, ↓reduceIte]; exact hpure _
              · simp only [hc, hiN, hi0, eq_self, Bool.false_eq_true, and_self, ↓reduceIte]; exact hdec_ot (i, a) e
            · have hi0 : i ≠ 0 := by omega
              simp only [hc, hiN, hi0, eq_self, Bool.false_eq_true, false_and, ↓reduceIte]; exact hpure _ }
  rw [implWith_eq_mkImpl, multiImplWith_eq_mkImpl]; exact hrel.mkImpl G maxSkip t

theorem multiOtBranch_true_eq_hybA_out (F : Bool → HS → Bool) (N : ℕ) (la : Bool)
    (A : RatchetAdversary CK MK AD M C) :
    𝒟[multiOtBranch ideal ae true N ((do
        let b ← (liftM ($ᵗ Bool : ProbComp Bool) : OracleComp (IndexedOtccaSpec AD M C) Bool)
        let z ← (simulateQ (multiImplWith ideal ae G maxSkip (hp N 0 la) N (DG G) otOps) A).run (hInit b .unknown)
        pure (F z.1 z.2.1)) : OracleComp (IndexedOtccaSpec AD M C) Bool)] =
      𝒟[($ᵗ Bool : ProbComp Bool) >>= fun b =>
        (simulateQ (implWith ideal ae G maxSkip (hp N N la) (DG G) noOps) A).run (hInit b .unknown) >>=
          fun z => pure (F z.1 z.2.1)] := by
  refine DEq.evalDist_eq ?_; unfold multiOtBranch
  simp only [simulateQ_bind, simulateQ_pure, slotLift, QueryImpl.simulateQ_add_liftM_left,
    simulateQ_liftTarget, StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_pure,
    bind_assoc, map_eq_bind_pure_comp, Function.comp_apply, pure_bind]
  have hsim : ∀ (K₀ : MK) (ks : List MK) (b : Bool),
      DEq ((simulateQ (slotLift (otImpl ideal ae))
          ((simulateQ (multiImplWith ideal ae G maxSkip (hp N 0 la) N (DG G) otOps) A).run (hInit b .unknown))).run
            (initOStM true K₀ ks) >>= fun x => pure (F x.1.1 x.1.2.1))
        ((simulateQ (implWith ideal ae G maxSkip (hp N N la) (DG G) noOps) A).run (hInit b .unknown) >>=
          fun z => pure (F z.1 z.2.1)) := fun K₀ ks b => by
    have hJ := (JM.simulateQ (jm_impl_ideal ideal ae G maxSkip N la) A
      (hInit b .unknown, initOStM true K₀ ks) (fun _ => rfl)).1
    simpa only [YM, Functor.map_map, map_eq_bind_pure_comp, Function.comp_def, Function.comp_apply,
      bind_assoc, pure_bind] using DEq.map hJ.symm (fun z => F z.1 z.2.1)
  refine (DEq.bind_right _ fun K₀ => DEq.bind_right _ fun ks =>
    DEq.bind_right _ fun b => hsim K₀ ks b).trans ((DEq.bind_const _ _).trans (DEq.bind_const _ _))

/-- Running `multiSlotOtccaReduction` against the multi-slot OT-CCA ideal world (`b = true`) matches `hybridA ideal ae G maxSkip N la A`. -/
theorem multiOtBranch_true_eq_hybAWith (N : ℕ) (la : Bool) (A : RatchetAdversary CK MK AD M C) :
    𝒟[multiOtBranch ideal ae true N (multiSlotOtccaReduction ideal ae G maxSkip N la A)] =
      𝒟[hybridA ideal ae G maxSkip N la A] :=
  multiOtBranch_true_eq_hybA_out ideal ae G maxSkip (fun a h => if la then h.lf else (h.b == a || h.win)) N la A

/-! ### Lazy-to-eager message-key sampling -/

private def liftK {α : Type} (x : SP α) : SPK α :=
  StateT.mk fun s => (fun z => (z.1, (z.2, s.2))) <$> x.run s.1

private def keysFill (N : ℕ) (hst : St) : Option (List MK) → ProbComp (Option (List MK))
  | none => match hst.2 with | .unknown => some <$> sampleKeys (N - hst.1.keys.length) | _ => pure none
  | some ks => match hst.2 with | .unknown => pure (some ks) | _ => pure none

private theorem idem_keysFill (N : ℕ) : Idem (keysFill (CK := CK) (MK := MK) (AD := AD) (M := M) (C := C) N) := by
  rintro ⟨h, sl⟩ opt; cases opt <;> cases sl <;>
    simp [keysFill, pure_bind, map_eq_bind_pure_comp, bind_assoc] <;> exact DEq.refl _

private theorem comm_getHK (N : ℕ) : Comm (keysFill N) (liftK (getH : SP HS)) := by
  rintro ⟨⟨h, sl⟩, opt⟩
  simp only [fillSt, fillOut, liftK, getH_run, StateT.run_mk, map_eq_bind_pure_comp, Function.comp_apply, bind_assoc, pure_bind]
  simpa only [bind_assoc] using DEq.bind_left (idem_keysFill N (h, sl) opt) fun opt' => pure (h, (h, sl), opt')

private theorem comm_sampleHK (N : ℕ) {α : Type} (p : ProbComp α) : Comm (keysFill N) (liftK (sampleH p : SP α)) := by
  rintro ⟨⟨h, sl⟩, opt⟩
  simp only [fillSt, fillOut, liftK, sampleH, StateT.run_monadLift, monadLift_self, StateT.run_mk,
    map_eq_bind_pure_comp, Function.comp_apply, bind_assoc, pure_bind]
  refine (DEq.swap (keysFill N (h, sl) opt) p _).trans (DEq.bind_right p fun a => ?_)
  simpa only [bind_assoc] using DEq.bind_left (idem_keysFill N (h, sl) opt) fun opt₂ => pure (a, (h, sl), opt₂)

private theorem comm_modifyHK (N : ℕ) (g : HS → HS) (hg : ∀ h, (g h).keys = h.keys) :
    Comm (keysFill N) (liftK (modifyH g : SP Unit)) := by
  rintro ⟨⟨h, sl⟩, opt⟩
  have hkf : ∀ opt', keysFill N (g h, sl) opt' = keysFill N (h, sl) opt' := fun opt' => by
    cases opt' <;> cases sl <;> simp [keysFill, hg h]
  simp only [fillSt, fillOut, liftK, modifyH_run, StateT.run_mk, map_eq_bind_pure_comp,
    Function.comp_apply, bind_assoc, pure_bind, hkf]
  simpa only [bind_assoc] using DEq.bind_left (idem_keysFill N (h, sl) opt) fun opt' => pure ((), (g h, sl), opt')

private def genStepK (P : Params) (D : ℕ → ProbComp (CK × MK)) : SPK Unit :=
  StateT.mk fun ⟨⟨h, sl⟩, opt⟩ =>
    match sl with
    | .seed w => pure ((), (({ h with keys := h.keys ++ [((G h.keys.length).gen w).2] }, .seed ((G h.keys.length).gen w).1), none))
    | .mat pos mt =>
      if h.keys.length < pos then do let K ← ($ᵗ MK : ProbComp MK); pure ((), (({ h with keys := h.keys ++ [K] }, .mat pos mt), none))
      else pure ((), (({ h with keys := h.keys ++ [mt.2] }, .seed mt.1), none))
    | .unknown =>
      if h.keys.length < P.j then
        match opt with
        | some (K :: ks) => pure ((), (({ h with keys := h.keys ++ [K] }, .unknown), some ks))
        | some [] => do let K ← ($ᵗ MK : ProbComp MK); pure ((), (({ h with keys := h.keys ++ [K] }, .unknown), some []))
        | none => do let K ← ($ᵗ MK : ProbComp MK); pure ((), (({ h with keys := h.keys ++ [K] }, .unknown), none))
      else do let mt ← D h.keys.length; pure ((), (({ h with keys := h.keys ++ [mt.2] }, .seed mt.1), none))

private def genNK (P : Params) (D : ℕ → ProbComp (CK × MK)) : ℕ → SPK Unit
  | 0 => pure () | n + 1 => do genStepK G P D; genNK P D n

private def genUpToK (P : Params) (D : ℕ → ProbComp (CK × MK)) (i : ℕ) : SPK Unit := do
  let st ← liftK getH; genNK G P D (i - st.keys.length)

private def revealK : SPK CK :=
  StateT.mk fun ⟨s, _⟩ => (fun z => (z.1, (z.2, none))) <$> (reveal : SP CK).run s

private def senderKeyK : SPK CK := do
  let st ← liftK getH
  match st.senderCorruptedAt, st.corrKey with
  | some c, some w => pure (chainFrom G c w (st.lastSentIdx - c)) | _, _ => revealK

private def opsK (P : Params) (D : ℕ → ProbComp (CK × MK))
    (ops : Option (SpecialOps AD M C ProbComp)) : HImplOps CK MK AD M C SPK where
  get := liftK getH; mod := fun g => liftK (modifyH g)
  coin := fun n => liftK ((QueryImpl.ofLift unifSpec ProbComp).liftTarget SP n)
  gen := genUpToK G P D; sk := senderKeyK G
  enc := fun i a msg => liftK (encIdxWith ideal ae P ops i a msg)
  dec := fun hint i a e => liftK (decIdx ae P ops hint i a e); la := P.la

private def implWithK (P : Params) (D : ℕ → ProbComp (CK × MK)) (ops : Option (SpecialOps AD M C ProbComp)) :
    QueryImpl (unifSpec + spec (RatchetSenderState CK) (RatchetReceiverState CK MK) AD M (ℕ × C)) SPK :=
  mkImpl G maxSkip (opsK ideal ae G P D ops)

private theorem liftK_pure {α : Type} (a : α) : liftK (pure a : SP α) = pure a := by ext ⟨_, _⟩; simp [liftK]

private theorem liftK_bind {α β : Type} (x : SP α) (k : α → SP β) :
    liftK (x >>= k) = liftK x >>= fun a => liftK (k a) := by
  ext ⟨_, _⟩; simp [liftK, StateT.run_bind, map_eq_bind_pure_comp, bind_assoc, pure_bind]

private theorem comm_implWithK (P : Params) (D : ℕ → ProbComp (CK × MK)) (t : GameDom) :
    Comm (keysFill P.j) (implWithK ideal ae G maxSkip P D noOps t) := by
  have hpure : ∀ {α} (a : α), Comm (keysFill P.j) (pure a : SPK α) := Comm.pure (idem_keysFill P.j)
  have hstep : Comm (keysFill P.j) (genStepK G P D : SPK Unit) := by
    rintro ⟨⟨h, sl⟩, opt⟩; cases sl with
    | seed _ => cases opt <;> simp [fillSt, fillOut, keysFill, genStepK, map_eq_bind_pure_comp, bind_assoc, pure_bind] <;> exact DEq.refl _
    | mat pos _ => by_cases hlt : h.keys.length < pos <;> cases opt <;>
        simp [fillSt, fillOut, keysFill, genStepK, hlt, map_eq_bind_pure_comp, bind_assoc, pure_bind] <;> exact DEq.refl _
    | unknown =>
      by_cases hlt : h.keys.length < P.j
      · cases opt with
        | none =>
          have hsub : P.j - h.keys.length = (P.j - (h.keys.length + 1)) + 1 := by omega
          simp [fillSt, fillOut, keysFill, genStepK, hlt, hsub, sampleKeys, map_eq_bind_pure_comp, bind_assoc, pure_bind]; exact DEq.refl _
        | some ks => cases ks <;> simp [fillSt, fillOut, keysFill, genStepK, hlt, map_eq_bind_pure_comp, bind_assoc, pure_bind] <;> exact DEq.refl _
      · have hsub : P.j - h.keys.length = 0 := by omega
        cases opt <;> simp [fillSt, fillOut, keysFill, genStepK, hlt, hsub, sampleKeys, map_eq_bind_pure_comp, bind_assoc, pure_bind] <;> exact DEq.refl _
  have hrel : HImplRel (opsK ideal ae G P D noOps) (opsK ideal ae G P D noOps) (fun x _ => Comm (keysFill P.j) x) :=
    { hla := rfl, hpure := hpure, hbind := fun hm hk => Comm.bind hm hk, hgetBind := Comm.bind (comm_getHK P.j),
      hmod := comm_modifyHK P.j, hcoin := fun _ => comm_sampleHK P.j _,
      hgen := fun i => Comm.bind (comm_getHK P.j) fun st => by
        induction (i - st.keys.length) with | zero => exact hpure () | succ _ ih => exact Comm.bind hstep fun _ => ih,
      hsk := by
        unfold opsK senderKeyK; refine Comm.bind (comm_getHK P.j) fun _ => ?_; split; · exact hpure _
        rintro ⟨_, _⟩; simp only [fillSt, revealK, StateT.run_mk, map_eq_bind_pure_comp, Function.comp_apply, bind_assoc, pure_bind]
        exact DEq.bind_const _ _
      henc := fun i a msg => by
        unfold opsK encIdxWith; change Comm _ (liftK (getH >>= _)); rw [liftK_bind]
        refine Comm.bind (comm_getHK P.j) fun _ => ?_; split
        · exact comm_sampleHK P.j _
        · next h => cases h
        · split; · rw [liftK_pure]; exact hpure _
          exact comm_sampleHK P.j _
      hdec := fun hint i a e => by
        cases hint with
        | some _ => dsimp only [opsK, decIdx]; rw [liftK_pure]; exact hpure _
        | none =>
          dsimp only [opsK, decIdx]; change Comm _ (liftK (getH >>= _)); rw [liftK_bind]
          refine Comm.bind (comm_getHK P.j) fun _ => ?_; split
          · rw [liftK_pure]; exact hpure _
          · next h => cases h
          · rw [liftK_pure]; exact hpure _ }
  exact hrel.mkImpl G maxSkip t

private def EqNone {α : Type} (x : SP α) (y : SPK α) : Prop := ∀ s, y.run (s, none) = (liftK x).run (s, none)

private theorem EqNone.bind {α β : Type} {x : SP α} {y : SPK α} {f : α → SP β} {g : α → SPK β}
    (hx : EqNone x y) (hf : ∀ a, EqNone (f a) (g a)) : EqNone (x >>= f) (y >>= g) := fun s => by
  simp only [StateT.run_bind, hx s, liftK, StateT.run_mk, map_eq_bind_pure_comp, Function.comp_apply, bind_assoc, pure_bind]
  congr 1; ext z; simpa only [liftK, StateT.run_mk, map_eq_bind_pure_comp] using hf z.1 z.2

private theorem EqNone.simulateQ {ι : Type} {ospec : OracleSpec ι} {α : Type}
    {impl : QueryImpl ospec SP} {implK : QueryImpl ospec SPK}
    (himpl : ∀ t, EqNone (impl t) (implK t)) (oa : OracleComp ospec α) :
    EqNone (simulateQ impl oa) (simulateQ implK oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact fun _ => rfl
  | query_bind t _ ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
    exact EqNone.bind (himpl t) ih

private theorem eqNone_implWithK (P : Params) (D : ℕ → ProbComp (CK × MK))
    (ops : Option (SpecialOps AD M C ProbComp)) (t : GameDom) :
    EqNone (implWith ideal ae G maxSkip P D ops t) (implWithK ideal ae G maxSkip P D ops t) := by
  have hstep : EqNone (genStep G P D : SP Unit) (genStepK G P D : SPK Unit) := fun ⟨h, sl⟩ => by
    cases sl with
    | seed _ => rfl
    | mat pos _ => by_cases hlt : h.keys.length < pos <;> simp [genStepK, liftK, genStep, hlt, map_eq_bind_pure_comp, bind_assoc, pure_bind]
    | unknown => by_cases hlt : h.keys.length < P.j <;> simp [genStepK, liftK, genStep, hlt, map_eq_bind_pure_comp, bind_assoc, pure_bind]
  have hrel : HImplRel (opsWith ideal ae G P D ops) (opsK ideal ae G P D ops) EqNone :=
    { hla := rfl, hpure := fun _ _ => rfl, hbind := EqNone.bind, hgetBind := EqNone.bind fun _ => rfl,
      hmod := fun _ _ _ => rfl, hcoin := fun _ _ => rfl,
      hgen := fun i => EqNone.bind (fun _ => rfl) fun st => by
        induction (i - st.keys.length) with | zero => exact fun _ => rfl | succ _ ih => exact EqNone.bind hstep fun _ => ih,
      hsk := by
        unfold opsWith opsK senderKey senderKeyK; refine EqNone.bind (fun _ => rfl) fun st => ?_
        cases st.senderCorruptedAt <;> cases st.corrKey <;> exact fun _ => rfl
      henc := fun _ _ _ _ => rfl, hdec := fun _ _ _ _ _ => rfl }
  rw [implWith_eq_mkImpl]; exact hrel.mkImpl G maxSkip t

private theorem eagerKeys_deq_hRun_out (F : Bool → HS → Bool) (N : ℕ) (la : Bool)
    (A : RatchetAdversary CK MK AD M C) :
    DEq (do let ks ← sampleKeys N; let b ← $ᵗ Bool
            let z ← (simulateQ (implWithK ideal ae G maxSkip (hp N 0 la) (DG G) noOps) A).run (hInit b .unknown, some ks)
            pure (F z.1 z.2.1.1))
      (($ᵗ Bool : ProbComp Bool) >>= fun b =>
        (simulateQ (implWith ideal ae G maxSkip (hp N 0 la) (DG G) noOps) A).run (hInit b .unknown) >>= fun z => pure (F z.1 z.2.1)) := by
  refine (DEq.swap (sampleKeys N) ($ᵗ Bool) _).trans (DEq.bind_right ($ᵗ Bool) fun b => ?_)
  have hcomm := Comm.simulateQ (idem_keysFill N) (comm_implWithK ideal ae G maxSkip (hp N 0 la) (DG G)) A (hInit b .unknown, none)
  have hchain := ((Lazy.map_fillOut (fill := keysFill N) (fun a h => F a h.1) _).symm.trans
    (DEq.map hcomm (fun a => F a.1 a.2.1.1))).trans (Lazy.map_fillOut (fill := keysFill N) (fun a h => F a h.1) _)
  have heq := EqNone.simulateQ (eqNone_implWithK ideal ae G maxSkip (hp N 0 la) (DG G) noOps) A (hInit b .unknown)
  have hfillInit : fillSt (keysFill N) (hInit (CK := CK) (MK := MK) (AD := AD) (M := M) (C := C) b .unknown, none) =
      (fun ks => (hInit b .unknown, some ks)) <$> sampleKeys N := by simp [fillSt, keysFill, hInit, Functor.map_map]
  rw [hfillInit, heq] at hchain
  simpa only [liftK, StateT.run_mk, map_eq_bind_pure_comp, Function.comp_def, Function.comp_apply, bind_assoc, pure_bind] using hchain

/-! ### Multi-slot real world (`b = false`) -/

section JMOnHStK

variable {ideal ae} {f : HSt CK MK AD M C × (ℕ → IndexedOtccaState MK AD C) → HSt CK MK AD M C × Option (List MK)}

private theorem JM.readK {α : Type} {P : JSt → Prop} {Q : α → JSt → Prop} {g : HS → SPK α} {h : HS → SO α}
    (hgh : ∀ σ, P σ → JM' f (· = σ) (g (f σ).1.1) (h σ.1.1) Q) : JM' f P (liftK getH >>= g) (getH >>= h) Q := fun σ hP => by
  simp only [YM_bind, YM_getH, pure_bind, StateT.run_bind, liftK, StateT.run_mk, getH_run, map_pure]
  exact hgh σ hP σ rfl

private theorem JM.modifyK {P : JSt → Prop} {Q : Unit → JSt → Prop} (gL gR : HS → HS)
    (hf : ∀ σ, P σ → f ((gR σ.1.1, σ.1.2), σ.2) = ((gL (f σ).1.1, (f σ).1.2), (f σ).2))
    (hQ : ∀ σ, P σ → Q () ((gR σ.1.1, σ.1.2), σ.2)) : JM' f P (liftK (modifyH gL) : SPK Unit) (modifyH gR : SO Unit) Q := fun σ hP => by
  simp only [YM_modifyH, liftK, StateT.run_mk, modifyH_run, map_pure, hf σ hP]; exact ⟨DEq.refl _, by simpa using hQ σ hP⟩

private theorem JM.sampleK {α : Type} {P : JSt → Prop} {Q : α → JSt → Prop}
    (p : ProbComp α) (hQ : ∀ σ a, P σ → Q a σ) : JM' f P (liftK (sampleH p) : SPK α) (sampleH p : SO α) Q := fun σ hP => by
  simp only [YM_sampleH, liftK, StateT.run_mk, sampleH_run, Functor.map_map]
  refine ⟨DEq.refl _, fun r hr => ?_⟩; rw [support_map] at hr; obtain ⟨a, -, rfl⟩ := hr; exact hQ σ a hP

end JMOnHStK

private def fixKeysAux (N : ℕ) (σ : ℕ → OSt) (cmp : ℕ → Bool) (ks : List MK) : List MK :=
  (List.range ks.length).map fun k =>
    match ks[k]? with | some K => if k < N && !cmp (k + 1) then (σ (k + 1)).key else K | none => (σ 0).key

private def fixHM (N : ℕ) (σ : ℕ → OSt) (h : HS) : HS := { h with keys := fixKeysAux N σ h.isCompromised h.keys }

private def remKeys (N : ℕ) (σ : ℕ → OSt) (len : ℕ) : List MK := ((List.range N).drop len).map fun k => (σ (k + 1)).key

private def fRM (N : ℕ) (σ : JSt) : HStK :=
  ((fixHM N σ.2 σ.1.1, σ.1.2), match σ.1.2 with | .unknown => some (remKeys N σ.2 σ.1.1.keys.length) | _ => none)

section ProjM

variable {N : ℕ} (σ : ℕ → IndexedOtccaState MK AD C) (h : HState CK MK AD M C)

@[simp] private theorem fixHM_length : (fixHM N σ h).keys.length = h.keys.length := by simp [fixHM, fixKeysAux]

private theorem fixKeysAux_getElem? (cmp : ℕ → Bool) (ks : List MK) (i : ℕ) :
    (fixKeysAux N σ cmp ks)[i]? = ks[i]?.map fun K => if i < N && !cmp (i + 1) then (σ (i + 1)).key else K := by
  simp only [fixKeysAux, List.getElem?_map, List.getElem?_range]
  by_cases hi : i < ks.length
  · simp [hi, List.getElem?_eq_getElem hi]
  · simp [hi, List.getElem?_eq_none (Nat.le_of_not_lt hi)]

private theorem fixHM_getElem?_of (i : ℕ) (hi : ¬ i < N ∨ h.isCompromised (i + 1) = true) :
    (fixHM N σ h).keys[i]? = h.keys[i]? := by
  simp only [fixHM, fixKeysAux_getElem?]; rcases hi with hi | hi <;> simp [hi]

private theorem fixHM_getElem?_self (i : ℕ) (hiN : i < N) (hl : i < h.keys.length)
    (hc : h.isCompromised (i + 1) = false) : (fixHM N σ h).keys[i]? = some (σ (i + 1)).key := by
  simp [fixHM, fixKeysAux_getElem?, List.getElem?_eq_getElem hl, hiN, hc]

private theorem fRM_key_congr {s : St} {σ' : ℕ → OSt} (hkey : ∀ i, (σ' i).key = (σ i).key) :
    fRM N (s, σ') = fRM N (s, σ) := by
  have h1 : fixHM N σ' s.1 = fixHM N σ s.1 := by
    simp only [fixHM]; congr 1; apply List.ext_getElem?; intro i; simp [fixKeysAux_getElem?, hkey]
  have h2 : remKeys N σ' s.1.keys.length = remKeys N σ s.1.keys.length := by
    unfold remKeys; congr 1; ext k; exact hkey (k + 1)
  simp only [fRM, h1, h2]

private theorem fixHM_upd' (g : HS → HS) (hk : ∀ h', (g h').keys = h'.keys)
    (hfc : ∀ k < N, k < h.keys.length → (g h).isCompromised (k + 1) = h.isCompromised (k + 1))
    (hg : ∀ ks, g { h with keys := ks } = { g h with keys := ks }) : fixHM N σ (g h) = g (fixHM N σ h) := by
  have hkeys : fixKeysAux N σ (g h).isCompromised (g h).keys = fixKeysAux N σ h.isCompromised h.keys := by
    apply List.ext_getElem?; intro i; simp only [fixKeysAux_getElem?, hk]
    cases hi : h.keys[i]? with
    | none => rfl
    | some _ =>
      have hlt := (List.getElem?_eq_some_iff.1 hi).1
      by_cases hiN : i < N
      · simp [hi, hiN, hfc i hiN hlt]
      · simp [hi, hiN]
  unfold fixHM; rw [hg (fixKeysAux N σ h.isCompromised h.keys), hkeys]

private theorem fixHM_app (y : MK) :
    fixHM N σ { h with keys := h.keys ++ [y] } =
      { fixHM N σ h with keys := (fixHM N σ h).keys ++
        [if h.keys.length < N && !h.isCompromised (h.keys.length + 1) then (σ (h.keys.length + 1)).key else y] } := by
  unfold fixHM; dsimp only; congr 1; apply List.ext_getElem?; intro i
  have hlen : (fixKeysAux N σ h.isCompromised h.keys).length = h.keys.length := by simp [fixKeysAux]
  simp only [fixKeysAux_getElem?]
  by_cases hi : i < h.keys.length
  · rw [List.getElem?_append_left hi, List.getElem?_append_left (hlen ▸ hi), fixKeysAux_getElem?]; rfl
  · by_cases heq : i = h.keys.length
    · subst heq; rw [List.getElem?_append_right le_rfl, List.getElem?_append_right hlen.le]
      simp [Nat.sub_self, hlen, HState.isCompromised]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp [hlen]; omega), Option.map_none]

private theorem remKeys_lt {len : ℕ} (hlt : len < N) :
    remKeys N σ len = (σ (len + 1)).key :: remKeys N σ (len + 1) := by
  unfold remKeys; rw [List.drop_eq_getElem_cons (by simp [hlt])]; simp

private theorem remKeys_ge {len : ℕ} (hge : ¬ len < N) : remKeys N σ len = [] := by
  simp [remKeys, Nat.le_of_not_lt hge]

private theorem remKeys_init (K₀ : MK) (ks : List MK) :
    remKeys ks.length (initOStM (AD := AD) (C := C) false K₀ ks) 0 = ks := by
  apply List.ext_getElem?; intro i
  simp only [remKeys, List.drop_zero, List.getElem?_map, List.getElem?_range]
  by_cases hi : i < ks.length
  · simp [hi, initOStM, List.getElem?_eq_getElem hi]
  · simp [hi, List.getElem?_eq_none (Nat.le_of_not_lt hi)]

end ProjM

section InvM

variable (N : ℕ)

private structure CoreM (σ : JSt) : Prop where
  b : ∀ i, (σ.2 i).b = false
  noMat : ∀ p mt, σ.1.2 ≠ .mat p mt
  unk : σ.1.2 = .unknown → σ.1.1.senderCorruptedAt = none
  skip : ∀ x ∈ σ.1.1.skipped, 1 ≤ x ∧ x ≤ σ.1.1.keys.length
  chalSent : ∀ i, (σ.2 i).chal.isSome → i ≤ σ.1.1.lastSentIdx
  ct : ∀ r ∈ σ.1.1.inTransit, r.ct.1 = r.idx
  chal : ∀ i i0 a e, (σ.2 i).chal = some ((i0, a), e) → i0 = i ∧
    ((∃ r ∈ σ.1.1.inTransit, r.idx = i ∧ r.ad = a ∧ r.ct = (i, e)) ∨ (i ≤ σ.1.1.receiverIdx ∧ i ∉ σ.1.1.skipped))
  seed : ∀ w, σ.1.2 = .seed w → ∀ k < N, σ.1.1.keys.length ≤ k → σ.1.1.isCompromised (k + 1) = true ∨ σ.1.1.ended = true

private def LenInvM (la : Bool) (σ : JSt) : Prop :=
  (σ.1.1.senderCorruptedAt = none → la = false → σ.1.1.keys.length = σ.1.1.lastSentIdx) ∧
    ∀ c, σ.1.1.senderCorruptedAt = some c → c ≤ σ.1.1.keys.length

private def KeyExtM (σ σ' : JSt) : Prop := σ'.2 = σ.2 ∧ σ'.1.1 = { σ.1.1 with keys := σ'.1.1.keys }

variable {N}

private theorem CoreM.app {h : HS} {sl sl' : Slot CK MK} {ot : ℕ → OSt} {y : MK}
    (hc : CoreM N ((h, sl), ot)) (hm : ∀ p mt, sl' ≠ .mat p mt) (hu : sl' = .unknown → h.senderCorruptedAt = none)
    (hs : ∀ w, sl' = .seed w → ∀ k < N, h.keys.length + 1 ≤ k → h.isCompromised (k + 1) = true ∨ h.ended = true) :
    CoreM N (({ h with keys := h.keys ++ [y] }, sl'), ot) where
  b := hc.b; noMat := hm; unk := hu; chalSent := hc.chalSent; ct := hc.ct; chal := hc.chal
  skip x hx := by have := hc.skip x hx; dsimp only at this ⊢; simp only [List.length_append, List.length_singleton]; omega
  seed w e k hk hl := by
    dsimp only at hl ⊢; simp only [List.length_append, List.length_singleton] at hl
    exact hs w e k hk hl

private theorem isCompromised_congr {h h' : HS} (hc : h'.senderCorruptedAt = h.senderCorruptedAt) (i : ℕ) :
    h'.isCompromised i = h.isCompromised i := by
  simp only [HState.isCompromised, hc]

private theorem mem_newSkipped {r i x : ℕ} (hx : x ∈ newSkipped r i) : r < x ∧ x < i := by
  simp only [newSkipped, List.mem_reverse, List.mem_range'_1] at hx; omega

private theorem CoreM.upd {h h' : HS} {sl : Slot CK MK} {ot : ℕ → OSt}
    (hc : CoreM N ((h, sl), ot)) (hk : h'.keys = h.keys := by rfl)
    (hsk : ∀ x ∈ h'.skipped, x ∈ h.skipped ∨ (h.receiverIdx < x ∧ x ≤ h.keys.length) := by exact fun _ hx => Or.inl hx)
    (hls : h'.lastSentIdx = h.lastSentIdx := by rfl) (hri : h.receiverIdx ≤ h'.receiverIdx := by exact le_rfl)
    (hct : ∀ r ∈ h'.inTransit, r ∈ h.inTransit := by exact fun _ hr => hr)
    (hch : ∀ r ∈ h.inTransit, r ∈ h'.inTransit ∨ (r.idx ≤ h'.receiverIdx ∧ r.idx ∉ h'.skipped) := by exact fun _ hr => Or.inl hr)
    (hcor : h'.senderCorruptedAt = h.senderCorruptedAt := by rfl)
    (hen : h.ended = true → h'.ended = true := by exact id) :
    CoreM N ((h', sl), ot) where
  b := hc.b; noMat := hc.noMat
  unk hu := by dsimp only; rw [hcor]; exact hc.unk hu
  seed w e k hk' hl := by
    dsimp only at hl ⊢; rw [isCompromised_congr hcor]; rw [hk] at hl
    exact (hc.seed w e k hk' hl).imp_right hen
  skip x hx := by
    dsimp only at hx ⊢; rw [hk]
    rcases hsk x hx with hx | hx
    · exact hc.skip x hx
    · omega
  chalSent i := by dsimp only; rw [hls]; exact hc.chalSent i
  ct r hr := hc.ct r (hct r hr)
  chal i i0 a e hce := by
    obtain ⟨h0, hr⟩ := hc.chal i i0 a e hce; refine ⟨h0, ?_⟩
    rcases hr with ⟨r, hr, h1, h2, h3⟩ | ⟨h1, h2⟩
    · exact (hch r hr).imp (fun hr' => ⟨r, hr', h1, h2, h3⟩) fun h' => h1 ▸ h'
    · refine Or.inr ⟨le_trans h1 hri, fun hx => ?_⟩
      rcases hsk _ hx with hx | hx
      · exact h2 hx
      · dsimp only at h1; omega

private theorem CoreM.toSeed {h h' : HS} {sl : Slot CK MK} {u : CK} {ot : ℕ → OSt}
    (hc : CoreM N ((h, sl), ot)) (hk : h'.keys = h.keys := by rfl) (hsk : h'.skipped = h.skipped := by rfl)
    (hls : h'.lastSentIdx = h.lastSentIdx := by rfl) (hit : h'.inTransit = h.inTransit := by rfl)
    (hri : h'.receiverIdx = h.receiverIdx := by rfl)
    (hseed : ∀ k < N, h'.keys.length ≤ k → h'.isCompromised (k + 1) = true ∨ h'.ended = true) :
    CoreM N ((h', .seed u), ot) where
  b := hc.b
  noMat _ _ h := by cases h
  unk h := by cases h
  skip x hx := by dsimp only at hx ⊢; rw [hk]; exact hc.skip x (hsk ▸ hx)
  chalSent i := by dsimp only; rw [hls]; exact hc.chalSent i
  ct r hr := hc.ct r (hit ▸ hr)
  chal i i0 a e hce := by
    obtain ⟨h0, hr⟩ := hc.chal i i0 a e hce
    exact ⟨h0, by dsimp only; rw [hit, hri, hsk]; exact hr⟩
  seed _ _ := hseed

private theorem LenInvM.ofEq {la : Bool} {h h' : HS} {sl sl' : Slot CK MK} {ot ot' : ℕ → OSt}
    (hl : LenInvM la ((h, sl), ot)) (hk : h'.keys = h.keys := by rfl)
    (hls : h'.lastSentIdx = h.lastSentIdx := by rfl) (hcor : h'.senderCorruptedAt = h.senderCorruptedAt := by rfl) :
    LenInvM la ((h', sl'), ot') := by unfold LenInvM at hl ⊢; dsimp only at hl ⊢; rw [hk, hls, hcor]; exact hl

end InvM

section OraclesM

variable (N : ℕ) (la : Bool)

private def InvM (σ : JSt) : Prop := CoreM N σ ∧ LenInvM la σ

local notation "JMR" => JM ideal ae (fRM N)

private theorem jmr_genUpTo (i : ℕ) (σ : JSt) (hc : CoreM N σ) (he : σ.1.1.ended = false) :
    JMR (· = σ) (genUpToK G (hp N 0 la) (DG G) i) (genUpTo G (hp N 0 la) (DG G) i)
      fun _ σ' => CoreM N σ' ∧ KeyExtM σ σ' ∧ σ'.1.1.keys.length = max σ.1.1.keys.length i := by
  have hstep : ∀ σ, CoreM N σ → σ.1.1.ended = false →
      JMR (· = σ) (genStepK G (hp N 0 la) (DG G)) (genStep G (hp N 0 la) (DG G))
        fun _ σ' => CoreM N σ' ∧ KeyExtM σ σ' ∧ σ'.1.1.keys.length = σ.1.1.keys.length + 1 := by
    rintro ⟨⟨h, sl⟩, ot⟩ hc he _ rfl
    cases sl with
    | seed w =>
      have hs : h.keys.length < N → h.isCompromised (h.keys.length + 1) = true := fun hlt =>
        (hc.seed w rfl h.keys.length hlt le_rfl).resolve_right (by simpa using he)
      have happ : fixHM N ot { h with keys := h.keys ++ [((G h.keys.length).gen w).2] } =
          { fixHM N ot h with keys := (fixHM N ot h).keys ++ [((G h.keys.length).gen w).2] } := by
        rw [fixHM_app]; by_cases hlt : h.keys.length < N <;> simp [hlt, hs]
      simp [YM, genStepK, genStep, fRM, happ]
      exact ⟨DEq.refl _, hc.app (by simp) (by simp) fun _ _ k hk hl => hc.seed w rfl k hk (by dsimp; omega), ⟨rfl, rfl⟩⟩
    | mat p mt => exact absurd rfl (hc.noMat p mt)
    | unknown =>
      have hunk : h.senderCorruptedAt = none := hc.unk rfl
      by_cases hlt : h.keys.length < N
      · have happ : ∀ y, fixHM N ot { h with keys := h.keys ++ [y] } =
            { fixHM N ot h with keys := (fixHM N ot h).keys ++ [(ot (h.keys.length + 1)).key] } := fun y => by
          rw [fixHM_app]; simp [hlt, HState.isCompromised, hunk]
        simp [YM, genStepK, genStep, hp, hlt, fRM, remKeys_lt ot hlt, happ,
          QueryImpl.simulateQ_add_liftM_left, simulateQ_liftTarget, slotLift, map_eq_bind_pure_comp, bind_assoc, pure_bind]
        exact ⟨(DEq.bind_const ($ᵗ MK) _).symm, fun _ => ⟨hc.app (by simp) (fun _ => hunk) (by simp), rfl, rfl⟩⟩
      · have happ : ∀ y, fixHM N ot { h with keys := h.keys ++ [y] } =
            { fixHM N ot h with keys := (fixHM N ot h).keys ++ [y] } := fun y => by rw [fixHM_app]; simp [hlt]
        simp [YM, genStepK, genStep, hp, hlt, fRM, remKeys_ge ot hlt, happ,
          QueryImpl.simulateQ_add_liftM_left, simulateQ_liftTarget, slotLift, map_eq_bind_pure_comp, bind_assoc, pure_bind]
        refine ⟨DEq.refl _, fun _ _ _ _ _ _ h1 h2 h3 => ?_⟩; subst h1 h2 h3
        exact ⟨hc.app (by simp) (by simp) fun _ _ k hk hl => by omega, ⟨rfl, rfl⟩, by simp⟩
  have hgenN : ∀ n σ, CoreM N σ → σ.1.1.ended = false →
      JMR (· = σ) (genNK G (hp N 0 la) (DG G) n) (genN G (hp N 0 la) (DG G) n)
        fun _ σ' => CoreM N σ' ∧ KeyExtM σ σ' ∧ σ'.1.1.keys.length = σ.1.1.keys.length + n := by
    intro n; induction n with
    | zero => intro σ hc _; exact JM.pure _ fun _ h => by subst h; exact ⟨hc, ⟨rfl, rfl⟩, rfl⟩
    | succ _ ih =>
      intro σ hc he
      refine JM.bind (hstep σ hc he) fun _ => JM.ofExact fun σ' ⟨hc', hx, hl⟩ => ?_
      exact (ih σ' hc' (by rw [hx.2]; exact he)).mono (fun _ h => h)
        fun _ _ ⟨c, x, l⟩ => ⟨c, ⟨x.1.trans hx.1, by rw [x.2, hx.2]⟩, by omega⟩
  unfold genUpToK genUpTo; refine JM.readK fun _ h0 => ?_; subst h0; simp only [fRM, fixHM_length]
  exact (hgenN _ _ hc he).mono (fun _ h => h) fun _ _ ⟨c, x, l⟩ => ⟨c, x, by omega⟩

private def RevPostM (σ σ' : JSt) : Prop := σ'.2 = σ.2 ∧ σ'.1.1 = σ.1.1 ∧ ∃ u, σ'.1.2 = .seed u

private theorem jmr_senderKey (σ : JSt) (hc : CoreM N σ) :
    JMR (· = σ) (senderKeyK G) (senderKey G) fun _ σ' => RevPostM σ σ' := by
  have hrev : ∀ σ, JMR (· = σ) revealK (reveal : SO CK) fun _ σ' => RevPostM σ σ' := by
    rintro ⟨⟨_, sl⟩, _⟩ _ rfl
    cases sl <;> simp [YM, revealK, reveal, fRM, RevPostM, QueryImpl.simulateQ_add_liftM_left,
      simulateQ_liftTarget, slotLift] <;> exact DEq.refl _
  unfold senderKeyK senderKey; refine JM.readK fun σ0 h0 => ?_; subst h0; dsimp only [fRM, fixHM]
  cases hcs : σ0.1.1.senderCorruptedAt <;> cases hck : σ0.1.1.corrKey <;> dsimp only
  · exact hrev _
  · exact hrev _
  · exact hrev _
  · refine JM.pure _ fun σ' h => ?_; subst h; refine ⟨rfl, rfl, ?_⟩
    cases hsl : σ'.1.2 with
    | seed u => exact ⟨u, rfl⟩ | mat p mt => exact absurd hsl (hc.noMat p mt) | unknown => simp [hc.unk hsl] at hcs

private def EncPostM (i : ℕ) (a : AD) (σ : JSt) (e : C) (σ' : JSt) : Prop :=
  σ'.1 = σ.1 ∧ (σ'.2 = σ.2 ∨ (1 ≤ i ∧ i ≤ N ∧ σ.1.1.isCompromised i = false ∧
    (σ.2 i).chal = none ∧ σ'.2 = Function.update σ.2 i { σ.2 i with chal := some ((i, a), e) }))

private theorem jmr_encIdx (i : ℕ) (a : AD) (msg : M) (σ : JSt) (hc : CoreM N σ)
    (hl : i ≤ σ.1.1.keys.length) (hi : i = σ.1.1.lastSentIdx + 1) :
    JMR (· = σ) (liftK (encIdxWith ideal ae (hp N 0 la) noOps i a msg))
      (multiEncIdxWith ideal ae 0 N otOps i a msg) (EncPostM N i a σ) := by
  obtain ⟨⟨h, sl⟩, ot⟩ := σ; dsimp only at hl hi
  unfold encIdxWith multiEncIdxWith; change JM _ _ _ _ (liftK (getH >>= _)) (getH >>= _) _; rw [liftK_bind]
  refine JM.readK fun _ h0 => ?_; subst h0; simp only [fRM]
  have hpure : ∀ c : C, JMR (· = ((h, sl), ot)) (liftK (pure c)) (pure c) (EncPostM N i a ((h, sl), ot)) :=
    fun c => by rw [liftK_pure]; exact JM.pure _ fun _ e => by subst e; exact ⟨rfl, Or.inl rfl⟩
  have hsamp : JMR (· = ((h, sl), ot)) (liftK (sampleH (ideal (i, a)))) (sampleH (ideal (i, a)))
      (EncPostM N i a ((h, sl), ot)) := JM.sampleK _ fun _ _ e => by subst e; exact ⟨rfl, Or.inl rfl⟩
  have hi0 : i ≠ 0 := by omega
  have hcmp_fix : (fixHM N ot h).isCompromised i = h.isCompromised i := rfl
  simp only [kind_hp_cases, multiKind_cases, hcmp_fix, hi0, Nat.le_zero, false_and, ↓reduceIte]
  by_cases hcmp : h.isCompromised i = true
  · simp only [hcmp, ↓reduceIte, fixHM_getElem?_of (N := N) ot h (i - 1) (Or.inr (by rwa [show i - 1 + 1 = i by omega]))]
    cases h.keys[i - 1]? <;> [exact hsamp; exact hpure _]
  · simp only [Bool.not_eq_true] at hcmp
    by_cases hiN : i ≤ N
    · simp only [hcmp, hiN, Bool.false_eq_true, ↓reduceIte,
        fixHM_getElem?_self (N := N) ot h (i - 1) (by omega) (by omega) (by rwa [show i - 1 + 1 = i by omega])]
      have hch : (ot i).chal = none := by
        cases hh : (ot i).chal with | none => rfl | some _ => have := hc.chalSent i (by simp [hh]); dsimp at this; omega
      have hb : (ot i).b = false := hc.b i; rintro _ rfl; rw [YM_lift, liftK_pure]
      rcases hslot : ot i with ⟨key, b, chal⟩; rw [hslot] at hch hb; dsimp at hch hb; subst hch hb
      have hkey_upd : ∀ j, (Function.update ot i ({ key, b := false, chal := some ((i, a), ae.enc key (i, a) msg) } : OSt) j).key =
          (ot j).key := fun j => by
        by_cases hj : j = i
        · subst hj; simp [hslot]
        · simp [Function.update_of_ne hj]
      simp [otOpsWith, slotLift, slotLiftOtcca, otImpl, hslot, AEADScheme.otccaEncryptAdIdeal,
        EncPostM, hcmp, hiN, show 1 ≤ i by omega, show i - 1 + 1 = i by omega, fRM_key_congr ot hkey_upd]
      exact DEq.refl _
    · simp only [hcmp, hiN, Bool.false_eq_true, ↓reduceIte, fixHM_getElem?_of (N := N) ot h (i - 1) (Or.inl (by omega))]
      cases h.keys[i - 1]? <;> [exact hsamp; exact hpure _]

private theorem jmr_decIdx (hint : Option M) (i : ℕ) (a : AD) (e : C) (σ : JSt)
    (hc : CoreM N σ) (hi : 1 ≤ i) (hch : hint = none → (σ.2 i).chal ≠ some ((i, a), e))
    (hk : i ≤ N → σ.1.1.isCompromised i = false → i - 1 < σ.1.1.keys.length) :
    JMR (· = σ) (liftK (decIdx ae (hp N 0 la) noOps hint i a e))
      (multiDecIdx ae 0 N otOps hint i a e) fun _ σ' => σ' = σ := by
  obtain ⟨⟨h, sl⟩, ot⟩ := σ; dsimp only at hch hk
  have hpure : ∀ c : Option M, JMR (· = ((h, sl), ot)) (liftK (pure c)) (pure c) fun _ σ' => σ' = ((h, sl), ot) :=
    fun c => by rw [liftK_pure]; exact JM.pure _ fun _ e => e
  cases hint with
  | some _ => exact hpure _
  | none =>
    unfold decIdx multiDecIdx; change JM _ _ _ _ (liftK (getH >>= _)) (getH >>= _) _; rw [liftK_bind]
    refine JM.readK fun _ h0 => ?_; subst h0; simp only [fRM]
    have hi0 : i ≠ 0 := by omega
    have hcmp_fix : (fixHM N ot h).isCompromised i = h.isCompromised i := rfl
    simp only [kind_hp_cases, multiKind_cases, hcmp_fix, hi0, Nat.le_zero, false_and, ↓reduceIte]
    by_cases hcmp : h.isCompromised i = true
    · simp only [hcmp, ↓reduceIte, fixHM_getElem?_of (N := N) ot h (i - 1) (Or.inr (by rwa [show i - 1 + 1 = i by omega]))]; exact hpure _
    · simp only [Bool.not_eq_true] at hcmp
      by_cases hiN : i ≤ N
      · simp only [hcmp, hiN, Bool.false_eq_true, ↓reduceIte,
          fixHM_getElem?_self (N := N) ot h (i - 1) (by omega) (hk hiN hcmp) (by rwa [show i - 1 + 1 = i by omega])]
        have hb : (ot i).b = false := hc.b i; have hne := hch rfl; rintro _ rfl; rw [YM_lift, liftK_pure]
        rcases hslot : ot i with ⟨key, b, chal⟩; rw [hslot] at hb hne; dsimp at hb hne; subst hb
        have hupd : Function.update ot i ({ key, b := false, chal } : OSt) = ot := by rw [← hslot, Function.update_eq_self]
        simp [otOpsWith, slotLift, slotLiftOtcca, otImpl, hslot, AEADScheme.otccaDecrypt,
          hne, hupd, show i - 1 + 1 = i by omega]; exact DEq.refl _
      · simp only [hcmp, hiN, Bool.false_eq_true, ↓reduceIte, fixHM_getElem?_of (N := N) ot h (i - 1) (Or.inl (by omega))]; exact hpure _

private theorem jmr_modify' (g : HS → HS) (σ : JSt) (hk : ∀ h, (g h).keys = h.keys := by intro _; rfl)
    (hfc : ∀ k < N, k < σ.1.1.keys.length → (g σ.1.1).isCompromised (k + 1) = σ.1.1.isCompromised (k + 1))
    (hg : ∀ ks, g { σ.1.1 with keys := ks } = { g σ.1.1 with keys := ks } := by intro _; rfl)
    {Q : Unit → JSt → Prop} (hQ : Q () ((g σ.1.1, σ.1.2), σ.2)) :
    JMR (· = σ) (liftK (modifyH g)) (modifyH g) Q :=
  JM.modifyK g g (fun _ e => by subst e; simp only [fRM, hk]; rw [fixHM_upd' _ _ g hk hfc hg]) fun _ e => e ▸ hQ

private theorem jmr_modify (g : HS → HS) (σ : JSt) (hk : ∀ h, (g h).keys = h.keys := by intro _; rfl)
    (hc : ∀ h, (g h).senderCorruptedAt = h.senderCorruptedAt := by intro _; rfl)
    (hg : ∀ h ks, g { h with keys := ks } = { g h with keys := ks } := by intro _ _; rfl)
    {Q : Unit → JSt → Prop} (hQ : Q () ((g σ.1.1, σ.1.2), σ.2)) :
    JMR (· = σ) (liftK (modifyH g)) (modifyH g) Q :=
  jmr_modify' ideal ae N g σ hk (fun _ _ _ => by simp [HState.isCompromised, hc]) (hg σ.1.1) hQ

private theorem jmr_send (σ : JSt) (hc : CoreM N σ) (hl : LenInvM la σ)
    (he : σ.1.1.ended = false) (a : AD) (msg : M) (g : C → HS → HS)
    (hk : ∀ e h, (g e h).keys = h.keys := by intro _ _; rfl)
    (hcor : ∀ e h, (g e h).senderCorruptedAt = h.senderCorruptedAt := by intro _ _; rfl)
    (hg : ∀ e h ks, g e { h with keys := ks } = { g e h with keys := ks } := by intro _ _ _; rfl)
    (hF : ∀ e h, (g e h).lastSentIdx = σ.1.1.lastSentIdx + 1 ∧
      (g e h).inTransit = ⟨σ.1.1.lastSentIdx + 1, a, msg, (σ.1.1.lastSentIdx + 1, e)⟩ :: h.inTransit ∧
      (g e h).receiverIdx = h.receiverIdx ∧ (g e h).skipped = h.skipped ∧ (g e h).ended = h.ended :=
      by intro _ _; exact ⟨rfl, rfl, rfl, rfl, rfl⟩) :
    JMR (· = σ)
      (do genUpToK G (hp N 0 la) (DG G) (σ.1.1.lastSentIdx + 1)
          let e ← liftK (encIdxWith ideal ae (hp N 0 la) noOps (σ.1.1.lastSentIdx + 1) a msg)
          liftK (modifyH (g e)); pure (some (σ.1.1.lastSentIdx + 1, e)) : SPK (Option (ℕ × C)))
      (do genUpTo G (hp N 0 la) (DG G) (σ.1.1.lastSentIdx + 1)
          let e ← multiEncIdxWith ideal ae 0 N otOps (σ.1.1.lastSentIdx + 1) a msg
          modifyH (g e); pure (some (σ.1.1.lastSentIdx + 1, e)) : SO (Option (ℕ × C)))
      fun _ σ' => InvM N la σ' := by
  obtain ⟨⟨h, sl⟩, ot⟩ := σ; dsimp only at he hF ⊢
  refine JM.bind (jmr_genUpTo ideal ae G N la _ _ hc he) fun _ => JM.ofExact fun ⟨⟨h1, sl1⟩, ot1⟩ ⟨hc1, ⟨hot, hh1⟩, hl1⟩ => ?_
  dsimp only at hot hh1 hl1 hc1; subst ot1; obtain ⟨ks, rfl⟩ : ∃ ks, h1 = { h with keys := ks } := ⟨_, hh1⟩
  dsimp only at hl1
  refine JM.bind (jmr_encIdx ideal ae N la _ _ _ _ hc1 (by dsimp; omega) rfl) fun e =>
    JM.ofExact fun ⟨⟨h2, sl2⟩, ot2⟩ ⟨h21, h22⟩ => ?_
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h21
  refine JM.bind (jmr_modify ideal ae N (g e) _ (hk e) (hcor e) (hg e) (Q := fun _ => InvM N la) ?_)
    fun _ => JM.pure _ fun _ h => h
  obtain ⟨hF1, hF2, hF3, hF4, hF5⟩ := hF e { h with keys := ks }
  have hcor' := hcor e { h with keys := ks }; have hk' := hk e { h with keys := ks }
  dsimp only at hF3 hF4 hF5 hcor' hk' hl1
  refine ⟨⟨?_, hc1.noMat, fun hu => by dsimp at hu ⊢; rw [hcor']; exact hc1.unk hu,
    fun x hx => by dsimp at hx ⊢; rw [hF4] at hx; rw [hk']; exact hc1.skip x hx,
    ?_, fun r hr => by dsimp at hr; rw [hF2] at hr; rcases List.mem_cons.1 hr with rfl | hr; exacts [rfl, hc.ct r hr],
    ?_, fun w e' k hkN hl' => by dsimp at e' hl' ⊢; rw [hk'] at hl'; rw [isCompromised_congr hcor', hF5]; exact hc1.seed w e' k hkN hl'⟩,
    fun hn hla => by dsimp at hn ⊢; rw [hcor'] at hn; rw [hk', hF1]; have := hl.1 hn hla; dsimp at this; omega,
    fun c hcs => by dsimp at hcs ⊢; rw [hcor'] at hcs; rw [hk']; have := hl.2 c hcs; dsimp at this; omega⟩
  · intro j; rcases h22 with rfl | ⟨-, -, -, -, rfl⟩
    · exact hc.b j
    · by_cases hj : j = h.lastSentIdx + 1
      · subst hj; simpa only [Function.update_self] using hc.b (h.lastSentIdx + 1)
      · simpa only [Function.update_of_ne hj] using hc.b j
  · intro j; dsimp; rw [hF1]; rcases h22 with rfl | ⟨-, -, -, -, rfl⟩
    · intro hs; have := hc.chalSent j hs; dsimp at this; omega
    · by_cases hj : j = h.lastSentIdx + 1
      · subst hj; intro _; omega
      · simp only [Function.update_of_ne hj]; intro hs; have := hc.chalSent j hs; dsimp at this; omega
  · intro j i0 a' e' hch; dsimp at hch ⊢; rw [hF2, hF3, hF4]
    have hprev : (ot j).chal = some ((i0, a'), e') → i0 = j ∧
        ((∃ r ∈ ⟨h.lastSentIdx + 1, a, msg, (h.lastSentIdx + 1, e)⟩ :: h.inTransit, r.idx = j ∧ r.ad = a' ∧ r.ct = (j, e')) ∨
          (j ≤ h.receiverIdx ∧ j ∉ h.skipped)) := fun hch =>
      let ⟨h0, hr⟩ := hc.chal j i0 a' e' hch
      ⟨h0, hr.imp (fun ⟨r, hr, h1, h2, h3⟩ => ⟨r, List.mem_cons_of_mem _ hr, h1, h2, h3⟩) id⟩
    rcases h22 with rfl | ⟨-, -, -, -, rfl⟩
    · exact hprev hch
    · by_cases hj : j = h.lastSentIdx + 1
      · subst hj; simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hch
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hch; exact ⟨rfl, Or.inl ⟨_, List.mem_cons_self .., rfl, rfl, rfl⟩⟩
      · simp only [Function.update_of_ne hj] at hch; exact hprev hch

private theorem jmr_receiveH (hint : Option M) (a : AD) (c : ℕ × C) (σ : JSt)
    (hc : CoreM N σ) (hl : LenInvM la σ) (he : σ.1.1.ended = false)
    (hnm : hint = none → ∀ r ∈ σ.1.1.inTransit, ¬(r.ad = a ∧ r.ct = c)) :
    JMR (· = σ) (mkReceive maxSkip (opsK ideal ae G (hp N 0 la) (DG G) noOps) hint a c)
      (multiReceiveH ae G maxSkip (hp N 0 la) N (DG G) otOps hint a c)
      fun res σ' => InvM N la σ' ∧ ∀ i' m, res = some (i', m) → i' = c.1 ∧ c.1 ∉ σ'.1.1.skipped := by
  obtain ⟨i, e⟩ := c; obtain ⟨⟨h, sl⟩, ot⟩ := σ; dsimp only at he hnm ⊢
  unfold mkReceive opsK multiReceiveH; simp only [hp_la]
  refine JM.readK fun _ h0 => ?_; subst h0; dsimp only [fRM, fixHM, HState.isCompromised, hp]
  have hchal : (i ∈ h.skipped ∨ h.receiverIdx < i) → hint = none → (ot i).chal ≠ some ((i, a), e) := by
    intro hcase hn hce; obtain ⟨_, hr⟩ := hc.chal i _ _ _ hce
    rcases hr with ⟨r, hr, -, h2, h3⟩ | ⟨h1, h2⟩
    · exact hnm hn r hr ⟨h2, by rw [h3]⟩
    · rcases hcase with hcase | hcase
      · exact h2 hcase
      · dsimp at h1; omega
  have hret : ∀ {h₀ sl₀} (hc₀ : CoreM N ((h₀, sl₀), ot)) (hl₀ : LenInvM la ((h₀, sl₀), ot)) (g : HS → HS),
      (∀ s, (g s).keys = s.keys) → (∀ s, (g s).senderCorruptedAt = s.senderCorruptedAt) →
      (∀ s ks, g { s with keys := ks } = { g s with keys := ks }) → (InvM N la ((g h₀, sl₀), ot) ∧ i ∉ (g h₀).skipped) →
      ∀ r : Option M, JMR (· = ((h₀, sl₀), ot))
        (match r with | some msg => do liftK (modifyH g); pure (some (i, msg)) | none => pure none)
        (match r with | some msg => do modifyH g; pure (some (i, msg)) | none => pure none)
        fun res σ' => InvM N la σ' ∧ ∀ i' m, res = some (i', m) → i' = i ∧ i ∉ σ'.1.1.skipped :=
    fun hc₀ hl₀ g hk hcor hg hQ r => match r with
      | none => JM.pure _ fun _ e' => e' ▸ ⟨⟨hc₀, hl₀⟩, by simp⟩
      | some _ => JM.bind (jmr_modify ideal ae N g _ hk hcor hg (Q := fun _ σ' => InvM N la σ' ∧ i ∉ σ'.1.1.skipped) hQ)
          fun _ => JM.pure _ fun _ ⟨h1, h2⟩ => ⟨h1, fun _ _ hh => by simp only [Option.some.injEq, Prod.mk.injEq] at hh; exact ⟨hh.1.symm, h2⟩⟩
  refine JM.ite _ (fun hs => ?_) fun hs => ?_
  · have hsm : i ∈ h.skipped := by simpa using hs
    have hsk := hc.skip i hsm; dsimp at hsk
    refine JM.bind (jmr_decIdx ideal ae N la hint i a e _ hc hsk.1 (hchal (Or.inl hsm)) fun _ _ => by dsimp; omega)
      (hret hc hl _ (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
        ⟨⟨hc.upd (hsk := fun _ hx => Or.inl (List.mem_filter.1 hx).1), hl.ofEq⟩, by simp⟩)
  · refine JM.ite _ (fun _ => JM.pure _ fun _ e' => e' ▸ ⟨⟨hc, hl⟩, by simp⟩) fun hw =>
      JM.ite _ (fun _ => JM.pure _ fun _ e' => e' ▸ ⟨⟨hc, hl⟩, by simp⟩) fun hg => ?_
    have hri : h.receiverIdx < i := by rcases not_or.1 hw with ⟨h1, -⟩; omega
    have hgi : h.senderCorruptedAt = none → la = false → i ≤ h.lastSentIdx := fun hn hla => by
      simp only [HState.isCompromised, hp, hn, hla, Bool.not_false, Bool.true_and, Bool.and_true] at hg
      exact Nat.le_of_not_lt fun hlt => hg (decide_eq_true hlt)
    refine JM.bind (jmr_genUpTo ideal ae G N la i _ hc he) fun _ =>
      JM.ofExact fun ⟨⟨h1, sl1⟩, ot1⟩ ⟨hc1, ⟨hot, hh1⟩, hl1⟩ => ?_
    dsimp only at hot hh1 hl1 hc1; subst ot1; obtain ⟨ks, rfl⟩ : ∃ ks, h1 = { h with keys := ks } := ⟨_, hh1⟩
    dsimp only at hl1
    have hl1' : LenInvM la (({ h with keys := ks }, sl1), ot) :=
      ⟨fun hn hla => by have h1 := hl.1 hn hla; have h2 := hgi hn hla; dsimp at h1 ⊢; omega,
       fun c hcs => by have := hl.2 c hcs; dsimp at this ⊢; omega⟩
    refine JM.bind (jmr_decIdx ideal ae N la hint i a e _ hc1 (by omega) (hchal (Or.inr hri)) fun _ _ => by dsimp; omega)
      (hret hc1 hl1' _ (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
        ⟨⟨hc1.upd (hsk := fun x hx => by
            rcases List.mem_append.1 hx with hx | hx
            · have := mem_newSkipped hx; exact Or.inr ⟨this.1, by dsimp; omega⟩
            · exact Or.inl hx), hl1'.ofEq⟩,
          fun hx => by
            rcases List.mem_append.1 hx with hx | hx
            · have := mem_newSkipped hx; omega
            · exact hs (by simpa using hx)⟩)

private theorem jmr_modP {α : Type} (a : α) (g : HS → HS) (σ : JSt)
    (hk : ∀ h, (g h).keys = h.keys := by intro _; rfl)
    (hcor : ∀ h, (g h).senderCorruptedAt = h.senderCorruptedAt := by intro _; rfl)
    (hg : ∀ h ks, g { h with keys := ks } = { g h with keys := ks } := by intro _ _; rfl)
    (hQ : InvM N la ((g σ.1.1, σ.1.2), σ.2)) :
    JMR (· = σ) (do liftK (modifyH g); pure a) (do modifyH g; pure a) fun _ => InvM N la :=
  JM.bind (jmr_modify ideal ae N g σ hk hcor hg hQ) fun _ => JM.pure a fun _ h => h

private theorem jmr_impl (t : GameDom) :
    JMR (InvM N la) (implWithK ideal ae G maxSkip (hp N 0 la) (DG G) noOps t)
      (multiImplWith ideal ae G maxSkip (hp N 0 la) N (DG G) otOps t) fun _ => InvM N la := by
  rw [multiImplWith_eq_mkImpl]
  rcases t with n | (((((q | q) | u) | u) | q) | q)
  · exact JM.sampleK _ fun _ _ h => h
  · dsimp only [implWithK, mkImpl, opsK, opsMulti]
    refine JM.readK fun σ ⟨hc, hl⟩ => ?_; dsimp only [fRM, fixHM, hp]
    exact JM.ite _ (fun _ => JM.pure _ fun _ e => e ▸ ⟨hc, hl⟩) fun he =>
      jmr_send ideal ae G N la σ hc hl (Bool.eq_false_iff.2 he) q.1 q.2 _
  · dsimp only [implWithK, mkImpl, opsK, opsMulti]
    refine JM.readK fun σ ⟨hc, hl⟩ => ?_; dsimp only [fRM, fixHM, hp]
    exact JM.ite _ (fun _ => JM.pure _ fun _ e => e ▸ ⟨hc, hl⟩) fun he =>
      jmr_send ideal ae G N la σ hc hl (Bool.or_eq_false_iff.1 (Bool.eq_false_iff.2 he)).1 q.1 _ _
  · dsimp only [implWithK, mkImpl, opsK, opsMulti]; simp only [hp_la]
    refine JM.readK fun ⟨⟨h, sl⟩, ot⟩ ⟨hc, hl⟩ => ?_; dsimp only [fRM, fixHM]
    refine JM.ite _ (fun _ => JM.pure _ fun _ e => e ▸ ⟨hc, hl⟩) fun _ =>
      JM.ite _ (fun _ => jmr_modP ideal ae N la none _ _ (hQ := ⟨hc.upd (hen := fun _ => rfl), hl.ofEq⟩)) fun hla => ?_
    have hla' : la = false := by simpa using hla
    have hcb : ∀ c, h.senderCorruptedAt.getD h.lastSentIdx = c → c ≤ h.keys.length := by
      rintro c rfl; cases hcs : h.senderCorruptedAt with
      | none => have := hl.1 hcs hla'; dsimp at this; simp; omega
      | some c0 => have := hl.2 c0 hcs; dsimp at this; simp; omega
    refine JM.bind (jmr_senderKey ideal ae G N _ hc) fun w =>
      JM.ofExact fun ⟨⟨h1, sl1⟩, ot1⟩ ⟨hot, hh, u0, hsl1⟩ => ?_
    dsimp at hot hh hsl1; subst ot1 h1 hsl1
    refine JM.bind (jmr_modify' ideal ae N
      (fun st' => { st' with
        senderCorruptedAt := some (h.senderCorruptedAt.getD h.lastSentIdx),
        corrKey := some (h.corrKey.getD w) }) _
      (hfc := fun k _ hlt => by
        dsimp at hlt ⊢; cases hcs : h.senderCorruptedAt with
        | none => have := hl.1 hcs hla'; dsimp at this; simp [HState.isCompromised, hcs]; omega
        | some _ => simp [HState.isCompromised, hcs])
      (Q := fun _ => InvM N la)
      (hQ := ⟨hc.toSeed (hseed := fun k _ hl' => Or.inl (by
          have := hcb _ rfl; dsimp at hl' ⊢; simp [HState.isCompromised]; omega)),
        fun hn => absurd hn (by simp), fun c hcs => hcb c (by simpa using hcs)⟩)) fun _ => JM.pure _ fun _ h => h
  · dsimp only [implWithK, mkImpl, opsK, opsMulti]; simp only [hp_la]
    refine JM.readK fun ⟨⟨h, sl⟩, ot⟩ ⟨hc, hl⟩ => ?_; dsimp only [fRM, fixHM, HState.isCompromised]
    refine JM.ite _ (fun _ => JM.pure _ fun _ e => e ▸ ⟨hc, hl⟩) fun _ =>
      JM.ite _ (fun _ => jmr_modP ideal ae N la none _ _ (hQ := ⟨hc.upd (hen := fun _ => rfl), hl.ofEq⟩))
        fun _ => JM.bind (jmr_senderKey ideal ae G N _ hc) fun w =>
          JM.ofExact fun ⟨⟨h1, sl1⟩, ot1⟩ ⟨hot, hh, u0, hsl1⟩ => ?_
    dsimp at hot hh hsl1; subst ot1 h1 hsl1
    refine JM.readK fun _ h2 => ?_; subst h2; dsimp only [fRM, fixHM, HState.isCompromised]
    have hD : ((h.skipped.filter ({ h with keys := fixKeysAux N ot h.isCompromised h.keys } : HS).isCompromised).filterMap
        fun i => ((fixKeysAux N ot h.isCompromised h.keys)[i - 1]?).map (i, ·)) =
        (h.skipped.filter h.isCompromised).filterMap fun i => (h.keys[i - 1]?).map (i, ·) := by
      have hcmpD : ({ h with keys := fixKeysAux N ot h.isCompromised h.keys } : HS).isCompromised = h.isCompromised := rfl
      rw [hcmpD]
      exact List.filterMap_congr fun i hi => by
        have hsk := hc.skip i (List.mem_filter.1 hi).1; dsimp at hsk
        have hge := fixHM_getElem?_of (N := N) ot h (i - 1)
          (Or.inr (by rw [show i - 1 + 1 = i by omega]; exact (List.mem_filter.1 hi).2))
        simpa only [fixHM] using congrArg (Option.map (i, ·)) hge
    rw [hD]
    exact jmr_modP ideal ae N la _ _ _ (hQ := ⟨hc.toSeed (hseed := fun _ _ _ => Or.inr rfl), hl.ofEq⟩)
  · dsimp only [implWithK, mkImpl, opsK, opsMulti]
    refine JM.readK fun ⟨⟨h, sl⟩, ot⟩ ⟨hc, hl⟩ => ?_; dsimp only [fRM, fixHM, HState.isCompromised]
    refine JM.ite _ (fun _ => JM.pure _ fun _ e => e ▸ ⟨hc, hl⟩) fun he => ?_
    cases hr : h.inTransit.find? (fun r => r.ad == q.1 && r.ct == q.2) with
    | none => exact JM.pure _ fun _ e => e ▸ ⟨hc, hl⟩
    | some r =>
      have hpr := List.find?_some hr; simp only [Bool.and_eq_true, beq_iff_eq] at hpr
      have hidx : r.idx = q.2.1 := by rw [← hc.ct r (List.mem_of_find?_eq_some hr), hpr.2]
      refine JM.bind (jmr_receiveH ideal ae G maxSkip N la (some r.msg) q.1 q.2 _ hc hl (Bool.eq_false_iff.2 he)
        (by intro hn; cases hn)) fun res => JM.ofExact fun ⟨⟨h', sl'⟩, ot'⟩ ⟨⟨hc', hl'⟩, hres⟩ => ?_
      rcases res with _ | ⟨i', m'⟩
      · exact jmr_modP ideal ae N la _ _ _ (hQ := ⟨hc'.upd, hl'.ofEq⟩)
      · obtain ⟨hi', hns⟩ := hres i' m' rfl; dsimp at hi' hns
        exact jmr_modP ideal ae N la _ _ _ (hQ := ⟨hc'.upd (hri := le_max_left _ _)
          (hct := fun _ hr => (List.mem_filter.1 hr).1)
          (hch := fun r' hr' => by
            by_cases hre : r'.idx = r.idx
            · exact Or.inr ⟨by show r'.idx ≤ max h'.receiverIdx i'; omega, by rw [hre, hidx]; exact hns⟩
            · exact Or.inl (List.mem_filter.2 ⟨hr', by simp [hre]⟩)), hl'.ofEq⟩)
  · dsimp only [implWithK, mkImpl, opsK, opsMulti]; simp only [hp_la]
    refine JM.readK fun ⟨⟨h, sl⟩, ot⟩ ⟨hc, hl⟩ => ?_; dsimp only [fRM, fixHM, HState.isCompromised, hp]
    refine JM.ite _ (fun _ => JM.pure _ fun _ e => e ▸ ⟨hc, hl⟩) fun hcond => ?_
    obtain ⟨he, hany⟩ := Bool.or_eq_false_iff.1 (Bool.eq_false_iff.2 hcond)
    have hnm : (none : Option M) = none → ∀ r ∈ h.inTransit, ¬(r.ad = q.1 ∧ r.ct = q.2) :=
      fun _ r hr ⟨h1, h2⟩ => by have := List.any_eq_false.1 hany r hr; simp [h1, h2] at this
    refine JM.bind (jmr_receiveH ideal ae G maxSkip N la none q.1 q.2 _ hc hl he hnm)
      fun res => JM.ofExact fun ⟨⟨h', sl'⟩, ot'⟩ ⟨⟨hc', hl'⟩, hres⟩ => ?_
    rcases res with _ | ⟨i', m'⟩
    · exact JM.pure _ fun _ e => e ▸ ⟨hc', hl'⟩
    · obtain ⟨hi', hns⟩ := hres i' m' rfl; dsimp at hi' hns
      exact jmr_modP ideal ae N la _ _ _ (hQ := ⟨hc'.upd (hri := le_max_left _ _)
        (hct := fun _ hr => (List.mem_filter.1 hr).1)
        (hch := fun r' hr' => by
          by_cases hre : r'.idx = i'
          · exact Or.inr ⟨by show r'.idx ≤ max h'.receiverIdx i'; omega, by rw [hre, hi']; exact hns⟩
          · exact Or.inl (List.mem_filter.2 ⟨hr', by simp [hre]⟩))
        (hen := fun hh => by simp [HState.removeFromTransit, hh]), hl'.ofEq⟩)

end OraclesM

theorem multiOtBranch_false_eq_hRun_out (F : Bool → HS → Bool)
    (hF : ∀ (a : Bool) (h : HS) (ks : List MK), F a { h with keys := ks } = F a h)
    (N : ℕ) (la : Bool) (A : RatchetAdversary CK MK AD M C) :
    𝒟[multiOtBranch ideal ae false N ((do
        let b ← (liftM ($ᵗ Bool : ProbComp Bool) : OracleComp (IndexedOtccaSpec AD M C) Bool)
        let z ← (simulateQ (multiImplWith ideal ae G maxSkip (hp N 0 la) N (DG G) otOps) A).run (hInit b .unknown)
        pure (F z.1 z.2.1)) : OracleComp (IndexedOtccaSpec AD M C) Bool)] =
      𝒟[($ᵗ Bool : ProbComp Bool) >>= fun b =>
        (simulateQ (implWith ideal ae G maxSkip (hp N 0 la) (DG G) noOps) A).run (hInit b .unknown) >>=
          fun z => pure (F z.1 z.2.1)] := by
  refine DEq.evalDist_eq (DEq.trans ?_ (eagerKeys_deq_hRun_out ideal ae G maxSkip F N la A))
  unfold multiOtBranch
  simp only [simulateQ_bind, simulateQ_pure, slotLift, QueryImpl.simulateQ_add_liftM_left,
    simulateQ_liftTarget, StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_pure,
    bind_assoc, map_eq_bind_pure_comp, Function.comp_apply, pure_bind]
  have hsim : ∀ (K₀ : MK) (ks : List MK), ks ∈ support (sampleKeys N) → ∀ (b : Bool),
      DEq ((simulateQ (slotLift (otImpl ideal ae))
          ((simulateQ (multiImplWith ideal ae G maxSkip (hp N 0 la) N (DG G) otOps) A).run (hInit b .unknown))).run
            (initOStM false K₀ ks) >>= fun x => pure (F x.1.1 x.1.2.1))
        ((simulateQ (implWithK ideal ae G maxSkip (hp N 0 la) (DG G) noOps) A).run (hInit b .unknown, some ks) >>=
          fun z => pure (F z.1 z.2.1.1)) := fun K₀ ks hks b => by
    have hinv0 : InvM (CK := CK) (AD := AD) (M := M) (C := C) N la (hInit b .unknown, initOStM false K₀ ks) :=
      ⟨⟨fun _ => rfl, by simp [hInit], fun _ => rfl, by simp [hInit], fun _ h => by simp [initOStM] at h,
        by simp [hInit], fun _ _ _ _ h => by simp [initOStM] at h, by simp [hInit]⟩, fun _ _ => rfl, fun _ h => by simp [hInit] at h⟩
    have hJ := (JM.simulateQ (jmr_impl ideal ae G maxSkip N la) A (hInit b .unknown, initOStM false K₀ ks) hinv0).1
    have hinit : fRM N (hInit (CK := CK) (MK := MK) (AD := AD) (M := M) (C := C) b .unknown, initOStM false K₀ ks) =
        (hInit b .unknown, some ks) := by
      rw [← length_mem_support_sampleKeys hks]; simp [fRM, fixHM, fixKeysAux, hInit, remKeys_init]
    rw [hinit] at hJ
    have hout : ∀ a σ, F a (fRM N σ).1.1 = F a σ.1.1 := fun _ _ => hF _ _ _
    simpa only [YM, Functor.map_map, map_eq_bind_pure_comp, Function.comp_def, Function.comp_apply,
      bind_assoc, pure_bind, hout] using DEq.map hJ.symm (fun z => F z.1 z.2.1.1)
  refine (DEq.bind_right ($ᵗ MK) fun K₀ => DEq.bind_right_supp (sampleKeys N) fun ks hks =>
    DEq.bind_right ($ᵗ Bool) fun b => hsim K₀ ks hks b).trans (DEq.bind_const ($ᵗ MK) _)

/-- Running `multiSlotOtccaReduction` against the multi-slot OT-CCA real world (`b = false`) matches `hRunWith ideal ae G maxSkip (hp N 0 la) (DG G) none A .unknown`. -/
theorem multiOtBranch_false_eq_hRunWith (N : ℕ) (la : Bool) (A : RatchetAdversary CK MK AD M C) :
    𝒟[multiOtBranch ideal ae false N (multiSlotOtccaReduction ideal ae G maxSkip N la A)] =
      𝒟[hRunWith ideal ae G maxSkip (hp N 0 la) (DG G) noOps A .unknown] :=
  multiOtBranch_false_eq_hRun_out ideal ae G maxSkip (fun a h => if la then h.lf else (h.b == a || h.win))
    (fun _ _ _ => by cases la <;> rfl) N la A

/-! ### Multi-slot query bounds -/

@[expose] def multiOffRange (N : ℕ) : (IndexedOtccaSpec AD M C).Domain → Bool
  | .inl _ => false
  | .inr (.inl ⟨h, _⟩) => !decide (1 ≤ h.1 ∧ h.1 ≤ N)
  | .inr (.inr ⟨h, _⟩) => !decide (1 ≤ h.1 ∧ h.1 ≤ N)

@[expose] def hybSlotOtcca {SL SR : Type}
    (implL : QueryImpl (IndexedOtccaSpec AD M C) (StateT SL ProbComp))
    (implR : QueryImpl (IndexedOtccaSpec AD M C) (StateT SR ProbComp))
    (k : ℕ) : QueryImpl (AEADScheme.otccaSpec (ℕ × AD) M C) (StateT ((ℕ → SL) × (ℕ → SR)) ProbComp)
  | .inl ⟨h, m⟩ =>
    if 1 ≤ h.1 ∧ h.1 ≤ k then
      StateT.mk fun s => (fun r => (r.1, (s.1, Function.update s.2 h.1 r.2))) <$> (implR (.inr (.inl ⟨h, m⟩))).run (s.2 h.1)
    else
      StateT.mk fun s => (fun r => (r.1, (Function.update s.1 h.1 r.2, s.2))) <$> (implL (.inr (.inl ⟨h, m⟩))).run (s.1 h.1)
  | .inr ⟨h, e⟩ =>
    if 1 ≤ h.1 ∧ h.1 ≤ k then
      StateT.mk fun s => (fun r => (r.1, (s.1, Function.update s.2 h.1 r.2))) <$> (implR (.inr (.inr ⟨h, e⟩))).run (s.2 h.1)
    else
      StateT.mk fun s => (fun r => (r.1, (Function.update s.1 h.1 r.2, s.2))) <$> (implL (.inr (.inr ⟨h, e⟩))).run (s.1 h.1)

/-- `k`-slot hybrid implementation of `IndexedOtccaSpec AD M C`, running `implR` on slots `1 ≤ i ≤ k` and `implL` elsewhere. -/
@[expose] def hybSlot {SL SR : Type}
    (implL : QueryImpl (IndexedOtccaSpec AD M C) (StateT SL ProbComp))
    (implR : QueryImpl (IndexedOtccaSpec AD M C) (StateT SR ProbComp))
    (k : ℕ) : QueryImpl (IndexedOtccaSpec AD M C) (StateT ((ℕ → SL) × (ℕ → SR)) ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT ((ℕ → SL) × (ℕ → SR)) ProbComp) + hybSlotOtcca implL implR k

@[simp] theorem hybSlot_inl {SL SR : Type}
    (implL : QueryImpl (IndexedOtccaSpec AD M C) (StateT SL ProbComp))
    (implR : QueryImpl (IndexedOtccaSpec AD M C) (StateT SR ProbComp)) (k n : ℕ) :
    hybSlot implL implR k (.inl n) =
      (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT ((ℕ → SL) × (ℕ → SR)) ProbComp) n := rfl

@[simp] theorem hybSlot_inr {SL SR : Type}
    (implL : QueryImpl (IndexedOtccaSpec AD M C) (StateT SL ProbComp))
    (implR : QueryImpl (IndexedOtccaSpec AD M C) (StateT SR ProbComp)) (k : ℕ)
    (q : (AEADScheme.otccaSpec (ℕ × AD) M C).Domain) :
    hybSlot implL implR k (.inr q) = hybSlotOtcca implL implR k q := rfl

@[simp] theorem slotLift_inl {S : Type}
    (impl : QueryImpl (IndexedOtccaSpec AD M C) (StateT S ProbComp)) (n : ℕ) :
    slotLift impl (.inl n) = (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (ℕ → S) ProbComp) n := rfl

@[simp] theorem slotLift_inr {S : Type}
    (impl : QueryImpl (IndexedOtccaSpec AD M C) (StateT S ProbComp))
    (q : (AEADScheme.otccaSpec (ℕ × AD) M C).Domain) :
    slotLift impl (.inr q) = slotLiftOtcca impl q := rfl

theorem simulateQ_liftM_run_of_inl {S : Type}
    (impl : QueryImpl (IndexedOtccaSpec AD M C) (StateT S ProbComp))
    (h_inl : ∀ n (s : S), (impl (.inl n)).run s =
      (liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp (Fin (n + 1))) >>= fun u => pure (u, s))
    {β : Type} (p : ProbComp β) (s : S) :
    (simulateQ impl (liftM p : OracleComp (IndexedOtccaSpec AD M C) β)).run s = (fun a => (a, s)) <$> p := by
  have heq : impl = (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT S ProbComp) + fun q => impl (.inr q) := by
    ext ⟨n | q⟩ s' <;> simp [h_inl]
  rw [heq]; simp [QueryImpl.simulateQ_add_liftM_left, simulateQ_liftTarget]

theorem hybSlot_zero {SL SR : Type}
    (implL : QueryImpl (IndexedOtccaSpec AD M C) (StateT SL ProbComp))
    (implR : QueryImpl (IndexedOtccaSpec AD M C) (StateT SR ProbComp))
    {α : Type} (oa : OracleComp (IndexedOtccaSpec AD M C) α) (sL : ℕ → SL) (sR : ℕ → SR) :
    (simulateQ (hybSlot implL implR 0) oa).run (sL, sR) =
      (fun z => (z.1, (z.2, sR))) <$> (simulateQ (slotLift implL) oa).run sL := by
  induction oa using OracleComp.inductionOn generalizing sL sR with
  | pure _ => simp
  | query_bind t _ ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind, map_bind]
    rcases t with n | ⟨h, m⟩ | ⟨h, e⟩
    · simp only [hybSlot_inl, slotLift_inl, QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply,
        StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind]
      exact bind_congr fun u => ih u sL sR
    all_goals
      have hcond : ¬ (1 ≤ h.1 ∧ h.1 ≤ 0) := by omega
      simp only [hybSlot_inr, hybSlotOtcca, slotLift_inr, slotLiftOtcca, hcond, ↓reduceIte,
        StateT.run_mk, bind_map_left, Function.comp_def, bind_assoc, pure_bind]
      congr 1; ext z; exact ih z.1 (Function.update sL h.1 z.2) sR

theorem hybSlot_eq_slotLift_of_offRange {SL SR : Type}
    (implL : QueryImpl (IndexedOtccaSpec AD M C) (StateT SL ProbComp))
    (implR : QueryImpl (IndexedOtccaSpec AD M C) (StateT SR ProbComp))
    (N : ℕ) {α : Type} (oa : OracleComp (IndexedOtccaSpec AD M C) α)
    (hoff : oa.IsQueryBoundP (fun t => multiOffRange N t = true) 0) (sL : ℕ → SL) (sR : ℕ → SR) :
    (simulateQ (hybSlot implL implR N) oa).run (sL, sR) =
      (fun z => (z.1, (sL, z.2))) <$> (simulateQ (slotLift implR) oa).run sR := by
  induction oa using OracleComp.inductionOn generalizing sL sR with
  | pure _ => simp
  | query_bind t _ ih =>
    rw [isQueryBoundP_query_bind_iff] at hoff
    have hnp : ¬ (multiOffRange N t = true) := hoff.1.resolve_right (Nat.lt_irrefl 0)
    have hcont : ∀ u, _ := fun u => by simpa [hnp] using hoff.2 u
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind, map_bind]
    rcases t with n | ⟨h, m⟩ | ⟨h, e⟩
    · simp only [hybSlot_inl, slotLift_inl, QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply,
        StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind]
      exact bind_congr fun u => ih u (hcont u) sL sR
    all_goals
      have hcond : 1 ≤ h.1 ∧ h.1 ≤ N := by simp only [multiOffRange, Bool.not_eq_true', decide_eq_false_iff_not] at hnp; omega
      simp only [hybSlot_inr, hybSlotOtcca, slotLift_inr, slotLiftOtcca, hcond, and_self, ↓reduceIte,
        StateT.run_mk, bind_map_left, Function.comp_def, bind_assoc, pure_bind]
      congr 1; ext z; exact ih z.1 (hcont z.1) sL (Function.update sR h.1 z.2)

private theorem hybSlot_step_gen {SL SR E : Type}
    (implL : QueryImpl (IndexedOtccaSpec AD M C) (StateT SL ProbComp))
    (implR : QueryImpl (IndexedOtccaSpec AD M C) (StateT SR ProbComp))
    (implE : QueryImpl (IndexedOtccaSpec AD M C) (StateT E ProbComp))
    (hE_inl : ∀ n (s : E), (implE (.inl n)).run s =
      (liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp (Fin (n + 1))) >>= fun u => pure (u, s))
    (k k' : ℕ) (ins : (ℕ → SL) × (ℕ → SR) → E → (ℕ → SL) × (ℕ → SR))
    (h_ot : ∀ (q : OracleSpec.Domain (AEADScheme.otccaSpec (ℕ × AD) M C))
        (s : (ℕ → SL) × (ℕ → SR)) (e : E),
      (fun z => (z.1.1, ins z.1.2 z.2)) <$>
        (simulateQ implE ((slotRedImpl implL implR k (.inr q)).run s)).run e =
      (hybSlotOtcca implL implR k' q).run (ins s e))
    {α : Type} (oa : OracleComp (IndexedOtccaSpec AD M C) α)
    (s : (ℕ → SL) × (ℕ → SR)) (e : E) :
    (fun z => (z.1.1, ins z.1.2 z.2)) <$>
      (simulateQ implE ((simulateQ (slotRedImpl implL implR k) oa).run s)).run e =
    (simulateQ (hybSlot implL implR k') oa).run (ins s e) := by
  induction oa using OracleComp.inductionOn generalizing s e with
  | pure _ => simp
  | query_bind t _ ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind, map_bind]
    rcases t with n | q
    · simp only [slotRedImpl, hybSlot_inl, QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply,
        StateT.run_lift, StateT.run_monadLift, monadLift_self, simulateQ_bind, simulateQ_query,
        OracleQuery.input_query, OracleQuery.cont_query, id_map, StateT.run_bind, hE_inl n e,
        map_bind, bind_assoc, pure_bind, simulateQ_pure, StateT.run_pure]
      exact bind_congr fun u => ih u s e
    · simp only [hybSlot_inr]; rw [← h_ot q s e]; simp only [map_bind, bind_map_left, Function.comp_def]
      exact bind_congr fun z => ih z.1.1 z.1.2 z.2

theorem hybSlot_step_left {SL SR : Type}
    (implL : QueryImpl (IndexedOtccaSpec AD M C) (StateT SL ProbComp))
    (implR : QueryImpl (IndexedOtccaSpec AD M C) (StateT SR ProbComp))
    (hL_inl : ∀ n (s : SL), (implL (.inl n)).run s =
      (liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp (Fin (n + 1))) >>= fun u => pure (u, s))
    (k : ℕ) {α : Type} (oa : OracleComp (IndexedOtccaSpec AD M C) α) (sL : ℕ → SL) (sR : ℕ → SR) (s_ext : SL) :
    (fun z => (z.1.1, (Function.update z.1.2.1 (k + 1) z.2, z.1.2.2))) <$>
      (simulateQ implL ((simulateQ (slotRedImpl implL implR k) oa).run (sL, sR))).run s_ext =
    (simulateQ (hybSlot implL implR k) oa).run (Function.update sL (k + 1) s_ext, sR) :=
  hybSlot_step_gen implL implR implL hL_inl k k (fun s e => (Function.update s.1 (k + 1) e, s.2))
    (fun q ⟨sL, sR⟩ e => by
      have hL_lift : ∀ {β} (p : ProbComp β) s, (simulateQ implL (liftM p : OracleComp (IndexedOtccaSpec AD M C) β)).run s =
          (fun a => (a, s)) <$> p := fun p s => simulateQ_liftM_run_of_inl (AD := AD) (M := M) (C := C) implL hL_inl p s
      rcases q with ⟨h, m⟩ | ⟨h, c⟩ <;> by_cases heq : h.1 = k + 1
      · have hnot : ¬ (1 ≤ k + 1 ∧ k + 1 ≤ k) := by omega
        simp [slotRedImpl, hybSlotOtcca, heq, hnot, StateT.run_lift, Function.update_self, Function.update_idem,
          map_bind, bind_map_left, Function.comp_def, bind_assoc, pure_bind]
      · by_cases hle : 1 ≤ h.1 ∧ h.1 ≤ k <;>
          simp [slotRedImpl, hybSlotOtcca, heq, hle, hL_lift, Function.update_of_ne heq,
            Function.update_comm (Ne.symm heq), map_bind, bind_map_left, Functor.map_map, Function.comp_def]
      · have hnot : ¬ (1 ≤ k + 1 ∧ k + 1 ≤ k) := by omega
        simp [slotRedImpl, hybSlotOtcca, heq, hnot, StateT.run_lift, Function.update_self, Function.update_idem,
          map_bind, bind_map_left, Function.comp_def, bind_assoc, pure_bind]
      · by_cases hle : 1 ≤ h.1 ∧ h.1 ≤ k <;>
          simp [slotRedImpl, hybSlotOtcca, heq, hle, hL_lift, Function.update_of_ne heq,
            Function.update_comm (Ne.symm heq), map_bind, bind_map_left, Functor.map_map, Function.comp_def])
    oa (sL, sR) s_ext

theorem hybSlot_step_right {SL SR : Type}
    (implL : QueryImpl (IndexedOtccaSpec AD M C) (StateT SL ProbComp))
    (implR : QueryImpl (IndexedOtccaSpec AD M C) (StateT SR ProbComp))
    (hR_inl : ∀ n (s : SR), (implR (.inl n)).run s =
      (liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp (Fin (n + 1))) >>= fun u => pure (u, s))
    (k : ℕ) {α : Type} (oa : OracleComp (IndexedOtccaSpec AD M C) α) (sL : ℕ → SL) (sR : ℕ → SR) (s_ext : SR) :
    (fun z => (z.1.1, (z.1.2.1, Function.update z.1.2.2 (k + 1) z.2))) <$>
      (simulateQ implR ((simulateQ (slotRedImpl implL implR k) oa).run (sL, sR))).run s_ext =
    (simulateQ (hybSlot implL implR (k + 1)) oa).run (sL, Function.update sR (k + 1) s_ext) :=
  hybSlot_step_gen implL implR implR hR_inl k (k + 1) (fun s e => (s.1, Function.update s.2 (k + 1) e))
    (fun q ⟨sL, sR⟩ e => by
      have hR_lift : ∀ {β} (p : ProbComp β) s, (simulateQ implR (liftM p : OracleComp (IndexedOtccaSpec AD M C) β)).run s =
          (fun a => (a, s)) <$> p := fun p s => simulateQ_liftM_run_of_inl (AD := AD) (M := M) (C := C) implR hR_inl p s
      rcases q with ⟨h, m⟩ | ⟨h, c⟩ <;> by_cases heq : h.1 = k + 1
      · have hle1 : 1 ≤ k + 1 ∧ k + 1 ≤ k + 1 := by omega
        simp [slotRedImpl, hybSlotOtcca, heq, hle1, StateT.run_lift, Function.update_self, Function.update_idem,
          map_bind, bind_map_left, Function.comp_def, bind_assoc, pure_bind]
      · by_cases hle : 1 ≤ h.1 ∧ h.1 ≤ k
        · have hle1 : 1 ≤ h.1 ∧ h.1 ≤ k + 1 := by omega
          simp [slotRedImpl, hybSlotOtcca, heq, hle, hle1, hR_lift, Function.update_of_ne heq,
            Function.update_comm (Ne.symm heq), map_bind, bind_map_left, Functor.map_map, Function.comp_def]
        · have hle1 : ¬ (1 ≤ h.1 ∧ h.1 ≤ k + 1) := by omega
          simp [slotRedImpl, hybSlotOtcca, heq, hle, hle1, hR_lift, map_bind, bind_map_left, Functor.map_map, Function.comp_def]
      · have hle1 : 1 ≤ k + 1 ∧ k + 1 ≤ k + 1 := by omega
        simp [slotRedImpl, hybSlotOtcca, heq, hle1, StateT.run_lift, Function.update_self, Function.update_idem,
          map_bind, bind_map_left, Function.comp_def, bind_assoc, pure_bind]
      · by_cases hle : 1 ≤ h.1 ∧ h.1 ≤ k
        · have hle1 : 1 ≤ h.1 ∧ h.1 ≤ k + 1 := by omega
          simp [slotRedImpl, hybSlotOtcca, heq, hle, hle1, hR_lift, Function.update_of_ne heq,
            Function.update_comm (Ne.symm heq), map_bind, bind_map_left, Functor.map_map, Function.comp_def]
        · have hle1 : ¬ (1 ≤ h.1 ∧ h.1 ≤ k + 1) := by omega
          simp [slotRedImpl, hybSlotOtcca, heq, hle, hle1, hR_lift, map_bind, bind_map_left, Functor.map_map, Function.comp_def])
    oa (sL, sR) s_ext

private theorem slotRedImpl_step_qb {SL SR : Type}
    (implL : QueryImpl (IndexedOtccaSpec AD M C) (StateT SL ProbComp))
    (implR : QueryImpl (IndexedOtccaSpec AD M C) (StateT SR ProbComp))
    (k d : ℕ) {Q : (IndexedOtccaSpec AD M C).Domain → Prop} [DecidablePred Q]
    (hQu : ∀ u, ¬ Q (.inl u)) (t : (IndexedOtccaSpec AD M C).Domain) (s : (ℕ → SL) × (ℕ → SR))
    (hQ : ∀ h, (match t with | .inl _ => False | .inr (.inl ⟨h', _⟩) => h' = h | .inr (.inr ⟨h', _⟩) => h' = h) →
      h.1 = k + 1 → Q t → 0 < d) :
    ((slotRedImpl implL implR k t).run s).IsQueryBoundP Q d := by
  rcases t with u | ⟨h, m⟩ | ⟨h, e⟩
  · dsimp only [slotRedImpl]; rw [StateT.run_lift]
    exact (isQueryBoundP_query_bind_iff Q _ _ _).2 ⟨Or.inl (hQu u), fun _ => by simp⟩
  · dsimp only [slotRedImpl]; split_ifs with heq
    · rw [StateT.run_lift]
      exact (isQueryBoundP_query_bind_iff Q _ _ _).2 ⟨by by_cases hqt : Q (.inr (.inl (h, m))); exacts [Or.inr (hQ h rfl heq hqt), Or.inl hqt], fun _ => by simp⟩
    · exact (isQueryBoundP_liftProb hQu _).mono (Nat.zero_le d)
    · exact (isQueryBoundP_liftProb hQu _).mono (Nat.zero_le d)
  · dsimp only [slotRedImpl]; split_ifs with heq
    · rw [StateT.run_lift]
      exact (isQueryBoundP_query_bind_iff Q _ _ _).2 ⟨by by_cases hqt : Q (.inr (.inr (h, e))); exacts [Or.inr (hQ h rfl heq hqt), Or.inl hqt], fun _ => by simp⟩
    · exact (isQueryBoundP_liftProb hQu _).mono (Nat.zero_le d)
    · exact (isQueryBoundP_liftProb hQu _).mono (Nat.zero_le d)

theorem slotRedImpl_isQueryBoundP {SL SR : Type}
    (implL : QueryImpl (IndexedOtccaSpec AD M C) (StateT SL ProbComp))
    (implR : QueryImpl (IndexedOtccaSpec AD M C) (StateT SR ProbComp))
    (k : ℕ) {Q : (IndexedOtccaSpec AD M C).Domain → Prop} [DecidablePred Q]
    (hQu : ∀ u, ¬ Q (.inl u)) {α : Type} (oa : OracleComp (IndexedOtccaSpec AD M C) α)
    (s : (ℕ → SL) × (ℕ → SR)) {n : ℕ} (hn : oa.IsQueryBoundP Q n) :
    ((simulateQ (slotRedImpl implL implR k) oa).run s).IsQueryBoundP Q n :=
  IsQueryBoundP.simulateQ_run_of_step hn
    (fun t _ s' => slotRedImpl_step_qb implL implR k 1 hQu t s' fun _ _ _ _ => Nat.zero_lt_one)
    (fun t ht s' => slotRedImpl_step_qb implL implR k 0 hQu t s' fun _ _ _ hq => absurd hq ht) s

theorem slotRedImpl_zero_of_slot {SL SR : Type}
    (implL : QueryImpl (IndexedOtccaSpec AD M C) (StateT SL ProbComp))
    (implR : QueryImpl (IndexedOtccaSpec AD M C) (StateT SR ProbComp))
    (k : ℕ) {Q : (IndexedOtccaSpec AD M C).Domain → Prop} [DecidablePred Q]
    (hQu : ∀ u, ¬ Q (.inl u))
    (hQe : ∀ a m, ¬ Q (.inr (.inl ((k + 1, a), m)))) (hQd : ∀ a e, ¬ Q (.inr (.inr ((k + 1, a), e))))
    {α : Type} (oa : OracleComp (IndexedOtccaSpec AD M C) α) (s : (ℕ → SL) × (ℕ → SR)) :
    ((simulateQ (slotRedImpl implL implR k) oa).run s).IsQueryBoundP Q 0 :=
  IsQueryBoundP.simulateQ_run_of_step (isQueryBoundP_false oa 0) (fun _ h => h.elim)
    (fun t _ s' => slotRedImpl_step_qb implL implR k 0 hQu t s' fun h hh heq hq => by
      rcases t with _ | ⟨⟨i, a⟩, m⟩ | ⟨⟨i, a⟩, e⟩
      · exact hh.elim
      · cases hh; dsimp at heq; subst heq; exact absurd hq (hQe a m)
      · cases hh; dsimp at heq; subst heq; exact absurd hq (hQd a e)) s

theorem multiKind_special {m : Type → Type} {N : ℕ} {ops : Option (SpecialOps AD M C m)}
    {st : HS} {i : ℕ} (h : multiKind 0 N ops st i = .special) : 1 ≤ i ∧ i ≤ N := by
  unfold multiKind at h; split_ifs at h with h1 h2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2
  have hnc : (!st.isCompromised i) = true := h2.2; simp only [hnc, and_true] at h1; exact ⟨by omega, h2.1.2⟩

section MultiQB

variable {Q : (RSpec AD M C).Domain → Prop} [DecidablePred Q] (hQu : ∀ u, ¬ Q (.inl u))
include hQu

theorem qb_multiEncIdx_at (N : ℕ) (i : ℕ) (a : AD) (msg : M)
    (hQe : 1 ≤ i → i ≤ N → ¬ Q (.inr (.inl ((i, a), msg)))) :
    QB Q (multiEncIdxWith ideal ae 0 N otOps i a msg : RM CK MK AD M C C) 0 := by
  unfold multiEncIdxWith; refine qb_bind0 qb_getH fun _ => ?_; split
  · exact qb_sampleH hQu _
  · rename_i heq hops; obtain rfl := Option.some.inj hops; obtain ⟨hi1, hiN⟩ := multiKind_special heq
    refine qb_liftOM _ ((isQueryBoundP_query_bind_iff Q _ _ _).2 ⟨Or.inl (hQe hi1 hiN), fun r => ?_⟩)
    cases r with
    | none => simpa [hQe hi1 hiN] using isQueryBoundP_liftProb hQu (ideal (i, a))
    | some _ => simp
  · split; exacts [qb_pure _ _, qb_sampleH hQu _]

omit hQu in
private theorem qb_multiDecIdx_gen (N d : ℕ) (hint : Option M) (i : ℕ) (a : AD) (e : C)
    (hQd : hint = none → 1 ≤ i → i ≤ N → Q (.inr (.inr ((i, a), e))) → 0 < d) :
    QB Q (multiDecIdx ae 0 N otOps hint i a e : RM CK MK AD M C (Option M)) d := by
  unfold multiDecIdx; split; · exact qb_pure _ _
  refine qb_bind0 qb_getH fun _ => ?_; split
  · exact qb_pure _ _
  · rename_i heq hops; obtain rfl := Option.some.inj hops; obtain ⟨hi1, hiN⟩ := multiKind_special heq
    exact qb_liftOM _ ((isQueryBoundP_query_iff Q _ _).2 (hQd rfl hi1 hiN))
  · exact qb_pure _ _

private theorem qb_multiReceiveH_gen (P : Params) (N : ℕ) (hP0 : P.t.getD 0 = 0)
    (D : ℕ → ProbComp (CK × MK)) (d : ℕ) (hint : Option M) (a : AD) (c : ℕ × C)
    (hQd : hint = none → 1 ≤ c.1 → c.1 ≤ N → Q (.inr (.inr ((c.1, a), c.2))) → 0 < d) :
    QB Q (multiReceiveH ae G maxSkip P N D otOps hint a c : RM CK MK AD M C _) d := by
  rcases c with ⟨i, e⟩; unfold multiReceiveH; rw [hP0]
  have hfin : ∀ f, QB Q (multiDecIdx ae 0 N otOps hint i a e >>= fun r =>
      match r with | some msg => do modifyH f; pure (some (i, msg)) | none => pure none : RM CK MK AD M C _) d :=
    fun _ => qb_bind_r (qb_multiDecIdx_gen ideal ae N d hint i a e hQd) fun r => by
      cases r with
      | none => exact qb_pure _ _
      | some _ => exact qb_bind0 (qb_modifyH _) fun _ => qb_pure _ _
  refine qb_bind0 qb_getH fun _ => ?_; split_ifs
  · exact hfin _
  · exact qb_pure _ _
  · exact qb_pure _ _
  · exact qb_bind0 (qb_genUpTo hQu G P D i) fun _ => hfin _

theorem qb_multiReceiveH_at (P : Params) (N : ℕ) (hP0 : P.t.getD 0 = 0)
    (D : ℕ → ProbComp (CK × MK)) (hint : Option M) (a : AD) (c : ℕ × C)
    (hQd : hint = none → 1 ≤ c.1 → c.1 ≤ N → ¬ Q (.inr (.inr ((c.1, a), c.2)))) :
    QB Q (multiReceiveH ae G maxSkip P N D otOps hint a c : RM CK MK AD M C _) 0 :=
  qb_multiReceiveH_gen ideal ae G maxSkip hQu P N hP0 D 0 hint a c fun h1 h2 h3 hQ => absurd hQ (hQd h1 h2 h3)

theorem qb_multiReceiveH (P : Params) (N : ℕ) (hP0 : P.t.getD 0 = 0)
    (D : ℕ → ProbComp (CK × MK)) (d : ℕ)
    (hQd : ∀ i a c, 1 ≤ i → i ≤ N → Q (.inr (.inr ((i, a), c))) → 0 < d)
    (hint : Option M) (a : AD) (c : ℕ × C) :
    QB Q (multiReceiveH ae G maxSkip P N D otOps hint a c : RM CK MK AD M C _) d :=
  qb_multiReceiveH_gen ideal ae G maxSkip hQu P N hP0 D d hint a c fun _ => hQd c.1 a c.2

private theorem qb_multiRed_of_step {P_A : GameDom → Prop} [DecidablePred P_A]
    (N : ℕ) (la : Bool) (A : RatchetAdversary CK MK AD M C) (n : ℕ) (hA : A.IsQueryBoundP P_A n)
    (h1 : 0 < n → ∀ t, P_A t → QB Q (multiImplWith ideal ae G maxSkip (hp N 0 la) N (DG G) otOps t) 1)
    (h0 : ∀ t, ¬ P_A t → QB Q (multiImplWith ideal ae G maxSkip (hp N 0 la) N (DG G) otOps t) 0) :
    (multiSlotOtccaReduction ideal ae G maxSkip N la A).IsQueryBoundP Q n := by
  have hsim : ∀ {α : Type} (oa : AdvComp α) {k : ℕ}, k ≤ n → oa.IsQueryBoundP P_A k → ∀ s,
      IsQueryBoundP ((simulateQ (multiImplWith ideal ae G maxSkip (hp N 0 la) N (DG G) otOps) oa).run s) Q k := by
    intro _ oa; induction oa using OracleComp.inductionOn with
    | pure _ => intro _ _ _ _; simp
    | query_bind t _ ih =>
      intro k hk hoa s; rw [isQueryBoundP_query_bind_iff] at hoa
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map, StateT.run_bind]
      by_cases ht : P_A t
      · have hkp : 0 < k := hoa.1.resolve_left (not_not.2 ht)
        have := isQueryBoundP_bind (h1 (by omega) t ht s) fun z _ => ih z.1 (k := k - 1) (by omega) (by simpa [ht] using hoa.2 z.1) z.2
        rwa [show 1 + (k - 1) = k by omega] at this
      · simpa using isQueryBoundP_bind (h0 t ht s) fun z _ => ih z.1 hk (by simpa [ht] using hoa.2 z.1) z.2
  unfold multiSlotOtccaReduction multiRunWith
  simpa using isQueryBoundP_bind (isQueryBoundP_liftProb hQu _) fun b _ =>
    isQueryBoundP_bind (hsim A le_rfl hA _) fun _ _ => isQueryBoundP_pure Q _ 0

private theorem qb_multiDeliverH (P : Params) (N : ℕ) (hP0 : P.t.getD 0 = 0)
    (D : ℕ → ProbComp (CK × MK)) (d : ℕ) (a : AD) (c : ℕ × C) :
    QB Q (multiDeliverH ae G maxSkip P N D otOps (a, c) : RM CK MK AD M C _) d := by
  unfold multiDeliverH; refine qb_bind0 qb_getH fun _ => ?_; split_ifs; · exact qb_pure _ _
  split; · exact qb_pure _ _
  exact qb_bind_r (qb_multiReceiveH_gen ideal ae G maxSkip hQu P N hP0 D d _ a c (fun h => nomatch h)) fun r => by
    cases r <;> exact qb_bind0 (qb_modifyH _) fun _ => qb_pure _ _

private theorem qb_multiInjectH (P : Params) (N : ℕ) (hP0 : P.t.getD 0 = 0)
    (D : ℕ → ProbComp (CK × MK)) (d : ℕ) (a : AD) (c : ℕ × C)
    (hQd : 1 ≤ c.1 → c.1 ≤ N → Q (.inr (.inr ((c.1, a), c.2))) → 0 < d) :
    QB Q (multiInjectH ae G maxSkip P N D otOps (a, c) : RM CK MK AD M C _) d := by
  unfold multiInjectH; refine qb_bind0 qb_getH fun _ => ?_; split_ifs; · exact qb_pure _ _
  exact qb_bind_r (qb_multiReceiveH_gen ideal ae G maxSkip hQu P N hP0 D d none a c (fun _ => hQd)) fun r => by
    cases r with
    | none => exact qb_pure _ _
    | some _ => exact qb_bind0 (qb_modifyH _) fun _ => qb_pure _ _

private theorem qb_multiSend (P : Params) (N : ℕ) (hP0 : P.t.getD 0 = 0) (D : ℕ → ProbComp (CK × MK))
    (a : AD) (msg : M) (f : C → HS → HS) (hQe : ∀ i, 1 ≤ i → i ≤ N → ¬ Q (.inr (.inl ((i, a), msg)))) (i : ℕ) :
    QB Q (do genUpTo G P D i; let e ← multiEncIdxWith ideal ae (P.t.getD 0) N otOps i a msg
             modifyH (f e); pure (some (i, e)) : RM CK MK AD M C _) 0 := by
  rw [hP0]
  exact qb_bind0 (qb_genUpTo hQu G P D _) fun _ => qb_bind0 (qb_multiEncIdx_at ideal ae hQu N _ a msg (hQe _))
    fun _ => qb_bind0 (qb_modifyH _) fun _ => qb_pure _ _

theorem multiRedWith_zero_of_zero {P_A : GameDom → Prop} [DecidablePred P_A]
    (N : ℕ) (la : Bool) (A : RatchetAdversary CK MK AD M C) (hA : A.IsQueryBoundP P_A 0)
    (hQe_tx : ∀ a m, ¬ P_A (.inr (.inl (.inl (.inl (.inl (.inl (a, m))))))) →
      ∀ i, 1 ≤ i → i ≤ N → ¬ Q (.inr (.inl ((i, a), m))))
    (hQe_ch : ∀ a m₀ m₁, ¬ P_A (.inr (.inl (.inl (.inl (.inl (.inr (a, m₀, m₁))))))) →
      ∀ i, 1 ≤ i → i ≤ N → ∀ m, ¬ Q (.inr (.inl ((i, a), m))))
    (hQd_inj : ∀ a i e, ¬ P_A (.inr (.inr (a, (i, e)))) → 1 ≤ i → i ≤ N → ¬ Q (.inr (.inr ((i, a), e)))) :
    (multiSlotOtccaReduction ideal ae G maxSkip N la A).IsQueryBoundP Q 0 :=
  qb_multiRed_of_step ideal ae G maxSkip hQu N la A 0 hA (fun h => absurd h (Nat.lt_irrefl 0))
    (fun t hnp => by
      rcases t with u | (((((⟨a, m⟩ | ⟨a, m₀, m₁⟩) | u) | u) | ⟨a, c⟩) | ⟨a, i, e⟩)
      · exact qb_sampleH hQu _
      · change QB Q (multiTransmitHWith ideal ae G (hp N 0 la) N (DG G) otOps (a, m)) 0
        unfold multiTransmitHWith; refine qb_bind0 qb_getH fun _ => ?_; split_ifs; · exact qb_pure _ _
        exact qb_multiSend ideal ae G hQu _ N rfl _ a m _ (hQe_tx a m hnp) _
      · change QB Q (multiChallengeHWith ideal ae G (hp N 0 la) N (DG G) otOps (a, m₀, m₁)) 0
        unfold multiChallengeHWith; refine qb_bind0 qb_getH fun _ => ?_; split_ifs; · exact qb_pure _ _
        all_goals exact qb_multiSend ideal ae G hQu _ N rfl _ a _ _ (fun i h1 hN => hQe_ch a m₀ m₁ hnp i h1 hN _) _
      · exact qb_corruptSenderH hQu G _ u
      · exact qb_corruptReceiverH hQu G _ u
      · exact qb_multiDeliverH ideal ae G maxSkip hQu _ N rfl (DG G) 0 a c
      · exact qb_multiInjectH ideal ae G maxSkip hQu _ N rfl (DG G) 0 a (i, e) (fun h1 hN hQ => absurd hQ (hQd_inj a i e hnp h1 hN)))

theorem multiRedWith_le_of_step {P_A : GameDom → Prop} [DecidablePred P_A]
    (N : ℕ) (la : Bool) (A : RatchetAdversary CK MK AD M C) (qd : ℕ) (hqd : A.IsQueryBoundP P_A qd)
    (hQe : ∀ i a m, 1 ≤ i → i ≤ N → ¬ Q (.inr (.inl ((i, a), m))))
    (hP_inl : ∀ u, ¬ P_A (.inl u))
    (hP_tx : ∀ a m, ¬ P_A (.inr (.inl (.inl (.inl (.inl (.inl (a, m))))))))
    (hP_ch : ∀ a m₀ m₁, ¬ P_A (.inr (.inl (.inl (.inl (.inl (.inr (a, m₀, m₁))))))))
    (hP_cs : ∀ u, ¬ P_A (.inr (.inl (.inl (.inl (.inr u))))))
    (hP_cr : ∀ u, ¬ P_A (.inr (.inl (.inl (.inr u)))))
    (hP_del : ∀ a c, P_A (.inr (.inl (.inr (a, c))))) (hP_inj : ∀ a c, P_A (.inr (.inr (a, c)))) :
    (multiSlotOtccaReduction ideal ae G maxSkip N la A).IsQueryBoundP Q qd :=
  qb_multiRed_of_step ideal ae G maxSkip hQu N la A qd hqd
    (fun _ t ht => by
      rcases t with u | (((((⟨a, m⟩ | ⟨a, m₀, m₁⟩) | u) | u) | ⟨a, c⟩) | ⟨a, c⟩)
      · exact absurd ht (hP_inl u)
      · exact absurd ht (hP_tx a m)
      · exact absurd ht (hP_ch a m₀ m₁)
      · exact absurd ht (hP_cs u)
      · exact absurd ht (hP_cr u)
      · exact qb_multiDeliverH ideal ae G maxSkip hQu _ N rfl (DG G) 1 a c
      · exact qb_multiInjectH ideal ae G maxSkip hQu _ N rfl (DG G) 1 a c (fun _ _ _ => Nat.zero_lt_one))
    (fun t hnt => by
      rcases t with u | (((((⟨a, m⟩ | ⟨a, m₀, m₁⟩) | u) | u) | ⟨a, c⟩) | ⟨a, c⟩)
      · exact qb_sampleH hQu _
      · change QB Q (multiTransmitHWith ideal ae G (hp N 0 la) N (DG G) otOps (a, m)) 0
        unfold multiTransmitHWith; refine qb_bind0 qb_getH fun _ => ?_; split_ifs; · exact qb_pure _ _
        exact qb_multiSend ideal ae G hQu _ N rfl _ a m _ (fun i => hQe i a m) _
      · change QB Q (multiChallengeHWith ideal ae G (hp N 0 la) N (DG G) otOps (a, m₀, m₁)) 0
        unfold multiChallengeHWith; refine qb_bind0 qb_getH fun _ => ?_; split_ifs; · exact qb_pure _ _
        all_goals exact qb_multiSend ideal ae G hQu _ N rfl _ a _ _ (fun i h1 hN => hQe i a _ h1 hN) _
      · exact qb_corruptSenderH hQu G _ u
      · exact qb_corruptReceiverH hQu G _ u
      · exact absurd (hP_del a c) hnt
      · exact absurd (hP_inj a c) hnt)

end MultiQB

theorem multiRedWith_offRange (N : ℕ) (la : Bool) (A : RatchetAdversary CK MK AD M C) :
    (multiSlotOtccaReduction ideal ae G maxSkip N la A).IsQueryBoundP (fun t => multiOffRange N t = true) 0 :=
  multiRedWith_zero_of_zero ideal ae G maxSkip (fun u => by simp [multiOffRange]) N la A
    (isQueryBoundP_false A 0)
    (fun _ _ _ _ h1 hN => by simp [multiOffRange, h1, hN])
    (fun _ _ _ _ _ h1 hN _ => by simp [multiOffRange, h1, hN])
    (fun _ _ _ _ h1 hN => by simp [multiOffRange, h1, hN])

end MultiSlotOTCCA

theorem sum_range_hopIdx (f : ℕ → ℝ≥0∞) (maxSkip q : ℕ) :
    ∑ j ∈ Finset.range (slotCount maxSkip q), f (slotToHybridHopIndex q j) =
      ∑ k ∈ Finset.range q, f (2 * k) + ∑ k ∈ Finset.range (q + (maxSkip + 1)), f (2 * k + 1) := by
  unfold slotCount
  rw [Finset.sum_range_add, Finset.sum_range_add (fun k => f (2 * k + 1)) q (maxSkip + 1), ← add_assoc]
  congr 1
  · rw [← sum_range_two_mul]
    exact Finset.sum_congr rfl fun j hj => by simp [slotToHybridHopIndex, Finset.mem_range.mp hj]
  · exact Finset.sum_congr rfl fun d _ => by
      simp [slotToHybridHopIndex, show ¬ (2 * q + d < 2 * q) by omega, show 2 * q + d - q = q + d by omega]

/-- Two-stage FS-AEAD bound for `fromAEADPRG` under restricted AEAD correctness (`AEADScheme.CorrectOn`), decomposing into `slotCount maxSkip q` chain-PRG hops at `t = 0` and two multi-slot OT-CCA experiments. -/
theorem theorem5With_on_multi (ae : AEADScheme MK (ℕ × AD) M C) (G : ℕ → PRGScheme CK (CK × MK))
    (maxSkip : ℕ) (ok : AD → Bool) (hae : ae.CorrectOn fun ia => ok ia.2)
    (ideal : ℕ × AD → ProbComp C) (A : RatchetAdversary CK MK AD M C) (q : ℕ)
    (hq : MakesAtMostQueries A q) (hA : EncADsOk ok A) :
    advantage (fromAEADPRG ae G maxSkip) A ≤
      2 * ∑ j ∈ Finset.range (slotCount maxSkip q),
        (G (slotToHybridHopIndex q j / 2)).prgAdvantage
          (cumulativeChainPrgReduction ideal ae G maxSkip (slotToHybridHopIndex q j) A) +
      2 * (𝒟[multiOtBranch ideal ae true q
            (multiSlotOtccaReduction ideal ae G maxSkip q false A)].boolDist
          𝒟[multiOtBranch ideal ae false q
            (multiSlotOtccaReduction ideal ae G maxSkip q false A)] +
        𝒟[multiOtBranch ideal ae true (q + (maxSkip + 1))
            (multiSlotOtccaReduction ideal ae G maxSkip (q + (maxSkip + 1)) true A)].boolDist
          𝒟[multiOtBranch ideal ae false (q + (maxSkip + 1))
            (multiSlotOtccaReduction ideal ae G maxSkip (q + (maxSkip + 1)) true A)]) := by
  set fP : ℕ → ℝ≥0∞ := fun j => (G (j / 2)).prgAdvantage (cumulativeChainPrgReduction ideal ae G maxSkip j A)
  have hchain : ∀ (N : ℕ) (la : Bool),
      𝒟[hybridA ideal ae G maxSkip 0 la A].boolDist 𝒟[hybridA ideal ae G maxSkip N la A] ≤
      (∑ k ∈ Finset.range N, fP (2 * k + la.toNat)) +
        𝒟[multiOtBranch ideal ae true N (multiSlotOtccaReduction ideal ae G maxSkip N la A)].boolDist
          𝒟[multiOtBranch ideal ae false N (multiSlotOtccaReduction ideal ae G maxSkip N la A)] := fun N la =>
    (MeasureTheory.Measure.boolDist_triangle _
      𝒟[hRunWith ideal ae G maxSkip (hp N 0 la) (DG G) (none : Option (SpecialOps AD M C ProbComp)) A .unknown] _).trans
      (add_le_add (chain_prg_zero_le ideal ae G maxSkip A la N)
        (by rw [← multiOtBranch_false_eq_hRunWith, ← multiOtBranch_true_eq_hybAWith, MeasureTheory.Measure.boolDist_comm]))
  have hmain := hchain q false; have hla := hchain (q + (maxSkip + 1)) true
  simp only [Bool.toNat_false, add_zero, Bool.toNat_true] at hmain hla
  rw [MeasureTheory.Measure.boolDist, Ends.final_main_idx ideal ae G maxSkip A q hq] at hmain
  rw [MeasureTheory.Measure.boolDist, Ends.final_la_idx ideal ae G maxSkip A q hq, ENNReal.absDiff_zero_right] at hla
  calc advantage (fromAEADPRG ae G maxSkip) A
      ≤ 2 * ENNReal.absDiff (𝒟[hybridA ideal ae G maxSkip 0 false A] {true}) (1 / 2) +
          2 * 𝒟[hybridA ideal ae G maxSkip 0 true A] {true} := Thm5On.start_on ideal ae G maxSkip A ok hae hA
    _ ≤ 2 * ((∑ k ∈ Finset.range q, fP (2 * k)) +
          𝒟[multiOtBranch ideal ae true q (multiSlotOtccaReduction ideal ae G maxSkip q false A)].boolDist
            𝒟[multiOtBranch ideal ae false q (multiSlotOtccaReduction ideal ae G maxSkip q false A)]) +
        2 * ((∑ k ∈ Finset.range (q + (maxSkip + 1)), fP (2 * k + 1)) +
          𝒟[multiOtBranch ideal ae true (q + (maxSkip + 1))
              (multiSlotOtccaReduction ideal ae G maxSkip (q + (maxSkip + 1)) true A)].boolDist
            𝒟[multiOtBranch ideal ae false (q + (maxSkip + 1))
              (multiSlotOtccaReduction ideal ae G maxSkip (q + (maxSkip + 1)) true A)]) := by gcongr
    _ = _ := by rw [sum_range_hopIdx fP maxSkip q]; ring

end CryptoGames.FSAEAD.Thm5
