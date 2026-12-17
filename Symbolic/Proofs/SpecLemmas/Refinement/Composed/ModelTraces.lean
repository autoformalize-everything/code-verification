/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.SpecLemmas.Refinement.Composed.OpkSent -- proof-setup: allow-public-import
import DyLeanLemmas.DY.Actions.ProtocolEvent
import Symbolic.Proofs.Swarm.COMPOSED.CompInv

/-!
# Model Trace and Run Lemmas

Monotonicity and list-append lemmas for `runMoves` and `runTraceMoves`, attacker-knowledge bounds
for visible trace entries (`runVis_known`, `stepView_known`) and setup messages (`setupSent_known`),
and prefix and snoc closure for `ModelRun`.
-/

public section

set_option autoImplicit false

namespace DY.Libsignal.Composed.Refinement

open DY DY.Comparse

/-! ## Algebra of model runs -/

@[simp] theorem runMoves_nil (tr : ExecTrace) : runMoves [] tr = (tr, []) := rfl

theorem runMoves_cons_fst (m : Move) (ms : List Move) (tr : ExecTrace) :
    (runMoves (m :: ms) tr).1 = (runMoves ms (m.next tr)).1 := rfl

theorem runMoves_cons_snd (m : Move) (ms : List Move) (tr : ExecTrace) :
    (runMoves (m :: ms) tr).2 = m.vis tr ++ (runMoves ms (m.next tr)).2 := rfl

theorem Move.le_next (m : Move) (tr : ExecTrace) : tr ≤ m.next tr := (m.act.run tr).2.property

theorem runMoves_le : ∀ (L : List Move) (tr : ExecTrace), tr ≤ (runMoves L tr).1
  | [], tr => Trace.le_refl tr
  | m :: L, tr => Trace.le_trans _ _ _ (m.le_next tr) (runMoves_le L (m.next tr))

theorem setupTrace_le_runTrace (r : ProtocolSetup) (ms : List Move) : setupTrace r ≤ runTraceMoves r ms :=
  runMoves_le ms (setupTrace r)

private theorem runMoves_append_fst : ∀ (ms₁ ms₂ : List Move) (tr : ExecTrace),
    (runMoves (ms₁ ++ ms₂) tr).1 = (runMoves ms₂ (runMoves ms₁ tr).1).1
  | [], _, _ => rfl
  | m :: ms₁, ms₂, tr => runMoves_append_fst ms₁ ms₂ (m.next tr)

theorem runTrace_take_le (r : ProtocolSetup) (ms : List Move) (i : Nat) :
    runTraceMoves r (ms.take i) ≤ runTraceMoves r ms := by
  conv_rhs => rw [← List.take_append_drop i ms]
  show (runMoves (ms.take i) (setupTrace r)).1 ≤ (runMoves (ms.take i ++ ms.drop i) (setupTrace r)).1
  rw [runMoves_append_fst]; exact runMoves_le (ms.drop i) _

/-! ## Observed terms are attacker-known -/

/-- Every term of a `send`, `recv`, or `leak` entry is attacker-known on `tr`. -/
@[expose] def VisKnown (tr : ExecTrace) (v : VisEntry) : Prop :=
  (v.kind = .send ∨ v.kind = .recv ∨ v.kind = .leak) → ∀ t ∈ v.terms, t.AttackerKnows tr

theorem VisKnown.mono {tr₁ tr₂ : ExecTrace} {v : VisEntry} (hle : tr₁ ≤ tr₂) (h : VisKnown tr₁ v) :
    VisKnown tr₂ v := fun hk t ht => Bytes.AttackerKnows_le _ _ _ hle (h hk t ht)

theorem visKnown_of_kind {tr : ExecTrace} {v : VisEntry}
    (h : v.kind = .rng ∨ v.kind = .pt ∨ v.kind = .accept) : VisKnown tr v := fun hk => by
  rcases h with h | h | h <;> rw [h] at hk <;> simp at hk

theorem getMessageSentAt_attackerKnows {tr : ExecTrace} {i : Nat} {b : DY.Bytes}
    (h : tr.getMessageSentAt i = some b) : b.AttackerKnows tr :=
  Trace.MessageSentAt_implies_AttackerKnows tr b i ((Trace.MessageSentAt_eq_getMessageSentAt b i tr).mpr h)

private theorem received_known {tr tr' : ExecTrace} (hle : tr ≤ tr') {hs : List Nat} {t : DY.Bytes}
    (ht : t ∈ received tr hs) : t.AttackerKnows tr' :=
  let ⟨_, _, hi⟩ := List.mem_filterMap.mp ht
  Bytes.AttackerKnows_le _ _ _ hle (getMessageSentAt_attackerKnows hi)

theorem exposures_known {tr tr' : ExecTrace} {v : VisEntry} (hv : v ∈ exposures tr tr') :
    VisKnown tr' v := by
  rcases List.mem_append.mp hv with hv | hv <;> obtain ⟨_, _, hj⟩ := List.mem_filterMap.mp hv
  · unfold pqExposureAt at hj; intro _ _ ht; split at hj <;> (try cases hj) <;>
      exact getMessageSentAt_attackerKnows (Option.mem_toList.mp ht)
  · unfold trExposureAt at hj; intro _ _ ht; split at hj <;> (try cases hj) <;>
      exact getMessageSentAt_attackerKnows (Option.mem_toList.mp ht)

theorem aliceDraws_kind (done : Option Nat) :
    ∀ (L : List DY.Bytes) {v : VisEntry}, v ∈ aliceDraws done L → v.kind = .rng
  | [], _, hv => by simp [aliceDraws] at hv
  | [_], _, hv => by simp [aliceDraws, rngEntry] at hv; subst hv; rfl
  | _ :: _ :: _, _, hv => by
    simp only [aliceDraws, List.cons_append, List.mem_cons, List.mem_append] at hv
    rcases hv with rfl | hv | hv
    · rfl
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv; rfl
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv; rfl

theorem encDraws_kind : ∀ (L : List (DY.Bytes × Nat)) {v : VisEntry},
    v ∈ encDraws L → v.kind = .rng ∨ v.kind = .pt
  | [], _, hv => by simp [encDraws] at hv
  | _ :: _, _, hv => by
    rcases List.mem_cons.mp hv with rfl | hv
    · exact Or.inr rfl
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv; exact Or.inl rfl

theorem lastSent_known {tr tr' : ExecTrace} {w : DY.Bytes} (h : lastSent tr tr' = some w) :
    w.AttackerKnows tr' := by
  unfold lastSent at h; split at h
  · exact getMessageSentAt_attackerKnows h
  · cases h

private theorem encVis_known {tr tr' : ExecTrace} (hle : tr ≤ tr') {wrap : Option (Nat × Nat)}
    {withSend : Bool} {v : VisEntry} (hv : v ∈ encVis tr tr' wrap withSend) : VisKnown tr' v := by
  unfold encVis at hv
  rcases List.mem_append.mp hv with hv | hv
  · exact visKnown_of_kind ((encDraws_kind _ hv).elim Or.inl (Or.inr ∘ Or.inl))
  · cases withSend
    · simp at hv
    · simp only [↓reduceIte, encSend] at hv; split at hv
      · rename_i w hw; split at hv <;> cases List.mem_singleton.mp hv
        · exact fun _ _ ht => (List.mem_singleton.mp ht) ▸ lastSent_known hw
        · exact fun _ _ ht => (List.mem_append.mp ht).elim (received_known hle)
            fun h => (List.mem_singleton.mp h) ▸ lastSent_known hw
      · cases hv

theorem decVis_known {tr tr' : ExecTrace} (hle : tr ≤ tr') {stateIdx msgIdx : Nat} {wrapped : Bool}
    {v : VisEntry} (hv : v ∈ decVis tr tr' stateIdx msgIdx wrapped) : VisKnown tr' v := by
  unfold decVis at hv
  rcases List.mem_append.mp hv with hv | hv
  · rcases List.mem_append.mp hv with hv | hv
    · rcases hm : tr.getMessageSentAt msgIdx with _ | _ <;> rw [hm] at hv
      · cases hv
      · cases List.mem_singleton.mp hv
        exact fun _ _ ht => (List.mem_singleton.mp ht) ▸
          Bytes.AttackerKnows_le _ _ _ hle (getMessageSentAt_attackerKnows hm)
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv; exact visKnown_of_kind (Or.inl rfl)
  · rcases hp : receivedPlaintext tr tr' with _ | _ <;> rw [hp] at hv
    · cases hv
    · cases List.mem_singleton.mp hv; exact visKnown_of_kind (Or.inr (Or.inr rfl))

theorem aliceVis_known {tr tr' : ExecTrace} (hle : tr ≤ tr') {h : PQXDH.BundleHandles}
    {v : VisEntry} (hv : v ∈ aliceVis tr tr' h) : VisKnown tr' v := by
  rcases List.mem_cons.mp hv with rfl | hv
  · exact fun _ _ ht => received_known hle ht
  · exact visKnown_of_kind (Or.inl (aliceDraws_kind _ _ hv))

theorem bobVis_known {tr tr' : ExecTrace} (hle : tr ≤ tr') {mh : PQXDH.PreKeyMsgHandles}
    {opk : Option DY.Bytes} (hopk : ∀ t ∈ opk.toList, t.AttackerKnows tr') {v : VisEntry}
    (hv : v ∈ bobVis tr tr' mh opk) : VisKnown tr' v := by
  rcases List.mem_cons.mp hv with rfl | hv
  · exact fun _ t ht => (List.mem_append.mp ht).elim (received_known hle) (hopk t)
  · rcases List.mem_append.mp hv with hv | hv
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv; exact visKnown_of_kind (Or.inl rfl)
    · rcases hp : receivedPlaintext tr tr' with _ | _ <;> rw [hp] at hv
      · cases hv
      · cases List.mem_singleton.mp hv; exact visKnown_of_kind (Or.inr (Or.inr rfl))

theorem mem_stepView_cases {s : Step} {tr : ExecTrace} {wrapped : Bool} {v : VisEntry}
    (hv : v ∈ stepView s tr wrapped) :
    v ∈ (match s with
      | .aliceStart _ _ _ _ h => aliceVis tr (s.next tr) h
      | .bobStart b _ kh _ mh _ _ => bobVis tr (s.next tr) mh (bobOpkPk b kh tr)
      | .messageEncrypt _ stateIdx _ _ =>
        encDraws (newRandoms tr (s.next tr)) ++ encSendEntry tr (s.next tr) stateIdx wrapped
      | .messageEncryptAbort _ _ => encDraws (newRandoms tr (s.next tr))
      | .messageDecrypt _ stateIdx msgIdx _ _ | .messageDecryptSkipped _ stateIdx msgIdx _ _ _ =>
        decVis tr (s.next tr) stateIdx msgIdx wrapped
      | _ => []) ∨ v ∈ exposures tr (s.next tr) := by
  unfold stepView at hv
  rcases List.mem_append.mp hv with hown | hexp
  · left; split at hown
    · exact hown
    · exact (List.mem_filter.mp hown).1
  · exact Or.inr hexp

theorem stepView_known {s : Step} {tr : ExecTrace} {wrapped : Bool}
    (hReach : tr.Reachable reachability) {v : VisEntry} (hv : v ∈ stepView s tr wrapped) :
    VisKnown (s.next tr) v := by
  have hle : tr ≤ s.next tr := ((reachability.step s.toInput).2.run tr).2.property
  rcases mem_stepView_cases hv with hown | hexp
  · cases s with
    | aliceStart _ _ _ _ _ => exact aliceVis_known hle hown
    | bobStart _ _ _ _ _ _ _ =>
      exact bobVis_known hle (fun _ ht =>
        Bytes.AttackerKnows_le _ _ _ hle (bobOpkPk_known (OpkNetOK.of_reachable hReach) ht)) hown
    | messageEncrypt _ _ _ _ =>
      rcases List.mem_append.mp hown with hdr | hsend
      · exact visKnown_of_kind ((encDraws_kind _ hdr).elim Or.inl (Or.inr ∘ Or.inl))
      · unfold encSendEntry at hsend; split at hsend
        · rename_i w hw; split at hsend
          · rename_i ek ct hp; cases List.mem_singleton.mp hsend
            have ⟨hEk, hCt⟩ : ek.AttackerKnows tr ∧ ct.AttackerKnows tr := by
              unfold pendingPreKey DY.ExecTrace.getLocalStateAt sessionHandshakeEvents at hp
              split at hp
              · dsimp only at hp; split at hp
                · cases hp
                · obtain ⟨_, hpq, hi⟩ := List.exists_of_findSome?_eq_some hp
                  obtain ⟨_, _, hget⟩ := List.mem_filterMap.mp hpq
                  split at hi
                  · rename_i a b ikA ikB spk pqpk opk _ _ keys; cases hi
                    split at hget
                    · rename_i _ d' _; split at hget
                      · have hLog : tr.EventLoggedAt (PQXDH.PQXDHEvent.AliceDone a b ikA ikB spk pqpk opk ek ct keys) d' := by
                          simp only [DY.Trace.getEventAt_eq_1] at hget; simp only [DY.Trace.EventLoggedAt_eq_1]
                          rcases hat : (tr.at? d' : Option (DY.ProtocolEvent.ExecEntryT PQXDH.PQXDHEvent)) with _ | ⟨⟨_⟩⟩ <;>
                            simp [hat] at hget; subst hget; rfl
                        obtain ⟨_, _, rfl, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hNE, hNC, hL'⟩, _⟩ :=
                          (Symbolic.Swarm.COMPOSED.CompInv.spqrInv_of_reachable tr hReach).aliceDone
                            a b ikA ikB spk pqpk opk ek ct keys d' hLog
                        rw [DY.Trace.EventLoggedAt_eq_1] at hLog hL'; cases hL'.symm.trans hLog
                        exact ⟨Symbolic.Swarm.COMPOSED.CompTrace.NetMsgAt.attackerKnows hNE,
                          Symbolic.Swarm.COMPOSED.CompTrace.NetMsgAt.attackerKnows hNC⟩
                      · cases hget
                    · cases hget
                  · cases hi
              · cases hp
            intro _ _ ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
            rcases ht with rfl | rfl | rfl
            · exact Bytes.AttackerKnows_le _ _ _ hle hEk
            · exact Bytes.AttackerKnows_le _ _ _ hle hCt
            · exact lastSent_known hw
          · cases List.mem_singleton.mp hsend
            exact fun _ _ ht => (List.mem_singleton.mp ht) ▸ lastSent_known hw
          · cases hsend
        · cases hsend
    | messageEncryptAbort _ _ =>
      exact visKnown_of_kind ((encDraws_kind _ hown).elim Or.inl (Or.inr ∘ Or.inl))
    | messageDecrypt _ _ _ _ _ | messageDecryptSkipped _ _ _ _ _ _ => exact decVis_known hle hown
    | _ => cases hown
  · exact exposures_known hexp

theorem move_known (m : Move) {tr : ExecTrace} (hs : OpkNetOK tr) {v : VisEntry}
    (hv : v ∈ m.vis tr) : VisKnown (m.next tr) v := by
  have hle := m.le_next tr
  rcases List.mem_append.mp hv with hv | hv
  · cases m with
    | aliceStart _ _ _ _ _ _ => exact aliceVis_known hle (List.mem_of_mem_take hv)
    | bobStart _ _ _ _ _ _ _ _ =>
      exact bobVis_known hle (fun _ ht => Bytes.AttackerKnows_le _ _ _ hle (bobOpkPk_known hs ht))
        (List.mem_of_mem_take hv)
    | encrypt _ _ _ _ _ | encryptAbort _ _ | encryptFail _ _ _ => exact encVis_known hle hv
    | decrypt _ _ _ _ _ _ | decryptSkipped _ _ _ _ _ _ _ => exact decVis_known hle hv
    | reject _ =>
      rcases List.mem_cons.mp hv with rfl | hv
      · exact fun _ _ ht => nomatch ht
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv; exact visKnown_of_kind (Or.inl rfl)
    | _ => cases hv
  · exact exposures_known hv

private theorem runMoves_known : ∀ (L : List Move) {tr : ExecTrace}, OpkNetOK tr → ∀ {v : VisEntry},
    v ∈ (runMoves L tr).2 → VisKnown (runMoves L tr).1 v
  | [], _, _, _, hv => nomatch hv
  | m :: L, tr, hs, _, hv => by
    rw [runMoves_cons_snd] at hv; rw [runMoves_cons_fst]
    exact (List.mem_append.mp hv).elim (fun hm => (move_known m hs hm).mono (runMoves_le L (m.next tr)))
      (runMoves_known L (hs.next m))

/-- Every term of a visible `send`, `recv`, or `leak` entry of `runVis r ms` is attacker-known on
`runTraceMoves r ms`. -/
theorem runVis_known {r : ProtocolSetup} {ms : List Move} {v : VisEntry} (hv : v ∈ runVis r ms) :
    VisKnown (runTraceMoves r ms) v := runMoves_known _ opkNetOK_nil hv

theorem newSent_known {tr tr' : ExecTrace} {t : DY.Bytes}
    (ht : t ∈ (newIndices tr tr').filterMap fun i => tr'.getMessageSentAt i) :
    t.AttackerKnows tr' :=
  let ⟨_, _, hi⟩ := List.mem_filterMap.mp ht; getMessageSentAt_attackerKnows hi

/-- Every public setup message in `setupSent r` is attacker-known on `runTraceMoves r ms`. -/
theorem setupSent_known {r : ProtocolSetup} {ms : List Move} {t : DY.Bytes} (ht : t ∈ setupSent r) :
    t.AttackerKnows (runTraceMoves r ms) :=
  Bytes.AttackerKnows_le _ _ _ (setupTrace_le_runTrace r ms) (newSent_known ht)

/-! ## Prefix reachability and `ModelRun` closure -/

theorem runTrace_take_reach_append {r : ProtocolSetup} {ms δ : List Move}
    (hall : ∀ k, (runTraceMoves r (ms.take k)).Reachable reachability)
    (hδ : ∀ j, (runTraceMoves r (ms ++ δ.take j)).Reachable reachability) :
    ∀ k, (runTraceMoves r ((ms ++ δ).take k)).Reachable reachability := fun k => by
  rw [List.take_append]
  by_cases hk : k ≤ ms.length
  · simpa [Nat.sub_eq_zero_of_le hk] using hall k
  · rw [List.take_of_length_le (by omega)]; exact hδ _

theorem runTrace_take_reach_snoc {r : ProtocolSetup} {ms : List Move} {m : Move}
    (hall : ∀ k, (runTraceMoves r (ms.take k)).Reachable reachability)
    (hlast : (runTraceMoves r (ms ++ [m])).Reachable reachability) :
    ∀ k, (runTraceMoves r ((ms ++ [m]).take k)).Reachable reachability :=
  runTrace_take_reach_append hall fun
    | 0 => by simpa using hall ms.length
    | _ + 1 => by simpa using hlast

theorem movesAnchored_append : ∀ (ms₁ ms₂ : List Move) (tr : ExecTrace),
    MovesAnchored (ms₁ ++ ms₂) tr ↔ MovesAnchored ms₁ tr ∧ MovesAnchored ms₂ (runMoves ms₁ tr).1
  | [], _, _ => by simp [MovesAnchored]
  | m :: ms₁, ms₂, tr => by
    simp only [List.cons_append, MovesAnchored, runMoves_cons_fst,
      movesAnchored_append ms₁ ms₂ (m.next tr), and_assoc]

theorem compromisesCurrentFrom_append : ∀ (ms₁ ms₂ : List Move) (tr : ExecTrace),
    compromisesCurrentFrom tr (ms₁ ++ ms₂) =
      (compromisesCurrentFrom tr ms₁ && compromisesCurrentFrom (runMoves ms₁ tr).1 ms₂)
  | [], _, _ => by simp [compromisesCurrentFrom]
  | m :: ms₁, ms₂, tr => by
    simp only [List.cons_append, compromisesCurrentFrom, runMoves_cons_fst,
      compromisesCurrentFrom_append ms₁ ms₂ (m.next tr), Bool.and_assoc]

theorem ownSaltsFrom_append : ∀ (ms₁ ms₂ : List Move) (tr : ExecTrace),
    ownSaltsFrom tr (ms₁ ++ ms₂) =
      (ownSaltsFrom tr ms₁ && ownSaltsFrom (runMoves ms₁ tr).1 ms₂)
  | [], _, _ => by simp [ownSaltsFrom]
  | m :: ms₁, ms₂, tr => by
    simp only [List.cons_append, ownSaltsFrom, runMoves_cons_fst,
      ownSaltsFrom_append ms₁ ms₂ (m.next tr), Bool.and_assoc]

theorem peerFaithful_append {r : ProtocolSetup} {ms₁ ms₂ : List Move} :
    PeerFaithful r (ms₁ ++ ms₂) ↔ PeerFaithful r ms₁ ∧ PeerFaithful r ms₂ := List.forall_mem_append

theorem peerFaithful_snoc {r : ProtocolSetup} {ms : List Move} {m : Move}
    (h : PeerFaithful r ms) (hm : m.MatchesSetupPeer r) : PeerFaithful r (ms ++ [m]) :=
  peerFaithful_append.mpr ⟨h, fun _ hx => (List.mem_singleton.mp hx) ▸ hm⟩

/-- `ModelRun` is closed under taking prefixes of the move list. -/
theorem modelRun_prefix {r : ProtocolSetup} {ms₀ δ : List Move} (h : ModelRun r (ms₀ ++ δ)) :
    ModelRun r ms₀ := by
  obtain ⟨hsetup, hns, ⟨_, hanc, hall⟩, hcomp, hown, hpeer, hstate⟩ := h
  have hpref : ∀ k, (runTraceMoves r (ms₀.take k)).Reachable reachability := fun k => by
    by_cases hk : k ≤ ms₀.length
    · simpa [List.take_append_of_le_length hk] using hall k
    · simpa [List.take_of_length_le (by omega : ms₀.length ≤ k),
        List.take_append_of_le_length (Nat.le_refl ms₀.length)] using hall ms₀.length
  exact ⟨hsetup, fun m hm => hns m (List.mem_append_left _ hm),
    ⟨by simpa using hpref ms₀.length, ((movesAnchored_append ms₀ δ _).mp hanc).1, hpref⟩,
    (Bool.and_eq_true _ _ |>.mp (compromisesCurrentFrom_append ms₀ δ _ ▸ hcomp)).1,
    (Bool.and_eq_true _ _ |>.mp (ownSaltsFrom_append ms₀ δ _ ▸ hown)).1,
    (peerFaithful_append.mp hpeer).1,
    fun i j mi mj p k b hij hi hj hl hs hl' => by
      have hj' := (List.getElem?_eq_some_iff.mp hj).1
      have hi' := Nat.lt_trans hij hj'
      exact hstate i j mi mj p k b hij ((List.getElem?_append_left hi').trans hi)
        ((List.getElem?_append_left hj').trans hj) hl
        (by rwa [List.take_append_of_le_length (Nat.le_of_lt hi')]) hl'⟩

/-- Extends `ModelRun r ms` by a single move `m`. -/
theorem modelRun_snoc_of_old {r : ProtocolSetup} {ms : List Move} {m : Move} (hrun : ModelRun r ms)
    (h : (setupRandoms r).length = (if r.withOpk then 7 else 6) ∧ (∀ m' ∈ ms ++ [m], m'.isSetup = false) ∧
      ((runTraceMoves r (ms ++ [m])).Reachable reachability ∧ MovesAnchored (ms ++ [m]) (setupTrace r)) ∧
      compromisesCurrentFrom (setupTrace r) (ms ++ [m]) = true ∧
      ownSaltsFrom (setupTrace r) (ms ++ [m]) = true)
    (hpeer : m.MatchesSetupPeer r) (hstate : StateFaithful r (ms ++ [m])) :
    ModelRun r (ms ++ [m]) :=
  ⟨h.1, h.2.1, ⟨h.2.2.1.1, h.2.2.1.2, runTrace_take_reach_snoc hrun.2.2.1.2.2 h.2.2.1.1⟩,
    h.2.2.2.1, h.2.2.2.2, peerFaithful_snoc hrun.2.2.2.2.2.1 hpeer, hstate⟩

end DY.Libsignal.Composed.Refinement
