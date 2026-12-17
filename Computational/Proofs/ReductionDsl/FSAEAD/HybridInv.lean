/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Computational.Proofs.SpecLemmas.Reductions.Primitives.FSAEAD.CostedTables
public import LibsignalBinary.Specifications.CryptoGames.FSAEAD.HybridWith
import Computational.Proofs.CryptoGames.FSAEAD.HybridWithProofDefs

/-!
# Reachable-state invariants of the FS-AEAD hybrid games

Length and index bounds (`HInv`) on `HState` after `n` Figure 5 queries of `implWith` and
`multiImplWith`, bounding the fuel required by the costed `cumulativeChainPrgReduction` and
`multiSlotOtccaReduction` programs.
-/

public section

namespace CryptoGames.FSAEAD.Thm5

open OracleComp OracleSpec

variable {CK MK AD M C : Type}

/-- Reachable-state invariant of a hybrid run after `n` Fig. 5 queries. -/
structure HInv (maxSkip n : ℕ) (st : HState CK MK AD M C) : Prop where
  sent_le : st.lastSentIdx ≤ n
  recv_le : st.receiverIdx ≤ (maxSkip + 1) * n
  keys_sent : st.lastSentIdx ≤ st.keys.length
  keys_recv : st.receiverIdx ≤ st.keys.length
  keys_le : st.keys.length ≤ (maxSkip + 1) * n
  corr_le : ∀ c, st.senderCorruptedAt = some c → c ≤ st.lastSentIdx
  transit_len : st.inTransit.length ≤ n
  chal_len : st.challengesInTransit.length ≤ n
  skipped_sorted : st.skipped.Pairwise (· > ·)
  skipped_pos : ∀ i ∈ st.skipped, 1 ≤ i
  skipped_le : ∀ i ∈ st.skipped, i ≤ st.receiverIdx

namespace HInv

variable {maxSkip n : ℕ} {st : HState CK MK AD M C}

theorem init (b : Bool) : HInv maxSkip 0 ({ b } : HState CK MK AD M C) :=
  ⟨le_rfl, by simp, le_rfl, le_rfl, by simp, by simp,
    le_rfl, le_rfl, List.Pairwise.nil, by simp, by simp⟩

theorem mono (h : HInv maxSkip n st) {n'} (hn : n ≤ n') : HInv maxSkip n' st :=
  ⟨h.sent_le.trans hn, h.recv_le.trans (Nat.mul_le_mul_left _ hn), h.keys_sent, h.keys_recv,
    h.keys_le.trans (Nat.mul_le_mul_left _ hn), h.corr_le, h.transit_len.trans hn,
    h.chal_len.trans hn, h.skipped_sorted, h.skipped_pos, h.skipped_le⟩

theorem step {ms n : ℕ} {s s' : HState CK MK AD M C} (h : HInv ms n s)
    (hsent : s'.lastSentIdx ≤ s.lastSentIdx + 1)
    (hrecv : s'.receiverIdx ≤ s.receiverIdx + (ms + 1))
    (hks : s'.keys.length ≤ s.keys.length + (ms + 1))
    (hkS : s'.lastSentIdx ≤ s'.keys.length) (hkR : s'.receiverIdx ≤ s'.keys.length)
    (hcorr : ∀ c, s'.senderCorruptedAt = some c → c ≤ s'.lastSentIdx)
    (htr : s'.inTransit.length ≤ s.inTransit.length + 1)
    (hch : s'.challengesInTransit.length ≤ s.challengesInTransit.length + 1)
    (hs : s'.skipped.Pairwise (· > ·)) (hp : ∀ i ∈ s'.skipped, 1 ≤ i)
    (hl : ∀ i ∈ s'.skipped, i ≤ s'.receiverIdx) : HInv ms (n + 1) s' := by
  have e : (ms + 1) * (n + 1) = (ms + 1) * n + (ms + 1) := Nat.mul_succ _ _
  have h1 := h.sent_le; have h2 := h.recv_le; have h3 := h.keys_le
  have h4 := h.transit_len; have h5 := h.chal_len
  generalize (ms + 1) * n = a at h2 h3 e
  exact ⟨by omega, by omega, hkS, hkR, by omega, hcorr, by omega, by omega, hs, hp, hl⟩

private theorem send_step {ms n : ℕ} {st : HState CK MK AD M C} (h : HInv ms n st)
    (ks : List MK) (hks : ks.length = st.lastSentIdx + 1 - st.keys.length)
    (r : Record AD M (ℕ × C)) (ch : List ℕ) (hch : ch.length ≤ st.challengesInTransit.length + 1) :
    HInv ms (n + 1)
      { st with
        keys := st.keys ++ ks, lastSentIdx := st.lastSentIdx + 1,
        inTransit := r :: st.inTransit, challengesInTransit := ch } := by
  have := h.keys_sent; have := h.keys_recv; have k3 := h.corr_le
  exact h.step (by simp) (by simp) (by simp; omega) (by simp; omega) (by simp; omega)
    (fun c hc => by have := k3 c hc; simp; omega) (by simp) hch
    h.skipped_sorted h.skipped_pos h.skipped_le

end HInv

/-! ## Chain generation -/

section Gen

variable {ι : Type} {T : OracleSpec.{0, 0} ι} [MonadLiftT ProbComp (OracleComp T)]
  [SampleableType MK]
  (G : ℕ → PRGScheme CK (CK × MK)) (P : Params) (D : ℕ → ProbComp (CK × MK))

local notation "St" => HSt CK MK AD M C

theorem genStep_support (s : St) :
    ∀ z ∈ support ((genStep (m := OracleComp T) G P D).run s),
      ∃ K, z.2.1 = { s.1 with keys := s.1.keys ++ [K] } := by
  rcases s with ⟨h, sl⟩
  intro z hz
  cases sl with
  | seed w => simp [genStep] at hz; subst hz; exact ⟨_, rfl⟩
  | mat pos mt =>
    simp only [genStep, StateT.run_mk] at hz
    split at hz
    · simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz
      obtain ⟨K, -, rfl⟩ := hz; exact ⟨K, rfl⟩
    · simp at hz; subst hz; exact ⟨_, rfl⟩
  | unknown =>
    simp only [genStep, StateT.run_mk] at hz
    split at hz <;>
    · simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz
      obtain ⟨x, -, rfl⟩ := hz; exact ⟨_, rfl⟩

theorem genN_support : ∀ (n : ℕ) (s : St),
    ∀ z ∈ support ((genN (m := OracleComp T) G P D n).run s),
      ∃ ks : List MK, ks.length = n ∧ z.2.1 = { s.1 with keys := s.1.keys ++ ks }
  | 0, s, z, hz => by simp [genN] at hz; subst hz; exact ⟨[], rfl, by simp⟩
  | n + 1, s, z, hz => by
    simp only [genN, StateT.run_bind, support_bind, Set.mem_iUnion] at hz
    obtain ⟨y, hy, hz⟩ := hz
    obtain ⟨K, hK⟩ := genStep_support G P D s y hy
    obtain ⟨ks, hl, hks⟩ := genN_support n y.2 z hz
    refine ⟨K :: ks, by simp [hl], ?_⟩
    rw [hks, hK]; simp

theorem genUpTo_support (i : ℕ) (s : St) :
    ∀ z ∈ support ((genUpTo (m := OracleComp T) G P D i).run s),
      ∃ ks : List MK, ks.length = i - s.1.keys.length ∧
        z.2.1 = { s.1 with keys := s.1.keys ++ ks } := by
  intro z hz
  simp only [genUpTo, getH, onH, StateT.run_bind, StateT.run_mk, StateT.run_get,
    map_pure, pure_bind] at hz
  exact genN_support G P D _ s z hz

end Gen

/-! ## Receive postcondition, frames, and `multiImplWith_inv` -/

section Impl

variable {ι : Type} {T : OracleSpec.{0, 0} ι}

local notation "St" => HSt CK MK AD M C

def RecvPost (maxSkip : ℕ) (s : St) (z : Option (ℕ × M) × St) : Prop :=
  ∃ ks sk, z.2.1 = { s.1 with keys := s.1.keys ++ ks, skipped := sk } ∧
    ks.length ≤ maxSkip + 1 ∧ sk.Pairwise (· > ·) ∧ (∀ i ∈ sk, 1 ≤ i) ∧
    (∀ i ∈ sk, i ≤ max s.1.receiverIdx (z.1.elim 0 Prod.fst)) ∧
    (∀ r ∈ z.1, r.1 ≤ (s.1.keys ++ ks).length ∧ r.1 ≤ s.1.receiverIdx + (maxSkip + 1))

def RecvOK (ms : ℕ) {n : ℕ}
    (recv : Option M → AD → ℕ × C → StateT St (OracleComp T) (Option (ℕ × M))) : Prop :=
  ∀ hint a c (s : St), HInv ms n s.1 → ∀ z ∈ support ((recv hint a c).run s), RecvPost ms s z

private theorem recvPost_none {ms : ℕ} {h : HState CK MK AD M C} {sl sl' : Slot CK MK}
    {ks : List MK} (hks : ks.length ≤ ms + 1)
    (hs : h.skipped.Pairwise (· > ·)) (hp : ∀ i ∈ h.skipped, 1 ≤ i)
    (hl : ∀ i ∈ h.skipped, i ≤ h.receiverIdx) :
    RecvPost ms (h, sl) (none, { h with keys := h.keys ++ ks }, sl') :=
  ⟨ks, h.skipped, rfl, hks, hs, hp, by simpa using hl, by simp⟩

private theorem hInv_recv_none {ms n : ℕ} {st : HState CK MK AD M C} (h : HInv ms n st)
    {sl : Slot CK MK} {s' : St} (hp : RecvPost ms (st, sl) (none, s')) (w : Bool) :
    HInv ms (n + 1) { s'.1 with win := w } := by
  obtain ⟨ks, sk, hy1, hks, hs, hpos, hl, -⟩ := hp
  have := h.keys_sent; have := h.keys_recv; have k3 := h.corr_le
  simp only at hy1 hl; rw [hy1]; simp at hl
  exact h.step (by simp) (by simp) (by simp; omega) (by simp; omega) (by simp; omega)
    k3 (by simp) (by simp) hs hpos hl

private theorem hInv_recv_some {ms n : ℕ} {st : HState CK MK AD M C} (h : HInv ms n st)
    {sl : Slot CK MK} {i' : ℕ} {m' : M} {s' : St}
    (hp : RecvPost ms (st, sl) (some (i', m'), s')) (rmIdx : ℕ) (w lf ended : Bool) :
    HInv ms (n + 1)
      ({ s'.1 with receiverIdx := max s'.1.receiverIdx i', win := w, lf := lf,
                   ended := ended }.removeFromTransit rmIdx) := by
  obtain ⟨ks, sk, hy1, hks, hs, hpos, hl, hr⟩ := hp
  have := h.keys_sent; have := h.keys_recv; have k3 := h.corr_le
  simp only at hy1 hl hr; rw [hy1]; simp at hl hr
  have := List.length_filter_le (fun x : Record AD M (ℕ × C) => x.idx != rmIdx) st.inTransit
  have := List.length_filter_le (fun x : ℕ => x != rmIdx) st.challengesInTransit
  simp only [HState.removeFromTransit]
  exact h.step (by simp) (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega)
    k3 (by simp; omega) (by simp; omega) hs hpos (fun i hi => by have := hl i hi; simp; omega)

theorem multiDecIdx_frame (ae : AEADScheme MK (ℕ × AD) M C) (P : Params) (mSlot : ℕ)
    (ops : Option (SpecialOps AD M C (OracleComp T))) :
    ∀ h i a e (s : St),
      ∀ z ∈ support ((multiDecIdx ae (P.t.getD 0) mSlot ops h i a e).run s), z.2 = s := by
  intro h i a e s z hz
  cases h with
  | some msg => simp [multiDecIdx] at hz; subst hz; rfl
  | none =>
    simp only [multiDecIdx, getH, onH, StateT.run_bind, StateT.run_mk,
      StateT.run_get, map_pure, pure_bind] at hz
    split at hz <;> simp at hz <;>
      first | (subst hz; rfl) | (obtain ⟨_, _, rfl⟩ := hz; rfl)

variable [MonadLiftT ProbComp (OracleComp T)]

private theorem multiEncIdxWith_frame (ideal : ℕ × AD → ProbComp C)
    (ae : AEADScheme MK (ℕ × AD) M C) (P : Params) (mSlot : ℕ)
    (ops : Option (SpecialOps AD M C (OracleComp T))) :
    ∀ i a msg (s : St),
      ∀ z ∈ support ((multiEncIdxWith ideal ae (P.t.getD 0) mSlot ops i a msg).run s), z.2 = s := by
  intro i a msg s z hz
  simp only [multiEncIdxWith, getH, onH, sampleH, StateT.run_bind, StateT.run_mk,
    StateT.run_get, map_pure, pure_bind] at hz
  split at hz <;> (try split at hz) <;> simp at hz <;>
    first | (subst hz; rfl) | (obtain ⟨_, _, rfl⟩ := hz; rfl)

theorem senderKey_fst (G : ℕ → PRGScheme CK (CK × MK)) [SampleableType CK] (s : St) :
    ∀ z ∈ support ((senderKey (m := OracleComp T) (AD := AD) (M := M)
      (C := C) (MK := MK) G).run s), z.2.1 = s.1 := by
  rcases s with ⟨st, sl⟩
  intro z hz
  simp only [senderKey, getH, onH, StateT.run_bind, StateT.run_mk, StateT.run_get,
    map_pure, pure_bind] at hz
  split at hz
  · simp at hz; subst hz; rfl
  · simp only [reveal, StateT.run_mk] at hz
    split at hz
    · simp at hz; subst hz; rfl
    · simp at hz; obtain ⟨_, -, rfl⟩ := hz; rfl

private theorem multiReceiveH_post [SampleableType MK] (ae : AEADScheme MK (ℕ × AD) M C)
    (G : ℕ → PRGScheme CK (CK × MK)) (ms : ℕ) (P : Params) (mSlot : ℕ)
    (D : ℕ → ProbComp (CK × MK)) (ops : Option (SpecialOps AD M C (OracleComp T))) {n : ℕ} :
    RecvOK ms (n := n) (multiReceiveH ae G ms P mSlot D ops) := by
  rintro hint a ⟨i, e⟩ ⟨h, sl⟩ hI z hz
  have hs := hI.skipped_sorted; have hp := hI.skipped_pos
  have hl := hI.skipped_le; have hk := hI.keys_recv
  simp only at hs hp hl hk
  simp only [multiReceiveH, getH, onH, StateT.run_bind, StateT.run_mk, StateT.run_get,
    map_pure, pure_bind] at hz
  split_ifs at hz with h1 h2 h3
  · simp only [StateT.run_bind, support_bind, Set.mem_iUnion] at hz
    obtain ⟨y, hy, hz⟩ := hz
    have hy2 := multiDecIdx_frame ae P mSlot ops _ _ _ _ _ y hy
    rcases y with ⟨_ | msg, s'⟩ <;> simp only at hy2 <;> subst hy2
    · simp at hz; subst hz
      simpa using recvPost_none (ms := ms) (sl := sl) (sl' := sl) (ks := []) (by simp) hs hp hl
    · simp [modifyH, onH] at hz; subst hz
      have hi := hl i (by simpa using h1)
      refine ⟨[], h.skipped.filter (· != i), by cases h; simp, by simp, hs.filter _,
        fun j hj => hp j (List.mem_of_mem_filter hj),
        fun j hj => by have := hl j (List.mem_of_mem_filter hj); simp; omega, ?_⟩
      simp; omega
  · simp at hz; subst hz
    simpa using recvPost_none (ms := ms) (sl := sl) (sl' := sl) (ks := []) (by simp) hs hp hl
  · simp at hz; subst hz
    simpa using recvPost_none (ms := ms) (sl := sl) (sl' := sl) (ks := []) (by simp) hs hp hl
  · simp only [StateT.run_bind, support_bind, Set.mem_iUnion] at hz
    obtain ⟨g, hg, y, hy, hz⟩ := hz
    obtain ⟨ks, hks, hg1⟩ := genUpTo_support G P D i (h, sl) g hg
    have hy2 := multiDecIdx_frame ae P mSlot ops _ _ _ _ _ y hy
    rcases y with ⟨_ | msg, s'⟩ <;> simp only at hy2 <;> subst hy2
    · simp at hz; subst hz
      exact ⟨ks, h.skipped, by rw [hg1], by simp at hks; omega, hs, hp, by simpa using hl, by simp⟩
    · simp [modifyH, onH] at hz; subst hz
      simp only [not_or, not_le, not_lt] at h2
      refine ⟨ks, newSkipped h.receiverIdx i ++ h.skipped, by rw [hg1], by simp at hks; omega,
        List.pairwise_append.mpr ⟨?_, hs, fun a ha b hb => by
          simp [newSkipped] at ha; have := hl b hb; omega⟩,
        fun j hj => (List.mem_append.mp hj).elim (fun h' => by simp [newSkipped] at h'; omega) (hp j),
        fun j hj => (List.mem_append.mp hj).elim (fun h' => by simp [newSkipped] at h'; simp; omega)
          (fun h' => by have := hl j h'; simp; omega),
        by simp at hks ⊢; omega⟩
      simp only [newSkipped]
      rw [List.pairwise_reverse]
      exact List.pairwise_lt_range' (step := 1) (by omega)

theorem multiImplWith_inv [DecidableEq AD] [DecidableEq M] [DecidableEq C]
    [SampleableType MK] [SampleableType CK]
    (ideal : ℕ × AD → ProbComp C) (ae : AEADScheme MK (ℕ × AD) M C)
    (G : ℕ → PRGScheme CK (CK × MK)) (P : Params) (mSlot : ℕ)
    (D : ℕ → ProbComp (CK × MK)) (ops : Option (SpecialOps AD M C (OracleComp T)))
    {ms n : ℕ} (t : ℕ ⊕ _) (s : St) (h : HInv ms n s.1) :
    ∀ z ∈ support (((multiImplWith (m := OracleComp T) ideal ae G ms P mSlot D ops) t).run s),
      HInv ms (if t.isRight = true then n + 1 else n) z.2.1 := by
  rcases s with ⟨st, sl⟩
  intro z hz
  have hSame : ∀ {st' : HState CK MK AD M C},
      st'.lastSentIdx = st.lastSentIdx → st'.receiverIdx = st.receiverIdx →
      st'.keys = st.keys → (∀ c, st'.senderCorruptedAt = some c → c ≤ st'.lastSentIdx) →
      st'.inTransit = st.inTransit → st'.challengesInTransit = st.challengesInTransit →
      st'.skipped = st.skipped → HInv ms (n + 1) st' := by
    intro st' h1 h2 h3 h4 h5 h6 h7
    exact HInv.mono ⟨h1 ▸ h.1, h2 ▸ h.2, h1 ▸ h3 ▸ h.3, h2 ▸ h3 ▸ h.4, h3 ▸ h.5, h4,
      h5 ▸ h.7, h6 ▸ h.8, h7 ▸ h.9, h7 ▸ h.10, h2 ▸ h7 ▸ h.11⟩ (Nat.le_succ n)
  rcases t with u | (((((q | q) | u) | u) | q) | q)
  · simp only [multiImplWith, QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply,
      QueryImpl.ofLift_apply, StateT.run_monadLift, mem_support_bind_iff,
      support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨_, -, rfl⟩ := hz; exact h
  · change z ∈ support ((multiTransmitHWith ideal ae G P mSlot D ops q).run (st, sl)) at hz
    simp only [multiTransmitHWith, getH, onH, StateT.run_bind, StateT.run_mk, StateT.run_get,
      map_pure, pure_bind] at hz
    split_ifs at hz
    · simp at hz; subst hz; exact h.mono (Nat.le_succ n)
    · simp only [StateT.run_bind, support_bind, Set.mem_iUnion] at hz
      obtain ⟨g, hg, y, hy, hz⟩ := hz
      obtain ⟨ks, hks, hg1⟩ := genUpTo_support G P D _ _ g hg
      have hy2 := multiEncIdxWith_frame ideal ae P mSlot ops _ _ _ _ y hy
      simp [modifyH, onH] at hz; subst hz; rw [hy2, hg1]
      exact h.send_step ks hks _ _ (Nat.le_succ _)
  · change z ∈ support ((multiChallengeHWith ideal ae G P mSlot D ops q).run (st, sl)) at hz
    simp only [multiChallengeHWith, getH, onH, StateT.run_bind, StateT.run_mk, StateT.run_get,
      map_pure, pure_bind] at hz
    split_ifs at hz
    · simp at hz; subst hz; exact h.mono (Nat.le_succ n)
    all_goals
      simp only [StateT.run_bind, support_bind, Set.mem_iUnion] at hz
      obtain ⟨g, hg, y, hy, hz⟩ := hz
      obtain ⟨ks, hks, hg1⟩ := genUpTo_support G P D _ _ g hg
      have hy2 := multiEncIdxWith_frame ideal ae P mSlot ops _ _ _ _ y hy
      simp [modifyH, onH] at hz; subst hz; rw [hy2, hg1]
      exact h.send_step ks hks _ _ (by simp)
  · change z ∈ support ((corruptSenderH (m := OracleComp T) (AD := AD) (M := M) (C := C) (MK := MK) G P u).run (st, sl)) at hz
    simp only [corruptSenderH, getH, onH, StateT.run_bind, StateT.run_mk, StateT.run_get,
      map_pure, pure_bind] at hz
    split_ifs at hz
    · simp at hz; subst hz; exact h.mono (Nat.le_succ n)
    · simp [modifyH, onH] at hz; subst hz; exact hSame rfl rfl rfl h.6 rfl rfl rfl
    · simp only [StateT.run_bind, support_bind, Set.mem_iUnion] at hz
      obtain ⟨w, hw, hz⟩ := hz
      have hw1 := senderKey_fst G _ w hw
      simp [modifyH, onH] at hz; subst hz; rw [hw1]
      refine hSame rfl rfl rfl ?_ rfl rfl rfl
      intro c hc
      cases e : st.senderCorruptedAt with
      | none => simp [e] at hc ⊢; omega
      | some c' => simp [e] at hc ⊢; have := h.corr_le c' e; simp only at this; omega
  · change z ∈ support ((corruptReceiverH (m := OracleComp T) (AD := AD) (M := M) (C := C) (MK := MK) G P u).run (st, sl)) at hz
    simp only [corruptReceiverH, getH, onH, StateT.run_bind, StateT.run_mk, StateT.run_get,
      map_pure, pure_bind] at hz
    split_ifs at hz
    · simp at hz; subst hz; exact h.mono (Nat.le_succ n)
    · simp [modifyH, onH] at hz; subst hz; exact hSame rfl rfl rfl h.6 rfl rfl rfl
    · simp only [StateT.run_bind, support_bind, Set.mem_iUnion] at hz
      obtain ⟨⟨w, st', sl'⟩, hw, hz⟩ := hz
      have hw1 := senderKey_fst G _ (w, st', sl') hw
      simp only at hw1; subst hw1; simp [modifyH, onH] at hz; subst hz
      exact hSame rfl rfl rfl h.6 rfl rfl rfl
  · change z ∈ support ((multiDeliverH ae G ms P mSlot D ops q).run (st, sl)) at hz
    simp only [multiDeliverH, getH, onH, StateT.run_bind, StateT.run_mk, StateT.run_get,
      map_pure, pure_bind] at hz
    split_ifs at hz
    · simp at hz; subst hz; exact h.mono (Nat.le_succ n)
    split at hz
    · simp at hz; subst hz; exact h.mono (Nat.le_succ n)
    rename_i r _
    simp only [StateT.run_bind, support_bind, Set.mem_iUnion] at hz
    obtain ⟨y, hy, hz⟩ := hz
    have hp := multiReceiveH_post ae G ms P mSlot D ops _ _ _ _ h y hy
    rcases y with ⟨_ | ⟨i', m'⟩, s'⟩ <;> simp [modifyH, onH] at hz <;> subst hz
    · exact hInv_recv_none h hp _
    · exact hInv_recv_some h hp r.idx _ _ _
  · change z ∈ support ((multiInjectH ae G ms P mSlot D ops q).run (st, sl)) at hz
    simp only [multiInjectH, getH, onH, StateT.run_bind, StateT.run_mk, StateT.run_get,
      map_pure, pure_bind] at hz
    split_ifs at hz
    · simp at hz; subst hz; exact h.mono (Nat.le_succ n)
    simp only [StateT.run_bind, support_bind, Set.mem_iUnion] at hz
    obtain ⟨y, hy, hz⟩ := hz
    have hp := multiReceiveH_post ae G ms P mSlot D ops _ _ _ _ h y hy
    rcases y with ⟨_ | ⟨i', m'⟩, s'⟩
    · simp at hz; subst hz; simpa using hInv_recv_none h hp s'.1.win
    · simp [modifyH, onH] at hz; subst hz; exact hInv_recv_some h hp i' _ _ _

end Impl

end CryptoGames.FSAEAD.Thm5
