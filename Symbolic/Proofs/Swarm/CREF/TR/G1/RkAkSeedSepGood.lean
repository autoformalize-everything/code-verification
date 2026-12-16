/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.COMPOSED.CompTrace -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.HonestSkelLocal -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.MacKdfSafeTR -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.MacKdfSafeTRStrong -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.OneSidedPeel -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.RkSpine -- proof-setup: allow-public-import
public import Symbolic.Specifications.Concrete.ExternInterpretation
public import Symbolic.Specifications.Model.Composed
public import Symbolic.Specifications.Model.Instance
public import Symbolic.Specifications.Refinement.Concretization
public import Symbolic.Specifications.Refinement.ModelTraces
import DY.Trace.Basic
import DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Manipulation
import Symbolic.Proofs.DyWP.CompStepWP
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.TrWireMsg
import Symbolic.Proofs.Swarm.COMPOSED.CompHsClass
import Symbolic.Proofs.Swarm.COMPOSED.CompInv
import Symbolic.Proofs.Swarm.COMPOSED.CompPubInv
import Symbolic.Proofs.Swarm.COMPOSED.CompTermAlgebra
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.Stage1Kyber
import Symbolic.Proofs.Swarm.CREF.TR.G1.CanonLocal
import Symbolic.Proofs.Swarm.CREF.TR.BobSessionSidInv
import Symbolic.Proofs.Swarm.CREF.TR.RecvDecStepMac
import Symbolic.Proofs.Swarm.Leaves.IC13_Stage1Kyber

/-!
# Relaxed Seed Separation Definitions, `Good` Predicate, and KDF Shape Algebra

Defines `AliceDoneKeys`, `BobDoneKeys`, `RecvRoot`, `RkInter`, `RootX`, the link/twin interfaces
(`RecvLinkStored`, `RecvLinkSkipped`, `AliceBobTwin`, `RkTwinStmt`, `RkTwinStoredStmt`,
`RootTwinStmt`), `aliceDone_twin`, `Good`, KDF injectivity/shape lemmas, and `spineDown_good`.
-/

public section

set_option autoImplicit false
cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.TR.G1

open DY DY.Comparse DY.DiffieHellman DY.Libsignal.TripleRatchet
open DY.Libsignal.Composed DY.Libsignal.Composed.Refinement
open DY.Libsignal.PQXDH (PQXDHState PQXDHEvent HandshakeKeys BundleHandles BobKeyHandles
  PreKeyMsgHandles)
open Symbolic.Swarm.CREF.TR Symbolic.Swarm.COMPOSED
open Symbolic.Swarm.COMPOSED.CompTrace (NetE RndE TRStE PQEvE TREvE CEvE TRStateStoredAt
  trStateStoredAt_mono trStateStoredAt_append_other trStateStoredAt_append_same
  pqxdhStoredAt_mono eventLoggedAt_mono eventLoggedAt_here)
open Symbolic.Swarm.COMPOSED.CompInv (SpqrInv spqrInv_of_reachable)
open Symbolic.Proofs.DyWP.CompStepWP (reachability_of_steps reachability_of_steps_le)
open Symbolic.Proofs.Swarm.CREF.TR.G1.StepWP

attribute [local instance 2000]
  DY.Libsignal.Composed.instHasExecBytes
  DY.Libsignal.Composed.instHasExecTrace

unseal DY.Bytes in
theorem randTerm_timestamp_inj {t₁ t₂ n₁ n₂ : Nat}
    (h : randTerm t₁ n₁ = randTerm t₂ n₂) : t₁ = t₂ := by
  have h1 := DY.BytesView.view_pack (SubF := DY.Random.Random) { timestamp := t₁, size := n₁ }
  have h2 := DY.BytesView.view_pack (SubF := DY.Random.Random) { timestamp := t₂, size := n₂ }
  change DY.Bytes.view? (randTerm t₁ n₁) _ = _ at h1
  change DY.Bytes.view? (randTerm t₂ n₂) _ = _ at h2
  rw [h, h2] at h1
  injection h1 with h1; injection h1 with ht _
  exact ht.symm

/-- Every DH public key timestamp occurring as
`X25519.normalizeX25519Key pk = dhPk (randTerm c 32)` is `< t`. -/
@[expose] def PeerLtAt (t : Nat) (pk : DY.Bytes) : Prop :=
  ∀ c : Nat, X25519.normalizeX25519Key pk = dhPk (randTerm c 32) → c < t

private theorem peerLtAt_mono {t₁ t₂ : Nat} {pk : DY.Bytes} (hle : t₁ ≤ t₂)
    (h : PeerLtAt t₁ pk) : PeerLtAt t₂ pk :=
  fun c hc => Nat.lt_of_lt_of_le (h c hc) hle

private theorem randAt_lt_len {tr : ExecTrace} {c n : Nat}
    (h : CompInv.RandAt tr c n) : c < tr.length := by
  unfold CompInv.RandAt Trace.at? at h
  split at h <;> [assumption; cases h]

private theorem lt_of_dhClass_rand32 {tr : ExecTrace} {c : Nat}
    (h : CompInv.DhClass tr (randTerm c 32)) : c < tr.length := by
  rcases h with ⟨_, t, heq, hr, _⟩ | ⟨_, t, heq, hr, _⟩ | ⟨_, t, heq, hr, _⟩ |
    ⟨t, heq, hr, _⟩ | ⟨t, heq, _, _, hr, _⟩ | ⟨t, _, heq, hr, _⟩ <;>
  (obtain ⟨rfl, _⟩ := CompInv.rnd_inj heq; exact randAt_lt_len hr)

private theorem lt_of_pqClass_rand32 {tr : ExecTrace} {c : Nat}
    (h : CompInv.PQClass tr (randTerm c 32)) : c < tr.length := by
  rcases h with ⟨_, t, heq, hr, _⟩
  obtain ⟨rfl, _⟩ := CompInv.rnd_inj heq; exact randAt_lt_len hr

private theorem lt_of_randExposed_rand32 {tr : ExecTrace} {c : Nat}
    (h : CompInv.RandExposed tr (randTerm c 32)) : c < tr.length := by
  rcases h with ⟨p, h, _⟩ | ⟨b, h, _⟩ | ⟨b, h, _⟩ | ⟨b, h, _⟩ | ⟨h, _⟩ |
    ⟨h, _⟩ | ⟨h | h, _⟩ | h
  · exact lt_of_dhClass_rand32 (.inl ⟨p, h⟩)
  · exact lt_of_dhClass_rand32 (.inr (.inl ⟨b, h⟩))
  · exact lt_of_pqClass_rand32 ⟨b, h⟩
  · exact lt_of_dhClass_rand32 (.inr (.inr (.inl ⟨b, h⟩)))
  · exact lt_of_dhClass_rand32 h
  · exact lt_of_pqClass_rand32 h
  · exact lt_of_dhClass_rand32 (.inr (.inr (.inr (.inr (.inl h)))))
  · exact lt_of_dhClass_rand32 (.inr (.inr (.inr (.inr (.inr h)))))
  · rcases h with ⟨t, _, _, heq, hr, _⟩ | ⟨t, _, _, heq, _, hr, _⟩ <;>
      (obtain ⟨rfl, _⟩ := CompInv.rnd_inj heq; exact randAt_lt_len hr)

private theorem peerLtAt_of_pub {tr : ExecTrace} (hinv : SpqrInv tr) {pk : DY.Bytes}
    (hpub : CompInv.Pub tr pk) : PeerLtAt tr.length pk := by
  intro c hk
  have hx : CompInv.Pub tr (dhPk (randTerm c 32)) :=
    hk ▸ CompInv.CompPubInv.Pub.normalizeX25519Key hinv hpub
  rcases CompInv.CompPubInv.Pub.inv_dhPk hinv hx with hdh | hr
  · exact lt_of_dhClass_rand32 hdh
  · exact lt_of_randExposed_rand32 (CompInv.CompPubInv.Pub.inv_rand hinv hr)

private theorem peerLtAt_of_parseTrSignalMsg {tr : ExecTrace} (hinv : SpqrInv tr)
    {raw : DY.Bytes} {msg : TRSignalMsg} (hraw : raw.AttackerKnows tr)
    (hparse : parseTrSignalMsg raw = some msg) : PeerLtAt tr.length msg.ratchetKey := by
  apply peerLtAt_of_pub hinv
  have hpub := CompInv.CompPubInv.Pub.of_attackerKnows hinv hraw
  unfold parseTrSignalMsg at hparse; dsimp only [bind, Option.bind] at hparse
  rcases hsplit : Concat.split raw (raw.length - Trunc.trunc8Length) with _ | ⟨wire, mac⟩
  · rw [hsplit] at hparse; cases hparse
  rw [hsplit] at hparse; dsimp only at hparse
  have hraw_eq := (Concat.concat_split raw (raw.length - Trunc.trunc8Length) wire mac hsplit).symm
  have hwire_pub := (CompInv.CompPubInv.Pub.inv_cat hinv (hraw_eq ▸ hpub)).1
  rcases hfields : TrWire.trWireMsgFields? wire with _ | x
  · rw [hfields] at hparse; cases hparse
  rw [hfields] at hparse; dsimp only [pure] at hparse; injection hparse with hmsg_eq
  have hrk_eq : msg.ratchetKey = x.senderRatchetKey := by rw [← hmsg_eq]
  rw [hrk_eq]; rw [TrWire.trWireMsg_of_fields? hfields] at hwire_pub
  exact (CompInv.CompPubInv.Pub.inv_trWire hinv hwire_pub).1

/-! ## `RkPairUniqInv` and Reachability -/

private structure RkPairUniqInv (tr : ExecTrace) : Prop where
  dhs_bound : ∀ p st idx, TRStateStoredAt p st idx tr → ∃ t < tr.length,
    st.dhs = randTerm t 32 ∧ ∃ rk_p pk_p, PeerLtAt t pk_p ∧
      st.rk = (createChain rk_p pk_p (randTerm t 32)).1
  pair_uniq : ∀ p₁ st₁ idx₁ p₂ st₂ idx₂,
    TRStateStoredAt p₁ st₁ idx₁ tr → TRStateStoredAt p₂ st₂ idx₂ tr →
    st₁.dhs = st₂.dhs → st₁.rk = st₂.rk ∧ p₁ = p₂

private theorem rkPairUniqInv_append_other {tr : ExecTrace} {E : Type}
    [ExecTraceTypes.Has E] {e : E} (h : RkPairUniqInv tr)
    (hst : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) :
      Option CompTrace.TRStEntry) = none := by rfl) :
    RkPairUniqInv (tr.append e) where
  dhs_bound p st idx hs := by
    obtain ⟨t, ht, hdhs, hrk⟩ := h.dhs_bound p st idx (trStateStoredAt_append_other hst hs)
    exact ⟨t, Nat.lt_of_lt_of_le ht (Trace.length_le _ _ (Trace.append_le _ _)), hdhs, hrk⟩
  pair_uniq p₁ st₁ i₁ p₂ st₂ i₂ hs₁ hs₂ heq :=
    h.pair_uniq p₁ st₁ i₁ p₂ st₂ i₂ (trStateStoredAt_append_other hst hs₁)
      (trStateStoredAt_append_other hst hs₂) heq

private theorem rkPairUniqInv_append_st_copy {tr : ExecTrace} (p : Participant)
    {st st₀ : TRState} {idx₀ : Nat} (hst₀ : TRStateStoredAt p st₀ idx₀ tr)
    (hdhs : st.dhs = st₀.dhs) (hrk : st.rk = st₀.rk) (h : RkPairUniqInv tr) :
    RkPairUniqInv (tr.append (TRStE p st)) where
  dhs_bound p' st' idx hs := by
    rcases trStateStoredAt_append_same hs with ⟨_, hs'⟩ | ⟨_, rfl, rfl⟩
    · obtain ⟨t, ht, hd, hr⟩ := h.dhs_bound p' st' idx hs'
      exact ⟨t, Nat.lt_of_lt_of_le ht (Trace.length_le _ _ (Trace.append_le _ _)), hd, hr⟩
    · obtain ⟨t, ht, hd, rk_p, pk_p, hplt, hr⟩ := h.dhs_bound p st₀ idx₀ hst₀
      exact ⟨t, Nat.lt_of_lt_of_le ht (Trace.length_le _ _ (Trace.append_le _ _)),
        hdhs.trans hd, rk_p, pk_p, hplt, hrk.trans hr⟩
  pair_uniq p₁ st₁ i₁ p₂ st₂ i₂ hs₁ hs₂ heq := by
    rcases trStateStoredAt_append_same hs₁ with ⟨_, hs₁'⟩ | ⟨_, rfl, rfl⟩ <;>
      rcases trStateStoredAt_append_same hs₂ with ⟨_, hs₂'⟩ | ⟨_, rfl, rfl⟩
    · exact h.pair_uniq p₁ st₁ i₁ p₂ st₂ i₂ hs₁' hs₂' heq
    · have ⟨hr, hp⟩ := h.pair_uniq p₁ st₁ i₁ p st₀ idx₀ hs₁' hst₀ (heq.trans hdhs)
      exact ⟨hr.trans hrk.symm, hp⟩
    · have ⟨hr, hp⟩ := h.pair_uniq p st₀ idx₀ p₂ st₂ i₂ hst₀ hs₂' (hdhs.symm.trans heq)
      exact ⟨hrk.trans hr, hp⟩
    · exact ⟨rfl, rfl⟩

private theorem rkPairUniqInv_append_st_fresh {tr₀ tr : ExecTrace} (p : Participant)
    {st : TRState} {t_new : Nat} (hJ₀ : RkPairUniqInv tr₀) (hnns : NoNewTRStore tr₀ tr)
    (ht_ge : tr₀.length ≤ t_new) (ht_lt : t_new < tr.length)
    (hdhs : st.dhs = randTerm t_new 32)
    (hrk : ∃ rk_p pk_p, PeerLtAt t_new pk_p ∧ st.rk = (createChain rk_p pk_p (randTerm t_new 32)).1)
    (h : RkPairUniqInv tr) : RkPairUniqInv (tr.append (TRStE p st)) := by
  have hfresh : ∀ p' st' idx', TRStateStoredAt p' st' idx' tr → st'.dhs ≠ randTerm t_new 32 := by
    intro p' st' idx' hs heq
    obtain ⟨t, ht, hd, _⟩ := hJ₀.dhs_bound p' st' idx' (hnns p' st' idx' hs)
    have := randTerm_timestamp_inj (hd.symm.trans heq); omega
  refine ⟨fun p' st' idx hs => ?_, fun p₁ st₁ i₁ p₂ st₂ i₂ hs₁ hs₂ heq => ?_⟩
  · rcases trStateStoredAt_append_same hs with ⟨_, hs'⟩ | ⟨_, rfl, rfl⟩
    · obtain ⟨t, ht, hd, hr⟩ := h.dhs_bound p' st' idx hs'
      exact ⟨t, Nat.lt_of_lt_of_le ht (Trace.length_le _ _ (Trace.append_le _ _)), hd, hr⟩
    · exact ⟨t_new, Nat.lt_of_lt_of_le ht_lt (Trace.length_le _ _ (Trace.append_le _ _)), hdhs, hrk⟩
  · rcases trStateStoredAt_append_same hs₁ with ⟨_, hs₁'⟩ | ⟨_, rfl, rfl⟩ <;>
      rcases trStateStoredAt_append_same hs₂ with ⟨_, hs₂'⟩ | ⟨_, rfl, rfl⟩
    · exact h.pair_uniq p₁ st₁ i₁ p₂ st₂ i₂ hs₁' hs₂' heq
    · exact absurd (heq.trans hdhs) (hfresh p₁ st₁ i₁ hs₁')
    · exact absurd (hdhs.symm.trans heq).symm (hfresh p₂ st₂ i₂ hs₂')
    · exact ⟨rfl, rfl⟩

private theorem rkPairUniqInv_logSkippedKeys (s : SessionInfo) (pk : DY.Bytes)
    (rIdx src k : Nat) (ck : DY.Bytes) (n : UInt32) (tr : ExecTrace) (hJ : RkPairUniqInv tr) :
    RkPairUniqInv ((logSkippedKeys s pk rIdx src ck n k).run tr).2.val :=
  logSkippedKeys_preserves (P := fun _ _ => True)
    (fun _ h => h) (fun h => h) (fun _ hI => rkPairUniqInv_append_other hI)
    s pk rIdx src k ck n tr trivial hJ

private theorem rkPairUniqInv_reachable {tr : ExecTrace} (hreach : ReachableTrace tr) :
    RkPairUniqInv tr :=
  reachability_of_steps RkPairUniqInv
    ⟨fun _ _ _ h => by simp [TRStateStoredAt, Trace.at?, DY.Trace.length_eq_1] at h,
     fun _ _ _ _ _ _ h => by simp [TRStateStoredAt, Trace.at?, DY.Trace.length_eq_1] at h⟩
    (fun _ _ h => rkPairUniqInv_append_other h) (fun _ _ h => rkPairUniqInv_append_other h)
    (fun _ _ h => rkPairUniqInv_append_other h) (fun _ _ _ h => rkPairUniqInv_append_other h)
    (fun _ _ _ _ h => rkPairUniqInv_append_other h)
    (fun a b idH regB bh tr hR hJ => by
      have hinv := spqrInv_of_reachable _ hR
      refine preserves_aliceStart_at a b idH regB bh hJ (rkPairUniqInv_append_other hJ)
        fun ikA ikB _ spk pqpk opk _ _ _ hspk _ _ _ hnns08 => ?_
      let tr2 := (tr.append (RndE 32)).append (RndE 32)
      have hge : tr.length ≤ tr2.length := by
        simp [tr2, DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega
      have hspk_lt := peerLtAt_mono hge
        (peerLtAt_of_pub hinv (CompInv.CompPubInv.Pub.of_attackerKnows hinv hspk.attackerKnows))
      exact rkPairUniqInv_append_st_fresh a hJ hnns08 hge
        (by simp [tr2, DY.Trace.append_eq_1, DY.Trace.length_eq_2])
        rfl ⟨_, _, hspk_lt, rfl⟩
        (rkPairUniqInv_append_other (rkPairUniqInv_append_other (rkPairUniqInv_append_other
          (rkPairUniqInv_append_other (rkPairUniqInv_append_other (rkPairUniqInv_append_other
            (rkPairUniqInv_append_other (rkPairUniqInv_append_other hJ)))))))))
    (fun b a kh regA mh pq sp tr hR hJ => by
      have hinv := spqrInv_of_reachable _ hR
      refine preserves_bobStart_at b a kh regA mh pq sp hJ
        (rkPairUniqInv_append_other ·) (fun _ _ _ _ _ h => rkPairUniqInv_append_other h)
        (fun _ _ h => rkPairUniqInv_append_other h) (fun _ _ _ h => rkPairUniqInv_append_other h)
        (fun _ _ h => rkPairUniqInv_append_other h)
        fun _ _ _ _ _ _ _ _ _ msg _ _ _ _ _ _ tr_pre _ _ hraw_ak hparse _ _ _
          _ hlt_pre _ hle14 _ hle47 hnns07 hJ4 =>
          ⟨rkPairUniqInv_logSkippedKeys _ _ _ _ _ _ _ _ hJ4, fun hJ7 =>
            rkPairUniqInv_append_st_fresh b hJ hnns07 (Nat.le_refl _)
              (Nat.lt_of_lt_of_le hlt_pre (Trace.length_le _ _
                (Trace.le_trans _ _ _ (Trace.append_le tr_pre _) (Trace.le_trans _ _ _ hle14 hle47))))
              rfl ⟨_, msg.ratchetKey, peerLtAt_of_parseTrSignalMsg hinv hraw_ak hparse, rfl⟩ hJ7⟩)
    (fun me stH coins pq tr _ _ hJ => preserves_messageEncrypt_at me stH coins pq hJ
      (fun _ _ h => rkPairUniqInv_append_other h)
      (fun _ _ _ h => rkPairUniqInv_append_other h)
      (fun _ _ _ h => rkPairUniqInv_append_other h)
      fun st _ hst _ hle03 hle35 hJ5 => rkPairUniqInv_append_other
        (rkPairUniqInv_append_st_copy me
          (trStateStoredAt_mono (Trace.le_trans _ _ _ hle03 hle35) hst) rfl rfl hJ5))
    (fun me stH msgH pq sp tr hR _ hJ => by
      have hinv := spqrInv_of_reachable _ hR
      refine preserves_messageDecrypt_at me stH msgH pq sp hJ
        (rkPairUniqInv_append_other ·) (fun _ _ _ _ _ _ h => rkPairUniqInv_append_other h)
        (fun _ _ _ h => rkPairUniqInv_append_other h)
        fun st0 st _ _ _ msg _ _ _ _ _ _ _ hst0 hraw_ak hparse hspec _ _ _
          hle_t hlt_t _ hle_t7 hnns07 hJt =>
          ⟨rkPairUniqInv_logSkippedKeys _ _ _ _ _ _ _ _ hJt, fun hJ7 => by
            rcases hspec with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
            · exact rkPairUniqInv_append_st_copy me
                (trStateStoredAt_mono (Trace.le_trans _ _ _ hle_t hle_t7) hst0) rfl rfl hJ7
            · exact rkPairUniqInv_append_st_fresh me hJ hnns07 (Nat.le_refl _)
                (Nat.lt_of_lt_of_le hlt_t (Trace.length_le _ _ hle_t7))
                rfl ⟨_, msg.ratchetKey, peerLtAt_of_parseTrSignalMsg hinv hraw_ak hparse, rfl⟩ hJ7⟩)
    (fun me stH msgH evH pq sp tr _ _ hJ => preserves_messageDecryptSkipped_at me stH msgH evH pq sp hJ
      (fun _ _ _ _ _ h => rkPairUniqInv_append_other h)
      (fun _ _ _ h => rkPairUniqInv_append_other h)
      fun _ _ _ _ _ _ _ _ _ _ _ _ hst _ _ _ hle04 hJ4 =>
        rkPairUniqInv_append_st_copy me (trStateStoredAt_mono hle04 hst) rfl rfl hJ4)
    hreach

/-- On any reachable trace `tr`, if `st₁` and `st₂` are stored states with `st₁.dhs = st₂.dhs`,
then `st₁.rk = st₂.rk` and `p₁ = p₂`. -/
theorem trStateStoredAt_rk_eq_of_dhs_eq {tr : ExecTrace} (hreach : ReachableTrace tr)
    {p₁ p₂ : Participant} {st₁ st₂ : TRState} {idx₁ idx₂ : Nat}
    (hst₁ : TRStateStoredAt p₁ st₁ idx₁ tr) (hst₂ : TRStateStoredAt p₂ st₂ idx₂ tr)
    (hdhs : st₁.dhs = st₂.dhs) : st₁.rk = st₂.rk ∧ p₁ = p₂ :=
  (rkPairUniqInv_reachable hreach).pair_uniq p₁ st₁ idx₁ p₂ st₂ idx₂ hst₁ hst₂ hdhs

theorem trStateStoredAt_rk_createChain {tr : ExecTrace} (hreach : ReachableTrace tr)
    {p : Participant} {st : TRState} {idx : Nat} (hst : TRStateStoredAt p st idx tr) :
    ∃ t < tr.length, st.dhs = randTerm t 32 ∧
      ∃ rk_p pk_p, PeerLtAt t pk_p ∧ st.rk = (createChain rk_p pk_p (randTerm t 32)).1 :=
  (rkPairUniqInv_reachable hreach).dhs_bound p st idx hst

/-! ## Stored-State Root-Key Corollaries -/

abbrev _root_.Symbolic.Swarm.COMPOSED.CompTrace.PQXDHStateStoredAt
    (b : Participant) (st : PQXDHState) (idx : Nat) (tr : ExecTrace) : Prop :=
  CompTrace.PQXDHStoredAt tr b st idx

theorem stored_rk_eq_of_dhs_eq {T : ExecTrace} (hT : ReachableTrace T)
    {p₁ p₂ : Participant} {st₁ st₂ : TRState} {i₁ i₂ : Nat}
    (h₁ : TRStateStoredAt p₁ st₁ i₁ T) (h₂ : TRStateStoredAt p₂ st₂ i₂ T)
    (hd : st₁.dhs = st₂.dhs) : st₁.rk = st₂.rk :=
  (trStateStoredAt_rk_eq_of_dhs_eq hT h₁ h₂ hd).1

/-- A stored ratchet secret `st.dhs` is never a signed-prekey secret. -/
theorem stored_dhs_ne_spkSk {T : ExecTrace} (hT : ReachableTrace T)
    {p b : Participant} {st : TRState} {i idx t : Nat} (h : TRStateStoredAt p st i T)
    (hspk : CompTrace.PQXDHStateStoredAt b { kind := .signedPrekey, sk := randTerm t 32 } idx T) :
    st.dhs ≠ randTerm t 32 := by
  intro hdhs
  have hinv := spqrInv_of_reachable T hT
  obtain ⟨_, _, _, _, _, hdhs_cls, _⟩ := hinv.trStOK p st i h
  obtain ⟨t_s, heq_s, _, hr64, _⟩ := hinv.stOK b { kind := .signedPrekey, sk := randTerm t 32 } idx hspk
  obtain ⟨rfl, _⟩ := CompInv.rnd_inj heq_s
  rcases hdhs_cls with ⟨_, heq_a, _, _, _, _, _, _, _, _, _, _, _, _, _, hnet, _⟩ |
      ⟨_, _, heq_r, _, hnet⟩
  · rw [hdhs] at heq_a; obtain ⟨rfl, _⟩ := CompInv.rnd_inj heq_a
    exact CompInv.HsClassHelpers.randAt_not_netAt hr64 hnet
  · rw [hdhs] at heq_r; obtain ⟨rfl, _⟩ := CompInv.rnd_inj heq_r
    exact CompInv.HsClassHelpers.randAt_not_netAt hr64 hnet

/-- The peer key of a stored state's root was received before its own `dhs` was drawn. -/
theorem stored_peer_lt {T : ExecTrace} (hT : ReachableTrace T)
    {p : Participant} {st : TRState} {i : Nat} (h : TRStateStoredAt p st i T)
    {rk1 k : DY.Bytes} {c s : Nat} (hdhs : st.dhs = randTerm s 32)
    (hrk : st.rk = (createChain rk1 k st.dhs).1)
    (hk : X25519.normalizeX25519Key k = dhPk (randTerm c 32)) : c < s := by
  obtain ⟨t, _, hdhs_t, rk_p, pk_p, hpeer_lt, hrk_t⟩ := trStateStoredAt_rk_createChain hT h
  obtain rfl := randTerm_timestamp_inj (hdhs.symm.trans hdhs_t)
  rw [hdhs] at hrk
  have hagree := (CompTermAlgebra.createChain_fst_inj (hrk_t.symm.trans hrk)).2
  unfold DY.Libsignal.PQXDH.agree at hagree; rw [hk] at hagree
  rcases CompTermAlgebra.dh_eq_dh_dhPk_cases hagree with ⟨hpk_eq, _⟩ | ⟨hpk_eq, hsk_eq⟩
  · exact hpeer_lt c hpk_eq
  · rw [hsk_eq] at hpk_eq; exact hpeer_lt c hpk_eq

/-! ## Root-Key History (`RkHistBase`, `RkHistStep`, `rkHist_of_stored`) -/

/-- A root key produced by a `dhRatchetStep` from an earlier stored `TRState` at `i' < i` on `T`. -/
@[expose] def RkHistStep (T : ExecTrace) (i : Nat) (st : TRState) : Prop :=
  ∃ (p' : Participant) (st' : TRState) (i' : Nat) (pk : DY.Bytes), i' < i ∧
    TRStateStoredAt p' st' i' T ∧
    st.rk = (createChain (createChain st'.rk pk st'.dhs).1 pk st.dhs).1

/-- Initial stored root-key forms produced by `aliceStart` and `bobStart`. -/
@[expose] def RkHistBase (T : ExecTrace) (st : TRState) : Prop :=
  (∃ (a b : Participant) (ikA ikB spk pqpk : DY.Bytes) (opk : Option DY.Bytes)
     (ek ct : DY.Bytes) (keys : HandshakeKeys) (j : Nat),
     T.EventLoggedAt (PQXDHEvent.AliceDone a b ikA ikB spk pqpk opk ek ct keys) j ∧
     st.rk = (createChain keys.rk spk st.dhs).1) ∨
  (∃ (b a : Participant) (ikB ikA spk pqpk : DY.Bytes) (opk : Option DY.Bytes)
     (ek ct : DY.Bytes) (keys : HandshakeKeys) (j t idx : Nat) (pk : DY.Bytes),
     T.EventLoggedAt (PQXDHEvent.BobDone b a ikB ikA spk pqpk opk ek ct keys) j ∧
     CompTrace.PQXDHStoredAt T b { kind := .signedPrekey, sk := randTerm t 32 } idx ∧
     st.rk = (createChain (createChain keys.rk pk (randTerm t 32)).1 pk st.dhs).1)

private theorem rkHist_preserve_rk_dhs {T : ExecTrace} {i₀ i₁ : Nat} (st₀ st₁ : TRState)
    (hlt : i₀ < i₁) (hrk : st₁.rk = st₀.rk) (hdhs : st₁.dhs = st₀.dhs)
    (h : RkHistBase T st₀ ∨ RkHistStep T i₀ st₀) :
    RkHistBase T st₁ ∨ RkHistStep T i₁ st₁ := by
  rcases h with (⟨a, b, ikA, ikB, spk, pqpk, opk, ek, ct, keys, j, hev, heq⟩ |
      ⟨b, a, ikB, ikA, spk, pqpk, opk, ek, ct, keys, j, t, idx, pk, hev, hspk, heq⟩) |
      ⟨p', st', i', pk, hi', hst', heq⟩
  · exact .inl (.inl ⟨a, b, ikA, ikB, spk, pqpk, opk, ek, ct, keys, j, hev, by rw [hrk, hdhs, heq]⟩)
  · exact .inl (.inr ⟨b, a, ikB, ikA, spk, pqpk, opk, ek, ct, keys, j, t, idx, pk, hev, hspk, by rw [hrk, hdhs, heq]⟩)
  · exact .inr ⟨p', st', i', pk, Nat.lt_trans hi' hlt, hst', by rw [hrk, hdhs, heq]⟩

private def JRkHist (T tr : ExecTrace) : Prop :=
  ∀ p st i, TRStateStoredAt p st i tr → RkHistBase T st ∨ RkHistStep T i st

private theorem jRkHist_append_other {T tr : ExecTrace} {E : Type} [ExecTraceTypes.Has E] {e : E}
    (h : JRkHist T tr)
    (hst : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) :
      Option CompTrace.TRStEntry) = none := by rfl) : JRkHist T (tr.append e) :=
  fun p st i hs => h p st i (trStateStoredAt_append_other hst hs)

private theorem jRkHist_append_st {T tr : ExecTrace} (p : Participant) {st : TRState}
    (hst : RkHistBase T st ∨ RkHistStep T tr.length st) (h : JRkHist T tr) :
    JRkHist T (tr.append (TRStE p st)) := fun p' st' i hs => by
  rcases trStateStoredAt_append_same hs with ⟨_, hs⟩ | ⟨rfl, rfl, rfl⟩
  · exact h p' st' i hs
  · exact hst

private theorem jRkHist_logSkippedKeys {T : ExecTrace} (s : SessionInfo) (pk : DY.Bytes)
    (rIdx src k : Nat) (ck : DY.Bytes) (n : UInt32) (tr : ExecTrace) (hJ : JRkHist T tr) :
    JRkHist T ((logSkippedKeys s pk rIdx src ck n k).run tr).2.val :=
  logSkippedKeys_preserves (P := fun _ _ => True)
    (fun _ h => h) (fun h => h) (fun _ hI => jRkHist_append_other hI)
    s pk rIdx src k ck n tr trivial hJ

private theorem trStateStoredAt_lt_len {p : Participant} {st : TRState} {i : Nat} {tr : ExecTrace}
    (h : TRStateStoredAt p st i tr) : i < tr.length := by
  have := Trace.at?_eq_some_implies_length_le (EntryT := CompTrace.TRStEntry) tr i
  rw [h] at this; exact this

private theorem jRkHistLe_append_other {T tr : ExecTrace} {E : Type} [ExecTraceTypes.Has E] {e : E}
    (h : tr ≤ T → JRkHist T tr)
    (hst : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) :
      Option CompTrace.TRStEntry) = none := by rfl) :
    tr.append e ≤ T → JRkHist T (tr.append e) :=
  fun hle => jRkHist_append_other (h (Trace.le_trans _ _ _ (Trace.append_le tr e) hle)) hst

private theorem jRkHist_reachable {T tr : ExecTrace} (hreach : ReachableTrace tr) (hle : tr ≤ T) :
    JRkHist T tr :=
  reachability_of_steps_le (JRkHist T)
    (fun _ _ _ h => by simp [TRStateStoredAt, Trace.at?, DY.Trace.length_eq_1] at h)
    (fun _ _ => jRkHist_append_other) (fun _ _ => jRkHist_append_other)
    (fun _ _ => jRkHist_append_other) (fun _ _ _ => jRkHist_append_other)
    (fun _ _ _ _ => jRkHist_append_other)
    (fun a b idH regB bh tr _ _ hle_e hJ =>
      preserves_aliceStart_at (Inv := fun t => t ≤ T → JRkHist T t)
        a b idH regB bh (fun _ => hJ) (fun _ => jRkHist_append_other hJ)
        (fun ikA ikB _ spk pqpk opk _ _ _ _ _ hle68 _ _ hle_end => by
          let hs := CompTrace.aliceOut tr ikA ikB spk pqpk opk
          let tr5 := ((((tr.append (RndE 32)).append (RndE 32)).append (RndE 32)).append
            (NetE hs.ek)).append (NetE hs.ct)
          have hle6T := Trace.le_trans _ _ _ hle68 (Trace.le_trans _ _ _ (Trace.append_le _ _) hle_end)
          exact jRkHist_append_st a
            (.inl (.inl ⟨a, b, hs.ikA, hs.ikB, hs.spk, hs.pqpk, hs.opk, hs.ek, hs.ct, hs.keys,
              tr5.length, eventLoggedAt_mono hle6T (eventLoggedAt_here tr5 _), rfl⟩))
            (jRkHist_append_other (jRkHist_append_other (jRkHist_append_other (jRkHist_append_other
              (jRkHist_append_other (jRkHist_append_other (jRkHist_append_other
                (jRkHist_append_other hJ))))))))) hle_e)
    (fun b a kh regA mh pq sp tr hR hprev hle_e hJ =>
      preserves_bobStart_at (Inv := fun t => t ≤ T → JRkHist T t)
        b a kh regA mh pq sp (fun _ => hJ)
        jRkHistLe_append_other (fun _ _ _ _ _ => jRkHistLe_append_other)
        (fun _ _ => jRkHistLe_append_other) (fun _ _ _ => jRkHistLe_append_other)
        (fun _ _ => jRkHistLe_append_other)
        (fun sB sS sQ o ikA ek ct keys _ msg _ _ _ _ _ _ tr_pre hspk _ _ _ _ _ _ _ _ _
          hle14 _ hle47 _ hJ4 =>
          ⟨fun hle5 => jRkHist_logSkippedKeys _ _ _ _ _ _ _ _
            (hJ4 (Trace.le_trans _ _ _ ((logSkippedKeys _ _ _ _ _ _ _).run _).2.property hle5)),
           fun hJ7 hle_end => by
            obtain ⟨t_sS, rfl, _, _, _⟩ := (spqrInv_of_reachable _ hR).stOK b
              { kind := .signedPrekey, sk := sS } kh.spk hspk
            have hle1T := Trace.le_trans _ _ _ hle14
              (Trace.le_trans _ _ _ hle47 (Trace.le_trans _ _ _ (Trace.append_le _ _) hle_end))
            exact jRkHist_append_st b
              (.inl (.inr ⟨b, a, dhPk sB, ikA, dhPk (randTerm t_sS 32), PQKem.kemPk sQ,
                o.map dhPk, ek, ct, keys, tr_pre.length, t_sS, kh.spk, msg.ratchetKey,
                eventLoggedAt_mono hle1T (eventLoggedAt_here tr_pre _),
                pqxdhStoredAt_mono hprev hspk, rfl⟩))
              (hJ7 (Trace.le_trans _ _ _ (Trace.append_le _ _) hle_end))⟩) hle_e)
    (fun me stH coins pq tr _ _ _ _ hJ => preserves_messageEncrypt_at me stH coins pq hJ
      (fun _ _ => jRkHist_append_other) (fun _ _ _ => jRkHist_append_other)
      (fun _ _ _ => jRkHist_append_other)
      fun st _ hst _ hle03 hle35 hJ5 => jRkHist_append_other (jRkHist_append_st me
        (rkHist_preserve_rk_dhs st _ (Nat.lt_of_lt_of_le (trStateStoredAt_lt_len hst)
          (Trace.length_le _ _ (Trace.le_trans _ _ _ hle03 hle35))) rfl rfl (hJ _ _ stH hst)) hJ5))
    (fun me stH msgH pq sp tr _ hprev _ _ hJ => preserves_messageDecrypt_at me stH msgH pq sp hJ
      (jRkHist_append_other ·) (fun _ _ _ _ _ _ => jRkHist_append_other)
      (fun _ _ _ => jRkHist_append_other)
      fun st0 st _ _ _ msg _ _ _ _ _ _ _ hst0 _ _ hspec _ _ _ hle_t _ _ hle_t7 _ hJt =>
        ⟨jRkHist_logSkippedKeys _ _ _ _ _ _ _ _ hJt, fun hJ7 => by
          have hlt7 := Nat.lt_of_lt_of_le (trStateStoredAt_lt_len hst0)
            (Trace.length_le _ _ (Trace.le_trans _ _ _ hle_t hle_t7))
          rcases hspec with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
          · exact jRkHist_append_st me (rkHist_preserve_rk_dhs st _ hlt7 rfl rfl (hJ _ _ stH hst0)) hJ7
          · exact jRkHist_append_st me (.inr ⟨me, st0, stH, msg.ratchetKey, hlt7,
              trStateStoredAt_mono hprev hst0, rfl⟩) hJ7⟩)
    (fun me stH msgH evH pq sp tr _ _ _ _ hJ => preserves_messageDecryptSkipped_at me stH msgH evH pq sp hJ
      (fun _ _ _ _ _ => jRkHist_append_other) (fun _ _ _ => jRkHist_append_other)
      fun st _ _ _ _ _ _ _ _ _ _ _ hst _ _ _ hle04 hJ4 => jRkHist_append_st me
        (rkHist_preserve_rk_dhs st _ (Nat.lt_of_lt_of_le (trStateStoredAt_lt_len hst)
          (Trace.length_le _ _ hle04)) rfl rfl (hJ _ _ stH hst)) hJ4)
    hreach hle

/-- Every `TRState` stored on a reachable trace `T` at index `i` satisfies
`RkHistBase T st ∨ RkHistStep T i st`. -/
theorem rkHist_of_stored {T : ExecTrace} (hT : ReachableTrace T)
    {p : Participant} {st : TRState} {i : Nat} (h : TRStateStoredAt p st i T) :
    RkHistBase T st ∨ RkHistStep T i st :=
  jRkHist_reachable hT (Trace.le_refl T) p st i h

end Symbolic.Swarm.CREF.TR.G1

namespace Symbolic.Swarm.CREF.TR.G1.Spine

cref_open
open DY DY.Comparse DY.DiffieHellman DY.Libsignal.TripleRatchet Symbolic.Swarm.CREF.TR
open DY.Libsignal.TripleRatchet (createChain chainKeyAt kdfCk kdfRk hmac hkdfBlock1 hkdfBlock2 lit
  litByte zeroSalt)
open DY.Libsignal.PQXDH (PQXDHEvent HandshakeKeys pqxdhIkm pqxdhKdf pqxdhLabel)
open CryptoProofLib.Refinement (ExternInterpretation)
open Symbolic.Swarm.COMPOSED.CompTrace Symbolic.Swarm.COMPOSED
open Symbolic.Swarm.COMPOSED.CompInv (SpqrInv spqrInv_of_reachable)
open Symbolic.Swarm.CREF.TR.RecvDecStep (shape_kdfExtract_tr shape_concat_tr)

attribute [local instance 2000]
  DY.Libsignal.Composed.instHasExecBytes
  DY.Libsignal.Composed.instHasExecTrace

/-! ## Handshake, receive-root, and twin interfaces -/

/-- `keys` is the key bundle of a logged `AliceDone` event. -/
@[expose] def AliceDoneKeys (T : ExecTrace) (keys : HandshakeKeys) : Prop :=
  ∃ a b ikA ikB spk pqpk opk ek ct j,
    T.EventLoggedAt (PQXDHEvent.AliceDone a b ikA ikB spk pqpk opk ek ct keys) j

/-- `keys` is the key bundle of a logged `BobDone` event. -/
@[expose] def BobDoneKeys (T : ExecTrace) (keys : HandshakeKeys) : Prop :=
  ∃ b a ikB ikA spk pqpk opk ek ct j,
    T.EventLoggedAt (PQXDHEvent.BobDone b a ikB ikA spk pqpk opk ek ct keys) j

/-- Honest receive-chain roots for peer ratchet key `pk`. -/
@[expose] def RecvRoot (T : ExecTrace) (pk R : DY.Bytes) : Prop :=
  (∃ (p : Participant) (st₀ : TRState) (i₀ : Nat), TRStateStoredAt p st₀ i₀ T ∧
    R = (createChain st₀.rk pk st₀.dhs).2) ∨
  (∃ (keys : HandshakeKeys) (t : Nat) (b : Participant) (idx : Nat), BobDoneKeys T keys ∧
    CompTrace.PQXDHStoredAt T b { kind := .signedPrekey, sk := randTerm t 32 } idx ∧
    R = (createChain keys.rk pk (randTerm t 32)).2) ∨
  (∃ keys : HandshakeKeys, AliceDoneKeys T keys ∧ R = keys.ck)

/-- Every receive chain of a stored state descends via `chainKeyAt` from an honest `RecvRoot`. -/
@[expose] def RecvLinkStored (T : ExecTrace) : Prop :=
  ∀ {p : Participant} {st : TRState} {i₀ : Nat}, TRStateStoredAt p st i₀ T →
    ∀ c ∈ st.recv, ∃ (R : DY.Bytes) (j : Nat), c.chainKey = chainKeyAt R j ∧
      RecvRoot T c.ratchetKey R

/-- Every logged skipped seed derives from `chainKeyAt` over an honest `RecvRoot`. -/
@[expose] def RecvLinkSkipped (T : ExecTrace) : Prop :=
  ∀ {k : Nat} {s : DY.Libsignal.TripleRatchet.SessionInfo} {pk : DY.Bytes} {n : UInt32}
    {seed : DY.Bytes} {rIdx src : Nat},
    T.EventLoggedAt (TREvent.SkippedKeyStored s pk n seed rIdx src) k →
    ∃ (pk' R : DY.Bytes) (j : Nat), seed = (kdfCk (chainKeyAt R j)).2 ∧ RecvRoot T pk' R

/-- Honest intermediate root-key nodes with peer key `pk`. -/
@[expose] def RkInter (T : ExecTrace) (pk x : DY.Bytes) : Prop :=
  (∃ (p : Participant) (st : TRState) (i₀ : Nat), TRStateStoredAt p st i₀ T ∧
    x = (createChain st.rk pk st.dhs).1) ∨
  (∃ (keys : HandshakeKeys) (t : Nat) (b : Participant) (idx : Nat), BobDoneKeys T keys ∧
    CompTrace.PQXDHStoredAt T b { kind := .signedPrekey, sk := randTerm t 32 } idx ∧
    x = (createChain keys.rk pk (randTerm t 32)).1)

/-- Honest chain roots on the twin (`u'`) side: honest sending root or Alice PQXDH chain key. -/
@[expose] def RootX (T : ExecTrace) (X : DY.Bytes) : Prop :=
  HonestSendRoot T X ∨ ∃ keys : HandshakeKeys, AliceDoneKeys T keys ∧ X = keys.ck

section TwinIfaces
variable (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)

/-- Shape-twin property between `AliceDone` and `BobDone` root keys. -/
@[expose] def AliceBobTwin (T : ExecTrace) : Prop :=
  ∀ {k₁ k₂ : HandshakeKeys} {t₁ t₂ : DY.Bytes}, AliceDoneKeys T k₁ → BobDoneKeys T k₂ →
    (∀ e ∈ (gamma' i S g k₁.rk).memo, e ∈ (gamma' i S g t₁).memo) →
    (∀ e ∈ (gamma' i S g k₂.rk).memo, e ∈ (gamma' i S g t₂).memo) →
    (gamma' i S g k₁.rk).shape = (gamma' i S g k₂.rk).shape → k₁.rk = k₂.rk

/-- Shape-twin property between a stored root key and an intermediate root-key node `RkInter`. -/
@[expose] def RkTwinStmt (T : ExecTrace) : Prop :=
  ∀ {p₁ : Participant} {st₁ : TRState} {i₁ : Nat} {pk x t₁ t₂ : DY.Bytes},
    TRStateStoredAt p₁ st₁ i₁ T → RkInter T pk x →
    (∀ e ∈ (gamma' i S g st₁.rk).memo, e ∈ (gamma' i S g t₁).memo) →
    (∀ e ∈ (gamma' i S g x).memo, e ∈ (gamma' i S g t₂).memo) →
    (gamma' i S g st₁.rk).shape = (gamma' i S g x).shape → st₁.rk = x

/-- Shape-twin property between two stored root keys. -/
@[expose] def RkTwinStoredStmt (T : ExecTrace) : Prop :=
  ∀ {p₁ p₂ : Participant} {st₁ st₂ : TRState} {i₁ i₂ : Nat} {t₁ t₂ : DY.Bytes},
    TRStateStoredAt p₁ st₁ i₁ T → TRStateStoredAt p₂ st₂ i₂ T →
    (∀ e ∈ (gamma' i S g st₁.rk).memo, e ∈ (gamma' i S g t₁).memo) →
    (∀ e ∈ (gamma' i S g st₂.rk).memo, e ∈ (gamma' i S g t₂).memo) →
    (gamma' i S g st₁.rk).shape = (gamma' i S g st₂.rk).shape → st₁.rk = st₂.rk

/-- Shape-twin property between an honest chain root `RootX` and a receive-chain root `RecvRoot`. -/
@[expose] def RootTwinStmt (T : ExecTrace) : Prop :=
  ∀ {X pk R t₁ t₂ : DY.Bytes}, RootX T X → RecvRoot T pk R →
    (∀ e ∈ (gamma' i S g X).memo, e ∈ (gamma' i S g t₁).memo) →
    (∀ e ∈ (gamma' i S g R).memo, e ∈ (gamma' i S g t₂).memo) →
    (gamma' i S g X).shape = (gamma' i S g R).shape → X = R

end TwinIfaces

theorem aliceAgreement_keys {ikA ek ikB spk pq e ct opk keys}
    (h : (ct, keys) = DY.Libsignal.PQXDH.aliceAgreement ikA ek ikB spk pq opk e) :
    ∃ a b c d, keys = pqxdhKdf (pqxdhIkm a b c d (DY.PQKem.kemEncap pq e).2) := by
  rcases hk : DY.PQKem.kemEncap pq e with ⟨_, _⟩
  unfold DY.Libsignal.PQXDH.aliceAgreement at h; rw [hk] at h
  simp only [Prod.mk.injEq] at h; exact ⟨_, _, _, _, h.2⟩

theorem aliceDoneKeys_pqxdh {T : ExecTrace} (hT : ReachableTrace T) {keys : HandshakeKeys}
    (h : AliceDoneKeys T keys) : ∃ ikm, keys = pqxdhKdf ikm := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hev⟩ := h
  obtain ⟨_, _, rfl, -, -, -, -, hag, -⟩ :=
    (spqrInv_of_reachable _ hT).aliceDone _ _ _ _ _ _ _ _ _ _ _ hev
  obtain ⟨_, _, _, _, hk⟩ := aliceAgreement_keys hag
  exact ⟨_, hk⟩

theorem doneKeys_pqxdh {T : ExecTrace} (hT : ReachableTrace T) {keys : HandshakeKeys}
    (h : AliceDoneKeys T keys ∨ BobDoneKeys T keys) : ∃ ikm, keys = pqxdhKdf ikm := by
  rcases h with h | ⟨_, _, _, _, _, _, _, _, _, _, hev⟩
  · exact aliceDoneKeys_pqxdh hT h
  · obtain ⟨_, _, _, _, _, -, -, -, -, -, -, -, -, -, -, hk, -⟩ :=
      (spqrInv_of_reachable _ hT).bobDone _ _ _ _ _ _ _ _ _ _ _ hev
    exact ⟨_, hk⟩

theorem shape_pqxdhIkm_kem_eq (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    {a₁ b₁ c₁ a₂ b₂ c₂ ss₁ ss₂ : DY.Bytes} {d₁ d₂ : Option DY.Bytes}
    (h1 : ShapeModKem.KemLeaf ss₁) (h2 : ShapeModKem.KemLeaf ss₂)
    (hikm : (gamma' i S g (pqxdhIkm a₁ b₁ c₁ d₁ ss₁)).shape =
      (gamma' i S g (pqxdhIkm a₂ b₂ c₂ d₂ ss₂)).shape) :
    (gamma' i S g ss₁).shape = (gamma' i S g ss₂).shape := by
  unfold pqxdhIkm at hikm
  have h := (shape_concat_inj i S g (shape_concat_inj i S g (shape_concat_inj i S g
    (shape_concat_inj i S g hikm).2).2).2).2
  cases d₁ <;> cases d₂ <;> dsimp only at h
  · exact h
  · exact absurd h (ShapeModKem.shape_kemLeaf_ne_concat i S g h1)
  · exact absurd h.symm (ShapeModKem.shape_kemLeaf_ne_concat i S g h2)
  · exact (shape_concat_inj i S g h).2

/-- Two `AliceDone` key bundles whose root or chain keys share a `gamma'` shape agree on `f`. -/
theorem aliceDone_twin (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    {T : ExecTrace} (hT : ReachableTrace T) (hKem32 : AliceKemLen32 i S g T)
    {k₁ k₂ : HandshakeKeys} (h₁ : AliceDoneKeys T k₁) (h₂ : AliceDoneKeys T k₂)
    (f : HandshakeKeys → DY.Bytes) (hf : f = HandshakeKeys.rk ∨ f = HandshakeKeys.ck)
    {t₁ t₂ : DY.Bytes} (_hm₁ : ∀ e ∈ (gamma' i S g (f k₁)).memo, e ∈ (gamma' i S g t₁).memo)
    (_hm₂ : ∀ e ∈ (gamma' i S g (f k₂)).memo, e ∈ (gamma' i S g t₂).memo)
    (hsh : (gamma' i S g (f k₁)).shape = (gamma' i S g (f k₂)).shape) :
    f k₁ = f k₂ := by
  obtain ⟨a₁, b₁, ikA₁, ikB₁, spk₁, pq₁, opk₁, ek₁, ct₁, j₁, hev₁⟩ := h₁
  obtain ⟨a₂, b₂, ikA₂, ikB₂, spk₂, pq₂, opk₂, ek₂, ct₂, j₂, hev₂⟩ := h₂
  have hinv : SpqrInv T := spqrInv_of_reachable _ hT
  obtain ⟨u₁, _, rfl, -, -, -, -, hag₁, -⟩ := hinv.aliceDone _ _ _ _ _ _ _ _ _ _ _ hev₁
  obtain ⟨u₂, _, rfl, -, -, -, -, hag₂, -⟩ := hinv.aliceDone _ _ _ _ _ _ _ _ _ _ _ hev₂
  obtain ⟨x₁, y₁, z₁, d₁, hk₁⟩ := aliceAgreement_keys hag₁
  obtain ⟨x₂, y₂, z₂, d₂, hk₂⟩ := aliceAgreement_keys hag₂
  have hsh' := hsh; rw [hk₁, hk₂] at hsh'
  have hikm : (gamma' i S g (pqxdhIkm x₁ y₁ z₁ d₁ (DY.PQKem.kemEncap pq₁
      (CompKeyInversion.rnd (u₁ + 1) 32)).2)).shape =
      (gamma' i S g (pqxdhIkm x₂ y₂ z₂ d₂ (DY.PQKem.kemEncap pq₂
      (CompKeyInversion.rnd (u₂ + 1) 32)).2)).shape := by
    rcases hf with rfl | rfl <;>
      exact (ShapeModKem.shape_kdfExtract_inj i S g (ShapeModKem.shape_kdfExtract_inj i S g hsh').1).2
  have hss := shape_pqxdhIkm_kem_eq i S g (.inl ⟨_, _, rfl⟩) (.inl ⟨_, _, rfl⟩) hikm
  have hts : u₁ + 1 = u₂ + 1 := Stage1Kyber.kemSS_rand32_twin_ts_eq i S g
    (hKem32 u₁ a₁ b₁ ikA₁ ikB₁ spk₁ pq₁ opk₁ ek₁ ct₁ k₁ hev₁) hss
  have hu : u₁ = u₂ := by omega
  subst hu
  injection CompInv.CompPresBob.evAt_unique hev₁ hev₂ with _ _ _ _ _ _ _ _ _ hk
  exact hk ▸ rfl

/-! ## Term-level KDF algebra -/

/-- Chain-key output selector: the chain key itself (`false`) or its message seed (`true`). -/
@[expose] def ckOut : Bool → DY.Bytes → DY.Bytes
  | false, x => x
  | true, x => (kdfCk x).2

theorem createChain_fst_eq (rk pk sk : DY.Bytes) : (createChain rk pk sk).1 =
    hkdfBlock1 (hmac rk (DiffieHellman.dh (X25519.normalizeX25519Key pk) sk))
      (lit "WhisperRatchet") := rfl

theorem createChain_snd_eq (rk pk sk : DY.Bytes) : (createChain rk pk sk).2 =
    hkdfBlock2 (hmac rk (DiffieHellman.dh (X25519.normalizeX25519Key pk) sk))
      (lit "WhisperRatchet") := rfl

theorem pqxdhKdf_rk_eq (ikm : DY.Bytes) :
    (pqxdhKdf ikm).rk = hkdfBlock1 (hmac zeroSalt ikm) pqxdhLabel := rfl

theorem pqxdhKdf_ck_eq (ikm : DY.Bytes) :
    (pqxdhKdf ikm).ck = hkdfBlock2 (hmac zeroSalt ikm) pqxdhLabel := rfl

theorem hmac_inj {k₁ m₁ k₂ m₂ : DY.Bytes} (h : hmac k₁ m₁ = hmac k₂ m₂) : k₁ = k₂ ∧ m₁ = m₂ :=
  kdfExtract_inj_rk h

theorem hkdfBlock1_inj {p₁ l₁ p₂ l₂ : DY.Bytes} (h : hkdfBlock1 p₁ l₁ = hkdfBlock1 p₂ l₂) :
    p₁ = p₂ ∧ l₁ = l₂ :=
  let h' := kdfExtract_inj_rk (show KdfExtract.kdfExtract p₁ _ = KdfExtract.kdfExtract p₂ _ from h)
  ⟨h'.1, (concat_inj_rk h'.2).1⟩

theorem hkdfBlock2_inj {p₁ l₁ p₂ l₂ : DY.Bytes} (h : hkdfBlock2 p₁ l₁ = hkdfBlock2 p₂ l₂) :
    p₁ = p₂ ∧ l₁ = l₂ :=
  let h' := kdfExtract_inj_rk (show KdfExtract.kdfExtract p₁ _ = KdfExtract.kdfExtract p₂ _ from h)
  ⟨h'.1, (concat_inj_rk (concat_inj_rk h'.2).2).1⟩

theorem litByte_two_ne_one : litByte 2 ≠ litByte 1 := fun h => by
  have h1 := congrArg (fun b : ByteArray => b.data[0]!) (literalToBytes_inj h)
  revert h1; decide

private theorem kdf_lit_ne_concat {s₁ s₂ l r : DY.Bytes} {b : ByteArray}
    (h : KdfExtract.kdfExtract s₁ (Literal.literalToBytes b) =
      KdfExtract.kdfExtract s₂ (Concat.concat l r)) : False :=
  concat_ne_literal_rk l r b (kdfExtract_inj_rk h).2.symm

theorem hkdfBlock2_ne_hkdfBlock1 (p₁ l₁ p₂ l₂ : DY.Bytes) : hkdfBlock2 p₁ l₁ ≠ hkdfBlock1 p₂ l₂ :=
  fun h => concat_ne_literal_rk _ _ _
    (concat_inj_rk (kdfExtract_inj_rk (show KdfExtract.kdfExtract p₁ _ = KdfExtract.kdfExtract p₂ _ from h)).2).2

theorem kdfCk_fst_ne_hkdfBlock1 (ck p l : DY.Bytes) : (kdfCk ck).1 ≠ hkdfBlock1 p l := kdf_lit_ne_concat
theorem kdfCk_snd_ne_hkdfBlock1 (ck p l : DY.Bytes) : (kdfCk ck).2 ≠ hkdfBlock1 p l := kdf_lit_ne_concat
theorem kdfCk_fst_ne_hkdfBlock2 (ck p l : DY.Bytes) : (kdfCk ck).1 ≠ hkdfBlock2 p l := kdf_lit_ne_concat
theorem kdfCk_snd_ne_hkdfBlock2 (ck p l : DY.Bytes) : (kdfCk ck).2 ≠ hkdfBlock2 p l := kdf_lit_ne_concat

theorem kdfCk_fst_ne_snd (a b : DY.Bytes) : (kdfCk a).1 ≠ (kdfCk b).2 :=
  fun h => litByte_two_ne_one
    (kdfExtract_inj_rk (show KdfExtract.kdfExtract a _ = KdfExtract.kdfExtract b _ from h)).2

theorem kdfCk_fst_inj {a b : DY.Bytes} (h : (kdfCk a).1 = (kdfCk b).1) : a = b :=
  (kdfExtract_inj_rk (show KdfExtract.kdfExtract a _ = KdfExtract.kdfExtract b _ from h)).1

theorem kdfCk_snd_inj {a b : DY.Bytes} (h : (kdfCk a).2 = (kdfCk b).2) : a = b :=
  (kdfExtract_inj_rk (show KdfExtract.kdfExtract a _ = KdfExtract.kdfExtract b _ from h)).1

theorem ckOut_ne_hkdfBlock1 (b : Bool) (p l p' l' : DY.Bytes) :
    ∀ j, ckOut b (chainKeyAt (hkdfBlock2 p l) j) ≠ hkdfBlock1 p' l'
  | _ => by
    cases b with
    | true => exact kdfCk_snd_ne_hkdfBlock1 _ _ _
    | false =>
      rename_i j; cases j with
      | zero => exact hkdfBlock2_ne_hkdfBlock1 p l p' l'
      | succ j =>
        show chainKeyAt (hkdfBlock2 p l) (j + 1) ≠ _
        rw [chainKeyAt_succ_eq_kdfCk_fst]; exact kdfCk_fst_ne_hkdfBlock1 _ _ _

theorem ckOut_align {p₁ l₁ p₂ l₂ : DY.Bytes} {b₁ b₂ : Bool} {j₁ j₂ : Nat}
    (h : ckOut b₁ (chainKeyAt (hkdfBlock2 p₁ l₁) j₁) =
      ckOut b₂ (chainKeyAt (hkdfBlock2 p₂ l₂) j₂)) :
    b₁ = b₂ ∧ j₁ = j₂ ∧ hkdfBlock2 p₁ l₁ = hkdfBlock2 p₂ l₂ := by
  have base : ∀ {k₁ k₂}, chainKeyAt (hkdfBlock2 p₁ l₁) k₁ = chainKeyAt (hkdfBlock2 p₂ l₂) k₂ →
      k₁ = k₂ ∧ hkdfBlock2 p₁ l₁ = hkdfBlock2 p₂ l₂ := fun hk =>
    let t := chainKeyAt_concat_base_inj (s₁ := p₁) (s₂ := p₂) _ _ hk; ⟨t.2, t.1⟩
  have mixed : ∀ {k₁ k₂ pa la pb lb},
      chainKeyAt (hkdfBlock2 pa la) k₁ ≠ (kdfCk (chainKeyAt (hkdfBlock2 pb lb) k₂)).2 := by
    intro k₁ _ _ _ _ _ hk; cases k₁ with
    | zero => exact kdfCk_snd_ne_hkdfBlock2 _ _ _ hk.symm
    | succ k => rw [chainKeyAt_succ_eq_kdfCk_fst] at hk; exact kdfCk_fst_ne_snd _ _ hk
  cases b₁ <;> cases b₂
  · obtain ⟨hj, hr⟩ := base h; exact ⟨rfl, hj, hr⟩
  · exact absurd h mixed
  · exact absurd h.symm mixed
  · obtain ⟨hj, hr⟩ := base (kdfCk_snd_inj h); exact ⟨rfl, hj, hr⟩

/-! ## Shapes commute with KDF symbols -/

section Shapes
variable (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)

theorem shape_lit (s : String) : (gamma' i S g (lit s)).shape = lit s := shape_literalToBytes i S g _
theorem shape_pqxdhLabel : (gamma' i S g pqxdhLabel).shape = pqxdhLabel := shape_literalToBytes i S g _

private theorem shape_litByte (b : UInt8) : (gamma' i S g (litByte b)).shape = litByte b :=
  shape_literalToBytes i S g _

theorem shape_hkdfBlock1 (p l : DY.Bytes) :
    (gamma' i S g (hkdfBlock1 p l)).shape = hkdfBlock1 (gamma' i S g p).shape (gamma' i S g l).shape := by
  change (gamma' i S g (KdfExtract.kdfExtract p (Concat.concat l (litByte 1)))).shape = _
  rw [shape_kdfExtract_tr, shape_concat_tr, shape_litByte]; rfl

theorem shape_hkdfBlock2 (p l : DY.Bytes) :
    (gamma' i S g (hkdfBlock2 p l)).shape = hkdfBlock2 (gamma' i S g p).shape (gamma' i S g l).shape := by
  change (gamma' i S g (KdfExtract.kdfExtract p (Concat.concat (hkdfBlock1 p l)
    (Concat.concat l (litByte 2))))).shape = _
  rw [shape_kdfExtract_tr, shape_concat_tr, shape_hkdfBlock1, shape_concat_tr, shape_litByte]; rfl

private theorem shape_chainKeyAt (ck : DY.Bytes) :
    ∀ j, (gamma' i S g (chainKeyAt ck j)).shape = chainKeyAt (gamma' i S g ck).shape j
  | 0 => rfl
  | j + 1 => by
    rw [chainKeyAt_succ_eq_kdfCk_fst, chainKeyAt_succ_eq_kdfCk_fst]
    change (gamma' i S g (KdfExtract.kdfExtract _ (litByte 2))).shape = _
    rw [shape_kdfExtract_tr, shape_litByte, shape_chainKeyAt ck j]; rfl

theorem shape_ckOut_chainKeyAt_hkdfBlock2 (b : Bool) (p l : DY.Bytes) (j : Nat) :
    (gamma' i S g (ckOut b (chainKeyAt (hkdfBlock2 p l) j))).shape =
      ckOut b (chainKeyAt (hkdfBlock2 (gamma' i S g p).shape (gamma' i S g l).shape) j) := by
  cases b
  · exact (shape_chainKeyAt i S g _ j).trans (by rw [shape_hkdfBlock2]; rfl)
  · change (gamma' i S g (KdfExtract.kdfExtract _ (litByte 1))).shape = _
    rw [shape_kdfExtract_tr, shape_litByte, shape_chainKeyAt, shape_hkdfBlock2]; rfl

theorem memo_ckOut {X : DY.Bytes} (b : Bool) (j : Nat) {e : DY.Bytes × DY.Bytes × HwBytes}
    (he : e ∈ (gamma' i S g X).memo) : e ∈ (gamma' i S g (ckOut b (chainKeyAt X j))).memo := by
  cases b
  · exact memo_mem_of_chainKeyAt i S g he j
  · exact memo_mem_of_kdfCk_snd i S g _ (memo_mem_of_chainKeyAt i S g he j)

theorem memo_hkdfBlock1_hkdfBlock2 (p l : DY.Bytes) {e : DY.Bytes × DY.Bytes × HwBytes}
    (he : e ∈ (gamma' i S g (hkdfBlock1 p l)).memo) : e ∈ (gamma' i S g (hkdfBlock2 p l)).memo :=
  memo_mem_of_hmac_right i S g p _ (memo_mem_of_concat_left i S g _ _ he)

end Shapes

/-! ## `Good` predicate & `SpineDown` -/

@[expose] def GoodRk (T : ExecTrace) (x : DY.Bytes) : Prop :=
  (∃ (p : Participant) (st : TRState) (i₀ : Nat), TRStateStoredAt p st i₀ T ∧ x = st.rk) ∨
  (∃ pk, RkInter T pk x) ∨
  (∃ keys : HandshakeKeys, (AliceDoneKeys T keys ∨ BobDoneKeys T keys) ∧ x = keys.rk)

@[expose] def GoodCk (T : ExecTrace) (x : DY.Bytes) : Prop :=
  ∃ (pk R : DY.Bytes) (j : Nat) (b : Bool), RecvRoot T pk R ∧ x = ckOut b (chainKeyAt R j)

/-- Combined honest receive-chain and root-key spine predicate. -/
@[expose] def Good (T : ExecTrace) (x : DY.Bytes) : Prop := GoodCk T x ∨ GoodRk T x

theorem stored_rk_form {T : ExecTrace} (hT : ReachableTrace T) {p : Participant} {st : TRState}
    {i₀ : Nat} (hst : TRStateStoredAt p st i₀ T) :
    ∃ prk, st.rk = hkdfBlock1 prk (lit "WhisperRatchet") := by
  rcases rkHist_of_stored hT hst with
    (⟨_, _, _, _, _, _, _, _, _, _, _, _, hrk⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hrk⟩) |
    ⟨_, _, _, _, _, _, hrk⟩
  all_goals exact ⟨_, hrk.trans (createChain_fst_eq _ _ _)⟩

theorem goodRk_form {T : ExecTrace} (hT : ReachableTrace T) {x : DY.Bytes} (h : GoodRk T x) :
    ∃ prk, x = hkdfBlock1 prk (lit "WhisperRatchet") ∨ x = hkdfBlock1 prk pqxdhLabel := by
  rcases h with ⟨_, _, _, hst, rfl⟩ | ⟨_, ⟨-, -, -, -, rfl⟩ | ⟨-, -, -, -, -, -, rfl⟩⟩ |
      ⟨_, hk, rfl⟩
  · obtain ⟨prk, h⟩ := stored_rk_form hT hst; exact ⟨prk, .inl h⟩
  · exact ⟨_, .inl (createChain_fst_eq _ _ _)⟩
  · exact ⟨_, .inl (createChain_fst_eq _ _ _)⟩
  · obtain ⟨ikm, rfl⟩ := doneKeys_pqxdh hT hk; exact ⟨_, .inr (pqxdhKdf_rk_eq ikm)⟩

theorem recvRoot_form {T : ExecTrace} (hT : ReachableTrace T) {pk R : DY.Bytes}
    (h : RecvRoot T pk R) :
    ∃ prk, R = hkdfBlock2 prk (lit "WhisperRatchet") ∨ R = hkdfBlock2 prk pqxdhLabel := by
  rcases h with ⟨-, -, -, -, rfl⟩ | ⟨-, -, -, -, -, -, rfl⟩ | ⟨_, hk, rfl⟩
  · exact ⟨_, .inl (createChain_snd_eq _ _ _)⟩
  · exact ⟨_, .inl (createChain_snd_eq _ _ _)⟩
  · obtain ⟨ikm, rfl⟩ := aliceDoneKeys_pqxdh hT hk; exact ⟨_, .inr (pqxdhKdf_ck_eq ikm)⟩

theorem spineDown_good {T : ExecTrace} (hT : ReachableTrace T) : SpineDown (Good T) where
  ck1 := by
    intro ck h
    rcases h with ⟨pk, R, j, b, hR, h⟩ | h
    · obtain ⟨_, rfl | rfl⟩ := recvRoot_form hT hR <;>
      · cases b with
        | true => exact absurd h (kdfCk_fst_ne_snd _ _)
        | false =>
          cases j with
          | zero => exact absurd h (kdfCk_fst_ne_hkdfBlock2 _ _ _)
          | succ j => exact .inl ⟨pk, _, j, false, hR,
              kdfCk_fst_inj (h.trans (chainKeyAt_succ_eq_kdfCk_fst _ _))⟩
    · obtain ⟨_, h' | h'⟩ := goodRk_form hT h <;> exact absurd h' (kdfCk_fst_ne_hkdfBlock1 _ _ _)
  ck2 := by
    intro ck h
    rcases h with ⟨pk, R, j, b, hR, h⟩ | h
    · obtain ⟨_, rfl | rfl⟩ := recvRoot_form hT hR <;>
      · cases b with
        | true => exact .inl ⟨pk, _, j, false, hR, kdfCk_snd_inj h⟩
        | false =>
          cases j with
          | zero => exact absurd h (kdfCk_snd_ne_hkdfBlock2 _ _ _)
          | succ j =>
            exact absurd (h.trans (chainKeyAt_succ_eq_kdfCk_fst _ _)).symm
              (kdfCk_fst_ne_snd _ _)
    · obtain ⟨_, h' | h'⟩ := goodRk_form hT h <;> exact absurd h' (kdfCk_snd_ne_hkdfBlock1 _ _ _)
  rk1 := by
    intro rk d h
    rcases h with ⟨_, _, j, b, hR, h⟩ | h
    · obtain ⟨_, rfl | rfl⟩ := recvRoot_form hT hR <;>
        exact absurd h.symm (ckOut_ne_hkdfBlock1 b _ _ _ _ j)
    · right
      rcases h with ⟨p, st, i₀, hst, h⟩ | ⟨_, ⟨p, st, i₀, hst, h⟩ | ⟨keys, _, _, _, hB, -, h⟩⟩ |
          ⟨_, hk, h⟩
      · rcases rkHist_of_stored hT hst with
          (⟨a, b, ikA, ikB, spk, pqpk, opk, ek, ct, keys, j, hev, hrk⟩ |
            ⟨b, a, ikB, ikA, spk, pqpk, opk, ek, ct, keys, j, t, idx, pk, hev, hspk, hrk⟩) |
            ⟨p', st', i', pk, -, hst', hrk⟩
        · exact .inr (.inr ⟨keys, .inl ⟨a, b, ikA, ikB, spk, pqpk, opk, ek, ct, j, hev⟩,
            (hmac_inj (hkdfBlock1_inj (h.trans hrk)).1).1⟩)
        · exact .inr (.inl ⟨pk, .inr ⟨keys, t, b, idx,
            ⟨b, a, ikB, ikA, spk, pqpk, opk, ek, ct, j, hev⟩, hspk,
            (hmac_inj (hkdfBlock1_inj (h.trans hrk)).1).1⟩⟩)
        · exact .inr (.inl ⟨pk, .inl ⟨p', st', i', hst',
            (hmac_inj (hkdfBlock1_inj (h.trans hrk)).1).1⟩⟩)
      · exact .inl ⟨p, st, i₀, hst, (hmac_inj (hkdfBlock1_inj h).1).1⟩
      · exact .inr (.inr ⟨keys, .inr hB, (hmac_inj (hkdfBlock1_inj h).1).1⟩)
      · obtain ⟨ikm, rfl⟩ := doneKeys_pqxdh hT hk
        exact absurd (hkdfBlock1_inj (h.trans (pqxdhKdf_rk_eq ikm))).2.symm
          pqxdhLabel_ne_whisperRatchet_rk
  rk2 := by
    intro rk d h
    rcases h with ⟨_, R, j, b, hR, h⟩ | h
    · have hR' := hR
      obtain ⟨_, rfl | rfl⟩ := recvRoot_form hT hR <;>
      · cases b with
        | true => exact absurd h.symm (kdfCk_snd_ne_hkdfBlock2 _ _ _)
        | false =>
          cases j with
          | succ j =>
            exact absurd (h.trans (chainKeyAt_succ_eq_kdfCk_fst _ _)).symm
              (kdfCk_fst_ne_hkdfBlock2 _ _ _)
          | zero =>
            rcases hR' with ⟨p₀, st₀, i₀, hst₀, hR⟩ | ⟨keys, _, _, _, hB, -, hR⟩ | ⟨_, hk, hR⟩
            · exact .inr (.inl ⟨p₀, st₀, i₀, hst₀, (hmac_inj (hkdfBlock2_inj (h.trans hR)).1).1⟩)
            · exact .inr (.inr (.inr ⟨keys, .inr hB, (hmac_inj (hkdfBlock2_inj (h.trans hR)).1).1⟩))
            · obtain ⟨ikm, rfl⟩ := aliceDoneKeys_pqxdh hT hk
              exact absurd (hkdfBlock2_inj ((h.trans hR).trans (pqxdhKdf_ck_eq ikm))).2.symm
                pqxdhLabel_ne_whisperRatchet_rk
    · obtain ⟨_, h' | h'⟩ := goodRk_form hT h <;> exact absurd h' (hkdfBlock2_ne_hkdfBlock1 _ _ _ _)

end Symbolic.Swarm.CREF.TR.G1.Spine
