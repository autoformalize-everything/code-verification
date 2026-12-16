/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.TR.G1.SpqrRkForgedMac -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.KdfProvNon01 -- proof-setup: allow-public-import
import Batteries.Tactic.SeqFocus
import DY.Trace.Basic
import DY.Trace.Manipulation
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Manipulation
import Symbolic.Proofs.DyWP.CompStepWP
import Symbolic.Proofs.Swarm.COMPOSED.CompInv
import Symbolic.Proofs.Swarm.COMPOSED.CompTermAlgebra
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.TR.BobSessionSidInv

/-!
# Root and Receiving-Chain Spine Invariant

Proves the state-side root and receiving-chain spine invariant `StRkSpine` for all stored `TRState`s
on any reachable trace (`stRkSpine_of_stored`), together with the receiving-chain step lemmas
`acceptedChain_honest_or_prkAK` and `acceptedBaseChain_ckAK`.
-/

public section

set_option autoImplicit false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.TR.G1

open DY DY.Comparse DY.DiffieHellman DY.Libsignal.TripleRatchet
open DY.Libsignal.Composed DY.Libsignal.Composed.Refinement
open DY.Libsignal.PQXDH (PQXDHEvent HandshakeKeys BundleHandles BobKeyHandles PreKeyMsgHandles
  pqxdhKdf pqxdhIkm)
open Symbolic.Swarm.CREF.TR Symbolic.Swarm.COMPOSED
open Symbolic.Swarm.COMPOSED.CompTrace (NetE RndE TRStE PQEvE TREvE CEvE TREntry TRStEntry
  TRStateStoredAt PQXDHStoredAt aliceOut trStateStoredAt_mono trStateStoredAt_append_other
  trStateStoredAt_append_same pqxdhStoredAt_mono eventLoggedAt_append_other
  eventLoggedAt_append_same)
open Symbolic.Swarm.COMPOSED.CompInv (SpqrInv spqrInv_of_reachable)
open Symbolic.Swarm.COMPOSED.CompInv.CompPresBob (bobRatchetedChain bobRatchetedSt)
open Symbolic.Swarm.COMPOSED.CompTermAlgebra (litByte_inj)
open Symbolic.Proofs.DyWP.CompStepWP (reachability_of_steps_le)
open Symbolic.Proofs.Swarm.CREF.TR.G1.StepWP

attribute [local instance 2000]
  DY.Libsignal.Composed.instHasExecBytes
  DY.Libsignal.Composed.instHasExecTrace

/-! ## Spine Definitions -/

/-- `root` is the base of the sending chain (`st'.cks = chainKeyAt root j'`) of a stored `TRState`
on `T`, paired with `st'.rk = (createChain rk1 k st'.dhs).1` and `root = (createChain rk1 k st'.dhs).2`. -/
@[expose] def HonestSendRoot (T : ExecTrace) (root : DY.Bytes) : Prop :=
  ∃ (p' : Participant) (st' : TRState) (i' j' : Nat),
    TRStateStoredAt p' st' i' T ∧ st'.cks = chainKeyAt root j' ∧
    ∃ (rk1 k : DY.Bytes), root = (createChain rk1 k st'.dhs).2 ∧ st'.rk = (createChain rk1 k st'.dhs).1

/-- Pairing invariant between a receiving chain's parent root key `rk'` and DH secret timestamp `t`. -/
def RkDhsPair (T : ExecTrace) (rk' : DY.Bytes) (t : Nat) : Prop :=
  (∃ t_rk, rk' = randTerm t_rk 32) ∨
  (∃ rk_p pk_p, rk' = (createChain rk_p pk_p (randTerm t 32)).1) ∨
  ((∃ (dh1 dh2 dh3 : DY.Bytes) (dh4 : Option DY.Bytes) (ss : DY.Bytes),
      rk' = (pqxdhKdf (pqxdhIkm dh1 dh2 dh3 dh4 ss)).rk) ∧
   ∃ (b : Participant) (idx : Nat),
      PQXDHStoredAt T b { kind := .signedPrekey, sk := randTerm t 32 } idx)

/-- A ratchet receiving chain (`createChain rk' c.ratchetKey (randTerm t 32)`): its root key `rk'`
lies in `RkTree T` with `RkDhsPair T rk' t`, and either its root is an `HonestSendRoot` or its
`prk` is `AttackerKnows T`. -/
@[expose] def CreateSpine (T : ExecTrace) (c : RecvChain) : Prop :=
  ∃ (rk' : DY.Bytes) (t j : Nat), RkTree T rk' ∧ RkDhsPair T rk' t ∧
    c.chainKey = chainKeyAt (createChain rk' c.ratchetKey (randTerm t 32)).2 j ∧
    (HonestSendRoot T (createChain rk' c.ratchetKey (randTerm t 32)).2 ∨
     (hmac rk' (DiffieHellman.dh (X25519.normalizeX25519Key c.ratchetKey) (randTerm t 32))).AttackerKnows T)

/-- Alice's initial PQXDH receiving chain `(pqxdhKdf ikm).ck` from `aliceStart`: either unconsumed
(`j = 0`) or its root chain key is `AttackerKnows T`. -/
@[expose] def BaseSpine (T : ExecTrace) (c : RecvChain) : Prop :=
  ∃ (dh1 dh2 dh3 : DY.Bytes) (dh4 : Option DY.Bytes) (pk_kem r_kem : DY.Bytes) (j : Nat),
    c.chainKey = chainKeyAt (pqxdhKdf (pqxdhIkm dh1 dh2 dh3 dh4 (PQKem.kemEncap pk_kem r_kem).2)).ck j ∧
    (j = 0 ∨ (pqxdhKdf (pqxdhIkm dh1 dh2 dh3 dh4 (PQKem.kemEncap pk_kem r_kem).2)).ck.AttackerKnows T)

/-- Receiving-chain spine invariant on `T`. -/
@[expose] def RecvChainSpine (T : ExecTrace) (c : RecvChain) : Prop :=
  CreateSpine T c ∨ BaseSpine T c

/-- Full state-side root and receiving-chain spine invariant for a stored `TRState`. -/
@[expose] def StRkSpine (T : ExecTrace) (st : TRState) : Prop :=
  StRkDhsInv T T.length st ∧ ∀ c ∈ st.recv, RecvChainSpine T c

/-- Every stored state's sending chain `st.cks` is `chainKeyAt (createChain rk1 k st.dhs).2 j`
paired with `st.rk = (createChain rk1 k st.dhs).1`. -/
@[expose] def StCksIsCreateChain (st : TRState) : Prop :=
  ∃ (rk1 k : DY.Bytes) (j : Nat), st.cks = chainKeyAt (createChain rk1 k st.dhs).2 j ∧
    st.rk = (createChain rk1 k st.dhs).1

/-- Active receiving-chain spine invariant on `T`. -/
@[expose] def ActiveRecvChainSpine (T : ExecTrace) (c : RecvChain) : Prop :=
  CreateSpine T c ∨
  ∃ (dh1 dh2 dh3 : DY.Bytes) (dh4 : Option DY.Bytes) (pk_kem r_kem : DY.Bytes) (j : Nat),
    c.chainKey = chainKeyAt (pqxdhKdf (pqxdhIkm dh1 dh2 dh3 dh4 (PQKem.kemEncap pk_kem r_kem).2)).ck j ∧
    (pqxdhKdf (pqxdhIkm dh1 dh2 dh3 dh4 (PQKem.kemEncap pk_kem r_kem).2)).ck.AttackerKnows T

@[expose] def SkippedSeedSpine (T : ExecTrace) (seed : DY.Bytes) : Prop :=
  ∃ c : RecvChain, ActiveRecvChainSpine T c ∧ seed = (kdfCk c.chainKey).2

/-! ## `chainKeyAt` Algebraic and Injectivity Helpers -/

theorem chainKeyAt_add (ck : DY.Bytes) :
    ∀ (m n : Nat), chainKeyAt (chainKeyAt ck m) n = chainKeyAt ck (m + n)
  | 0, _ => by simp [chainKeyAt]
  | m + 1, n => by simp only [chainKeyAt, Nat.succ_add]; exact chainKeyAt_add (kdfCk ck).1 m n

theorem chainKeyAt_succ_eq_kdfCk_fst (ck : DY.Bytes) :
    ∀ (n : Nat), chainKeyAt ck (n + 1) = (kdfCk (chainKeyAt ck n)).1
  | 0 => rfl
  | n + 1 => chainKeyAt_succ_eq_kdfCk_fst (kdfCk ck).1 n

theorem activeRecvChainSpine_imp_recvChainSpine {T : ExecTrace} {c : RecvChain}
    (hc : ActiveRecvChainSpine T c) : RecvChainSpine T c := by
  rcases hc with hcreate | ⟨dh1, dh2, dh3, dh4, pk_kem, r_kem, j, hck, hak⟩
  · exact .inl hcreate
  · exact .inr ⟨dh1, dh2, dh3, dh4, pk_kem, r_kem, j, hck, .inr hak⟩

private theorem activeRecvChainSpine_advance {T : ExecTrace} {c : RecvChain}
    (hc : ActiveRecvChainSpine T c) (d : Nat) (idx' : UInt32) :
    ActiveRecvChainSpine T { c with chainKey := chainKeyAt c.chainKey d, index := idx' } := by
  rcases hc with ⟨rk', t, j, hrk, hpair, hck, hdisj⟩ | ⟨dh1, dh2, dh3, dh4, pk_kem, r_kem, j, hck, hak⟩
  · exact .inl ⟨rk', t, j + d, hrk, hpair, by dsimp only; rw [hck, chainKeyAt_add], hdisj⟩
  · exact .inr ⟨dh1, dh2, dh3, dh4, pk_kem, r_kem, j + d, by dsimp only; rw [hck, chainKeyAt_add], hak⟩

theorem chainKeyAt_concat_base_inj {s₁ a₁ b₁ s₂ a₂ b₂ : DY.Bytes} :
    ∀ (j₁ j₂ : Nat),
      chainKeyAt (KdfExtract.kdfExtract s₁ (Concat.concat a₁ b₁)) j₁ =
      chainKeyAt (KdfExtract.kdfExtract s₂ (Concat.concat a₂ b₂)) j₂ →
      KdfExtract.kdfExtract s₁ (Concat.concat a₁ b₁) =
        KdfExtract.kdfExtract s₂ (Concat.concat a₂ b₂) ∧ j₁ = j₂
  | 0, 0, h => ⟨h, rfl⟩
  | 0, _ + 1, h => by
    rw [chainKeyAt, chainKeyAt_succ_eq_kdfCk_fst] at h
    exact absurd (kdfExtract_inj_rk h).2 (concat_ne_literal_rk a₁ b₁ _)
  | _ + 1, 0, h => by
    rw [chainKeyAt, chainKeyAt_succ_eq_kdfCk_fst] at h
    exact absurd (kdfExtract_inj_rk h).2.symm (concat_ne_literal_rk a₂ b₂ _)
  | j₁ + 1, j₂ + 1, h => by
    rw [chainKeyAt_succ_eq_kdfCk_fst, chainKeyAt_succ_eq_kdfCk_fst] at h
    obtain ⟨hbase, hj⟩ := chainKeyAt_concat_base_inj j₁ j₂ (kdfExtract_inj_rk h).1
    exact ⟨hbase, congrArg Nat.succ hj⟩

theorem createChain_snd_ne_pqxdhKdf_ck (rk pk sk ikm : DY.Bytes) (j₁ j₂ : Nat) :
    chainKeyAt (createChain rk pk sk).2 j₁ ≠ chainKeyAt (pqxdhKdf ikm).ck j₂ := by
  intro h
  have hi := (kdfExtract_inj_rk (chainKeyAt_concat_base_inj j₁ j₂ h).1).2
  exact pqxdhLabel_ne_whisperRatchet_rk (concat_inj_rk (concat_inj_rk hi).2).1.symm

unseal DY.Bytes in
private theorem kdfExtract_ne_randTerm_spine (s i : DY.Bytes) (t n : Nat) :
    KdfExtract.kdfExtract s i ≠ randTerm t n := by
  intro h
  have h1 : DY.Bytes.view? (KdfExtract.kdfExtract s i) DY.Random.SubF = none := by
    erw [DY.BytesView.view?_pack_eq_none _ _]
  have h2 : DY.Bytes.view? (randTerm t n) DY.Random.SubF = some { timestamp := t, size := n } :=
    DY.BytesView.view_pack _
  rw [h, h2] at h1; cases h1

private theorem chainKeyAt_concat2_ne_st_rk {T : ExecTrace} {bound : Nat} {st : TRState}
    (hst : StRkDhsInv T bound st) (s a b c : DY.Bytes) (m : Nat) :
    chainKeyAt (KdfExtract.kdfExtract s (Concat.concat a (Concat.concat b c))) m ≠ st.rk := by
  intro h
  rcases hst with ⟨_, _, _, _, ⟨_, hrk_eq⟩ | ⟨_, _, hrk_eq⟩⟩
  · rw [hrk_eq] at h
    cases m with
    | zero => exact kdfExtract_ne_randTerm_spine _ _ _ _ h
    | succ => rw [chainKeyAt_succ_eq_kdfCk_fst] at h; exact kdfExtract_ne_randTerm_spine _ _ _ _ h
  · rw [hrk_eq] at h
    cases m with
    | zero => exact concat_ne_literal_rk _ _ _ (concat_inj_rk (kdfExtract_inj_rk h).2).2
    | succ => rw [chainKeyAt_succ_eq_kdfCk_fst] at h
              exact concat_ne_literal_rk _ _ _ (kdfExtract_inj_rk h).2.symm

private theorem createChain_snd_chainKeyAt_eq_imp_prk_eq {rk₁ pk₁ sk₁ rk₂ pk₂ sk₂ : DY.Bytes}
    {j₁ j₂ : Nat} (h : chainKeyAt (createChain rk₁ pk₁ sk₁).2 j₁ = chainKeyAt (createChain rk₂ pk₂ sk₂).2 j₂) :
    (createChain rk₁ pk₁ sk₁).2 = (createChain rk₂ pk₂ sk₂).2 ∧
    hmac rk₁ (DiffieHellman.dh (X25519.normalizeX25519Key pk₁) sk₁) =
      hmac rk₂ (DiffieHellman.dh (X25519.normalizeX25519Key pk₂) sk₂) := by
  have hbase := (chainKeyAt_concat_base_inj j₁ j₂ h).1
  exact ⟨hbase, (kdfExtract_inj_rk hbase).1⟩

/-! ## Trace Invariant `JRkSpine` and Step Lemmas -/

@[expose] def StSpineInv (T : ExecTrace) (st : TRState) : Prop :=
  StCksIsCreateChain st ∧ ∀ c ∈ st.recv, RecvChainSpine T c

@[expose] def JRkSpine (T tr : ExecTrace) : Prop :=
  (∀ p st i, TRStateStoredAt p st i tr → StSpineInv T st) ∧
  (∀ i s pk n seed rIdx src, tr.EventLoggedAt (TREvent.SkippedKeyStored s pk n seed rIdx src) i →
    SkippedSeedSpine T seed)

private theorem jRkSpine_append_other {T tr : ExecTrace} {E : Type} [ExecTraceTypes.Has E] {e : E}
    (h : JRkSpine T tr)
    (hdr : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option TREntry) = none := by rfl)
    (hst : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option TRStEntry) = none := by rfl) :
    JRkSpine T (tr.append e) :=
  ⟨fun p st i hs => h.1 p st i (trStateStoredAt_append_other hst hs),
   fun i s pk n seed rIdx src hev => h.2 i s pk n seed rIdx src (eventLoggedAt_append_other hdr hev)⟩

private theorem jRkSpine_append_ev {T tr : ExecTrace} (ev : TREvent)
    (hev : ∀ s pk n seed rIdx src, ev = .SkippedKeyStored s pk n seed rIdx src → SkippedSeedSpine T seed)
    (h : JRkSpine T tr) : JRkSpine T (tr.append (TREvE ev)) := by
  refine ⟨fun p st i hs => h.1 p st i (trStateStoredAt_append_other rfl hs),
    fun i s pk n seed rIdx src hevl => ?_⟩
  rcases eventLoggedAt_append_same hevl with ⟨_, hevl⟩ | ⟨_, hp⟩
  · exact h.2 i s pk n seed rIdx src hevl
  · exact hev s pk n seed rIdx src hp

private theorem jRkSpine_append_nonSkip {T tr : ExecTrace} (ev : TREvent)
    (hne : ∀ s pk n seed rIdx src, ev ≠ .SkippedKeyStored s pk n seed rIdx src) (h : JRkSpine T tr) :
    JRkSpine T (tr.append (TREvE ev)) :=
  jRkSpine_append_ev ev (fun s pk n seed rIdx src hp => absurd hp (hne s pk n seed rIdx src)) h

private theorem jRkSpine_append_st {T tr : ExecTrace} (p : Participant) {st : TRState}
    (hst : StSpineInv T st) (h : JRkSpine T tr) : JRkSpine T (tr.append (TRStE p st)) := by
  refine ⟨fun p' st' i hs => ?_,
    fun i s pk n seed rIdx src hevl => h.2 i s pk n seed rIdx src (eventLoggedAt_append_other rfl hevl)⟩
  rcases trStateStoredAt_append_same hs with ⟨_, hs⟩ | ⟨_, rfl, rfl⟩
  · exact h.1 p' st' i hs
  · exact hst

private theorem stSpineInv_setRecvChain {T : ExecTrace} {st : TRState} {c : RecvChain}
    {spqr' : DY.Bytes} (hst : StSpineInv T st) (hc : RecvChainSpine T c) :
    StSpineInv T { st with recv := setRecvChain st.recv c, spqr := spqr' } := by
  refine ⟨hst.1, fun c0 hc0 => ?_⟩
  unfold setRecvChain at hc0; rw [List.mem_map] at hc0; obtain ⟨c1, hc1, rfl⟩ := hc0
  by_cases hk : (c1.ratchetKey == c.ratchetKey) = true
  · simp only [hk, ↓reduceIte]; exact hc
  · simp only [hk, Bool.false_eq_true, ↓reduceIte]; exact hst.2 c1 hc1

private theorem jRkSpine_logSkippedKeys {T : ExecTrace} (s : SessionInfo) (pk : DY.Bytes)
    (rIdx src k : Nat) (c : RecvChain) (n : UInt32) (tr : ExecTrace)
    (hc : ActiveRecvChainSpine T c) (hJ : JRkSpine T tr) :
    JRkSpine T ((DY.Libsignal.TripleRatchet.logSkippedKeys s pk rIdx src c.chainKey n k).run tr).2.val :=
  logSkippedKeys_preserves (P := fun _ ck => ∃ c0 : RecvChain, ActiveRecvChainSpine T c0 ∧ c0.chainKey = ck)
    (fun _ h => h)
    (fun ⟨c0, hc0, hck⟩ => ⟨{ c0 with chainKey := (kdfCk c0.chainKey).1, index := 0 },
      activeRecvChainSpine_advance hc0 1 0, by rw [hck]⟩)
    (fun ⟨c0, hc0, hck⟩ hI => jRkSpine_append_ev _
      (fun _ _ _ _ _ _ h => by cases h; exact ⟨c0, hc0, by rw [hck]⟩) hI)
    s pk rIdx src k c.chainKey n tr ⟨c, hc, rfl⟩ hJ

private theorem messageDecrypt_honestCks_or_seed_attackerKnows {tr : ExecTrace}
    (hreach : ReachableTrace tr) {t pqSalt seed ck peerIk myIk : DY.Bytes} {msg : TRSignalMsg}
    (ht_ak : t.AttackerKnows tr) (hparse : parseTrSignalMsg t = some msg)
    (hmac_eq : msg.mac = computeMac (trMsgKeys pqSalt seed).macKey peerIk myIk msg.wire)
    (hseed : seed = KdfExtract.kdfExtract ck (litByte 0x01)) :
    (∃ (me : Participant) (st_s : TRState) (stH : Nat), TRStateStoredAt me st_s stH tr ∧ st_s.cks = ck) ∨
    seed.AttackerKnows tr :=
  (messageDecrypt_honest_or_seed_attackerKnows hreach ht_ak hparse hmac_eq hseed).imp
    (fun ⟨me, st_s, stH, _, hst_s, hcks, _⟩ => ⟨me, st_s, stH, hst_s, hcks⟩) id

private theorem kdfProv_litByte01_of_reachable {T : ExecTrace} (hT : ReachableTrace T) {s : DY.Bytes}
    (hk : (KdfExtract.kdfExtract s (litByte 0x01)).AttackerKnows T) :
    s.AttackerKnows T ∨
    ∃ j ses pk n rIdx src,
      T.EventLoggedAt (TREvent.SkippedKeyStored ses pk n (KdfExtract.kdfExtract s (litByte 0x01)) rIdx src) j := by
  rcases kdfInputValidProv_of_attackerKnows_reachable hT hk with
    ⟨hs, _⟩ | ⟨_, hskip⟩ | ⟨hi, _⟩ | ⟨hi, _⟩ | ⟨_, hi, _⟩ | ⟨_, hi, _⟩ | ⟨_, hi⟩
  · exact .inl hs
  · exact .inr hskip
  · exact absurd (litByte_inj hi) (by decide)
  · exact absurd hi.symm (concat_ne_literal_rk _ _ _)
  · exact absurd hi.symm (concat_ne_literal_rk _ _ _)
  · exact absurd hi.symm (concat_ne_literal_rk _ _ _)
  · exact absurd hi.symm (concat_ne_literal_rk _ _ _)

private theorem honestSendRoot_of_stored_cks_eq {T tr : ExecTrace} (hle : tr ≤ T) (hJ : JRkSpine T tr)
    {me : Participant} {st₁ : TRState} {idx₁ : Nat} (hst₁ : TRStateStoredAt me st₁ idx₁ tr)
    {rk' pk sk : DY.Bytes} {m : Nat} (hcks : st₁.cks = chainKeyAt (createChain rk' pk sk).2 m) :
    HonestSendRoot T (createChain rk' pk sk).2 := by
  obtain ⟨rk1, k_pk, j_s, hcks_create, hrk_create⟩ := (hJ.1 me st₁ idx₁ hst₁).1
  exact ⟨me, st₁, idx₁, m, trStateStoredAt_mono hle hst₁, hcks, rk1, k_pk,
    (chainKeyAt_concat_base_inj m j_s (hcks.symm.trans hcks_create)).1, hrk_create⟩

private theorem honestKdfOut_pqxdhKdf_ck_succ_imp_ak {T tr : ExecTrace}
    (hreach : ReachableTrace tr) (hle : tr ≤ T) (hJ : JRkSpine T tr)
    {ikm : DY.Bytes} {m : Nat} (hout : HonestKdfOut tr (chainKeyAt (pqxdhKdf ikm).ck (m + 1))) :
    (pqxdhKdf ikm).ck.AttackerKnows T := by
  obtain ⟨me, st₁, idx₁, hst₁, hrk | hcks | ⟨c₁, hc₁, hck₁⟩⟩ := hout
  · exact absurd hrk (chainKeyAt_concat2_ne_st_rk ((JRk_reachable hreach hle).2.1 me st₁ idx₁ hst₁).1 _ _ _ _ _)
  · obtain ⟨rk_s, pk_s, j_s, hcks_eq, _⟩ := (hJ.1 me st₁ idx₁ hst₁).1
    exact absurd (hcks.trans hcks_eq).symm (createChain_snd_ne_pqxdhKdf_ck rk_s pk_s st₁.dhs ikm j_s (m + 1))
  · rcases (hJ.1 me st₁ idx₁ hst₁).2 c₁ hc₁ with
      ⟨rk₁, t₁, j₁, _, _, hc₁_eq, _⟩ | ⟨dh1, dh2, dh3, dh4, pk_kem, r_kem, j₁, hc₁_eq, hj₁_or_ak⟩
    · exact absurd (hck₁.trans hc₁_eq).symm
        (createChain_snd_ne_pqxdhKdf_ck rk₁ c₁.ratchetKey (randTerm t₁ 32) ikm j₁ (m + 1))
    · obtain ⟨hbase, hj_eq⟩ := chainKeyAt_concat_base_inj (m + 1) j₁ (hck₁.trans hc₁_eq)
      rcases hj₁_or_ak with rfl | hak
      · exact absurd hj_eq (Nat.succ_ne_zero m)
      · have hbase' : (pqxdhKdf ikm).ck =
            (pqxdhKdf (pqxdhIkm dh1 dh2 dh3 dh4 (PQKem.kemEncap pk_kem r_kem).2)).ck := hbase
        rw [hbase']; exact hak

private theorem chainKeyAt_pqxdhKdf_ck_ak_imp_ak {T tr : ExecTrace}
    (hreach : ReachableTrace tr) (hle : tr ≤ T) (hJ : JRkSpine T tr) {ikm : DY.Bytes} :
    ∀ (k : Nat), (chainKeyAt (pqxdhKdf ikm).ck k).AttackerKnows tr → (pqxdhKdf ikm).ck.AttackerKnows T
  | 0, hak => DY.Bytes.AttackerKnows_le _ tr T hle hak
  | m + 1, hak => by
    rw [chainKeyAt_succ_eq_kdfCk_fst] at hak
    rcases kdfProv_litByte02_of_reachable hreach hak with hprev | hout
    · exact chainKeyAt_pqxdhKdf_ck_ak_imp_ak hreach hle hJ m hprev
    · exact honestKdfOut_pqxdhKdf_ck_succ_imp_ak hreach hle hJ (by rw [chainKeyAt_succ_eq_kdfCk_fst]; exact hout)

private theorem acceptedBaseChain_ckAK {T tr : ExecTrace} (hreach : ReachableTrace tr)
    (hle : tr ≤ T) (hJ : JRkSpine T tr) {t pqSalt seed peerIk myIk ikm : DY.Bytes}
    {msg : TRSignalMsg} {k : Nat} (ht_ak : t.AttackerKnows tr) (hparse : parseTrSignalMsg t = some msg)
    (hmac_eq : msg.mac = computeMac (trMsgKeys pqSalt seed).macKey peerIk myIk msg.wire)
    (hseed : seed = KdfExtract.kdfExtract (chainKeyAt (pqxdhKdf ikm).ck k) (litByte 0x01)) :
    (pqxdhKdf ikm).ck.AttackerKnows T := by
  rcases messageDecrypt_honestCks_or_seed_attackerKnows hreach ht_ak hparse hmac_eq hseed with
    ⟨me, st_s, stH, hst_s, hcks_eq⟩ | hseed_ak
  · obtain ⟨rk_s, pk_s, j_s, hcks_create, _⟩ := (hJ.1 me st_s stH hst_s).1
    exact absurd (hcks_create.symm.trans hcks_eq) (createChain_snd_ne_pqxdhKdf_ck rk_s pk_s st_s.dhs ikm j_s k)
  · rw [hseed] at hseed_ak
    rcases kdfProv_litByte01_of_reachable hreach hseed_ak with hck_ak | ⟨j_ev, ses, pk_ev, n_ev, rIdx, src, hev⟩
    · exact chainKeyAt_pqxdhKdf_ck_ak_imp_ak hreach hle hJ k hck_ak
    · obtain ⟨c₁, hc₁_active, hseed_eq⟩ := hJ.2 j_ev ses pk_ev n_ev _ rIdx src hev
      have hck_eq : chainKeyAt (pqxdhKdf ikm).ck k = c₁.chainKey := (kdfExtract_inj_rk hseed_eq).1
      rcases hc₁_active with ⟨rk₁, t₁, j₁, _, _, hc₁_eq, _⟩ | ⟨dh1, dh2, dh3, dh4, pk_kem, r_kem, j₁, hc₁_eq, hak⟩
      · exact absurd (hck_eq.trans hc₁_eq).symm
          (createChain_snd_ne_pqxdhKdf_ck rk₁ c₁.ratchetKey (randTerm t₁ 32) ikm j₁ k)
      · have hbase : (pqxdhKdf ikm).ck =
            (pqxdhKdf (pqxdhIkm dh1 dh2 dh3 dh4 (PQKem.kemEncap pk_kem r_kem).2)).ck :=
          (chainKeyAt_concat_base_inj k j₁ (hck_eq.trans hc₁_eq)).1
        rw [hbase]; exact hak

private theorem honestKdfOut_createChain_imp_honest_or_prkAK {T tr : ExecTrace}
    (hreach : ReachableTrace tr) (hle : tr ≤ T) (hJ : JRkSpine T tr)
    {rk' pk : DY.Bytes} {t_dhs m : Nat}
    (hout : HonestKdfOut tr (chainKeyAt (createChain rk' pk (randTerm t_dhs 32)).2 m)) :
    HonestSendRoot T (createChain rk' pk (randTerm t_dhs 32)).2 ∨
    (hmac rk' (DiffieHellman.dh (X25519.normalizeX25519Key pk) (randTerm t_dhs 32))).AttackerKnows T := by
  obtain ⟨me, st₁, idx₁, hst₁, hrk | hcks | ⟨c₁, hc₁, hck₁⟩⟩ := hout
  · exact absurd hrk (chainKeyAt_concat2_ne_st_rk ((JRk_reachable hreach hle).2.1 me st₁ idx₁ hst₁).1 _ _ _ _ _)
  · exact .inl (honestSendRoot_of_stored_cks_eq hle hJ hst₁ hcks.symm)
  · rcases (hJ.1 me st₁ idx₁ hst₁).2 c₁ hc₁ with
      ⟨_, _, _, _, _, hc₁_eq, hdisj₁⟩ | ⟨_, _, _, _, _, _, j₁, hc₁_eq, _⟩
    · obtain ⟨hroot_eq, hprk_eq⟩ := createChain_snd_chainKeyAt_eq_imp_prk_eq (hck₁.trans hc₁_eq)
      exact hdisj₁.imp (hroot_eq.symm ▸ ·) (hprk_eq.symm ▸ ·)
    · exact absurd (hck₁.trans hc₁_eq) (createChain_snd_ne_pqxdhKdf_ck rk' pk (randTerm t_dhs 32) _ m j₁)

private theorem chainKeyAt_createChain_ak_imp_honest_or_prkAK {T tr : ExecTrace}
    (hreach : ReachableTrace tr) (hle : tr ≤ T) (hJ : JRkSpine T tr)
    {rk' pk : DY.Bytes} {t_dhs : Nat} :
    ∀ (k : Nat), (chainKeyAt (createChain rk' pk (randTerm t_dhs 32)).2 k).AttackerKnows tr →
      HonestSendRoot T (createChain rk' pk (randTerm t_dhs 32)).2 ∨
      (hmac rk' (DiffieHellman.dh (X25519.normalizeX25519Key pk) (randTerm t_dhs 32))).AttackerKnows T
  | 0, hak => by
    rcases kdfProv_wr2_of_reachable hreach hak with hprk_ak | hout
    · exact .inr (DY.Bytes.AttackerKnows_le _ tr T hle hprk_ak)
    · exact honestKdfOut_createChain_imp_honest_or_prkAK hreach hle hJ (m := 0) hout
  | m + 1, hak => by
    rw [chainKeyAt_succ_eq_kdfCk_fst] at hak
    rcases kdfProv_litByte02_of_reachable hreach hak with hprev | hout
    · exact chainKeyAt_createChain_ak_imp_honest_or_prkAK hreach hle hJ m hprev
    · exact honestKdfOut_createChain_imp_honest_or_prkAK hreach hle hJ (m := m + 1)
        (by rw [chainKeyAt_succ_eq_kdfCk_fst]; exact hout)

private theorem acceptedChain_honest_or_prkAK {T tr : ExecTrace}
    (hreach : ReachableTrace tr) (hle : tr ≤ T) (hJ : JRkSpine T tr)
    {t pqSalt seed peerIk myIk rk' pk : DY.Bytes} {msg : TRSignalMsg} {t_dhs k : Nat}
    (ht_ak : t.AttackerKnows tr) (hparse : parseTrSignalMsg t = some msg)
    (hmac_eq : msg.mac = computeMac (trMsgKeys pqSalt seed).macKey peerIk myIk msg.wire)
    (hseed : seed = KdfExtract.kdfExtract (chainKeyAt (createChain rk' pk (randTerm t_dhs 32)).2 k) (litByte 0x01)) :
    HonestSendRoot T (createChain rk' pk (randTerm t_dhs 32)).2 ∨
    (hmac rk' (DiffieHellman.dh (X25519.normalizeX25519Key pk) (randTerm t_dhs 32))).AttackerKnows T := by
  rcases messageDecrypt_honestCks_or_seed_attackerKnows hreach ht_ak hparse hmac_eq hseed with
    ⟨me, st_s, stH, hst_s, hcks_eq⟩ | hseed_ak
  · exact .inl (honestSendRoot_of_stored_cks_eq hle hJ hst_s hcks_eq)
  · rw [hseed] at hseed_ak
    rcases kdfProv_litByte01_of_reachable hreach hseed_ak with hck_ak | ⟨j_ev, ses, pk_ev, n_ev, rIdx, src, hev⟩
    · exact chainKeyAt_createChain_ak_imp_honest_or_prkAK hreach hle hJ k hck_ak
    · obtain ⟨c₁, hc₁_active, hseed_eq⟩ := hJ.2 j_ev ses pk_ev n_ev _ rIdx src hev
      have hck_eq : chainKeyAt (createChain rk' pk (randTerm t_dhs 32)).2 k = c₁.chainKey :=
        (kdfExtract_inj_rk hseed_eq).1
      rcases activeRecvChainSpine_imp_recvChainSpine hc₁_active with
        ⟨_, _, _, _, _, hc₁_eq, hdisj₁⟩ | ⟨_, _, _, _, _, _, j₁, hc₁_eq, _⟩
      · obtain ⟨hroot_eq, hprk_eq⟩ := createChain_snd_chainKeyAt_eq_imp_prk_eq (hck_eq.trans hc₁_eq)
        exact hdisj₁.imp (hroot_eq.symm ▸ ·) (hprk_eq.symm ▸ ·)
      · exact absurd (hck_eq.trans hc₁_eq) (createChain_snd_ne_pqxdhKdf_ck rk' pk (randTerm t_dhs 32) _ k j₁)

theorem consumeMessageKey_eq_spine {c c' : RecvChain} {counter : UInt32} {seed : DY.Bytes}
    (h : consumeMessageKey c counter = some (seed, c')) :
    seed = KdfExtract.kdfExtract (chainKeyAt c.chainKey (counter.toNat - c.index.toNat)) (litByte 0x01) ∧
    c' = { c with chainKey := chainKeyAt c.chainKey ((counter.toNat - c.index.toNat) + 1), index := counter + 1 } := by
  unfold consumeMessageKey at h
  split at h <;> [cases h; (split at h <;> [cases h; (split at h <;> [cases h; skip])])]
  injection h with h; injection h with h1 h2; subst h1 h2
  refine ⟨rfl, ?_⟩; rw [chainKeyAt_succ_eq_kdfCk_fst]

theorem jRkSpine_reachable {T tr : ExecTrace} (hreach : ReachableTrace tr) (hle : tr ≤ T) :
    JRkSpine T tr :=
  reachability_of_steps_le (JRkSpine T)
    ⟨fun _ _ _ h => by simp [TRStateStoredAt, Trace.at?, DY.Trace.length_eq_1] at h,
     fun _ _ _ _ _ _ _ h => by simp [DY.Trace.EventLoggedAt_eq_1, Trace.at?, DY.Trace.length_eq_1] at h⟩
    (fun _ _ => jRkSpine_append_other) (fun _ _ => jRkSpine_append_other)
    (fun _ _ => jRkSpine_append_other) (fun _ _ _ => jRkSpine_append_other)
    (fun _ _ _ hne => jRkSpine_append_nonSkip _ hne)
    (fun a b idH regB bh t _ _ _ hJ => preserves_aliceStart_at a b idH regB bh hJ
      (jRkSpine_append_other hJ) fun ikA ikB _ spk pqpk opk _ _ _ _ _ _ _ _ =>
      jRkSpine_append_st a ⟨⟨_, _, 0, rfl, rfl⟩, fun c hc => by
        dsimp only [aliceInitSt] at hc; rw [List.mem_singleton] at hc; subst hc
        dsimp [aliceOut, DY.Libsignal.PQXDH.aliceAgreement]
        exact .inr ⟨_, _, _, _, _, _, 0, rfl, .inl rfl⟩⟩
        (jRkSpine_append_other (jRkSpine_append_nonSkip _ (by intros; rintro ⟨⟩)
          (jRkSpine_append_other (jRkSpine_append_other (jRkSpine_append_other
            (jRkSpine_append_other (jRkSpine_append_other (jRkSpine_append_other hJ)))))))))
    (fun b a kh regA mh pq sp t hR hprev _ hJ => preserves_bobStart_at b a kh regA mh pq sp hJ
      (jRkSpine_append_other ·) (fun _ _ _ _ _ => jRkSpine_append_other)
      (fun _ _ => jRkSpine_append_other) (fun _ _ hne => jRkSpine_append_nonSkip _ hne)
      (fun _ _ => jRkSpine_append_other)
      fun sB sS sQ o ikA ek ct keys raw msg seed c' spqr' _ pqSalt m _
        hspk hbob hraw_ak hparse hCons _ hmac _ _ _ _ _ _ _ hJ4 => by
        obtain ⟨t_sS, rfl, _, _, _⟩ := (spqrInv_of_reachable _ hR).stOK b
          { kind := .signedPrekey, sk := sS } kh.spk hspk
        have hkeys_eq := bobAgreement_eq_pqxdhKdf hbob
        obtain ⟨hseed_eq, hc'_eq⟩ := consumeMessageKey_eq_spine hCons
        let c := bobRatchetedChain keys msg.ratchetKey (randTerm t_sS 32)
        have hrk0 : RkTree T keys.rk := by rw [hkeys_eq]; exact .pqxdh _ _ _ _ _
        have hpair0 : RkDhsPair T keys.rk t_sS :=
          .inr (.inr ⟨⟨_, _, _, _, _, congrArg HandshakeKeys.rk hkeys_eq⟩, b, kh.spk,
            pqxdhStoredAt_mono hprev hspk⟩)
        have hdisj := acceptedChain_honest_or_prkAK hR hprev hJ hraw_ak hparse hmac hseed_eq
        have hc_active : ActiveRecvChainSpine T c := .inl ⟨keys.rk, t_sS, 0, hrk0, hpair0, rfl, hdisj⟩
        refine ⟨jRkSpine_logSkippedKeys _ _ _ _ _ c c.index _ hc_active hJ4, fun hJ7 => ?_⟩
        have hc'_spine : RecvChainSpine T c' := by
          rw [hc'_eq]
          exact activeRecvChainSpine_imp_recvChainSpine
            (activeRecvChainSpine_advance hc_active (msg.counter.toNat - c.index.toNat + 1) (msg.counter + 1))
        refine jRkSpine_append_st b (stSpineInv_setRecvChain
          ⟨⟨_, msg.ratchetKey, 0, rfl, rfl⟩, fun c0 hc0 => by
            dsimp [bobRatchetedSt] at hc0
            rw [List.mem_singleton] at hc0; subst hc0
            exact activeRecvChainSpine_imp_recvChainSpine hc_active⟩ hc'_spine) hJ7)
    (fun me stH coins pq t _ _ _ _ hJ => preserves_messageEncrypt_at me stH coins pq hJ
      (fun _ _ => jRkSpine_append_other) (fun _ _ _ => jRkSpine_append_other)
      (fun _ _ hne => jRkSpine_append_nonSkip _ hne)
      fun st _ hst _ _ _ hJ5 => by
        obtain ⟨⟨rk1, k_pk, j_s, hcks_eq, hrk_eq⟩, hrecv⟩ := hJ.1 me st stH hst
        exact jRkSpine_append_other (jRkSpine_append_st me
          ⟨⟨rk1, k_pk, j_s + 1, by dsimp only; rw [hcks_eq, ← chainKeyAt_succ_eq_kdfCk_fst], hrk_eq⟩,
           hrecv⟩ hJ5))
    (fun me stH msgH pq sp t hR hprev _ _ hJ => preserves_messageDecrypt_at me stH msgH pq sp hJ
      (jRkSpine_append_other ·) (fun _ _ _ _ _ _ => jRkSpine_append_other)
      (fun _ _ hne => jRkSpine_append_nonSkip _ hne)
      fun st0 st c c' raw msg seed spqr' _ pqSalt m _ _
        hst0 hraw_ak hparse hspec hCons _ hmac _ _ _ _ _ hJt => by
        obtain ⟨hseed_eq, hc'_eq⟩ := consumeMessageKey_eq_spine hCons
        let d := msg.counter.toNat - c.index.toNat
        have hst0_sp := hJ.1 me st0 stH hst0
        have ⟨hc_active, hst_sp⟩ : ActiveRecvChainSpine T c ∧ StSpineInv T st := by
          rcases hspec with ⟨_, rfl, hfind⟩ | ⟨_, rfl, rfl⟩
          · refine ⟨?_, hst0_sp⟩
            rcases hst0_sp.2 c (List.mem_of_find?_eq_some hfind) with
              hcreate | ⟨dh1, dh2, dh3, dh4, pk_kem, r_kem, j, hck_eq, _⟩
            · exact .inl hcreate
            · have hseed_base : seed = KdfExtract.kdfExtract (chainKeyAt
                  (pqxdhKdf (pqxdhIkm dh1 dh2 dh3 dh4 (PQKem.kemEncap pk_kem r_kem).2)).ck (j + d))
                  (litByte 0x01) := by rw [hseed_eq, hck_eq, chainKeyAt_add]
              exact .inr ⟨dh1, dh2, dh3, dh4, pk_kem, r_kem, j, hck_eq,
                acceptedBaseChain_ckAK hR hprev hJ hraw_ak hparse hmac hseed_base⟩
          · obtain ⟨hrk0, t_old, _, hdhs0_eq, hpair0⟩ := ((JRk_reachable hR hprev).2.1 me st0 stH hst0).1
            have hc_ck0 : (dhRatchetNextChain st0 msg.ratchetKey).chainKey =
                chainKeyAt (createChain st0.rk msg.ratchetKey (randTerm t_old 32)).2 0 := by
              dsimp [dhRatchetNextChain]; rw [hdhs0_eq]; rfl
            have hseed_c : seed = KdfExtract.kdfExtract
                (chainKeyAt (createChain st0.rk msg.ratchetKey (randTerm t_old 32)).2 d) (litByte 0x01) := by
              rw [hseed_eq, hc_ck0, chainKeyAt]
            have hc_act : ActiveRecvChainSpine T (dhRatchetNextChain st0 msg.ratchetKey) :=
              .inl ⟨st0.rk, t_old, 0, hrk0, hpair0.imp id .inl, hc_ck0,
                acceptedChain_honest_or_prkAK hR hprev hJ hraw_ak hparse hmac hseed_c⟩
            refine ⟨hc_act, ⟨_, msg.ratchetKey, 0, rfl, rfl⟩, fun c0 hc0 => ?_⟩
            have hmem := List.mem_of_mem_drop hc0
            rw [List.mem_append, List.mem_singleton] at hmem
            rcases hmem with hmem | rfl
            · exact hst0_sp.2 c0 hmem
            · exact activeRecvChainSpine_imp_recvChainSpine hc_act
        refine ⟨jRkSpine_logSkippedKeys _ _ _ _ _ c c.index _ hc_active hJt, fun hJ7 => ?_⟩
        have hc'_spine : RecvChainSpine T c' := by
          rw [hc'_eq]
          exact activeRecvChainSpine_imp_recvChainSpine
            (activeRecvChainSpine_advance hc_active (d + 1) (msg.counter + 1))
        exact jRkSpine_append_st me (stSpineInv_setRecvChain hst_sp hc'_spine) hJ7)
    (fun me stH msgH evH pq sp t _ _ _ _ hJ => preserves_messageDecryptSkipped_at me stH msgH evH pq sp hJ
      (fun _ _ _ _ _ => jRkSpine_append_other) (fun _ _ hne => jRkSpine_append_nonSkip _ hne)
      fun st _ _ _ _ _ _ _ _ _ _ _ hst _ _ _ _ hJ4 => jRkSpine_append_st me (hJ.1 me st stH hst) hJ4)
    hreach hle

/-- Every `TRState` stored on a reachable trace `T` satisfies `StRkSpine T st`. -/
theorem stRkSpine_of_stored {T : ExecTrace} (hT : ReachableTrace T)
    {p : Participant} {st : TRState} {i : Nat} (hst : TRStateStoredAt p st i T) :
    StRkSpine T st :=
  ⟨((JRk_reachable hT (Trace.le_refl T)).2.1 p st i hst).1,
   ((jRkSpine_reachable hT (Trace.le_refl T)).1 p st i hst).2⟩

theorem stCksIsCreateChain_of_stored {T : ExecTrace} (hT : ReachableTrace T)
    {p : Participant} {st : TRState} {i : Nat} (hst : TRStateStoredAt p st i T) :
    StCksIsCreateChain st :=
  ((jRkSpine_reachable hT (Trace.le_refl T)).1 p st i hst).1

end Symbolic.Swarm.CREF.TR.G1
