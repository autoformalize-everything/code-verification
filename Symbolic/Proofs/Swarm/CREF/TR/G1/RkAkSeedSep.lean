/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.TR.G1.OneSidedPeel -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.RkAkSeedSepGood -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.TR.G1.CanonLocal
import Symbolic.Proofs.Swarm.CREF.TR.G1.RatchetDHRkSwapPeelTR

/-!
# Relaxed Seed Separation and One-Sided Peel for `Good` Spine Terms

Defines `SeedSepAK`, proves `false_of_oneSidedPeelAK`, proves `seedSepAK_good`, and packages
`SeedSepAKRun` via `seedSepAKRun_of`.
-/

public section

set_option autoImplicit false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.TR.G1.Spine

cref_open
open DY DY.Comparse DY.DiffieHellman DY.Libsignal.TripleRatchet Symbolic.Swarm.CREF.TR
open DY.Libsignal.TripleRatchet (RecvChain createChain chainKeyAt kdfCk hmac hkdfBlock1 hkdfBlock2
  lit litByte zeroSalt findRecvChain)
open DY.Libsignal.PQXDH (pqxdhLabel)
open CryptoProofLib.Refinement (ExternInterpretation)
open Symbolic.Swarm.COMPOSED.CompTrace Symbolic.Swarm.COMPOSED

attribute [local instance 2000]
  DY.Libsignal.Composed.instHasExecBytes
  DY.Libsignal.Composed.instHasExecTrace

/-! ## Relaxed seed separation & one-sided spine peel -/

/-- Relaxed seed separation: an attacker-known honest or skipped-seed term `u'` matching the shape
of a `Q`-term `v'` equals `v'`, forces `v'` attacker-known, or decomposes into attacker-known KDF
inputs. -/
@[expose] def SeedSepAK (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (T : ExecTrace) (Q : DY.Bytes → Prop) (t₁ t₂ : DY.Bytes) : Prop :=
  ∀ (u' v' : DY.Bytes), u'.AttackerKnows T → (HonestKdfOut T u' ∨ SkippedSeedLogged T u') → Q v' →
    (∀ e ∈ (gamma' i S g u').memo, e ∈ (gamma' i S g t₁).memo) →
    (∀ e ∈ (gamma' i S g v').memo, e ∈ (gamma' i S g t₂).memo) →
    (gamma' i S g u').shape = (gamma' i S g v').shape →
    u' = v' ∨ v'.AttackerKnows T ∨
      ∃ s i, u' = KdfExtract.kdfExtract s i ∧ s.AttackerKnows T ∧ i.AttackerKnows T

private theorem oneSidedPeelAK (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    {T : ExecTrace} (hT : ReachableTrace T) {Q : DY.Bytes → Prop} (hQ : SpineDown Q)
    {B : Bool → DY.Bytes → Prop}
    (hKemB : ∀ {c : Bool} {ikm : DY.Bytes}, B c ikm → IkmHolesKemK i S g T ikm)
    {t₁ t₂ : DY.Bytes} (hSP : SeedSepAK i S g T Q t₁ t₂)
    {c : Bool} {v : DY.Bytes} (hv : SpineRkK (·.AttackerKnows T) B c v) :
    Q v → ∀ {u : DY.Bytes}, u.AttackerKnows T →
      (∀ e ∈ (gamma' i S g u).memo, e ∈ (gamma' i S g t₁).memo) →
      (∀ e ∈ (gamma' i S g v).memo, e ∈ (gamma' i S g t₂).memo) →
      (gamma' i S g u).shape = (gamma' i S g v).shape → v.AttackerKnows T := by
  have step : ∀ {s₁ i₁ u : DY.Bytes}, Q (KdfExtract.kdfExtract s₁ i₁) →
      (∀ b1, (gamma' i S g (Concat.concat b1 (Concat.concat pqxdhLabel (litByte 3)))).shape ≠
        (gamma' i S g i₁).shape) →
      u.AttackerKnows T → (∀ e ∈ (gamma' i S g u).memo, e ∈ (gamma' i S g t₁).memo) →
      (∀ e ∈ (gamma' i S g (KdfExtract.kdfExtract s₁ i₁)).memo, e ∈ (gamma' i S g t₂).memo) →
      (gamma' i S g u).shape = (gamma' i S g (KdfExtract.kdfExtract s₁ i₁)).shape →
      (KdfExtract.kdfExtract s₁ i₁).AttackerKnows T ∨ ∃ s' i', u = KdfExtract.kdfExtract s' i' ∧
        (gamma' i S g s').shape = (gamma' i S g s₁).shape ∧ s'.AttackerKnows T := by
    intro s₁ i₁ u hQv h7 hu hm₁ hm₂ hsh
    obtain ⟨s', i', hu_eq, hs, hi, hprov⟩ := peel_outer i S g hT hu hsh
    rcases hprov with hH | ⟨b1, rfl⟩ | ⟨hs', _⟩
    · rcases hSP u _ hu hH hQv hm₁ hm₂ hsh with h | h | ⟨s'', _, hu'', hs'', _⟩
      · exact .inl (h ▸ hu)
      · exact .inl h
      · exact .inr ⟨s', i', hu_eq, hs, (kdfExtract_injective (hu_eq.symm.trans hu'')).1 ▸ hs''⟩
    · exact absurd hi (h7 b1)
    · exact .inr ⟨s', i', hu_eq, hs, hs'⟩
  induction hv with
  | @hsRk c ikm hB _ =>
    intro hQv u hu hm₁ hm₂ hsh
    rcases step (s₁ := hmac zeroSalt ikm) hQv (no7_x1 i S g _) hu hm₁ hm₂ hsh with h | ⟨_, _, rfl, hs, hs'⟩
    · exact h
    · exact ak_hkdfBlock1 (ak_hmac (ak_lit _) (peel_ikm i S g hT (hKemB hB) hs' hs)) (ak_lit _)
  | @hsCk c ikm hB _ =>
    intro hQv u hu hm₁ hm₂ hsh
    rcases step (s₁ := hmac zeroSalt ikm) hQv (no7_pq2 i S g _) hu hm₁ hm₂ hsh with h | ⟨_, _, rfl, hs, hs'⟩
    · exact h
    · exact ak_hkdfBlock2 (ak_hmac (ak_lit _) (peel_ikm i S g hT (hKemB hB) hs' hs)) (ak_lit _)
  | @rkStep1 c rk d _ _ hD ih =>
    intro hQv u hu hm₁ hm₂ hsh
    rcases step (s₁ := hmac rk d) hQv (no7_x1 i S g _) hu hm₁ hm₂ hsh with h | ⟨_, _, rfl, hs, hs'⟩
    · exact h
    · obtain ⟨_, _, rfl, hrk', hrkK', hdK⟩ := peel_rk i S g hT hD hs' hs
      exact ak_hkdfBlock1 (ak_hmac (ih (hQ.rk1 hQv) hrkK'
        (fun _ hx => hm₁ _ (memo_mem_of_kdfExtract_left i S g _ _
          (memo_mem_of_kdfExtract_left i S g _ _ hx)))
        (fun _ hx => hm₂ _ (memo_mem_of_kdfRk_fst_rk i S g _ _ hx)) hrk') hdK) (ak_lit _)
  | @rkStep2 c rk d _ _ hD ih =>
    intro hQv u hu hm₁ hm₂ hsh
    rcases step (s₁ := hmac rk d) hQv (no7_wr2 i S g _) hu hm₁ hm₂ hsh with h | ⟨_, _, rfl, hs, hs'⟩
    · exact h
    · obtain ⟨_, _, rfl, hrk', hrkK', hdK⟩ := peel_rk i S g hT hD hs' hs
      exact ak_hkdfBlock2 (ak_hmac (ih (hQ.rk2 hQv) hrkK'
        (fun _ hx => hm₁ _ (memo_mem_of_kdfExtract_left i S g _ _
          (memo_mem_of_kdfExtract_left i S g _ _ hx)))
        (fun _ hx => hm₂ _ (memo_mem_of_kdfRk_snd_rk i S g _ _ hx)) hrk') hdK) (ak_lit _)
  | @ckStep1 c ck _ ih =>
    intro hQv u hu hm₁ hm₂ hsh
    rcases step (s₁ := ck) hQv (no7_lit i S g _) hu hm₁ hm₂ hsh with h | ⟨_, _, rfl, hs, hs'⟩
    · exact h
    · exact ak_hmac (ih (hQ.ck1 hQv) hs' (fun _ hx => hm₁ _ (memo_mem_of_kdfExtract_left i S g _ _ hx))
        (fun _ hx => hm₂ _ (memo_mem_of_kdfCk_fst i S g _ hx)) hs) (ak_lit _)
  | @ckStep2 c ck _ ih =>
    intro hQv u hu hm₁ hm₂ hsh
    rcases step (s₁ := ck) hQv (no7_lit i S g _) hu hm₁ hm₂ hsh with h | ⟨_, _, rfl, hs, hs'⟩
    · exact h
    · exact ak_hmac (ih (hQ.ck2 hQv) hs' (fun _ hx => hm₁ _ (memo_mem_of_kdfExtract_left i S g _ _ hx))
        (fun _ hx => hm₂ _ (memo_mem_of_kdfCk_snd i S g _ hx)) hs) (ak_lit _)

theorem false_of_oneSidedPeelAK (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    {T : ExecTrace} (hT : ReachableTrace T) {Q : DY.Bytes → Prop} (hQ : SpineDown Q)
    {B : Bool → DY.Bytes → Prop}
    (hKemB : ∀ {c : Bool} {ikm : DY.Bytes}, B c ikm → IkmHolesKemK i S g T ikm)
    {t₁ t₂ : DY.Bytes} (hSP : SeedSepAK i S g T Q t₁ t₂)
    {c : Bool} {u v : DY.Bytes} (hv : SpineRkK (·.AttackerKnows T) B c v) (hQv : Q v)
    (hvK : ¬v.AttackerKnows T) (hu : u.AttackerKnows T)
    (hm₁ : ∀ e ∈ (gamma' i S g u).memo, e ∈ (gamma' i S g t₁).memo)
    (hm₂ : ∀ e ∈ (gamma' i S g v).memo, e ∈ (gamma' i S g t₂).memo)
    (hsh : (gamma' i S g u).shape = (gamma' i S g v).shape) : False :=
  hvK (oneSidedPeelAK i S g hT hQ hKemB hSP hv hQv hu hm₁ hm₂ hsh)

/-! ## Chains over attacker-known roots & `SeedSepAK` for `Good T` -/

theorem ckOut_split_of_ak {T : ExecTrace} {s₀ i₀ : DY.Bytes} (hs : s₀.AttackerKnows T)
    (hi : i₀.AttackerKnows T) (b : Bool) (j : Nat) :
    ∃ s i, ckOut b (chainKeyAt (KdfExtract.kdfExtract s₀ i₀) j) = KdfExtract.kdfExtract s i ∧
      s.AttackerKnows T ∧ i.AttackerKnows T := by
  have hX : (KdfExtract.kdfExtract s₀ i₀).AttackerKnows T := ak_hmac hs hi
  cases b with
  | true => exact ⟨_, litByte 1, rfl, attackerKnows_chainKeyAt_srk j hX, ak_lit _⟩
  | false =>
    cases j with
    | zero => exact ⟨s₀, i₀, rfl, hs, hi⟩
    | succ j => exact ⟨_, litByte 2, chainKeyAt_succ_eq_kdfCk_fst _ j,
        attackerKnows_chainKeyAt_srk j hX, ak_lit _⟩

theorem ckOut_hkdfBlock2_split_of_ak {T : ExecTrace} {prk : DY.Bytes} (hp : prk.AttackerKnows T)
    (b : Bool) (j : Nat) :
    ∃ s i, ckOut b (chainKeyAt (hkdfBlock2 prk (lit "WhisperRatchet")) j) =
      KdfExtract.kdfExtract s i ∧ s.AttackerKnows T ∧ i.AttackerKnows T :=
  ckOut_split_of_ak (s₀ := prk)
    (i₀ := Concat.concat (hkdfBlock1 prk (lit "WhisperRatchet"))
      (Concat.concat (lit "WhisperRatchet") (litByte 2)))
    hp (ak_concat (ak_hkdfBlock1 hp (ak_lit _)) (ak_concat (ak_lit _) (ak_lit _))) b j

theorem twin_root (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    {T : ExecTrace} (hT : ReachableTrace T) (hRootTwin : RootTwinStmt i S g T)
    {X : DY.Bytes} (hX : RootX T X) (j : Nat) (b : Bool) {v t₁ t₂ : DY.Bytes} (hv : Good T v)
    (hm₁ : ∀ e ∈ (gamma' i S g (ckOut b (chainKeyAt X j))).memo, e ∈ (gamma' i S g t₁).memo)
    (hm₂ : ∀ e ∈ (gamma' i S g v).memo, e ∈ (gamma' i S g t₂).memo)
    (hsh : (gamma' i S g (ckOut b (chainKeyAt X j))).shape = (gamma' i S g v).shape) :
    ckOut b (chainKeyAt X j) = v := by
  have ⟨prkX, lblX, hXf⟩ : ∃ prk lbl, X = hkdfBlock2 prk lbl := by
    rcases hX with ⟨_, _, _, _, _, _, _, _, rfl, _⟩ | ⟨_, hk, rfl⟩
    · exact ⟨_, _, createChain_snd_eq _ _ _⟩
    · obtain ⟨ikm, rfl⟩ := aliceDoneKeys_pqxdh hT hk; exact ⟨_, _, pqxdhKdf_ck_eq ikm⟩
  rcases hv with ⟨pk, R, j', b', hR, rfl⟩ | hv
  · obtain ⟨_, hRf | hRf⟩ := recvRoot_form hT hR <;>
    · have hsh' := hsh
      rw [hXf, hRf, shape_ckOut_chainKeyAt_hkdfBlock2, shape_ckOut_chainKeyAt_hkdfBlock2] at hsh'
      obtain ⟨hb, hj, hroot⟩ := ckOut_align hsh'
      rw [← shape_hkdfBlock2, ← shape_hkdfBlock2, ← hXf, ← hRf] at hroot
      rw [hRootTwin hX hR (fun _ he => hm₁ _ (memo_ckOut i S g b j he))
        (fun _ he => hm₂ _ (memo_ckOut i S g b' j' he)) hroot, hb, hj]
  · obtain ⟨_, hvf | hvf⟩ := goodRk_form hT hv <;>
    · rw [hXf, hvf, shape_ckOut_chainKeyAt_hkdfBlock2, shape_hkdfBlock1] at hsh
      exact absurd hsh (ckOut_ne_hkdfBlock1 b _ _ _ _ j)

theorem seedSepAK_good (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    {T : ExecTrace} (hT : ReachableTrace T) (hLink : RecvLinkStored T)
    (hRkTwin : RkTwinStmt i S g T) (hRkTwinStored : RkTwinStoredStmt i S g T)
    (hRootTwin : RootTwinStmt i S g T) (t₁ t₂ : DY.Bytes) :
    SeedSepAK i S g T (Good T) t₁ t₂ := by
  intro u v _ hu hv hm₁ hm₂ hsh
  have hunf : (∃ (p : Participant) (st : TRState) (i₀ : Nat), TRStateStoredAt p st i₀ T ∧ u = st.rk) ∨
      (∃ (X : DY.Bytes) (j : Nat) (b : Bool), RootX T X ∧ u = ckOut b (chainKeyAt X j)) ∨
      (∃ s i, u = KdfExtract.kdfExtract s i ∧ s.AttackerKnows T ∧ i.AttackerKnows T) := by
    rcases hu with ⟨me, st, idx, hst, rfl | rfl | ⟨c, hc, rfl⟩⟩ | ⟨k, ses, pk, n, rIdx, src, hev⟩
    · exact .inl ⟨me, st, idx, hst, rfl⟩
    · obtain ⟨rk1, k, j, hcks, hrk⟩ := stCksIsCreateChain_of_stored hT hst
      exact .inr (.inl ⟨_, j, false, .inl ⟨me, st, idx, j, hst, hcks, rk1, k, rfl, hrk⟩, hcks⟩)
    · rcases (stRkSpine_of_stored hT hst).2 c hc with
        ⟨_, _, j, -, -, hcj, hH | hprk⟩ | ⟨_, _, _, _, _, _, _, hcj, -⟩
      · exact .inr (.inl ⟨_, j, false, .inl hH, hcj⟩)
      · rw [hcj, createChain_snd_eq]
        exact .inr (.inr (ckOut_hkdfBlock2_split_of_ak hprk false j))
      · obtain ⟨R, jR, hcR, hR⟩ := hLink hst c hc
        rcases hR with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ | ⟨keys, hk, rfl⟩
        · exact absurd (hcR.symm.trans hcj) (createChain_snd_ne_pqxdhKdf_ck _ _ _ _ _ _)
        · exact absurd (hcR.symm.trans hcj) (createChain_snd_ne_pqxdhKdf_ck _ _ _ _ _ _)
        · exact .inr (.inl ⟨keys.ck, jR, false, .inr ⟨keys, hk, rfl⟩, hcR⟩)
    · obtain ⟨c, hc, rfl⟩ := (jRkSpine_reachable hT (Trace.le_refl T)).2 k ses pk n u rIdx src hev
      rcases hc with ⟨_, _, j, -, -, hcj, hH | hprk⟩ | ⟨_, _, _, _, _, _, j, hcj, hak⟩
      · rw [hcj]; exact .inr (.inl ⟨_, j, true, .inl hH, rfl⟩)
      · rw [hcj, createChain_snd_eq]; exact .inr (.inr (ckOut_hkdfBlock2_split_of_ak hprk true j))
      · rw [hcj]; exact .inr (.inr ⟨_, litByte 1, rfl, attackerKnows_chainKeyAt_srk j hak, ak_lit _⟩)
  rcases hunf with ⟨_, _, _, hst, rfl⟩ | ⟨X, j, b, hX, rfl⟩ | h4
  · left
    obtain ⟨prk, hrk⟩ := stored_rk_form hT hst
    rcases hv with ⟨_, _, j, b, hR, rfl⟩ | ⟨_, _, _, hst₂, rfl⟩ | ⟨_, hx⟩ | ⟨_, hk, rfl⟩
    · obtain ⟨_, rfl | rfl⟩ := recvRoot_form hT hR <;>
      · rw [hrk, shape_hkdfBlock1, shape_ckOut_chainKeyAt_hkdfBlock2] at hsh
        exact absurd hsh.symm (ckOut_ne_hkdfBlock1 b _ _ _ _ j)
    · exact hRkTwinStored hst hst₂ hm₁ hm₂ hsh
    · exact hRkTwin hst hx hm₁ hm₂ hsh
    · obtain ⟨ikm, rfl⟩ := doneKeys_pqxdh hT hk
      rw [hrk, pqxdhKdf_rk_eq, shape_hkdfBlock1, shape_hkdfBlock1, shape_lit, shape_pqxdhLabel] at hsh
      exact absurd (hkdfBlock1_inj hsh).2.symm pqxdhLabel_ne_whisperRatchet_rk
  · exact .inl (twin_root i S g hT hRootTwin hX j b hv hm₁ hm₂ hsh)
  · exact .inr (.inr h4)

theorem good_of_recvSeed {T : ExecTrace} (hLink : RecvLinkStored T) {p : Participant}
    {st : TRState} {i₀ : Nat} (hst : TRStateStoredAt p st i₀ T) {msg : TRSignalMsg}
    {seed : DY.Bytes} (hseed : recvSeed st msg = some seed) : Good T seed := by
  rcases hf : findRecvChain st.recv msg.ratchetKey with _ | c
  · rw [recvSeed_eq_of_findRecvChain_none hf hseed]
    exact .inl ⟨msg.ratchetKey, _, msg.counter.toNat, true, .inl ⟨p, st, i₀, hst, rfl⟩, rfl⟩
  · obtain ⟨hc, -, rfl⟩ := recvSeed_eq_of_findRecvChain_some hf hseed
    obtain ⟨R, j, hcR, hR⟩ := hLink hst c hc
    rw [hcR, chainKeyAt_add]
    exact .inl ⟨c.ratchetKey, R, j + (msg.counter.toNat - c.index.toNat), true, hR, rfl⟩

/-- Run-level package of `SeedSepAK` for `Q` over `runTraceMoves r₀ ms`. -/
structure SeedSepAKRun (interpretation : ExternInterpretation) (r₀ : ProtocolSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (ms : List Move) (Q : DY.Bytes → Prop) : Prop where
  down : SpineDown Q
  seed : ∀ {st : TRState} {msg : TRSignalMsg} {seed : DY.Bytes},
    st ∈ DY.Libsignal.Composed.Refinement.availableStates r₀ (runTraceMoves r₀ ms) →
    recvSeed st msg = some seed → Q seed
  sep  : ∀ t₁ t₂ : DY.Bytes, SeedSepAK interpretation S g (runTraceMoves r₀ ms) Q t₁ t₂

theorem seedSepAKRun_of (interpretation : ExternInterpretation) (r₀ : ProtocolSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (ms : List Move)
    (hT : ReachableTrace (runTraceMoves r₀ ms)) (hLink : RecvLinkStored (runTraceMoves r₀ ms))
    (hRkTwin : RkTwinStmt interpretation S g (runTraceMoves r₀ ms))
    (hRkTwinStored : RkTwinStoredStmt interpretation S g (runTraceMoves r₀ ms))
    (hRootTwin : RootTwinStmt interpretation S g (runTraceMoves r₀ ms)) :
    SeedSepAKRun interpretation r₀ S g ms (Good (runTraceMoves r₀ ms)) where
  down := spineDown_good hT
  seed := fun hst hseed =>
    let ⟨_, _, hst'⟩ := trStateStoredAt_of_mem_availableStates hst
    good_of_recvSeed hLink hst' hseed
  sep := seedSepAK_good interpretation S g hT hLink hRkTwin hRkTwinStored hRootTwin

end Symbolic.Swarm.CREF.TR.G1.Spine
