/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Tests.Shared.Composed.Adversary -- proof-setup: allow-public-import
import DY.ALaCarte.Basic
import DY.Trace.Basic
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.ALaCarte.Basic
import DyLeanLemmas.DY.Trace.Basic

public section

set_option autoImplicit false

/-!
# Shared Triple Ratchet Tightness Helpers

Provides the symbolic KDF-depth measure (`saltDepth`), schedule injectivity and key-shape
distinctness lemmas, chain-root and root-ancestry characterization (`IsChainRoot`, `RootDescends`),
and no-compromise reductions to `ExposedKey` for Triple Ratchet specification-tightness tests.
-/

namespace Symbolic.Proofs.Tests.Shared.ExplanationTightness.TRCommon

open Symbolic.Proofs.DyWP.ComposedWP (concat_inj eventLoggedAt_append_other eventLoggedAt_append_same
  hkdfBlock1_inj hkdfBlock2_inj hmac_inj pqxdhLabel_ne_whisperRatchet)
open Symbolic.Proofs.Tests.Shared.Composed.Adversary (isAnyTRExposure not_tr_logged trEvIdx)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession
  (dhsA dhsA2 dhsB1 ikA ikB keys1 spkB stA0 stA1 stA2 stA4 stB00 stB1 stB2 stB3)
open Symbolic.Proofs.Tests.Shared.Composed.Runs (EvT NetE encTr rnd)
open DY DY.DiffieHellman DY.KdfExtract DY.Concat DY.Literal DY.Libsignal DY.Libsignal.Composed
open DY.Libsignal.Composed.Security DY.Libsignal.TripleRatchet DY.Libsignal.TripleRatchet.Cheval
open DY.Libsignal.PQXDH (pqxdhKdf AliceHandshakeWasCompromised BobHandshakeWasCompromised NoCompromise)

/-! ## Symbolic KDF-depth measure (`saltDepth`) -/

section SizeOfPos
unseal Bytes
attribute [local instance_reducible] Bytes
private theorem bytes_sizeOf_pos (b : Bytes) : 1 ≤ sizeOf b := by
  cases b with
  | mk val prop =>
    change 1 ≤ sizeOf (Subtype.mk val prop)
    rw [Subtype.mk.sizeOf_spec val prop]
    omega
end SizeOfPos

set_option linter.unusedVariables false in
/-- Number of `kdfExtract` (`hmac`) applications along the left (`salt`) spine of a symbolic term. -/
@[expose] def saltDepth (b : Bytes) : Nat :=
  match h : b.view? KdfExtract.KdfExtract.SubF with
  | some v => saltDepth v.salt + 1
  | none => 0
termination_by sizeOf b
decreasing_by
  have hsz := Bytes.sizeOf_view KdfExtract.KdfExtract.SubF b; rw [h] at hsz
  have hpos : 1 ≤ sizeOf v.ikm := bytes_sizeOf_pos v.ikm
  change sizeOf v.salt + sizeOf v.ikm ≤ sizeOf b at hsz; omega

@[simp] theorem saltDepth_kdfExtract (salt ikm : Bytes) :
    saltDepth (kdfExtract salt ikm) = saltDepth salt + 1 := by
  conv => lhs; unfold saltDepth
  split <;> next h =>
    change (BytesView.pack ({ salt, ikm } : KdfExtract.KdfExtract.SubF Bytes)).view? _ = _ at h
    rw [BytesView.view_pack] at h; cases h; try rfl

@[simp] theorem saltDepth_hmac (k m : Bytes) : saltDepth (hmac k m) = saltDepth k + 1 :=
  saltDepth_kdfExtract k m

@[simp] theorem saltDepth_hkdfBlock1 (prk info : Bytes) :
    saltDepth (hkdfBlock1 prk info) = saltDepth prk + 1 := saltDepth_kdfExtract prk _

@[simp] theorem saltDepth_hkdfBlock2 (prk info : Bytes) :
    saltDepth (hkdfBlock2 prk info) = saltDepth prk + 1 := saltDepth_kdfExtract prk _

@[simp] theorem saltDepth_hkdfBlock3 (prk info : Bytes) :
    saltDepth (hkdfBlock3 prk info) = saltDepth prk + 1 := saltDepth_kdfExtract prk _

@[simp] theorem saltDepth_kdfRk_fst (rk dhOut : Bytes) :
    saltDepth (kdfRk rk dhOut).1 = saltDepth rk + 2 := by simp [kdfRk]

@[simp] theorem saltDepth_kdfRk_snd (rk dhOut : Bytes) :
    saltDepth (kdfRk rk dhOut).2 = saltDepth rk + 2 := by simp [kdfRk]

@[simp] theorem saltDepth_createChain_fst (rk pk sk : Bytes) :
    saltDepth (createChain rk pk sk).1 = saltDepth rk + 2 := by simp [createChain, DY.X25519.agree]

@[simp] theorem saltDepth_createChain_snd (rk pk sk : Bytes) :
    saltDepth (createChain rk pk sk).2 = saltDepth rk + 2 := by simp [createChain, DY.X25519.agree]

@[simp] theorem saltDepth_kdfCk_fst (ck : Bytes) : saltDepth (kdfCk ck).1 = saltDepth ck + 1 := by
  simp [kdfCk]

@[simp] theorem saltDepth_kdfCk_snd (ck : Bytes) : saltDepth (kdfCk ck).2 = saltDepth ck + 1 := by
  simp [kdfCk]

@[simp] theorem saltDepth_chainKeyAt (ck : Bytes) :
    ∀ n : Nat, saltDepth (chainKeyAt ck n) = saltDepth ck + n
  | 0 => by simp [chainKeyAt]
  | n + 1 => by simp only [chainKeyAt, saltDepth_chainKeyAt _ n, saltDepth_kdfCk_fst]; omega

@[simp] theorem saltDepth_trMsgKeys_cipherKey (pqSalt seed : Bytes) :
    saltDepth (trMsgKeys pqSalt seed).cipherKey = saltDepth pqSalt + 2 := by simp [trMsgKeys]

@[simp] theorem saltDepth_trMsgKeys_macKey (pqSalt seed : Bytes) :
    saltDepth (trMsgKeys pqSalt seed).macKey = saltDepth pqSalt + 2 := by simp [trMsgKeys]

private theorem saltDepth_of_view_none {b : Bytes}
    (h : b.view? KdfExtract.KdfExtract.SubF = none) : saltDepth b = 0 := by
  unfold saltDepth; split <;> simp_all

@[simp] theorem saltDepth_rnd (t n : Nat) : saltDepth (rnd t n) = 0 :=
  saltDepth_of_view_none (DY.BytesView.view?_pack_eq_none _ _)

@[simp] theorem saltDepth_literalToBytes (b : ByteArray) : saltDepth (literalToBytes b) = 0 :=
  saltDepth_of_view_none (DY.BytesView.view?_pack_eq_none _ _)

@[simp] theorem saltDepth_lit (s : String) : saltDepth (lit s) = 0 := saltDepth_literalToBytes _
@[simp] theorem saltDepth_litByte (b : UInt8) : saltDepth (litByte b) = 0 := saltDepth_literalToBytes _
@[simp] theorem saltDepth_zeroSalt : saltDepth zeroSalt = 0 := saltDepth_literalToBytes _
@[simp] theorem saltDepth_pqxdhKdf_rk (ikm : Bytes) : saltDepth (pqxdhKdf ikm).rk = 2 := by simp [pqxdhKdf]
@[simp] theorem saltDepth_pqxdhKdf_ck (ikm : Bytes) : saltDepth (pqxdhKdf ikm).ck = 2 := by simp [pqxdhKdf]
@[simp] theorem saltDepth_pqxdhKdf_pqr (ikm : Bytes) : saltDepth (pqxdhKdf ikm).pqr = 2 := by simp [pqxdhKdf]

theorem keys1_eq_pqxdhKdf : ∃ ikm, keys1 = pqxdhKdf ikm := ⟨_, rfl⟩

@[simp] theorem saltDepth_keys1_rk : saltDepth keys1.rk = 2 := by
  obtain ⟨_, h⟩ := keys1_eq_pqxdhKdf; simp [h]

@[simp] theorem saltDepth_keys1_ck : saltDepth keys1.ck = 2 := by
  obtain ⟨_, h⟩ := keys1_eq_pqxdhKdf; simp [h]

@[simp] theorem saltDepth_keys1_pqr : saltDepth keys1.pqr = 2 := by
  obtain ⟨_, h⟩ := keys1_eq_pqxdhKdf; simp [h]

@[simp] theorem saltDepth_stA0_rk : saltDepth stA0.rk = 4 := by
  change saltDepth (createChain keys1.rk (dhPk spkB) dhsA).1 = 4; simp

@[simp] theorem saltDepth_stA0_cks : saltDepth stA0.cks = 4 := by
  change saltDepth (createChain keys1.rk (dhPk spkB) dhsA).2 = 4; simp

@[simp] theorem saltDepth_stA1_rk : saltDepth stA1.rk = 4 := saltDepth_stA0_rk

@[simp] theorem saltDepth_stA1_cks : saltDepth stA1.cks = 5 := by
  change saltDepth (kdfCk stA0.cks).1 = 5; simp

@[simp] theorem saltDepth_stA2_rk : saltDepth stA2.rk = 4 := saltDepth_stA0_rk

@[simp] theorem saltDepth_stA2_cks : saltDepth stA2.cks = 6 := by
  change saltDepth (kdfCk stA1.cks).1 = 6; simp

@[simp] theorem saltDepth_stB00_rk : saltDepth stB00.rk = 2 := saltDepth_keys1_rk
@[simp] theorem saltDepth_stB00_cks : saltDepth stB00.cks = 2 := saltDepth_keys1_ck

@[simp] theorem saltDepth_stB1_rk : saltDepth stB1.rk = 6 := by
  change saltDepth (createChain (createChain keys1.rk (dhPk dhsA) spkB).1 (dhPk dhsA) dhsB1).1 = 6
  simp

@[simp] theorem saltDepth_stB1_cks : saltDepth stB1.cks = 6 := by
  change saltDepth (createChain (createChain keys1.rk (dhPk dhsA) spkB).1 (dhPk dhsA) dhsB1).2 = 6
  simp

@[simp] theorem saltDepth_stB2_rk : saltDepth stB2.rk = 6 := saltDepth_stB1_rk
@[simp] theorem saltDepth_stB2_cks : saltDepth stB2.cks = 6 := saltDepth_stB1_cks
@[simp] theorem saltDepth_stB3_rk : saltDepth stB3.rk = 6 := saltDepth_stB2_rk

@[simp] theorem saltDepth_stB3_cks : saltDepth stB3.cks = 7 := by
  change saltDepth (kdfCk stB2.cks).1 = 7; simp

@[simp] theorem saltDepth_stA4_rk : saltDepth stA4.rk = 8 := by
  change saltDepth (createChain (createChain stA2.rk (dhPk dhsB1) dhsA).1 (dhPk dhsB1) dhsA2).1 = 8
  simp

@[simp] theorem saltDepth_stA4_cks : saltDepth stA4.cks = 8 := by
  change saltDepth (createChain (createChain stA2.rk (dhPk dhsB1) dhsA).1 (dhPk dhsB1) dhsA2).2 = 8
  simp

theorem saltDepth_le_of_rootDescends {rk₁ rk₂ : Bytes} (h : RootDescends rk₁ rk₂) :
    saltDepth rk₁ ≤ saltDepth rk₂ := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [saltDepth_createChain_fst]; omega

theorem saltDepth_lt_of_rootDescends_ne {rk₁ rk₂ : Bytes}
    (h : RootDescends rk₁ rk₂) (hne : rk₂ ≠ rk₁) : saltDepth rk₁ + 2 ≤ saltDepth rk₂ := by
  cases h with
  | refl => exact (hne rfl).elim
  | step h' => have := saltDepth_le_of_rootDescends h'; rw [saltDepth_createChain_fst]; omega

theorem saltDepth_lt_of_derivesChain {rk ck : Bytes} (h : DerivesChain rk ck) :
    saltDepth rk + 2 ≤ saltDepth ck := by
  rcases h with ⟨_, _, _, hdesc, rfl⟩
  have := saltDepth_le_of_rootDescends hdesc; rw [saltDepth_createChain_snd]; omega

theorem saltDepth_lt_of_derivesMsgKey {ck mk : Bytes} (h : DerivesMsgKey ck mk) :
    saltDepth ck + 1 ≤ saltDepth mk := by
  rcases h with ⟨_, rfl⟩; rw [saltDepth_kdfCk_snd, saltDepth_chainKeyAt]; omega

/-! ## Schedule injectivity, distinctness, `IsChainRoot`, and `RootDescends` -/

theorem rnd_inj_pair {t₁ n₁ t₂ n₂ : Nat} (h : rnd t₁ n₁ = rnd t₂ n₂) : t₁ = t₂ ∧ n₁ = n₂ := by
  have hv := congrArg (fun b : Bytes => b.view? Random.Random) h
  simpa only [rnd, BytesView.view_pack, Option.some.injEq, Random.Random.mk.injEq] using hv

theorem kdfCk_snd_inj {ck₁ ck₂ : Bytes} (h : (kdfCk ck₁).2 = (kdfCk ck₂).2) : ck₁ = ck₂ :=
  (hmac_inj h).1

theorem createChain_fst_inj {rk₁ pk₁ sk₁ rk₂ pk₂ sk₂ : Bytes}
    (h : (createChain rk₁ pk₁ sk₁).1 = (createChain rk₂ pk₂ sk₂).1) : rk₁ = rk₂ :=
  (hmac_inj (hmac_inj h).1).1

theorem createChain_snd_inj {rk₁ pk₁ sk₁ rk₂ pk₂ sk₂ : Bytes}
    (h : (createChain rk₁ pk₁ sk₁).2 = (createChain rk₂ pk₂ sk₂).2) : rk₁ = rk₂ :=
  (hmac_inj (hmac_inj h).1).1

theorem chainKeyAt_add (ck : Bytes) :
    ∀ m n : Nat, chainKeyAt ck (m + n) = chainKeyAt (chainKeyAt ck m) n
  | 0, _ => by simp [chainKeyAt]
  | m + 1, n => by rw [Nat.add_right_comm, Nat.add_assoc]; exact chainKeyAt_add (kdfCk ck).1 m n

theorem chainKeyAt_succ_eq_kdfCk_fst (ck : Bytes) (n : Nat) :
    chainKeyAt ck (n + 1) = (kdfCk (chainKeyAt ck n)).1 := by rw [chainKeyAt_add ck n 1]; rfl

private theorem chainKeyAt_inj {n : Nat} :
    ∀ {ck₁ ck₂ : Bytes}, chainKeyAt ck₁ n = chainKeyAt ck₂ n → ck₁ = ck₂ := by
  induction n with
  | zero => intro _ _ h; exact h
  | succ _ ih => intro _ _ h; exact (hmac_inj (ih h)).1

private theorem hmac_concat_ne_lit (k₁ a b k₂ : Bytes) (c : ByteArray) :
    hmac k₁ (concat a b) ≠ hmac k₂ (literalToBytes c) :=
  fun h => (DY.BytesView.pack_ne_pack_of_proj_none (hmac_inj h).2).elim

theorem pqxdhKdf_rk_ne_ck (ikm₁ ikm₂ : Bytes) : (pqxdhKdf ikm₁).rk ≠ (pqxdhKdf ikm₂).ck :=
  fun h => (DY.BytesView.pack_ne_pack_of_proj_none (concat_inj (hmac_inj h).2).2).elim

theorem pqxdhKdf_rk_ne_createChain_fst (ikm rk pk sk : Bytes) :
    (pqxdhKdf ikm).rk ≠ (createChain rk pk sk).1 :=
  fun h => pqxdhLabel_ne_whisperRatchet (hkdfBlock1_inj h).2

theorem pqxdhKdf_ck_ne_createChain_snd (ikm rk pk sk : Bytes) :
    (pqxdhKdf ikm).ck ≠ (createChain rk pk sk).2 :=
  fun h => pqxdhLabel_ne_whisperRatchet (hkdfBlock2_inj h).2

theorem pqxdhKdf_rk_ne_kdfCk_snd (ikm ck : Bytes) : (pqxdhKdf ikm).rk ≠ (kdfCk ck).2 :=
  hmac_concat_ne_lit _ _ _ _ _

theorem pqxdhKdf_ck_ne_kdfCk_fst (ikm ck : Bytes) : (pqxdhKdf ikm).ck ≠ (kdfCk ck).1 :=
  hmac_concat_ne_lit _ _ _ _ _

theorem pqxdhKdf_ck_ne_kdfCk_snd (ikm ck : Bytes) : (pqxdhKdf ikm).ck ≠ (kdfCk ck).2 :=
  hmac_concat_ne_lit _ _ _ _ _

/-- A chain root `ck₀` is not the `.1` step of any `kdfCk`. -/
@[expose] def IsChainRoot (ck₀ : Bytes) : Prop := ∀ x, ck₀ ≠ (kdfCk x).1

theorem isChainRoot_createChain_snd (rk pk sk : Bytes) : IsChainRoot (createChain rk pk sk).2 :=
  fun _ => hmac_concat_ne_lit _ _ _ _ _

theorem isChainRoot_pqxdhKdf_rk (ikm : Bytes) : IsChainRoot (pqxdhKdf ikm).rk :=
  fun _ => hmac_concat_ne_lit _ _ _ _ _

theorem isChainRoot_pqxdhKdf_ck (ikm : Bytes) : IsChainRoot (pqxdhKdf ikm).ck :=
  fun _ => hmac_concat_ne_lit _ _ _ _ _

theorem chainKeyAt_root_inj {ck₁ ck₂ : Bytes} (h₁ : IsChainRoot ck₁) (h₂ : IsChainRoot ck₂) :
    ∀ {n₁ n₂ : Nat}, chainKeyAt ck₁ n₁ = chainKeyAt ck₂ n₂ → ck₁ = ck₂ ∧ n₁ = n₂
  | 0, 0, h => ⟨h, rfl⟩
  | 0, _ + 1, h => by rw [chainKeyAt_succ_eq_kdfCk_fst] at h; exact (h₁ _ h).elim
  | _ + 1, 0, h => by rw [chainKeyAt_succ_eq_kdfCk_fst] at h; exact (h₂ _ h.symm).elim
  | _ + 1, _ + 1, h => by
    rw [chainKeyAt_succ_eq_kdfCk_fst, chainKeyAt_succ_eq_kdfCk_fst] at h
    obtain ⟨rfl, rfl⟩ := chainKeyAt_root_inj h₁ h₂ (hmac_inj h).1; exact ⟨rfl, rfl⟩

theorem not_chainKeyAt_eq_of_root {R c : Bytes} {n m : Nat} (hR : IsChainRoot R)
    (hd : saltDepth c < saltDepth R) (h : chainKeyAt R n = chainKeyAt c m) : False := by
  have h1 := congrArg saltDepth h
  rw [saltDepth_chainKeyAt, saltDepth_chainKeyAt] at h1
  obtain ⟨k, hk⟩ : ∃ k, m = (k + 1) + n := ⟨m - n - 1, by omega⟩
  rw [hk, chainKeyAt_add c (k + 1) n] at h
  have h2 := chainKeyAt_inj h
  rw [chainKeyAt_succ_eq_kdfCk_fst] at h2
  exact hR _ h2

theorem eq_of_derivesMsgKey_createChain_zero {ck rk₀ pk₀ sk₀ : Bytes}
    (h : DerivesMsgKey ck (kdfCk (createChain rk₀ pk₀ sk₀).2).2) :
    ck = (createChain rk₀ pk₀ sk₀).2 := by
  rcases h with ⟨steps, hmk⟩
  have hck := kdfCk_snd_inj hmk.symm
  cases steps with
  | zero => exact hck
  | succ _ =>
    rw [chainKeyAt_succ_eq_kdfCk_fst] at hck
    exact (isChainRoot_createChain_snd rk₀ pk₀ sk₀ _ hck.symm).elim

theorem eq_of_rootDescends_pqxdhKdf_rk {rk ikm : Bytes}
    (h : RootDescends rk (pqxdhKdf ikm).rk) : rk = (pqxdhKdf ikm).rk := by
  generalize ht : (pqxdhKdf ikm).rk = t at h
  cases h with
  | refl => rfl
  | step _ => exact (pqxdhKdf_rk_ne_createChain_fst ikm _ _ _ ht).elim

theorem eq_of_rootDescends_keys1_rk {rk : Bytes} (h : RootDescends rk keys1.rk) : rk = keys1.rk := by
  obtain ⟨_, heq⟩ := keys1_eq_pqxdhKdf; rw [heq] at h ⊢; exact eq_of_rootDescends_pqxdhKdf_rk h

theorem eq_or_rootDescends_of_createChain_fst {rk rk₀ pk₀ sk₀ : Bytes}
    (h : RootDescends rk (createChain rk₀ pk₀ sk₀).1) :
    rk = (createChain rk₀ pk₀ sk₀).1 ∨ RootDescends rk rk₀ := by
  generalize ht : (createChain rk₀ pk₀ sk₀).1 = t at h
  cases h with
  | refl => exact .inl rfl
  | step h' => have heq := createChain_fst_inj ht.symm; subst heq; exact .inr h'

/-! ## Test predicate bundle -/

/-- Bundle of trace predicates (`MessageKey`, `AttackerKnows`, `Compromised`, `HonestDH`) allowing
mutant-tightness tests to perturb individual disjuncts. -/
structure TestTracePredicates where
  MessageKey : Bytes → Prop
  AttackerKnows : Bytes → Prop
  Compromised : Bytes → Prop
  HonestDH : Bytes → Prop

@[expose] def mkTestTracePredicates (tr : ExecTrace)
    (Knows : Bytes → Prop := fun t => t.AttackerKnows tr) : TestTracePredicates where
  MessageKey seed := ∃ pqSalt, MessageSeedUsed tr seed pqSalt
  AttackerKnows seed := ∃ pqSalt, MessageSeedUsed tr seed pqSalt ∧ TRKeyKnown Knows seed pqSalt
  Compromised := CompromisedKey tr
  HonestDH := HonestDHKey tr

@[expose] def FSQueryP (P : TestTracePredicates) : Prop :=
  ∀ mk : Bytes, P.MessageKey mk → P.AttackerKnows mk → P.Compromised mk ∨
    (∃ ck, DerivesMsgKey ck mk ∧ P.Compromised ck) ∨
    (∃ rk ck, DerivesChain rk ck ∧ DerivesMsgKey ck mk ∧ P.Compromised rk)

@[expose] def PCSQueryP (P : TestTracePredicates) : Prop :=
  ∀ mk rk_prev ownSk peerSk : Bytes,
    P.MessageKey mk → P.AttackerKnows mk → P.HonestDH ownSk → P.HonestDH peerSk →
    let (rk_heal, ck_heal) := createChain rk_prev (DiffieHellman.dhPk peerSk) ownSk
    (DerivesMsgKey ck_heal mk ∨ ∃ ck, DerivesChain rk_heal ck ∧ DerivesMsgKey ck mk) →
    P.Compromised mk ∨
    (∃ ck, DerivesMsgKey ck mk ∧ P.Compromised ck) ∨
    (∃ rk ck, RootDescends rk_heal rk ∧ DerivesChain rk ck ∧ DerivesMsgKey ck mk ∧ P.Compromised rk) ∨
    ((∃ rk, RootDescends rk rk_prev ∧ P.Compromised rk) ∧ (P.Compromised ownSk ∨ P.Compromised peerSk))

theorem fsQuery_iff_test (tr : ExecTrace) (Knows : Bytes → Prop) :
    FSQuery tr Knows ↔ FSQueryP (mkTestTracePredicates tr Knows) :=
  ⟨fun h mk _ ⟨s, hs, hk⟩ => h mk s hs hk, fun h mk s hs hk => h mk ⟨s, hs⟩ ⟨s, hs, hk⟩⟩

theorem pcsQuery_iff_test (tr : ExecTrace) (Knows : Bytes → Prop) :
    PCSQuery tr Knows ↔ PCSQueryP (mkTestTracePredicates tr Knows) :=
  ⟨fun h mk r o p _ ⟨s, hs, hk⟩ => h mk s r o p hs hk,
   fun h mk s r o p hs hk => h mk r o p ⟨s, hs⟩ ⟨s, hs, hk⟩⟩

/-! ## No-compromise reduction and `ExposedKey` helpers -/

/-- Disjunction of the five `TREvent.Exposed*` events for `k`. -/
@[expose] def ExposedKey (tr : ExecTrace) (k : Bytes) : Prop :=
  (∃ s i, tr.EventLogged (TREvent.ExposedRK s k i)) ∨
  (∃ s i, tr.EventLogged (TREvent.ExposedDHs s k i)) ∨
  (∃ s ns i, tr.EventLogged (TREvent.ExposedCKs s k ns i)) ∨
  (∃ s nr i, tr.EventLogged (TREvent.ExposedCKr s k nr i)) ∨
  (∃ s n i, tr.EventLogged (TREvent.ExposedMK s k n i))

theorem not_thm7Excuse_of_noCompromise {tr : ExecTrace} (hnc : NoCompromise tr)
    {b : Participant} {ikB spk pqpk : Bytes} {i : Nat} :
    ¬ AliceHandshakeWasCompromised b ikB spk pqpk i tr := by
  rintro (⟨j, hj, _⟩ | ⟨j, hj, _⟩)
  · exact hnc.1 b ikB ⟨j, hj⟩
  · exact hnc.2.2.2.2.1 ⟨j, hj⟩

theorem not_thm9Excuse_of_noCompromise {tr : ExecTrace} (hnc : NoCompromise tr)
    {b a : Participant} {ikB ikA spk pqpk : Bytes} {opk : Option Bytes} {i : Nat} :
    ¬ BobHandshakeWasCompromised b a ikB ikA spk pqpk opk i tr := by
  rintro ((⟨j, hj, _⟩ | ⟨j, hj, _⟩ | ⟨j, hj, _⟩) | ⟨hI, _⟩ | ⟨hD, _⟩)
  · exact hnc.1 a ikA ⟨j, hj⟩
  · exact hnc.2.1 b spk ⟨j, hj⟩
  · exact hnc.2.2.2.2.1 ⟨j, hj⟩
  · exact hnc.1 b ikB hI
  · exact hnc.2.2.2.2.1 hD

theorem not_handshakeRootCompromised_of_noCompromise {tr : ExecTrace} (hnc : NoCompromise tr)
    {k : Bytes} : ¬ HandshakeRootCompromised tr k := by
  rintro ⟨⟨keys, j, hhk, hkb⟩, hall⟩
  rcases hall keys j hhk hkb with
    ⟨_, _, _, _, _, _, _, _, _, _, _, h7⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, h9⟩
  · exact not_thm7Excuse_of_noCompromise hnc h7
  · exact not_thm9Excuse_of_noCompromise hnc h9

theorem compromised_iff_exposedKey_of_noCompromise {tr : ExecTrace} {Knows : Bytes → Prop}
    (hnc : NoCompromise tr) {k : Bytes} :
    (mkTestTracePredicates tr Knows).Compromised k ↔ ExposedKey tr k := by
  constructor
  · rintro (h | h | h | h | h | hhs | ⟨_, hdh⟩)
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr h)))
    · exact (not_handshakeRootCompromised_of_noCompromise hnc hhs).elim
    · exact (hnc.2.2.2.2.1 hdh).elim
  · rintro (h | h | h | h | h)
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr (.inl h))))

theorem not_exposedKey_of_trEvIdx {tr : ExecTrace} (hno : trEvIdx tr isAnyTRExposure = [])
    {k : Bytes} : ¬ ExposedKey tr k := by
  rintro (⟨s, i, h⟩ | ⟨s, i, h⟩ | ⟨s, ns, i, h⟩ | ⟨s, nr, i, h⟩ | ⟨s, n, i, h⟩)
  · exact not_tr_logged hno (e := .ExposedRK s k i) rfl h
  · exact not_tr_logged hno (e := .ExposedDHs s k i) rfl h
  · exact not_tr_logged hno (e := .ExposedCKs s k ns i) rfl h
  · exact not_tr_logged hno (e := .ExposedCKr s k nr i) rfl h
  · exact not_tr_logged hno (e := .ExposedMK s k n i) rfl h

/-! ## Trace-peeling helpers for `ExposedKey` -/

abbrev TREntry := ProtocolEvent.ExecEntryT TREvent

theorem eventLogged_append_other {E : Type} [ExecTraceTypes.Has E]
    {tr : ExecTrace} {e : E}
    (hnone : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option TREntry) = none)
    {ev : TREvent} (h : (tr.append e).EventLogged ev) : tr.EventLogged ev :=
  let ⟨i, hi⟩ := h; ⟨i, eventLoggedAt_append_other hnone hi⟩

theorem eventLogged_append_ev {tr : ExecTrace} {ev₀ ev : TREvent}
    (h : (tr.append (EvT ev₀)).EventLogged ev) : tr.EventLogged ev ∨ ev₀ = ev := by
  obtain ⟨i, hi⟩ := h
  rcases eventLoggedAt_append_same hi with ⟨_, h'⟩ | ⟨_, h'⟩
  · exact .inl ⟨i, h'⟩
  · exact .inr h'

@[expose] def exposedKeyOf : TREvent → Option Bytes
  | .ExposedRK _ k _ | .ExposedDHs _ k _ | .ExposedCKs _ k _ _
  | .ExposedCKr _ k _ _ | .ExposedMK _ k _ _ => some k
  | _ => none

theorem exposedKey_append_other {E : Type} [ExecTraceTypes.Has E]
    {tr : ExecTrace} {e : E} {k : Bytes} (h : ExposedKey (tr.append e) k)
    (hnone : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option TREntry) =
      none := by rfl) : ExposedKey tr k := by
  rcases h with ⟨s, i, h⟩ | ⟨s, i, h⟩ | ⟨s, ns, i, h⟩ | ⟨s, nr, i, h⟩ | ⟨s, n, i, h⟩
  · exact .inl ⟨s, i, eventLogged_append_other hnone h⟩
  · exact .inr (.inl ⟨s, i, eventLogged_append_other hnone h⟩)
  · exact .inr (.inr (.inl ⟨s, ns, i, eventLogged_append_other hnone h⟩))
  · exact .inr (.inr (.inr (.inl ⟨s, nr, i, eventLogged_append_other hnone h⟩)))
  · exact .inr (.inr (.inr (.inr ⟨s, n, i, eventLogged_append_other hnone h⟩)))

private theorem exposedKey_append_ev {tr : ExecTrace} {ev₀ : TREvent} {k : Bytes}
    (h : ExposedKey (tr.append (EvT ev₀)) k) :
    ExposedKey tr k ∨ exposedKeyOf ev₀ = some k := by
  rcases h with ⟨s, i, h⟩ | ⟨s, i, h⟩ | ⟨s, ns, i, h⟩ | ⟨s, nr, i, h⟩ | ⟨s, n, i, h⟩ <;>
    rcases eventLogged_append_ev h with h | rfl
  · exact .inl (.inl ⟨s, i, h⟩)
  · exact .inr rfl
  · exact .inl (.inr (.inl ⟨s, i, h⟩))
  · exact .inr rfl
  · exact .inl (.inr (.inr (.inl ⟨s, ns, i, h⟩)))
  · exact .inr rfl
  · exact .inl (.inr (.inr (.inr (.inl ⟨s, nr, i, h⟩))))
  · exact .inr rfl
  · exact .inl (.inr (.inr (.inr (.inr ⟨s, n, i, h⟩))))
  · exact .inr rfl

theorem exposedKey_append_ev_nonExpose {tr : ExecTrace} {ev₀ : TREvent}
    (hno : exposedKeyOf ev₀ = none) {k : Bytes} (h : ExposedKey (tr.append (EvT ev₀)) k) :
    ExposedKey tr k := by
  rcases exposedKey_append_ev h with h | hk; exact h; rw [hno] at hk; cases hk

theorem exposedKey_append_expose {tr : ExecTrace} {ev₀ : TREvent} {k₀ k : Bytes}
    (h : ExposedKey ((tr.append (EvT ev₀)).append (NetE k₀)) k)
    (hexp : exposedKeyOf ev₀ = some k₀ := by rfl) : ExposedKey tr k ∨ k = k₀ := by
  rcases exposedKey_append_ev (exposedKey_append_other h) with h | hk
  · exact .inl h
  · rw [hexp] at hk; injection hk with hk; exact .inr hk.symm

theorem exposedKey_encTr {tr : ExecTrace} {me : Participant} {stH : Nat}
    {st : TRState} {pq k : Bytes} (h : ExposedKey (encTr tr me stH st pq) k) :
    ExposedKey tr k := by
  dsimp only [encTr] at h
  have h := exposedKey_append_other (exposedKey_append_other h)
  have h := exposedKey_append_ev_nonExpose rfl (exposedKey_append_ev_nonExpose rfl h)
  exact exposedKey_append_other (exposedKey_append_other (exposedKey_append_other h))

end Symbolic.Proofs.Tests.Shared.ExplanationTightness.TRCommon
