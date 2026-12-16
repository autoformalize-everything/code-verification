/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Tests.Shared.ExplanationTightness.TRCommon -- proof-setup: allow-public-import
import Symbolic.Proofs.Tests.Shared.ExplanationTightness.TRPCSTraces

public section

set_option autoImplicit false

/-!
# Tightness of Triple Ratchet Post-Compromise Security

Single-point mutant refutations for `PCSQuery`, `RootDescends`, `DerivesChain`, and
`DerivesMsgKey` in the composed `PostCompromiseSecurity` property. Dropping any compromise
disjunct or healing-share alternative, or restricting root descent or symmetric-ratchet steps, is
refuted on reachable traces of the composed protocol.
-/

namespace Symbolic.Proofs.Tests.Model.ExplanationTightness.TripleRatchetPCS

open Symbolic.Proofs.Tests.Shared.Composed.HonestSession (dhsA dhsA2 dhsB1 dhsB2 stA0 stA4 stB1 stB5)
open Symbolic.Proofs.Tests.Shared.Composed.Runs (createChain_comm rnd_inj)
open Symbolic.Proofs.Tests.Shared.ExplanationTightness.TRCommon (PCSQueryP TestTracePredicates
  eq_of_derivesMsgKey_createChain_zero isChainRoot_createChain_snd kdfCk_snd_inj
  mkTestTracePredicates pcsQuery_iff_test saltDepth saltDepth_createChain_fst
  saltDepth_createChain_snd saltDepth_kdfCk_snd saltDepth_keys1_rk saltDepth_le_of_rootDescends
  saltDepth_lt_of_derivesChain saltDepth_lt_of_derivesMsgKey saltDepth_lt_of_rootDescends_ne
  saltDepth_rnd saltDepth_stA0_rk saltDepth_stA4_rk saltDepth_stB1_rk saltDepth_stB2_cks)
open Symbolic.Proofs.Tests.Shared.ExplanationTightness.TRPCSTraces (mkA4_0 mkA4_1 mkB0 mkB1 mkB5_0
  rootDescends_stA0_rk saltDepth_mkA4_0 saltDepth_mkA4_1 saltDepth_mkB0 saltDepth_mkB1
  saltDepth_mkB5_0 saltDepth_of_rootDescends_stA0_rk stA4_cks_eq stA4_rk_eq stB1_cks_eq stB1_rk_eq
  stB2_cks_eq stB5_cks_eq trCK trCK2 trCK2_compromised trCK2_wit trCK_compromised trCK_wit trDC
  trDC_compromised_saltDepth trDC_wit trMK trMK_compromised trMK_wit trRKP2
  trRKP2_compromised_saltDepth trRKP2_not_ck trRKP2_wit trRKPost trRKPost_compromised_saltDepth
  trRKPost_wit trRKPre trRKPre_compromised trRKPre_compromised_saltDepth trRKPre_wit trRP
  trRP_compromised_saltDepth trRP_wit)
open DY DY.DiffieHellman DY.Libsignal DY.Libsignal.Composed DY.Libsignal.Composed.Security
open DY.Libsignal.TripleRatchet (createChain kdfCk chainKeyAt DerivesMsgKey RootDescends DerivesChain)
open DY.Libsignal.TripleRatchet.Cheval

/-- `PostCompromiseSecurity` parameterized by the trace query `Q`. -/
def PostCompromiseSecurityWith (Q : TestTracePredicates → Prop) : Prop :=
  ∀ tr : ExecTrace, tr.Reachable reachability → Q (mkTestTracePredicates tr)

theorem postCompromiseSecurityWith_real : PostCompromiseSecurityWith PCSQueryP ↔ PostCompromiseSecurity :=
  forall₂_congr fun tr _ => (pcsQuery_iff_test tr _).symm

theorem PostCompromiseSecurityWith.mono {Q Q' : TestTracePredicates → Prop}
    (h : ∀ P, Q P → Q' P) (hQ : PostCompromiseSecurityWith Q) : PostCompromiseSecurityWith Q' :=
  fun tr hR => h _ (hQ tr hR)

/-! ## Disjunct-drop and boundary mutants -/

private def PCSQueryGen (D1 : TestTracePredicates → Bytes → Prop) (D2 : TestTracePredicates → Bytes → Prop)
    (D3 : TestTracePredicates → Bytes → Bytes → Prop) (D4 : TestTracePredicates → Bytes → Bytes → Bytes → Prop)
    (P : TestTracePredicates) : Prop :=
  ∀ mk rk_prev ownSk peerSk, P.MessageKey mk → P.AttackerKnows mk → P.HonestDH ownSk → P.HonestDH peerSk →
    let (rk_heal, ck_heal) := createChain rk_prev (DiffieHellman.dhPk peerSk) ownSk
    (DerivesMsgKey ck_heal mk ∨ ∃ ck, DerivesChain rk_heal ck ∧ DerivesMsgKey ck mk) →
    D1 P mk ∨ D2 P mk ∨ D3 P rk_heal mk ∨ D4 P rk_prev ownSk peerSk

private abbrev d1Real (P : TestTracePredicates) (mk : Bytes) : Prop := P.Compromised mk
private abbrev d2Real (P : TestTracePredicates) (mk : Bytes) : Prop := ∃ ck, DerivesMsgKey ck mk ∧ P.Compromised ck
private abbrev d3Real (P : TestTracePredicates) (rk_heal mk : Bytes) : Prop :=
  ∃ rk ck, RootDescends rk_heal rk ∧ DerivesChain rk ck ∧ DerivesMsgKey ck mk ∧ P.Compromised rk
private abbrev d4Real (P : TestTracePredicates) (rk_prev ownSk peerSk : Bytes) : Prop :=
  (∃ rk, RootDescends rk rk_prev ∧ P.Compromised rk) ∧ (P.Compromised ownSk ∨ P.Compromised peerSk)

private abbrev PcsHeal (rk_prev ownSk peerSk mk : Bytes) : Prop :=
  DerivesMsgKey (createChain rk_prev (dhPk peerSk) ownSk).2 mk ∨
    ∃ ck, DerivesChain (createChain rk_prev (dhPk peerSk) ownSk).1 ck ∧ DerivesMsgKey ck mk

private abbrev pcsQueryBody (body : TestTracePredicates → Bytes → Bytes → Bytes → Bytes → Bytes → Prop)
    (P : TestTracePredicates) : Prop :=
  ∀ mk rk_prev ownSk peerSk, P.MessageKey mk → P.AttackerKnows mk → P.HonestDH ownSk → P.HonestDH peerSk →
    let (rk_heal, ck_heal) := createChain rk_prev (DiffieHellman.dhPk peerSk) ownSk
    (DerivesMsgKey ck_heal mk ∨ ∃ ck, DerivesChain rk_heal ck ∧ DerivesMsgKey ck mk) →
    body P mk rk_prev ownSk peerSk rk_heal

private theorem heal_mkB0 : PcsHeal stA0.rk dhsB1 dhsA mkB0 := .inl ⟨0, by rw [← stB1_cks_eq]; rfl⟩
private theorem heal_mkA4_0 : PcsHeal stA0.rk dhsB1 dhsA mkA4_0 :=
  .inr ⟨stA4.cks, ⟨stB1.rk, dhPk dhsB1, dhsA2, stB1_rk_eq ▸ .refl, stA4_cks_eq⟩, ⟨0, rfl⟩⟩

private theorem trRKPre_not_d123 :
    ¬ d1Real (mkTestTracePredicates trRKPre) mkB0 ∧ ¬ d2Real (mkTestTracePredicates trRKPre) mkB0 ∧
    ¬ d3Real (mkTestTracePredicates trRKPre) (createChain stA0.rk (dhPk dhsA) dhsB1).1 mkB0 := by
  refine ⟨fun h => by have := trRKPre_compromised_saltDepth h; rw [saltDepth_mkB0] at this; omega,
    fun ⟨ck, hDM, hComp⟩ => ?_, fun ⟨rk, _, hDesc, _, _, hComp⟩ => ?_⟩
  · have hck := eq_of_derivesMsgKey_createChain_zero
      (show DerivesMsgKey ck (kdfCk (createChain stA0.rk (dhPk dhsA) dhsB1).2).2 by rw [← stB2_cks_eq]; exact hDM)
    have h0 := trRKPre_compromised_saltDepth hComp
    rw [hck, saltDepth_createChain_snd, saltDepth_stA0_rk] at h0; omega
  · have h1 := saltDepth_le_of_rootDescends hDesc
    change saltDepth (createChain stA0.rk (dhPk dhsA) dhsB1).1 ≤ saltDepth rk at h1
    rw [saltDepth_createChain_fst, saltDepth_stA0_rk] at h1
    have h0 := trRKPre_compromised_saltDepth hComp; omega

private theorem trRKPost_not_d124 :
    ¬ d1Real (mkTestTracePredicates trRKPost) mkA4_0 ∧ ¬ d2Real (mkTestTracePredicates trRKPost) mkA4_0 ∧
    ¬ d4Real (mkTestTracePredicates trRKPost) stA0.rk dhsB1 dhsA := by
  refine ⟨fun h => by have := trRKPost_compromised_saltDepth h; rw [saltDepth_mkA4_0] at this; omega,
    fun ⟨ck, hDM, hComp⟩ => ?_, fun ⟨⟨rk, hDesc, hComp⟩, _⟩ => ?_⟩
  · have hck := eq_of_derivesMsgKey_createChain_zero
      (show DerivesMsgKey ck (kdfCk (createChain stB1.rk (dhPk dhsB1) dhsA2).2).2 by rw [← stA4_cks_eq]; exact hDM)
    have h0 := trRKPost_compromised_saltDepth hComp
    rw [hck, saltDepth_createChain_snd, saltDepth_stB1_rk] at h0; omega
  · have h1 := saltDepth_of_rootDescends_stA0_rk hDesc
    have h0 := trRKPost_compromised_saltDepth hComp; omega

section DisjunctAndBoundaryMutants

def PCSQuery_mkWith (D1 : TestTracePredicates → Bytes → Prop) (P : TestTracePredicates) : Prop :=
  PCSQueryGen D1 d2Real d3Real d4Real P
theorem pcsQuery_mkWith_real (P : TestTracePredicates) :
    PCSQuery_mkWith (fun P mk => P.Compromised mk) P ↔ PCSQueryP P := Iff.rfl
def PCSQuery_withoutMK (P : TestTracePredicates) : Prop :=
  pcsQueryBody (fun P mk rk_prev ownSk peerSk rk_heal => d2Real P mk ∨ d3Real P rk_heal mk ∨ d4Real P rk_prev ownSk peerSk) P
theorem pcsQuery_withoutMK_iff (P : TestTracePredicates) :
    PCSQuery_withoutMK P ↔ PCSQuery_mkWith (fun _ _ => False) P := by simp [PCSQuery_withoutMK, PCSQuery_mkWith, PCSQueryGen]
def PostCompromiseSecurity_withoutMK : Prop := PostCompromiseSecurityWith PCSQuery_withoutMK

def PCSQuery_ckWith (D2 : TestTracePredicates → Bytes → Prop) (P : TestTracePredicates) : Prop :=
  PCSQueryGen d1Real D2 d3Real d4Real P
theorem pcsQuery_ckWith_real (P : TestTracePredicates) :
    PCSQuery_ckWith (fun P mk => ∃ ck, DerivesMsgKey ck mk ∧ P.Compromised ck) P ↔ PCSQueryP P := Iff.rfl
def PCSQuery_withoutCK (P : TestTracePredicates) : Prop :=
  pcsQueryBody (fun P mk rk_prev ownSk peerSk rk_heal => d1Real P mk ∨ d3Real P rk_heal mk ∨ d4Real P rk_prev ownSk peerSk) P
theorem pcsQuery_withoutCK_iff (P : TestTracePredicates) :
    PCSQuery_withoutCK P ↔ PCSQuery_ckWith (fun _ _ => False) P := by simp [PCSQuery_withoutCK, PCSQuery_ckWith, PCSQueryGen]
def PostCompromiseSecurity_withoutCK : Prop := PostCompromiseSecurityWith PCSQuery_withoutCK

def PCSQuery_rkPostWith (D3 : TestTracePredicates → Bytes → Bytes → Prop) (P : TestTracePredicates) : Prop :=
  PCSQueryGen d1Real d2Real D3 d4Real P
theorem pcsQuery_rkPostWith_real (P : TestTracePredicates) :
    PCSQuery_rkPostWith (fun P rk_heal mk =>
      ∃ rk ck, RootDescends rk_heal rk ∧ DerivesChain rk ck ∧ DerivesMsgKey ck mk ∧ P.Compromised rk) P ↔ PCSQueryP P := Iff.rfl
def PCSQuery_withoutRKPost (P : TestTracePredicates) : Prop :=
  pcsQueryBody (fun P mk rk_prev ownSk peerSk _ => d1Real P mk ∨ d2Real P mk ∨ d4Real P rk_prev ownSk peerSk) P
theorem pcsQuery_withoutRKPost_iff (P : TestTracePredicates) :
    PCSQuery_withoutRKPost P ↔ PCSQuery_rkPostWith (fun _ _ _ => False) P := by
  simp [PCSQuery_withoutRKPost, PCSQuery_rkPostWith, PCSQueryGen]

def PCSQuery_rkPostDescWith (R : Bytes → Bytes → Prop) (P : TestTracePredicates) : Prop :=
  PCSQueryGen d1Real d2Real
    (fun P rk_heal mk => ∃ rk ck, R rk_heal rk ∧ DerivesChain rk ck ∧ DerivesMsgKey ck mk ∧ P.Compromised rk) d4Real P
theorem pcsQuery_rkPostDescWith_real (P : TestTracePredicates) : PCSQuery_rkPostDescWith RootDescends P ↔ PCSQueryP P := Iff.rfl
def PCSQuery_rkPostStrict (P : TestTracePredicates) : Prop :=
  PCSQuery_rkPostDescWith (fun rk_heal rk => RootDescends rk_heal rk ∧ rk ≠ rk_heal) P
theorem pcsQuery_rkPostStrict_def (P : TestTracePredicates) :
    PCSQuery_rkPostStrict P ↔ PCSQuery_rkPostDescWith (fun rk_heal rk => RootDescends rk_heal rk ∧ rk ≠ rk_heal) P := Iff.rfl

def PostCompromiseSecurity_withoutRKPost : Prop := PostCompromiseSecurityWith PCSQuery_withoutRKPost
def PostCompromiseSecurity_rkPostStrict : Prop := PostCompromiseSecurityWith PCSQuery_rkPostStrict

def PCSQuery_rkPreShareWith (S : TestTracePredicates → Bytes → Bytes → Prop) (P : TestTracePredicates) : Prop :=
  PCSQueryGen d1Real d2Real d3Real (fun P rk_prev ownSk peerSk =>
    (∃ rk, RootDescends rk rk_prev ∧ P.Compromised rk) ∧ S P ownSk peerSk) P
theorem pcsQuery_rkPreShareWith_real (P : TestTracePredicates) :
    PCSQuery_rkPreShareWith (fun P ownSk peerSk => P.Compromised ownSk ∨ P.Compromised peerSk) P ↔ PCSQueryP P := Iff.rfl
def PCSQuery_withoutRKPreOwn (P : TestTracePredicates) : Prop :=
  PCSQuery_rkPreShareWith (fun P _ peerSk => P.Compromised peerSk) P
theorem pcsQuery_withoutRKPreOwn_def (P : TestTracePredicates) :
    PCSQuery_withoutRKPreOwn P ↔ PCSQuery_rkPreShareWith (fun P _ peerSk => P.Compromised peerSk) P := Iff.rfl
def PCSQuery_withoutRKPrePeer (P : TestTracePredicates) : Prop :=
  PCSQuery_rkPreShareWith (fun P ownSk _ => P.Compromised ownSk) P
theorem pcsQuery_withoutRKPrePeer_def (P : TestTracePredicates) :
    PCSQuery_withoutRKPrePeer P ↔ PCSQuery_rkPreShareWith (fun P ownSk _ => P.Compromised ownSk) P := Iff.rfl

def PCSQuery_rkPreWith (D4 : TestTracePredicates → Bytes → Bytes → Bytes → Prop) (P : TestTracePredicates) : Prop :=
  PCSQueryGen d1Real d2Real d3Real D4 P
theorem pcsQuery_rkPreWith_real (P : TestTracePredicates) :
    PCSQuery_rkPreWith (fun P rk_prev ownSk peerSk =>
      (∃ rk, RootDescends rk rk_prev ∧ P.Compromised rk) ∧ (P.Compromised ownSk ∨ P.Compromised peerSk)) P ↔
      PCSQueryP P := Iff.rfl
def PCSQuery_withoutRKPre (P : TestTracePredicates) : Prop :=
  pcsQueryBody (fun P mk _ _ _ rk_heal => d1Real P mk ∨ d2Real P mk ∨ d3Real P rk_heal mk) P
theorem pcsQuery_withoutRKPre_iff (P : TestTracePredicates) :
    PCSQuery_withoutRKPre P ↔ PCSQuery_rkPreWith (fun _ _ _ _ => False) P := by
  simp [PCSQuery_withoutRKPre, PCSQuery_rkPreWith, PCSQueryGen]

def PCSQuery_rkPreDescWith (R : Bytes → Bytes → Prop) (P : TestTracePredicates) : Prop :=
  PCSQueryGen d1Real d2Real d3Real (fun P rk_prev ownSk peerSk =>
    (∃ rk, R rk rk_prev ∧ P.Compromised rk) ∧ (P.Compromised ownSk ∨ P.Compromised peerSk)) P
theorem pcsQuery_rkPreDescWith_real (P : TestTracePredicates) : PCSQuery_rkPreDescWith RootDescends P ↔ PCSQueryP P := Iff.rfl
def PCSQuery_rkPreStrict (P : TestTracePredicates) : Prop :=
  PCSQuery_rkPreDescWith (fun rk rk_prev => RootDescends rk rk_prev ∧ rk ≠ rk_prev) P
theorem pcsQuery_rkPreStrict_def (P : TestTracePredicates) :
    PCSQuery_rkPreStrict P ↔ PCSQuery_rkPreDescWith (fun rk rk_prev => RootDescends rk rk_prev ∧ rk ≠ rk_prev) P := Iff.rfl

def PostCompromiseSecurity_withoutRKPreOwn : Prop := PostCompromiseSecurityWith PCSQuery_withoutRKPreOwn
def PostCompromiseSecurity_withoutRKPrePeer : Prop := PostCompromiseSecurityWith PCSQuery_withoutRKPrePeer
def PostCompromiseSecurity_withoutRKPre : Prop := PostCompromiseSecurityWith PCSQuery_withoutRKPre
def PostCompromiseSecurity_rkPreStrict : Prop := PostCompromiseSecurityWith PCSQuery_rkPreStrict

theorem not_PostCompromiseSecurity_withoutMK : ¬ PostCompromiseSecurity_withoutMK := by
  intro hPCS
  rcases hPCS trMK trMK_wit.reach mkB0 stA0.rk dhsB1 dhsA trMK_wit.msgKey trMK_wit.knows
      trMK_wit.hdh1 trMK_wit.hdh2 heal_mkB0 with
    ⟨ck, hDM, hComp⟩ | ⟨rk, ck, _, hDC, hDM, hComp⟩ | ⟨⟨rk, hDesc, hComp⟩, _⟩
  · have h1 := saltDepth_lt_of_derivesMsgKey hDM; rw [trMK_compromised hComp] at h1; omega
  · have h1 := saltDepth_lt_of_derivesChain hDC; have h2 := saltDepth_lt_of_derivesMsgKey hDM
    rw [trMK_compromised hComp] at h1; omega
  · have h1 := saltDepth_le_of_rootDescends hDesc
    rw [trMK_compromised hComp, saltDepth_mkB0, saltDepth_stA0_rk] at h1; omega

theorem not_PostCompromiseSecurity_withoutCK : ¬ PostCompromiseSecurity_withoutCK := by
  intro hPCS
  rcases hPCS trCK trCK_wit.reach mkB0 stA0.rk dhsB1 dhsA trCK_wit.msgKey trCK_wit.knows
      trCK_wit.hdh1 trCK_wit.hdh2 heal_mkB0 with
    hComp | ⟨rk, ck, _, hDC, hDM, hComp⟩ | ⟨⟨rk, hDesc, hComp⟩, _⟩
  · have h0 := congrArg saltDepth (trCK_compromised hComp); rw [saltDepth_mkB0, saltDepth_stB2_cks] at h0; omega
  · have h1 := saltDepth_lt_of_derivesChain hDC; have h2 := saltDepth_lt_of_derivesMsgKey hDM
    rw [trCK_compromised hComp, saltDepth_stB2_cks] at h1; rw [saltDepth_mkB0] at h2; omega
  · have h1 := saltDepth_le_of_rootDescends hDesc
    rw [trCK_compromised hComp, saltDepth_stB2_cks, saltDepth_stA0_rk] at h1; omega

theorem not_PostCompromiseSecurity_rkPostStrict : ¬ PostCompromiseSecurity_rkPostStrict := by
  intro hPCS
  rcases hPCS trRKPost trRKPost_wit.reach mkA4_0 stA0.rk dhsB1 dhsA trRKPost_wit.msgKey
      trRKPost_wit.knows trRKPost_wit.hdh1 trRKPost_wit.hdh2 heal_mkA4_0 with
    h | h | ⟨rk, _, ⟨hDesc, hne⟩, _, _, hComp⟩ | h
  · exact trRKPost_not_d124.1 h
  · exact trRKPost_not_d124.2.1 h
  · have h1 := saltDepth_lt_of_rootDescends_ne hDesc hne
    change saltDepth (createChain stA0.rk (dhPk dhsA) dhsB1).1 + 2 ≤ saltDepth rk at h1
    rw [saltDepth_createChain_fst, saltDepth_stA0_rk] at h1
    have h0 := trRKPost_compromised_saltDepth hComp; omega
  · exact trRKPost_not_d124.2.2 h

theorem not_PostCompromiseSecurity_withoutRKPost : ¬ PostCompromiseSecurity_withoutRKPost :=
  fun h => not_PostCompromiseSecurity_rkPostStrict <| h.mono fun _ hP mk rk_prev o p hm hk ho hp hh =>
    (hP mk rk_prev o p hm hk ho hp hh).elim .inl fun h => h.elim (.inr ∘ .inl) (.inr ∘ .inr ∘ .inr)

theorem not_PostCompromiseSecurity_withoutRKPrePeer : ¬ PostCompromiseSecurity_withoutRKPrePeer := by
  intro hPCS
  rcases hPCS trRKPre trRKPre_wit.reach mkB0 stA0.rk dhsB1 dhsA trRKPre_wit.msgKey
      trRKPre_wit.knows trRKPre_wit.hdh1 trRKPre_wit.hdh2 heal_mkB0 with
    h | h | h | ⟨_, hCompOwn⟩
  · exact trRKPre_not_d123.1 h
  · exact trRKPre_not_d123.2.1 h
  · exact trRKPre_not_d123.2.2 h
  · rcases trRKPre_compromised hCompOwn with heq | heq
    · have h0 := congrArg saltDepth heq; rw [saltDepth_rnd, saltDepth_stA0_rk] at h0; omega
    · have := rnd_inj heq; omega

theorem pcsQuery_withoutRKPreOwn_iff_withoutRKPrePeer (P : TestTracePredicates) :
    PCSQuery_withoutRKPreOwn P ↔ PCSQuery_withoutRKPrePeer P := by
  have swap : ∀ (S₁ S₂ : TestTracePredicates → Bytes → Bytes → Prop), (∀ o p, S₁ P p o → S₂ P o p) →
      PCSQuery_rkPreShareWith S₁ P → PCSQuery_rkPreShareWith S₂ P := by
    intro S₁ S₂ hS h mk rk_prev o p hm hk ho hp hh
    have h' := h mk rk_prev p o hm hk hp ho; rw [createChain_comm rk_prev o p] at h'
    exact (h' hh).elim .inl fun h => h.elim (.inr ∘ .inl) fun h =>
      h.elim (.inr ∘ .inr ∘ .inl) fun ⟨hrk, hs⟩ => .inr (.inr (.inr ⟨hrk, hS o p hs⟩))
  exact ⟨swap _ _ (fun _ _ h => h), swap _ _ (fun _ _ h => h)⟩

theorem not_PostCompromiseSecurity_withoutRKPreOwn : ¬ PostCompromiseSecurity_withoutRKPreOwn :=
  fun h => not_PostCompromiseSecurity_withoutRKPrePeer <|
    h.mono fun P => (pcsQuery_withoutRKPreOwn_iff_withoutRKPrePeer P).mp

theorem not_PostCompromiseSecurity_withoutRKPre : ¬ PostCompromiseSecurity_withoutRKPre :=
  fun h => not_PostCompromiseSecurity_withoutRKPrePeer <|
    h.mono fun _ hP mk rk_prev o p hm hk ho hp hh =>
      (hP mk rk_prev o p hm hk ho hp hh).elim .inl fun h => h.elim (.inr ∘ .inl) (.inr ∘ .inr ∘ .inl)

theorem not_PostCompromiseSecurity_rkPreStrict : ¬ PostCompromiseSecurity_rkPreStrict := by
  intro hPCS
  rcases hPCS trRKPre trRKPre_wit.reach mkB0 stA0.rk dhsB1 dhsA trRKPre_wit.msgKey
      trRKPre_wit.knows trRKPre_wit.hdh1 trRKPre_wit.hdh2 heal_mkB0 with
    h | h | h | ⟨⟨rk, ⟨hDesc, hne⟩, hComp⟩, _⟩
  · exact trRKPre_not_d123.1 h
  · exact trRKPre_not_d123.2.1 h
  · exact trRKPre_not_d123.2.2 h
  · rcases rootDescends_stA0_rk hDesc with rfl | rfl
    · exact hne rfl
    · have h0 := trRKPre_compromised_saltDepth hComp; rw [saltDepth_keys1_rk] at h0; omega

end DisjunctAndBoundaryMutants

/-! ## Root-descent and chain-derivation mutants -/

section DescentMutants

def PCSQuery_rkPreDirect (P : TestTracePredicates) : Prop :=
  PCSQueryGen d1Real d2Real d3Real
    (fun P rk_prev ownSk peerSk => P.Compromised rk_prev ∧ (P.Compromised ownSk ∨ P.Compromised peerSk)) P
theorem pcsQuery_rkPreDirect_iff (P : TestTracePredicates) :
    PCSQuery_rkPreDirect P ↔ PCSQuery_rkPreDescWith Eq P := by
  simp [PCSQuery_rkPreDirect, PCSQuery_rkPreDescWith, PCSQueryGen]
def PostCompromiseSecurity_rkPreDirect : Prop := PostCompromiseSecurityWith PCSQuery_rkPreDirect

theorem not_PostCompromiseSecurity_rkPreDirect : ¬ PostCompromiseSecurity_rkPreDirect := by
  intro hPCS
  have hHeal : PcsHeal stB1.rk dhsA2 dhsB1 mkA4_0 := .inl ⟨0, by rw [← stA4_cks_eq]; rfl⟩
  rcases hPCS trDC trDC_wit.reach mkA4_0 stB1.rk dhsA2 dhsB1 trDC_wit.msgKey trDC_wit.knows
      trDC_wit.hdh1 trDC_wit.hdh2 hHeal with
    hComp | ⟨ck, hDM, hComp⟩ | ⟨rk, _, hDesc, _, _, hComp⟩ | ⟨hComp, _⟩
  · have h0 := trDC_compromised_saltDepth hComp; rw [saltDepth_mkA4_0] at h0; omega
  · have hck := eq_of_derivesMsgKey_createChain_zero (by rw [mkA4_0, stA4_cks_eq] at hDM; exact hDM)
    have h0 := trDC_compromised_saltDepth hComp; rw [hck, saltDepth_createChain_snd, saltDepth_stB1_rk] at h0; omega
  · have h1 := saltDepth_le_of_rootDescends hDesc
    change saltDepth (createChain stB1.rk (dhPk dhsB1) dhsA2).1 ≤ saltDepth rk at h1
    rw [saltDepth_createChain_fst, saltDepth_stB1_rk] at h1
    have h0 := trDC_compromised_saltDepth hComp; omega
  · have h0 := trDC_compromised_saltDepth hComp; rw [saltDepth_stB1_rk] at h0; omega

def PCSQuery_rkPostDirect (P : TestTracePredicates) : Prop :=
  PCSQuery_rkPostDescWith (fun rk_heal rk => rk = rk_heal) P
theorem pcsQuery_rkPostDirect_def (P : TestTracePredicates) :
    PCSQuery_rkPostDirect P ↔ PCSQuery_rkPostDescWith (fun rk_heal rk => rk = rk_heal) P := Iff.rfl
def PostCompromiseSecurity_rkPostDirect : Prop := PostCompromiseSecurityWith PCSQuery_rkPostDirect

theorem not_PostCompromiseSecurity_rkPostDirect : ¬ PostCompromiseSecurity_rkPostDirect := by
  intro hPCS
  have hDescHeal : RootDescends (createChain stA0.rk (dhPk dhsA) dhsB1).1 stA4.rk := by
    rw [← stB1_rk_eq, stA4_rk_eq]; exact .step .refl
  have hHeal : PcsHeal stA0.rk dhsB1 dhsA mkB5_0 :=
    .inr ⟨stB5.cks, ⟨stA4.rk, dhPk dhsA2, dhsB2, hDescHeal, stB5_cks_eq⟩, ⟨0, rfl⟩⟩
  rcases hPCS trRP trRP_wit.reach mkB5_0 stA0.rk dhsB1 dhsA trRP_wit.msgKey trRP_wit.knows
      trRP_wit.hdh1 trRP_wit.hdh2 hHeal with
    hComp | ⟨ck, hDM, hComp⟩ | ⟨rk, _, hrk, _, _, hComp⟩ | ⟨⟨rk, hDesc, hComp⟩, _⟩
  · have h0 := trRP_compromised_saltDepth hComp; rw [saltDepth_mkB5_0] at h0; omega
  · have hck := eq_of_derivesMsgKey_createChain_zero (by rw [mkB5_0, stB5_cks_eq] at hDM; exact hDM)
    have h0 := trRP_compromised_saltDepth hComp; rw [hck, saltDepth_createChain_snd, saltDepth_stA4_rk] at h0; omega
  · have h0 := trRP_compromised_saltDepth hComp; rw [hrk] at h0
    change saltDepth (createChain stA0.rk (dhPk dhsA) dhsB1).1 = 8 ∨
      saltDepth (createChain stA0.rk (dhPk dhsA) dhsB1).1 = 0 at h0
    rw [saltDepth_createChain_fst, saltDepth_stA0_rk] at h0; omega
  · have h1 := saltDepth_of_rootDescends_stA0_rk hDesc; have h0 := trRP_compromised_saltDepth hComp; omega

def DerivesChainWith (R : Bytes → Bytes → Prop) (rk ck : Bytes) : Prop :=
  ∃ rk' theirPk ourSk, R rk rk' ∧ ck = (createChain rk' theirPk ourSk).2
theorem derivesChainWith_real (rk ck : Bytes) : DerivesChainWith RootDescends rk ck ↔ DerivesChain rk ck := Iff.rfl
def DerivesChainStrict (rk ck : Bytes) : Prop := DerivesChainWith (fun rk rk' => RootDescends rk rk' ∧ rk' ≠ rk) rk ck
theorem derivesChainStrict_def (rk ck : Bytes) :
    DerivesChainStrict rk ck ↔ DerivesChainWith (fun rk rk' => RootDescends rk rk' ∧ rk' ≠ rk) rk ck := Iff.rfl

def PCSQuery_rkPostChainWith (DC : Bytes → Bytes → Prop) (P : TestTracePredicates) : Prop :=
  PCSQueryGen d1Real d2Real
    (fun P rk_heal mk => ∃ rk ck, RootDescends rk_heal rk ∧ DC rk ck ∧ DerivesMsgKey ck mk ∧ P.Compromised rk) d4Real P
theorem pcsQuery_rkPostChainWith_real (P : TestTracePredicates) : PCSQuery_rkPostChainWith DerivesChain P ↔ PCSQueryP P := Iff.rfl
def PCSQuery_rkPostChainStrict (P : TestTracePredicates) : Prop := PCSQuery_rkPostChainWith DerivesChainStrict P
theorem pcsQuery_rkPostChainStrict_def (P : TestTracePredicates) :
    PCSQuery_rkPostChainStrict P ↔ PCSQuery_rkPostChainWith DerivesChainStrict P := Iff.rfl
def PostCompromiseSecurity_rkPostChainStrict : Prop := PostCompromiseSecurityWith PCSQuery_rkPostChainStrict

theorem not_PostCompromiseSecurity_rkPostChainStrict : ¬ PostCompromiseSecurity_rkPostChainStrict := by
  intro hPCS
  rcases hPCS trRKPost trRKPost_wit.reach mkA4_0 stA0.rk dhsB1 dhsA trRKPost_wit.msgKey
      trRKPost_wit.knows trRKPost_wit.hdh1 trRKPost_wit.hdh2 heal_mkA4_0 with
    h | h | ⟨rk, ck, hDesc, ⟨rk', _, _, ⟨hDesc', hne⟩, hck⟩, hDM, _⟩ | h
  · exact trRKPost_not_d124.1 h
  · exact trRKPost_not_d124.2.1 h
  · have h1 := congrArg saltDepth
      ((eq_of_derivesMsgKey_createChain_zero (by rw [mkA4_0, stA4_cks_eq] at hDM; exact hDM)).symm.trans hck)
    simp only [saltDepth_createChain_snd, saltDepth_stB1_rk] at h1
    have h2 := saltDepth_lt_of_rootDescends_ne hDesc' hne
    have h3 := saltDepth_le_of_rootDescends hDesc
    change saltDepth (createChain stA0.rk (dhPk dhsA) dhsB1).1 ≤ saltDepth rk at h3
    rw [saltDepth_createChain_fst, saltDepth_stA0_rk] at h3; omega
  · exact trRKPost_not_d124.2.2 h

end DescentMutants

/-! ## Symmetric-ratchet step mutants -/

section MsgKeyStepMutants

def DerivesMsgKey0 (ck mk : Bytes) : Prop := mk = (kdfCk ck).2
theorem derivesMsgKey_zero_iff (ck mk : Bytes) :
    (∃ steps : Nat, steps = 0 ∧ mk = (kdfCk (chainKeyAt ck steps)).2) ↔ DerivesMsgKey0 ck mk := by
  simp [DerivesMsgKey0, chainKeyAt]

def PCSQuery_ckStepsWith (DM : Bytes → Bytes → Prop) (P : TestTracePredicates) : Prop :=
  PCSQueryGen d1Real (fun P mk => ∃ ck, DM ck mk ∧ P.Compromised ck) d3Real d4Real P
theorem pcsQuery_ckStepsWith_real (P : TestTracePredicates) : PCSQuery_ckStepsWith DerivesMsgKey P ↔ PCSQueryP P := Iff.rfl
def PCSQuery_ckSteps0 (P : TestTracePredicates) : Prop := PCSQuery_ckStepsWith DerivesMsgKey0 P
theorem pcsQuery_ckSteps0_def (P : TestTracePredicates) : PCSQuery_ckSteps0 P ↔ PCSQuery_ckStepsWith DerivesMsgKey0 P := Iff.rfl

def PCSQuery_rkPostStepsWith (DM : Bytes → Bytes → Prop) (P : TestTracePredicates) : Prop :=
  PCSQueryGen d1Real d2Real
    (fun P rk_heal mk => ∃ rk ck, RootDescends rk_heal rk ∧ DerivesChain rk ck ∧ DM ck mk ∧ P.Compromised rk) d4Real P
theorem pcsQuery_rkPostStepsWith_real (P : TestTracePredicates) : PCSQuery_rkPostStepsWith DerivesMsgKey P ↔ PCSQueryP P := Iff.rfl
def PCSQuery_rkPostSteps0 (P : TestTracePredicates) : Prop := PCSQuery_rkPostStepsWith DerivesMsgKey0 P
theorem pcsQuery_rkPostSteps0_def (P : TestTracePredicates) :
    PCSQuery_rkPostSteps0 P ↔ PCSQuery_rkPostStepsWith DerivesMsgKey0 P := Iff.rfl

def PostCompromiseSecurity_ckSteps0 : Prop := PostCompromiseSecurityWith PCSQuery_ckSteps0
def PostCompromiseSecurity_rkPostSteps0 : Prop := PostCompromiseSecurityWith PCSQuery_rkPostSteps0

theorem not_PostCompromiseSecurity_ckSteps0 : ¬ PostCompromiseSecurity_ckSteps0 := by
  intro hPCS
  have hHeal : PcsHeal stA0.rk dhsB1 dhsA mkB1 := .inl ⟨1, by rw [← stB1_cks_eq]; rfl⟩
  rcases hPCS trCK2 trCK2_wit.reach mkB1 stA0.rk dhsB1 dhsA trCK2_wit.msgKey trCK2_wit.knows
      trCK2_wit.hdh1 trCK2_wit.hdh2 hHeal with
    hComp | ⟨ck, hDM, hComp⟩ | ⟨rk, ck, _, hDC, hDM, hComp⟩ | ⟨⟨rk, hDesc, hComp⟩, _⟩
  · have h0 := congrArg saltDepth (trCK2_compromised hComp); rw [saltDepth_mkB1, saltDepth_stB2_cks] at h0; omega
  · have h0 := congrArg saltDepth (show mkB1 = (kdfCk ck).2 from hDM)
    rw [trCK2_compromised hComp, saltDepth_mkB1, saltDepth_kdfCk_snd, saltDepth_stB2_cks] at h0; omega
  · have h1 := saltDepth_lt_of_derivesChain hDC; have h2 := saltDepth_lt_of_derivesMsgKey hDM
    rw [trCK2_compromised hComp, saltDepth_stB2_cks] at h1; rw [saltDepth_mkB1] at h2; omega
  · have h1 := saltDepth_le_of_rootDescends hDesc
    rw [trCK2_compromised hComp, saltDepth_stB2_cks, saltDepth_stA0_rk] at h1; omega

theorem not_PostCompromiseSecurity_rkPostSteps0 : ¬ PostCompromiseSecurity_rkPostSteps0 := by
  intro hPCS
  have hHeal : PcsHeal stA0.rk dhsB1 dhsA mkA4_1 :=
    .inr ⟨stA4.cks, ⟨stB1.rk, dhPk dhsB1, dhsA2, stB1_rk_eq ▸ .refl, stA4_cks_eq⟩, ⟨1, rfl⟩⟩
  rcases hPCS trRKP2 trRKP2_wit.reach mkA4_1 stA0.rk dhsB1 dhsA trRKP2_wit.msgKey trRKP2_wit.knows
      trRKP2_wit.hdh1 trRKP2_wit.hdh2 hHeal with
    hComp | ⟨ck, hDM, hComp⟩ | ⟨rk, ck, _, ⟨_, _, _, _, rfl⟩, hDM, _⟩ | ⟨⟨rk, hDesc, hComp⟩, _⟩
  · have h0 := trRKP2_compromised_saltDepth hComp; rw [saltDepth_mkA4_1] at h0; omega
  · exact trRKP2_not_ck hDM hComp
  · exact isChainRoot_createChain_snd _ _ _ _ (kdfCk_snd_inj hDM).symm
  · have h1 := saltDepth_of_rootDescends_stA0_rk hDesc; have h0 := trRKP2_compromised_saltDepth hComp; omega

end MsgKeyStepMutants

end Symbolic.Proofs.Tests.Model.ExplanationTightness.TripleRatchetPCS
