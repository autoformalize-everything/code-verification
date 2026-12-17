/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Specifications.Security.Model
import Symbolic.Proofs.Tests.Shared.ExplanationTightness.HandshakeTraces
import Symbolic.Proofs.Tests.Shared.ExplanationTightness.PQXDHAuthTraces

public section

set_option autoImplicit false

/-!
# Premise Tightness for Composed Security Corollaries

Single-conjunct premise-drop mutants for `HandshakeForwardSecrecy`, `HNDLResistance`,
`SessionIndependence`, `PeerAuthentication`, and `KCIResistance`. Twenty-one strengthened
mutants are refuted by reachable traces of the composed protocol, and the remaining six
follow from `AliceInitiatorSecrecy`, `BobResponderSecrecy`, or `Authentication`.
-/

namespace Symbolic.Proofs.Tests.Model.ExplanationTightness.Scope

open Symbolic.Proofs.DyWP.ComposedWP (append2_ev_at at?_mono evIdxOf eventLoggedAt_mono)
open Symbolic.Proofs.Tests.Shared.Composed.Adversary
  (PqWit advIkB advSetup bobFinishTr compIkTr compIkTr_reach forgedBobStartTr forgedPreKeyPrefix
   forgedPreKeyStage2 isAliceDoneAny isBrokenDH_imp isBrokenKEM_imp isCompIK_imp isCompIkOf_imp
   isCompOPK_imp isCompPQ_imp isCompSPK_imp logged_after_of_singleton trBrokenDHB trIKA trIKA_pre trSPKB
   witBrokenDHA_bundle witBrokenDHB_bundle witIKA_bundle witIKB_bundle witSPKB_bundle witT7C3)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession (evIdx ikA ikB keys1 o1 pqskB spkB t4_facts)
open Symbolic.Proofs.Tests.Shared.ExplanationTightness.HandshakeTraces (fsPremise_of_noCompromise
  hndlPremise_of_noCompromise siPremise_of_noCompromise trExpSpqrA trExpSpqrA_aliceDone_at
  trExpSpqrA_knows_pqr trExpSpqrA_noCompromise trExpSpqrA_reach)
open Symbolic.Proofs.Tests.Shared.ExplanationTightness.PQXDHAuthTraces (no_thm8Agreement_of_no_aliceDone)
open DY DY.DiffieHellman DY.PQKem DY.Libsignal DY.Libsignal.Composed DY.Libsignal.Composed.Security
open DY.Libsignal.PQXDH
  (PQXDHEvent HandshakeKeys IsHandshakeBlock SessionStateExposed LoggedBefore SameOPK
   HandshakeAuthWasCompromised ResponderSessionAgreement HandshakeCompletedAt HandshakeBlocksSecret
   FSPremise ForwardSecrecyQuery HNDLPremise HNDLQuery SIPremise SessionIndependenceQuery
   PeerAuthenticationQuery KCIQuery)

/-! ## Shared Helpers -/

abbrev noEv (tr : ExecTrace) (e : PQXDHEvent) : Prop := ¬ tr.EventLogged e
abbrev afterEv (tr : ExecTrace) (i : Nat) (e : PQXDHEvent) : Prop :=
  ∀ j, tr.EventLoggedAt e j → i < j
abbrev noSpk (b : Participant) (spk : Bytes) (tr : ExecTrace) : Prop :=
  ∀ s, tr.EventLogged (PQXDHEvent.CompromisedSPK b s) → s ≠ spk
abbrev noPq (b : Participant) (pqpk : Bytes) (tr : ExecTrace) : Prop :=
  ∀ q, tr.EventLogged (PQXDHEvent.CompromisedPQSPK b q) → q ≠ pqpk
abbrev noOpk (b : Participant) (opk : Option Bytes) (tr : ExecTrace) : Prop :=
  ∀ o, tr.EventLogged (PQXDHEvent.CompromisedOPK b o) → ¬ SameOPK (some o) opk

private theorem perm1 {a b r : Prop} : (b ∧ a ∧ r) ↔ (a ∧ b ∧ r) :=
  ⟨fun ⟨h1, h0, hr⟩ => ⟨h0, h1, hr⟩, fun ⟨h0, h1, hr⟩ => ⟨h1, h0, hr⟩⟩
private theorem perm2 {a b c r : Prop} : (c ∧ a ∧ b ∧ r) ↔ (a ∧ b ∧ c ∧ r) :=
  ⟨fun ⟨h2, h0, h1, hr⟩ => ⟨h0, h1, h2, hr⟩, fun ⟨h0, h1, h2, hr⟩ => ⟨h2, h0, h1, hr⟩⟩
private theorem perm3 {a b c d r : Prop} : (d ∧ a ∧ b ∧ c ∧ r) ↔ (a ∧ b ∧ c ∧ d ∧ r) :=
  ⟨fun ⟨h3, h0, h1, h2, hr⟩ => ⟨h0, h1, h2, h3, hr⟩, fun ⟨h0, h1, h2, h3, hr⟩ => ⟨h3, h0, h1, h2, hr⟩⟩
private theorem perm4 {a b c d e r : Prop} : (e ∧ a ∧ b ∧ c ∧ d ∧ r) ↔ (a ∧ b ∧ c ∧ d ∧ e ∧ r) :=
  ⟨fun ⟨h4, h0, h1, h2, h3, hr⟩ => ⟨h0, h1, h2, h3, h4, hr⟩, fun ⟨h0, h1, h2, h3, h4, hr⟩ => ⟨h4, h0, h1, h2, h3, hr⟩⟩
private theorem perm5 {a b c d e f r : Prop} : (f ∧ a ∧ b ∧ c ∧ d ∧ e ∧ r) ↔ (a ∧ b ∧ c ∧ d ∧ e ∧ f ∧ r) :=
  ⟨fun ⟨h5, h0, h1, h2, h3, h4, hr⟩ => ⟨h0, h1, h2, h3, h4, h5, hr⟩,
   fun ⟨h0, h1, h2, h3, h4, h5, hr⟩ => ⟨h5, h0, h1, h2, h3, h4, hr⟩⟩
private theorem perm5_last {a b c d e f : Prop} : ((a ∧ b ∧ c ∧ d ∧ e) ∧ f) ↔ (a ∧ b ∧ c ∧ d ∧ e ∧ f) :=
  ⟨fun ⟨⟨h0, h1, h2, h3, h4⟩, h5⟩ => ⟨h0, h1, h2, h3, h4, h5⟩,
   fun ⟨h0, h1, h2, h3, h4, h5⟩ => ⟨⟨h0, h1, h2, h3, h4⟩, h5⟩⟩
private theorem perm6_last {a b c d e f g : Prop} : ((a ∧ b ∧ c ∧ d ∧ e ∧ f) ∧ g) ↔ (a ∧ b ∧ c ∧ d ∧ e ∧ f ∧ g) :=
  ⟨fun ⟨⟨h0, h1, h2, h3, h4, h5⟩, h6⟩ => ⟨h0, h1, h2, h3, h4, h5, h6⟩,
   fun ⟨h0, h1, h2, h3, h4, h5, h6⟩ => ⟨⟨h0, h1, h2, h3, h4, h5⟩, h6⟩⟩

private theorem after_of_noEv {tr : ExecTrace} {i : Nat} {e : PQXDHEvent} (h : noEv tr e) : afterEv tr i e :=
  fun _ hj => (h ⟨_, hj⟩).elim

private def HandshakeSecrecyQueryWith
    (P : Participant → Participant → Bytes → Bytes → Bytes → Bytes → Option Bytes → Nat → ExecTrace → Prop)
    (SSE : ExecTrace → HandshakeKeys → Bytes → Prop) (tr : ExecTrace) (Knows : Bytes → Prop) : Prop :=
  (∀ a b ikA ikB spk pqpk opk ek ct keys i,
    tr.EventLoggedAt (PQXDHEvent.AliceDone a b ikA ikB spk pqpk opk ek ct keys) i →
    P a b ikA ikB spk pqpk opk i tr → ∀ k, IsHandshakeBlock keys k → ¬ SSE tr keys k → ¬ Knows k) ∧
  (∀ b a ikB ikA spk pqpk opk ek ct keys i,
    tr.EventLoggedAt (PQXDHEvent.BobDone b a ikB ikA spk pqpk opk ek ct keys) i →
    P a b ikA ikB spk pqpk opk i tr → ∀ k, IsHandshakeBlock keys k → ¬ SSE tr keys k → ¬ Knows k)

private theorem handshakeSecrecyQueryWith_iff
    (P : Participant → Participant → Bytes → Bytes → Bytes → Bytes → Option Bytes → Nat → ExecTrace → Prop)
    (tr : ExecTrace) (Knows : Bytes → Prop) :
    HandshakeSecrecyQueryWith P SessionStateExposed tr Knows ↔
      ∀ a b ikA ikB spk pqpk opk keys i, HandshakeCompletedAt tr a b ikA ikB spk pqpk opk keys i →
        P a b ikA ikB spk pqpk opk i tr → HandshakeBlocksSecret tr Knows keys :=
  ⟨fun ⟨hA, hB⟩ a b ikA ikB spk pqpk opk keys i hComp hp =>
      hComp.elim (fun ⟨ek, ct, hEv⟩ => hA a b ikA ikB spk pqpk opk ek ct keys i hEv hp)
                 (fun ⟨ek, ct, hEv⟩ => hB b a ikB ikA spk pqpk opk ek ct keys i hEv hp),
   fun h =>
      ⟨fun a b ikA ikB spk pqpk opk ek ct keys i hEv hp => h a b ikA ikB spk pqpk opk keys i (.inl ⟨ek, ct, hEv⟩) hp,
       fun b a ikB ikA spk pqpk opk ek ct keys i hEv hp => h a b ikA ikB spk pqpk opk keys i (.inr ⟨ek, ct, hEv⟩) hp⟩⟩

private theorem not_secA_of {P} {tr : ExecTrace} {l} {a b ikA ikB spk pqpk opk ek ct keys i}
    (bw : PqWit tr l ∧ tr.EventLoggedAt (PQXDHEvent.AliceDone a b ikA ikB spk pqpk opk ek ct keys) i ∧
      ∀ {k}, IsHandshakeBlock keys k → k.AttackerKnows tr)
    (hP : PqWit tr l → P a b ikA ikB spk pqpk opk i tr) :
    ¬ ∀ tr : ExecTrace, tr.Reachable reachability →
        HandshakeSecrecyQueryWith P SessionStateExposed tr (fun t => t.AttackerKnows tr) :=
  fun h => (h tr bw.1.reach).1 a b ikA ikB spk pqpk opk ek ct keys i bw.2.1 (hP bw.1)
    keys.rk (.inl rfl) (bw.1.noSSE _ _) (bw.2.2 (.inl rfl))

private theorem not_secB_of {P} {tr : ExecTrace} {l} {b a ikB ikA spk pqpk opk ek ct keys i}
    (bw : PqWit tr l ∧ tr.EventLoggedAt (PQXDHEvent.BobDone b a ikB ikA spk pqpk opk ek ct keys) i ∧
      (∀ {k}, IsHandshakeBlock keys k → k.AttackerKnows tr) ∧ evIdx tr isAliceDoneAny = [])
    (hP : PqWit tr l → P a b ikA ikB spk pqpk opk i tr) :
    ¬ ∀ tr : ExecTrace, tr.Reachable reachability →
        HandshakeSecrecyQueryWith P SessionStateExposed tr (fun t => t.AttackerKnows tr) :=
  fun h => (h tr bw.1.reach).2 b a ikB ikA spk pqpk opk ek ct keys i bw.2.1 (hP bw.1)
    keys.rk (.inl rfl) (bw.1.noSSE _ _) (bw.2.2.1 (.inl rfl))

private theorem not_secSSE_of {P}
    (hP : P "alice" "bob" (dhPk ikA) (dhPk ikB) (dhPk spkB) (kemPk pqskB) none 27 trExpSpqrA) :
    ¬ ∀ tr : ExecTrace, tr.Reachable reachability →
        HandshakeSecrecyQueryWith P (fun _ _ _ => False) tr (fun t => t.AttackerKnows tr) :=
  fun h => (h trExpSpqrA trExpSpqrA_reach).1 "alice" "bob" (dhPk ikA) (dhPk ikB) (dhPk spkB)
    (kemPk pqskB) none o1.ek o1.ct keys1 27 trExpSpqrA_aliceDone_at hP
    keys1.pqr (.inr (.inr rfl)) not_false trExpSpqrA_knows_pqr

/-! ## Handshake Forward Secrecy -/

section HandshakeForwardSecrecy

def ForwardSecrecyQueryWith (P : Participant → Participant → Bytes → Bytes → Bytes → Bytes → Nat → ExecTrace → Prop)
    (SSE : ExecTrace → HandshakeKeys → Bytes → Prop) (tr : ExecTrace) (Knows : Bytes → Prop) : Prop :=
  HandshakeSecrecyQueryWith (fun a b ikA ikB spk pqpk _ i tr => P a b ikA ikB spk pqpk i tr) SSE tr Knows

theorem forwardSecrecyQueryWith_real (tr : ExecTrace) (Knows : Bytes → Prop) :
    ForwardSecrecyQueryWith FSPremise SessionStateExposed tr Knows ↔ ForwardSecrecyQuery tr Knows :=
  handshakeSecrecyQueryWith_iff (fun a b ikA ikB spk pqpk _ i tr => FSPremise a b ikA ikB spk pqpk i tr) tr Knows

def HandshakeForwardSecrecyWith
    (P : Participant → Participant → Bytes → Bytes → Bytes → Bytes → Nat → ExecTrace → Prop)
    (SSE : ExecTrace → HandshakeKeys → Bytes → Prop) : Prop :=
  ∀ tr : ExecTrace, tr.Reachable reachability → ForwardSecrecyQueryWith P SSE tr (fun t => t.AttackerKnows tr)

theorem handshakeForwardSecrecyWith_real :
    HandshakeForwardSecrecyWith FSPremise SessionStateExposed ↔ HandshakeForwardSecrecy :=
  forall_congr' fun tr => imp_congr_right fun _ => forwardSecrecyQueryWith_real tr _

def FSPremiseSlots (c0 c1 c2 c3 c4 c5 : Prop) : Prop := c0 ∧ c1 ∧ c2 ∧ c3 ∧ c4 ∧ c5

theorem fsPremiseSlots_real (a b : Participant) (ikA ikB spk pqpk : Bytes) (i : Nat) (tr : ExecTrace) :
    FSPremiseSlots (afterEv tr i (.CompromisedIK a ikA)) (afterEv tr i (.CompromisedIK b ikB))
      (noEv tr (.CompromisedSPK b spk)) (noEv tr (.CompromisedPQSPK b pqpk))
      (noEv tr .BrokenDH) (noEv tr .BrokenKEM) ↔ FSPremise a b ikA ikB spk pqpk i tr := Iff.rfl

def FSPremise_withoutIKA (_a b : Participant) (_ikA ikB spk pqpk : Bytes) (i : Nat) (tr : ExecTrace) : Prop :=
  afterEv tr i (.CompromisedIK b ikB) ∧ noEv tr (.CompromisedSPK b spk) ∧
  noEv tr (.CompromisedPQSPK b pqpk) ∧ noEv tr .BrokenDH ∧ noEv tr .BrokenKEM

theorem fsPremise_withoutIKA_real (a b : Participant) (ikA ikB spk pqpk : Bytes) (i : Nat) (tr : ExecTrace) :
    (afterEv tr i (.CompromisedIK a ikA) ∧ FSPremise_withoutIKA a b ikA ikB spk pqpk i tr) ↔
      FSPremise a b ikA ikB spk pqpk i tr := Iff.rfl

def FSPremise_withoutIKB (a b : Participant) (ikA _ikB spk pqpk : Bytes) (i : Nat) (tr : ExecTrace) : Prop :=
  afterEv tr i (.CompromisedIK a ikA) ∧ noEv tr (.CompromisedSPK b spk) ∧
  noEv tr (.CompromisedPQSPK b pqpk) ∧ noEv tr .BrokenDH ∧ noEv tr .BrokenKEM

theorem fsPremise_withoutIKB_real (a b : Participant) (ikA ikB spk pqpk : Bytes) (i : Nat) (tr : ExecTrace) :
    (afterEv tr i (.CompromisedIK b ikB) ∧ FSPremise_withoutIKB a b ikA ikB spk pqpk i tr) ↔
      FSPremise a b ikA ikB spk pqpk i tr := perm1

def FSPremise_withoutSPK (a b : Participant) (ikA ikB _spk pqpk : Bytes) (i : Nat) (tr : ExecTrace) : Prop :=
  afterEv tr i (.CompromisedIK a ikA) ∧ afterEv tr i (.CompromisedIK b ikB) ∧
  noEv tr (.CompromisedPQSPK b pqpk) ∧ noEv tr .BrokenDH ∧ noEv tr .BrokenKEM

theorem fsPremise_withoutSPK_real (a b : Participant) (ikA ikB spk pqpk : Bytes) (i : Nat) (tr : ExecTrace) :
    (noEv tr (.CompromisedSPK b spk) ∧ FSPremise_withoutSPK a b ikA ikB spk pqpk i tr) ↔
      FSPremise a b ikA ikB spk pqpk i tr := perm2

def FSPremise_withoutPQSPK (a b : Participant) (ikA ikB spk _pqpk : Bytes) (i : Nat) (tr : ExecTrace) : Prop :=
  afterEv tr i (.CompromisedIK a ikA) ∧ afterEv tr i (.CompromisedIK b ikB) ∧
  noEv tr (.CompromisedSPK b spk) ∧ noEv tr .BrokenDH ∧ noEv tr .BrokenKEM

theorem fsPremise_withoutPQSPK_real (a b : Participant) (ikA ikB spk pqpk : Bytes) (i : Nat) (tr : ExecTrace) :
    (noEv tr (.CompromisedPQSPK b pqpk) ∧ FSPremise_withoutPQSPK a b ikA ikB spk pqpk i tr) ↔
      FSPremise a b ikA ikB spk pqpk i tr := perm3

def FSPremise_withoutDH (a b : Participant) (ikA ikB spk pqpk : Bytes) (i : Nat) (tr : ExecTrace) : Prop :=
  afterEv tr i (.CompromisedIK a ikA) ∧ afterEv tr i (.CompromisedIK b ikB) ∧
  noEv tr (.CompromisedSPK b spk) ∧ noEv tr (.CompromisedPQSPK b pqpk) ∧ noEv tr .BrokenKEM

theorem fsPremise_withoutDH_real (a b : Participant) (ikA ikB spk pqpk : Bytes) (i : Nat) (tr : ExecTrace) :
    (noEv tr .BrokenDH ∧ FSPremise_withoutDH a b ikA ikB spk pqpk i tr) ↔
      FSPremise a b ikA ikB spk pqpk i tr := perm4

def FSPremise_withoutKEM (a b : Participant) (ikA ikB spk pqpk : Bytes) (i : Nat) (tr : ExecTrace) : Prop :=
  afterEv tr i (.CompromisedIK a ikA) ∧ afterEv tr i (.CompromisedIK b ikB) ∧
  noEv tr (.CompromisedSPK b spk) ∧ noEv tr (.CompromisedPQSPK b pqpk) ∧ noEv tr .BrokenDH

theorem fsPremise_withoutKEM_real (a b : Participant) (ikA ikB spk pqpk : Bytes) (i : Nat) (tr : ExecTrace) :
    (FSPremise_withoutKEM a b ikA ikB spk pqpk i tr ∧ noEv tr .BrokenKEM) ↔
      FSPremise a b ikA ikB spk pqpk i tr := perm5_last

abbrev HandshakeForwardSecrecy_withoutSSE : Prop := HandshakeForwardSecrecyWith FSPremise (fun _ _ _ => False)
abbrev HandshakeForwardSecrecy_withoutIKA : Prop := HandshakeForwardSecrecyWith FSPremise_withoutIKA SessionStateExposed
abbrev HandshakeForwardSecrecy_withoutIKB : Prop := HandshakeForwardSecrecyWith FSPremise_withoutIKB SessionStateExposed
abbrev HandshakeForwardSecrecy_withoutSPK : Prop := HandshakeForwardSecrecyWith FSPremise_withoutSPK SessionStateExposed
abbrev HandshakeForwardSecrecy_withoutPQSPK : Prop := HandshakeForwardSecrecyWith FSPremise_withoutPQSPK SessionStateExposed
abbrev HandshakeForwardSecrecy_withoutDH : Prop := HandshakeForwardSecrecyWith FSPremise_withoutDH SessionStateExposed
abbrev HandshakeForwardSecrecy_withoutKEM : Prop := HandshakeForwardSecrecyWith FSPremise_withoutKEM SessionStateExposed

private theorem handshakeForwardSecrecy_of_core
    {P : Participant → Participant → Bytes → Bytes → Bytes → Bytes → Nat → ExecTrace → Prop}
    (h7 : AliceInitiatorSecrecy) (h9 : BobResponderSecrecy)
    (hCore : ∀ a b ikA ikB spk pqpk i tr, P a b ikA ikB spk pqpk i tr →
      afterEv tr i (.CompromisedIK a ikA) ∧ afterEv tr i (.CompromisedIK b ikB) ∧
      noEv tr (.CompromisedSPK b spk) ∧ noEv tr .BrokenDH) :
    HandshakeForwardSecrecyWith P SessionStateExposed := fun tr hR =>
  ⟨fun a b ikA ikB spk pqpk opk ek ct keys i hAlice hP k hk hNoSSE hK =>
    let ⟨_, hIKB, hSPK, hDH⟩ := hCore a b ikA ikB spk pqpk i tr hP
    match h7 tr hR a b ikA ikB spk pqpk opk ek ct keys i hAlice k hk hK with
    | .inl (.inl ⟨j, hj, .inl hlt⟩) => Nat.lt_asymm hlt (hIKB j hj)
    | .inl (.inl ⟨_, _, .inr ⟨hSpk, _⟩⟩) => hSPK hSpk
    | .inl (.inr ⟨j, hj, _⟩) => hDH ⟨j, hj⟩
    | .inr hSSE => hNoSSE hSSE,
   fun b a ikB ikA spk pqpk opk ek ct keys i hBob hP k hk hNoSSE hK =>
    let ⟨hIKA, _, hSPK, hDH⟩ := hCore a b ikA ikB spk pqpk i tr hP
    match h9 tr hR b a ikB ikA spk pqpk opk ek ct keys i hBob k hk hK with
    | .inl (.inl (.inl ⟨j, hj, hlt⟩)) => Nat.lt_asymm hlt (hIKA j hj)
    | .inl (.inl (.inr (.inl ⟨j, hj, _⟩))) => hSPK ⟨j, hj⟩
    | .inl (.inl (.inr (.inr ⟨j, hj, _⟩))) => hDH ⟨j, hj⟩
    | .inl (.inr (.inl ⟨_, hSpk, _⟩)) => hSPK hSpk
    | .inl (.inr (.inr ⟨hDh, _⟩)) => hDH hDh
    | .inr hSSE => hNoSSE hSSE⟩

theorem not_HandshakeForwardSecrecy_withoutSSE : ¬ HandshakeForwardSecrecy_withoutSSE :=
  not_secSSE_of (fsPremise_of_noCompromise trExpSpqrA_noCompromise _ _ _ _ _ _ 27)

theorem not_HandshakeForwardSecrecy_withoutIKA : ¬ HandshakeForwardSecrecy_withoutIKA :=
  not_secB_of witIKA_bundle fun w =>
    ⟨after_of_noEv (w.no_ev (isCompIkOf_imp "bob")), w.no_ev isCompSPK_imp, w.no_ev isCompPQ_imp,
     w.no_ev isBrokenDH_imp, w.no_ev isBrokenKEM_imp⟩

theorem not_HandshakeForwardSecrecy_withoutIKB : ¬ HandshakeForwardSecrecy_withoutIKB :=
  not_secA_of witIKB_bundle fun w =>
    ⟨after_of_noEv (w.no_ev (isCompIkOf_imp "alice")), w.no_ev isCompSPK_imp, w.no_ev isCompPQ_imp,
     w.no_ev isBrokenDH_imp, w.no_ev isBrokenKEM_imp⟩

theorem not_HandshakeForwardSecrecy_withoutSPK : ¬ HandshakeForwardSecrecy_withoutSPK :=
  not_secB_of witSPKB_bundle fun w =>
    ⟨after_of_noEv (w.no_ev isCompIK_imp), after_of_noEv (w.no_ev isCompIK_imp),
     w.no_ev isCompPQ_imp, w.no_ev isBrokenDH_imp, w.no_ev isBrokenKEM_imp⟩

theorem handshakeForwardSecrecy_withoutPQSPK_of_real (h7 : AliceInitiatorSecrecy) (h9 : BobResponderSecrecy) :
    HandshakeForwardSecrecy_withoutPQSPK :=
  handshakeForwardSecrecy_of_core h7 h9 fun _ _ _ _ _ _ _ _ ⟨hA, hB, hS, hD, _⟩ => ⟨hA, hB, hS, hD⟩

theorem not_HandshakeForwardSecrecy_withoutDH : ¬ HandshakeForwardSecrecy_withoutDH :=
  not_secA_of witBrokenDHA_bundle fun w =>
    ⟨after_of_noEv (w.no_ev isCompIK_imp), after_of_noEv (w.no_ev isCompIK_imp),
     w.no_ev isCompSPK_imp, w.no_ev isCompPQ_imp, w.no_ev isBrokenKEM_imp⟩

theorem handshakeForwardSecrecy_withoutKEM_of_real (h7 : AliceInitiatorSecrecy) (h9 : BobResponderSecrecy) :
    HandshakeForwardSecrecy_withoutKEM :=
  handshakeForwardSecrecy_of_core h7 h9 fun _ _ _ _ _ _ _ _ ⟨hA, hB, hS, _, hD⟩ => ⟨hA, hB, hS, hD⟩

end HandshakeForwardSecrecy

/-! ## Harvest-Now-Decrypt-Later Resistance -/

section HNDLResistance

def HNDLQueryWith (P : Participant → Participant → Bytes → Bytes → Bytes → Bytes → Nat → ExecTrace → Prop)
    (SSE : ExecTrace → HandshakeKeys → Bytes → Prop) (tr : ExecTrace) (Knows : Bytes → Prop) : Prop :=
  HandshakeSecrecyQueryWith (fun a b ikA ikB spk pqpk _ i tr => P a b ikA ikB spk pqpk i tr) SSE tr Knows

theorem hndlQueryWith_real (tr : ExecTrace) (Knows : Bytes → Prop) :
    HNDLQueryWith HNDLPremise SessionStateExposed tr Knows ↔ HNDLQuery tr Knows :=
  handshakeSecrecyQueryWith_iff (fun a b ikA ikB spk pqpk _ i tr => HNDLPremise a b ikA ikB spk pqpk i tr) tr Knows

def HNDLResistanceWith (P : Participant → Participant → Bytes → Bytes → Bytes → Bytes → Nat → ExecTrace → Prop)
    (SSE : ExecTrace → HandshakeKeys → Bytes → Prop) : Prop :=
  ∀ tr : ExecTrace, tr.Reachable reachability → HNDLQueryWith P SSE tr (fun t => t.AttackerKnows tr)

theorem hndlResistanceWith_real : HNDLResistanceWith HNDLPremise SessionStateExposed ↔ HNDLResistance :=
  forall_congr' fun tr => imp_congr_right fun _ => hndlQueryWith_real tr _

def HNDLPremiseSlots (c0 c1 c2 c3 c4 c5 : Prop) : Prop := c0 ∧ c1 ∧ c2 ∧ c3 ∧ c4 ∧ c5

theorem hndlPremiseSlots_real (a b : Participant) (ikA ikB spk pqpk : Bytes) (i : Nat) (tr : ExecTrace) :
    HNDLPremiseSlots (afterEv tr i .BrokenDH) (noEv tr .BrokenKEM)
      (noEv tr (.CompromisedIK a ikA)) (noEv tr (.CompromisedIK b ikB))
      (noEv tr (.CompromisedSPK b spk)) (noEv tr (.CompromisedPQSPK b pqpk)) ↔
      HNDLPremise a b ikA ikB spk pqpk i tr := Iff.rfl

def HNDLPremise_withoutDH (a b : Participant) (ikA ikB spk pqpk : Bytes) (_i : Nat) (tr : ExecTrace) : Prop :=
  noEv tr .BrokenKEM ∧ noEv tr (.CompromisedIK a ikA) ∧ noEv tr (.CompromisedIK b ikB) ∧
  noEv tr (.CompromisedSPK b spk) ∧ noEv tr (.CompromisedPQSPK b pqpk)

theorem hndlPremise_withoutDH_real (a b : Participant) (ikA ikB spk pqpk : Bytes) (i : Nat) (tr : ExecTrace) :
    (afterEv tr i .BrokenDH ∧ HNDLPremise_withoutDH a b ikA ikB spk pqpk i tr) ↔
      HNDLPremise a b ikA ikB spk pqpk i tr := Iff.rfl

def HNDLPremise_withoutKEM (a b : Participant) (ikA ikB spk pqpk : Bytes) (i : Nat) (tr : ExecTrace) : Prop :=
  afterEv tr i .BrokenDH ∧ noEv tr (.CompromisedIK a ikA) ∧ noEv tr (.CompromisedIK b ikB) ∧
  noEv tr (.CompromisedSPK b spk) ∧ noEv tr (.CompromisedPQSPK b pqpk)

theorem hndlPremise_withoutKEM_real (a b : Participant) (ikA ikB spk pqpk : Bytes) (i : Nat) (tr : ExecTrace) :
    (noEv tr .BrokenKEM ∧ HNDLPremise_withoutKEM a b ikA ikB spk pqpk i tr) ↔
      HNDLPremise a b ikA ikB spk pqpk i tr := perm1

def HNDLPremise_withoutIKA (_a b : Participant) (_ikA ikB spk pqpk : Bytes) (i : Nat) (tr : ExecTrace) : Prop :=
  afterEv tr i .BrokenDH ∧ noEv tr .BrokenKEM ∧ noEv tr (.CompromisedIK b ikB) ∧
  noEv tr (.CompromisedSPK b spk) ∧ noEv tr (.CompromisedPQSPK b pqpk)

theorem hndlPremise_withoutIKA_real (a b : Participant) (ikA ikB spk pqpk : Bytes) (i : Nat) (tr : ExecTrace) :
    (noEv tr (.CompromisedIK a ikA) ∧ HNDLPremise_withoutIKA a b ikA ikB spk pqpk i tr) ↔
      HNDLPremise a b ikA ikB spk pqpk i tr := perm2

def HNDLPremise_withoutIKB (a b : Participant) (ikA _ikB spk pqpk : Bytes) (i : Nat) (tr : ExecTrace) : Prop :=
  afterEv tr i .BrokenDH ∧ noEv tr .BrokenKEM ∧ noEv tr (.CompromisedIK a ikA) ∧
  noEv tr (.CompromisedSPK b spk) ∧ noEv tr (.CompromisedPQSPK b pqpk)

theorem hndlPremise_withoutIKB_real (a b : Participant) (ikA ikB spk pqpk : Bytes) (i : Nat) (tr : ExecTrace) :
    (noEv tr (.CompromisedIK b ikB) ∧ HNDLPremise_withoutIKB a b ikA ikB spk pqpk i tr) ↔
      HNDLPremise a b ikA ikB spk pqpk i tr := perm3

def HNDLPremise_withoutSPK (a b : Participant) (ikA ikB _spk pqpk : Bytes) (i : Nat) (tr : ExecTrace) : Prop :=
  afterEv tr i .BrokenDH ∧ noEv tr .BrokenKEM ∧ noEv tr (.CompromisedIK a ikA) ∧
  noEv tr (.CompromisedIK b ikB) ∧ noEv tr (.CompromisedPQSPK b pqpk)

theorem hndlPremise_withoutSPK_real (a b : Participant) (ikA ikB spk pqpk : Bytes) (i : Nat) (tr : ExecTrace) :
    (noEv tr (.CompromisedSPK b spk) ∧ HNDLPremise_withoutSPK a b ikA ikB spk pqpk i tr) ↔
      HNDLPremise a b ikA ikB spk pqpk i tr := perm4

def HNDLPremise_withoutPQSPK (a b : Participant) (ikA ikB spk _pqpk : Bytes) (i : Nat) (tr : ExecTrace) : Prop :=
  afterEv tr i .BrokenDH ∧ noEv tr .BrokenKEM ∧ noEv tr (.CompromisedIK a ikA) ∧
  noEv tr (.CompromisedIK b ikB) ∧ noEv tr (.CompromisedSPK b spk)

theorem hndlPremise_withoutPQSPK_real (a b : Participant) (ikA ikB spk pqpk : Bytes) (i : Nat) (tr : ExecTrace) :
    (HNDLPremise_withoutPQSPK a b ikA ikB spk pqpk i tr ∧ noEv tr (.CompromisedPQSPK b pqpk)) ↔
      HNDLPremise a b ikA ikB spk pqpk i tr := perm5_last

abbrev HNDLResistance_withoutSSE : Prop := HNDLResistanceWith HNDLPremise (fun _ _ _ => False)
abbrev HNDLResistance_withoutDH : Prop := HNDLResistanceWith HNDLPremise_withoutDH SessionStateExposed
abbrev HNDLResistance_withoutKEM : Prop := HNDLResistanceWith HNDLPremise_withoutKEM SessionStateExposed
abbrev HNDLResistance_withoutIKA : Prop := HNDLResistanceWith HNDLPremise_withoutIKA SessionStateExposed
abbrev HNDLResistance_withoutIKB : Prop := HNDLResistanceWith HNDLPremise_withoutIKB SessionStateExposed
abbrev HNDLResistance_withoutSPK : Prop := HNDLResistanceWith HNDLPremise_withoutSPK SessionStateExposed
abbrev HNDLResistance_withoutPQSPK : Prop := HNDLResistanceWith HNDLPremise_withoutPQSPK SessionStateExposed

theorem not_HNDLResistance_withoutSSE : ¬ HNDLResistance_withoutSSE :=
  not_secSSE_of (hndlPremise_of_noCompromise trExpSpqrA_noCompromise _ _ _ _ _ _ 27)

theorem not_HNDLResistance_withoutDH : ¬ HNDLResistance_withoutDH :=
  not_secA_of witBrokenDHA_bundle fun w =>
    ⟨w.no_ev isBrokenKEM_imp, w.no_ev isCompIK_imp, w.no_ev isCompIK_imp,
     w.no_ev isCompSPK_imp, w.no_ev isCompPQ_imp⟩

theorem not_HNDLResistance_withoutKEM : ¬ HNDLResistance_withoutKEM :=
  not_secA_of (witT7C3 true) fun w =>
    ⟨logged_after_of_singleton (k := 31) (w.evIdx_eq isBrokenDH_imp) rfl (by decide),
     w.no_ev isCompIK_imp, w.no_ev isCompIK_imp, w.no_ev isCompSPK_imp, w.no_ev isCompPQ_imp⟩

theorem not_HNDLResistance_withoutIKA : ¬ HNDLResistance_withoutIKA :=
  not_secB_of witIKA_bundle fun w =>
    ⟨after_of_noEv (w.no_ev isBrokenDH_imp), w.no_ev isBrokenKEM_imp,
     w.no_ev (isCompIkOf_imp "bob"), w.no_ev isCompSPK_imp, w.no_ev isCompPQ_imp⟩

theorem not_HNDLResistance_withoutIKB : ¬ HNDLResistance_withoutIKB :=
  not_secA_of witIKB_bundle fun w =>
    ⟨after_of_noEv (w.no_ev isBrokenDH_imp), w.no_ev isBrokenKEM_imp,
     w.no_ev (isCompIkOf_imp "alice"), w.no_ev isCompSPK_imp, w.no_ev isCompPQ_imp⟩

theorem not_HNDLResistance_withoutSPK : ¬ HNDLResistance_withoutSPK :=
  not_secB_of witSPKB_bundle fun w =>
    ⟨after_of_noEv (w.no_ev isBrokenDH_imp), w.no_ev isBrokenKEM_imp,
     w.no_ev isCompIK_imp, w.no_ev isCompIK_imp, w.no_ev isCompPQ_imp⟩

theorem not_HNDLResistance_withoutPQSPK : ¬ HNDLResistance_withoutPQSPK :=
  not_secA_of (witT7C3 false) fun w =>
    ⟨logged_after_of_singleton (k := 31) (w.evIdx_eq isBrokenDH_imp) rfl (by decide),
     w.no_ev isBrokenKEM_imp, w.no_ev isCompIK_imp, w.no_ev isCompIK_imp, w.no_ev isCompSPK_imp⟩

end HNDLResistance

/-! ## Session Independence -/

section SessionIndependence

def SessionIndependenceQueryWith
    (P : Participant → Participant → Bytes → Bytes → Bytes → Bytes → Option Bytes → ExecTrace → Prop)
    (SSE : ExecTrace → HandshakeKeys → Bytes → Prop) (tr : ExecTrace) (Knows : Bytes → Prop) : Prop :=
  HandshakeSecrecyQueryWith (fun a b ikA ikB spk pqpk opk _ tr => P a b ikA ikB spk pqpk opk tr) SSE tr Knows

theorem sessionIndependenceQueryWith_real (tr : ExecTrace) (Knows : Bytes → Prop) :
    SessionIndependenceQueryWith SIPremise SessionStateExposed tr Knows ↔ SessionIndependenceQuery tr Knows :=
  handshakeSecrecyQueryWith_iff (fun a b ikA ikB spk pqpk opk _ tr => SIPremise a b ikA ikB spk pqpk opk tr) tr Knows

def SessionIndependenceWith
    (P : Participant → Participant → Bytes → Bytes → Bytes → Bytes → Option Bytes → ExecTrace → Prop)
    (SSE : ExecTrace → HandshakeKeys → Bytes → Prop) : Prop :=
  ∀ tr : ExecTrace, tr.Reachable reachability → SessionIndependenceQueryWith P SSE tr (fun t => t.AttackerKnows tr)

theorem sessionIndependenceWith_real :
    SessionIndependenceWith SIPremise SessionStateExposed ↔ SessionIndependence :=
  forall_congr' fun tr => imp_congr_right fun _ => sessionIndependenceQueryWith_real tr _

def SIPremiseSlots (c0 c1 c2 c3 c4 c5 c6 : Prop) : Prop := c0 ∧ c1 ∧ c2 ∧ c3 ∧ c4 ∧ c5 ∧ c6

theorem siPremiseSlots_real (a b : Participant) (ikA ikB spk pqpk : Bytes) (opk : Option Bytes) (tr : ExecTrace) :
    SIPremiseSlots (noEv tr (.CompromisedIK a ikA)) (noEv tr (.CompromisedIK b ikB))
      (noEv tr .BrokenDH) (noEv tr .BrokenKEM) (noSpk b spk tr) (noPq b pqpk tr) (noOpk b opk tr) ↔
      SIPremise a b ikA ikB spk pqpk opk tr := Iff.rfl

def SIPremise_withoutIKA (_a b : Participant) (_ikA ikB spk pqpk : Bytes) (opk : Option Bytes) (tr : ExecTrace) : Prop :=
  noEv tr (.CompromisedIK b ikB) ∧ noEv tr .BrokenDH ∧ noEv tr .BrokenKEM ∧
  noSpk b spk tr ∧ noPq b pqpk tr ∧ noOpk b opk tr

theorem siPremise_withoutIKA_real (a b : Participant) (ikA ikB spk pqpk : Bytes) (opk : Option Bytes) (tr : ExecTrace) :
    (noEv tr (.CompromisedIK a ikA) ∧ SIPremise_withoutIKA a b ikA ikB spk pqpk opk tr) ↔
      SIPremise a b ikA ikB spk pqpk opk tr := Iff.rfl

def SIPremise_withoutIKB (a b : Participant) (ikA _ikB spk pqpk : Bytes) (opk : Option Bytes) (tr : ExecTrace) : Prop :=
  noEv tr (.CompromisedIK a ikA) ∧ noEv tr .BrokenDH ∧ noEv tr .BrokenKEM ∧
  noSpk b spk tr ∧ noPq b pqpk tr ∧ noOpk b opk tr

theorem siPremise_withoutIKB_real (a b : Participant) (ikA ikB spk pqpk : Bytes) (opk : Option Bytes) (tr : ExecTrace) :
    (noEv tr (.CompromisedIK b ikB) ∧ SIPremise_withoutIKB a b ikA ikB spk pqpk opk tr) ↔
      SIPremise a b ikA ikB spk pqpk opk tr := perm1

def SIPremise_withoutDH (a b : Participant) (ikA ikB spk pqpk : Bytes) (opk : Option Bytes) (tr : ExecTrace) : Prop :=
  noEv tr (.CompromisedIK a ikA) ∧ noEv tr (.CompromisedIK b ikB) ∧ noEv tr .BrokenKEM ∧
  noSpk b spk tr ∧ noPq b pqpk tr ∧ noOpk b opk tr

theorem siPremise_withoutDH_real (a b : Participant) (ikA ikB spk pqpk : Bytes) (opk : Option Bytes) (tr : ExecTrace) :
    (noEv tr .BrokenDH ∧ SIPremise_withoutDH a b ikA ikB spk pqpk opk tr) ↔
      SIPremise a b ikA ikB spk pqpk opk tr := perm2

def SIPremise_withoutKEM (a b : Participant) (ikA ikB spk pqpk : Bytes) (opk : Option Bytes) (tr : ExecTrace) : Prop :=
  noEv tr (.CompromisedIK a ikA) ∧ noEv tr (.CompromisedIK b ikB) ∧ noEv tr .BrokenDH ∧
  noSpk b spk tr ∧ noPq b pqpk tr ∧ noOpk b opk tr

theorem siPremise_withoutKEM_real (a b : Participant) (ikA ikB spk pqpk : Bytes) (opk : Option Bytes) (tr : ExecTrace) :
    (noEv tr .BrokenKEM ∧ SIPremise_withoutKEM a b ikA ikB spk pqpk opk tr) ↔
      SIPremise a b ikA ikB spk pqpk opk tr := perm3

def SIPremise_withoutSPK (a b : Participant) (ikA ikB _spk pqpk : Bytes) (opk : Option Bytes) (tr : ExecTrace) : Prop :=
  noEv tr (.CompromisedIK a ikA) ∧ noEv tr (.CompromisedIK b ikB) ∧ noEv tr .BrokenDH ∧
  noEv tr .BrokenKEM ∧ noPq b pqpk tr ∧ noOpk b opk tr

theorem siPremise_withoutSPK_real (a b : Participant) (ikA ikB spk pqpk : Bytes) (opk : Option Bytes) (tr : ExecTrace) :
    (noSpk b spk tr ∧ SIPremise_withoutSPK a b ikA ikB spk pqpk opk tr) ↔
      SIPremise a b ikA ikB spk pqpk opk tr := perm4

def SIPremise_withoutPQSPK (a b : Participant) (ikA ikB spk _pqpk : Bytes) (opk : Option Bytes) (tr : ExecTrace) : Prop :=
  noEv tr (.CompromisedIK a ikA) ∧ noEv tr (.CompromisedIK b ikB) ∧ noEv tr .BrokenDH ∧
  noEv tr .BrokenKEM ∧ noSpk b spk tr ∧ noOpk b opk tr

theorem siPremise_withoutPQSPK_real (a b : Participant) (ikA ikB spk pqpk : Bytes) (opk : Option Bytes) (tr : ExecTrace) :
    (noPq b pqpk tr ∧ SIPremise_withoutPQSPK a b ikA ikB spk pqpk opk tr) ↔
      SIPremise a b ikA ikB spk pqpk opk tr := perm5

def SIPremise_withoutOPK (a b : Participant) (ikA ikB spk pqpk : Bytes) (_opk : Option Bytes) (tr : ExecTrace) : Prop :=
  noEv tr (.CompromisedIK a ikA) ∧ noEv tr (.CompromisedIK b ikB) ∧ noEv tr .BrokenDH ∧
  noEv tr .BrokenKEM ∧ noSpk b spk tr ∧ noPq b pqpk tr

theorem siPremise_withoutOPK_real (a b : Participant) (ikA ikB spk pqpk : Bytes) (opk : Option Bytes) (tr : ExecTrace) :
    (SIPremise_withoutOPK a b ikA ikB spk pqpk opk tr ∧ noOpk b opk tr) ↔
      SIPremise a b ikA ikB spk pqpk opk tr := perm6_last

abbrev SessionIndependence_withoutSSE : Prop := SessionIndependenceWith SIPremise (fun _ _ _ => False)
abbrev SessionIndependence_withoutIKA : Prop := SessionIndependenceWith SIPremise_withoutIKA SessionStateExposed
abbrev SessionIndependence_withoutIKB : Prop := SessionIndependenceWith SIPremise_withoutIKB SessionStateExposed
abbrev SessionIndependence_withoutDH : Prop := SessionIndependenceWith SIPremise_withoutDH SessionStateExposed
abbrev SessionIndependence_withoutKEM : Prop := SessionIndependenceWith SIPremise_withoutKEM SessionStateExposed
abbrev SessionIndependence_withoutSPK : Prop := SessionIndependenceWith SIPremise_withoutSPK SessionStateExposed
abbrev SessionIndependence_withoutPQSPK : Prop := SessionIndependenceWith SIPremise_withoutPQSPK SessionStateExposed
abbrev SessionIndependence_withoutOPK : Prop := SessionIndependenceWith SIPremise_withoutOPK SessionStateExposed

private theorem sessionIndependence_of_core
    {P : Participant → Participant → Bytes → Bytes → Bytes → Bytes → Option Bytes → ExecTrace → Prop}
    (h7 : AliceInitiatorSecrecy) (h9 : BobResponderSecrecy)
    (hCore : ∀ a b ikA ikB spk pqpk opk tr, P a b ikA ikB spk pqpk opk tr →
      noEv tr (.CompromisedIK a ikA) ∧ noEv tr (.CompromisedIK b ikB) ∧ noEv tr .BrokenDH ∧ noSpk b spk tr) :
    SessionIndependenceWith P SessionStateExposed := fun tr hR =>
  ⟨fun a b ikA ikB spk pqpk opk ek ct keys i hAlice hP k hk hNoSSE hK =>
    let ⟨_, hIKB, hDH, _⟩ := hCore a b ikA ikB spk pqpk opk tr hP
    match h7 tr hR a b ikA ikB spk pqpk opk ek ct keys i hAlice k hk hK with
    | .inl (.inl ⟨j, hj, _⟩) => hIKB ⟨j, hj⟩
    | .inl (.inr ⟨j, hj, _⟩) => hDH ⟨j, hj⟩
    | .inr hSSE => hNoSSE hSSE,
   fun b a ikB ikA spk pqpk opk ek ct keys i hBob hP k hk hNoSSE hK =>
    let ⟨hIKA, hIKB, hDH, hSPK⟩ := hCore a b ikA ikB spk pqpk opk tr hP
    match h9 tr hR b a ikB ikA spk pqpk opk ek ct keys i hBob k hk hK with
    | .inl (.inl (.inl ⟨j, hj, _⟩)) => hIKA ⟨j, hj⟩
    | .inl (.inl (.inr (.inl ⟨j, hj, _⟩))) => hSPK spk ⟨j, hj⟩ rfl
    | .inl (.inl (.inr (.inr ⟨j, hj, _⟩))) => hDH ⟨j, hj⟩
    | .inl (.inr (.inl ⟨hIkb, _⟩)) => hIKB hIkb
    | .inl (.inr (.inr ⟨hDh, _⟩)) => hDH hDh
    | .inr hSSE => hNoSSE hSSE⟩

theorem not_SessionIndependence_withoutSSE : ¬ SessionIndependence_withoutSSE :=
  not_secSSE_of (siPremise_of_noCompromise trExpSpqrA_noCompromise _ _ _ _ _ _ none)

theorem not_SessionIndependence_withoutIKA : ¬ SessionIndependence_withoutIKA :=
  not_secB_of witIKA_bundle fun w =>
    ⟨w.no_ev (isCompIkOf_imp "bob"), w.no_ev isBrokenDH_imp, w.no_ev isBrokenKEM_imp,
     fun _ hs => absurd hs (w.no_ev isCompSPK_imp), fun _ hq => absurd hq (w.no_ev isCompPQ_imp),
     fun _ ho => absurd ho (w.no_ev isCompOPK_imp)⟩

theorem not_SessionIndependence_withoutIKB : ¬ SessionIndependence_withoutIKB :=
  not_secA_of witIKB_bundle fun w =>
    ⟨w.no_ev (isCompIkOf_imp "alice"), w.no_ev isBrokenDH_imp, w.no_ev isBrokenKEM_imp,
     fun _ hs => absurd hs (w.no_ev isCompSPK_imp), fun _ hq => absurd hq (w.no_ev isCompPQ_imp),
     fun _ ho => absurd ho (w.no_ev isCompOPK_imp)⟩

theorem not_SessionIndependence_withoutDH : ¬ SessionIndependence_withoutDH :=
  not_secA_of witBrokenDHA_bundle fun w =>
    ⟨w.no_ev isCompIK_imp, w.no_ev isCompIK_imp, w.no_ev isBrokenKEM_imp,
     fun _ hs => absurd hs (w.no_ev isCompSPK_imp), fun _ hq => absurd hq (w.no_ev isCompPQ_imp),
     fun _ ho => absurd ho (w.no_ev isCompOPK_imp)⟩

theorem sessionIndependence_withoutKEM_of_real (h7 : AliceInitiatorSecrecy) (h9 : BobResponderSecrecy) :
    SessionIndependence_withoutKEM :=
  sessionIndependence_of_core h7 h9 fun _ _ _ _ _ _ _ _ ⟨hA, hB, hD, hS, _⟩ => ⟨hA, hB, hD, hS⟩

theorem not_SessionIndependence_withoutSPK : ¬ SessionIndependence_withoutSPK :=
  not_secB_of witSPKB_bundle fun w =>
    ⟨w.no_ev isCompIK_imp, w.no_ev isCompIK_imp, w.no_ev isBrokenDH_imp, w.no_ev isBrokenKEM_imp,
     fun _ hq => absurd hq (w.no_ev isCompPQ_imp), fun _ ho => absurd ho (w.no_ev isCompOPK_imp)⟩

theorem sessionIndependence_withoutPQSPK_of_real (h7 : AliceInitiatorSecrecy) (h9 : BobResponderSecrecy) :
    SessionIndependence_withoutPQSPK :=
  sessionIndependence_of_core h7 h9 fun _ _ _ _ _ _ _ _ ⟨hA, hB, hD, _, hS, _⟩ => ⟨hA, hB, hD, hS⟩

theorem sessionIndependence_withoutOPK_of_real (h7 : AliceInitiatorSecrecy) (h9 : BobResponderSecrecy) :
    SessionIndependence_withoutOPK :=
  sessionIndependence_of_core h7 h9 fun _ _ _ _ _ _ _ _ ⟨hA, hB, hD, _, hS, _⟩ => ⟨hA, hB, hD, hS⟩

end SessionIndependence

/-! ## Peer Authentication -/

section PeerAuthentication

def PeerAuthenticationQueryWith (P1 P2 P3 : Participant → Participant → Bytes → Bytes → Nat → ExecTrace → Prop)
    (tr : ExecTrace) : Prop :=
  ∀ b a ikB ikA spk pqpk opk ek ct keys i,
    tr.EventLoggedAt (PQXDHEvent.BobDone b a ikB ikA spk pqpk opk ek ct keys) i →
    P1 b a ikA spk i tr → P2 b a ikA spk i tr → P3 b a ikA spk i tr →
    ResponderSessionAgreement a spk pqpk opk i tr

theorem peerAuthenticationQueryWith_real (tr : ExecTrace) : PeerAuthenticationQueryWith
      (fun _ a ikA _ i tr => ¬ LoggedBefore (PQXDHEvent.CompromisedIK a ikA) i tr)
      (fun b _ _ spk i tr => ¬ LoggedBefore (PQXDHEvent.CompromisedSPK b spk) i tr)
      (fun _ _ _ _ i tr => ¬ LoggedBefore PQXDHEvent.BrokenDH i tr) tr ↔ PeerAuthenticationQuery tr :=
  ⟨fun h b a ikB ikA spk pqpk opk ek ct keys i hBob hNo =>
    h b a ikB ikA spk pqpk opk ek ct keys i hBob (fun h1 => hNo (.inl h1))
      (fun h2 => hNo (.inr (.inl h2))) (fun h3 => hNo (.inr (.inr h3))),
   fun h b a ikB ikA spk pqpk opk ek ct keys i hBob h1 h2 h3 =>
    h b a ikB ikA spk pqpk opk ek ct keys i hBob (fun hc => hc.elim h1 fun hc => hc.elim h2 h3)⟩

def PeerAuthenticationWith (Q : ExecTrace → Prop) : Prop := ∀ tr : ExecTrace, tr.Reachable reachability → Q tr
theorem peerAuthenticationWith_real : PeerAuthenticationWith PeerAuthenticationQuery ↔ PeerAuthentication := Iff.rfl

def PeerAuthenticationQuery_withoutIKA (tr : ExecTrace) : Prop :=
  ∀ b a ikB ikA spk pqpk opk ek ct keys i,
    tr.EventLoggedAt (PQXDHEvent.BobDone b a ikB ikA spk pqpk opk ek ct keys) i →
    ¬ LoggedBefore (PQXDHEvent.CompromisedSPK b spk) i tr → ¬ LoggedBefore PQXDHEvent.BrokenDH i tr →
    ResponderSessionAgreement a spk pqpk opk i tr

def PeerAuthenticationQuery_withoutSPK (tr : ExecTrace) : Prop :=
  ∀ b a ikB ikA spk pqpk opk ek ct keys i,
    tr.EventLoggedAt (PQXDHEvent.BobDone b a ikB ikA spk pqpk opk ek ct keys) i →
    ¬ LoggedBefore (PQXDHEvent.CompromisedIK a ikA) i tr → ¬ LoggedBefore PQXDHEvent.BrokenDH i tr →
    ResponderSessionAgreement a spk pqpk opk i tr

def PeerAuthenticationQuery_withoutDH (tr : ExecTrace) : Prop :=
  ∀ b a ikB ikA spk pqpk opk ek ct keys i,
    tr.EventLoggedAt (PQXDHEvent.BobDone b a ikB ikA spk pqpk opk ek ct keys) i →
    ¬ LoggedBefore (PQXDHEvent.CompromisedIK a ikA) i tr →
    ¬ LoggedBefore (PQXDHEvent.CompromisedSPK b spk) i tr →
    ResponderSessionAgreement a spk pqpk opk i tr

theorem peerAuthenticationQuery_withoutIKA_iff (tr : ExecTrace) : PeerAuthenticationQuery_withoutIKA tr ↔
      PeerAuthenticationQueryWith (fun _ _ _ _ _ _ => True)
        (fun b _ _ spk i tr => ¬ LoggedBefore (PQXDHEvent.CompromisedSPK b spk) i tr)
        (fun _ _ _ _ i tr => ¬ LoggedBefore PQXDHEvent.BrokenDH i tr) tr := by
  unfold PeerAuthenticationQuery_withoutIKA PeerAuthenticationQueryWith; simp

theorem peerAuthenticationQuery_withoutSPK_iff (tr : ExecTrace) : PeerAuthenticationQuery_withoutSPK tr ↔
      PeerAuthenticationQueryWith (fun _ a ikA _ i tr => ¬ LoggedBefore (PQXDHEvent.CompromisedIK a ikA) i tr)
        (fun _ _ _ _ _ _ => True) (fun _ _ _ _ i tr => ¬ LoggedBefore PQXDHEvent.BrokenDH i tr) tr := by
  unfold PeerAuthenticationQuery_withoutSPK PeerAuthenticationQueryWith; simp

theorem peerAuthenticationQuery_withoutDH_iff (tr : ExecTrace) : PeerAuthenticationQuery_withoutDH tr ↔
      PeerAuthenticationQueryWith (fun _ a ikA _ i tr => ¬ LoggedBefore (PQXDHEvent.CompromisedIK a ikA) i tr)
        (fun b _ _ spk i tr => ¬ LoggedBefore (PQXDHEvent.CompromisedSPK b spk) i tr)
        (fun _ _ _ _ _ _ => True) tr := by
  unfold PeerAuthenticationQuery_withoutDH PeerAuthenticationQueryWith; simp

abbrev PeerAuthentication_withoutIKA : Prop := PeerAuthenticationWith PeerAuthenticationQuery_withoutIKA
abbrev PeerAuthentication_withoutSPK : Prop := PeerAuthenticationWith PeerAuthenticationQuery_withoutSPK
abbrev PeerAuthentication_withoutDH : Prop := PeerAuthenticationWith PeerAuthenticationQuery_withoutDH

theorem not_PeerAuthentication_withoutIKA : ¬ PeerAuthentication_withoutIKA := fun h =>
  let ⟨w, hEv, _, hNoA⟩ := witIKA_bundle
  no_thm8Agreement_of_no_aliceDone hNoA (h trIKA w.reach _ _ _ _ _ _ _ _ _ _ _ hEv
    (fun ⟨_, hj, _⟩ => absurd ⟨_, hj⟩ (w.no_ev isCompSPK_imp))
    (fun ⟨_, hj, _⟩ => absurd ⟨_, hj⟩ (w.no_ev isBrokenDH_imp)))

theorem not_PeerAuthentication_withoutSPK : ¬ PeerAuthentication_withoutSPK := fun h =>
  let ⟨w, hEv, _, hNoA⟩ := witSPKB_bundle
  no_thm8Agreement_of_no_aliceDone hNoA (h trSPKB w.reach _ _ _ _ _ _ _ _ _ _ _ hEv
    (fun ⟨_, hj, _⟩ => absurd ⟨_, hj⟩ (w.no_ev isCompIK_imp))
    (fun ⟨_, hj, _⟩ => absurd ⟨_, hj⟩ (w.no_ev isBrokenDH_imp)))

theorem not_PeerAuthentication_withoutDH : ¬ PeerAuthentication_withoutDH := fun h =>
  let ⟨w, hEv, _, hNoA⟩ := witBrokenDHB_bundle
  no_thm8Agreement_of_no_aliceDone hNoA (h trBrokenDHB w.reach _ _ _ _ _ _ _ _ _ _ _ hEv
    (fun ⟨_, hj, _⟩ => absurd ⟨_, hj⟩ (w.no_ev isCompIK_imp))
    (fun ⟨_, hj, _⟩ => absurd ⟨_, hj⟩ (w.no_ev isCompSPK_imp)))

end PeerAuthentication

/-! ## Key-Compromise-Impersonation Resistance -/

section KCIResistance

def KCIQueryWith (P1 : Participant → Bytes → ExecTrace → Prop)
    (P2 : Participant → Participant → Bytes → Bytes → Nat → ExecTrace → Prop) (tr : ExecTrace) : Prop :=
  ∀ b a ikB ikA spk pqpk opk ek ct keys i,
    tr.EventLoggedAt (PQXDHEvent.BobDone b a ikB ikA spk pqpk opk ek ct keys) i →
    P1 b ikB tr → P2 b a ikA spk i tr → ResponderSessionAgreement a spk pqpk opk i tr

theorem kciQueryWith_real (tr : ExecTrace) : KCIQueryWith
      (fun b ikB tr => tr.EventLogged (PQXDHEvent.CompromisedIK b ikB))
      (fun b a ikA spk i tr => ¬ HandshakeAuthWasCompromised b a ikA spk i tr) tr ↔ KCIQuery tr := Iff.rfl

def KCIResistanceWith (Q : ExecTrace → Prop) : Prop := ∀ tr : ExecTrace, tr.Reachable reachability → Q tr
theorem kciResistanceWith_real : KCIResistanceWith KCIQuery ↔ KCIResistance := Iff.rfl

def KCIQuery_withoutExcuse (tr : ExecTrace) : Prop :=
  ∀ b a ikB ikA spk pqpk opk ek ct keys i,
    tr.EventLoggedAt (PQXDHEvent.BobDone b a ikB ikA spk pqpk opk ek ct keys) i →
    tr.EventLogged (PQXDHEvent.CompromisedIK b ikB) → ResponderSessionAgreement a spk pqpk opk i tr

def KCIQuery_withoutIK (tr : ExecTrace) : Prop :=
  ∀ b a ikB ikA spk pqpk opk ek ct keys i,
    tr.EventLoggedAt (PQXDHEvent.BobDone b a ikB ikA spk pqpk opk ek ct keys) i →
    ¬ HandshakeAuthWasCompromised b a ikA spk i tr → ResponderSessionAgreement a spk pqpk opk i tr

theorem kciQuery_withoutExcuse_iff (tr : ExecTrace) : KCIQuery_withoutExcuse tr ↔ KCIQueryWith
      (fun b ikB tr => tr.EventLogged (PQXDHEvent.CompromisedIK b ikB)) (fun _ _ _ _ _ _ => True) tr := by
  unfold KCIQuery_withoutExcuse KCIQueryWith; simp

theorem kciQuery_withoutIK_iff (tr : ExecTrace) : KCIQuery_withoutIK tr ↔ KCIQueryWith
      (fun _ _ _ => True) (fun b a ikA spk i tr => ¬ HandshakeAuthWasCompromised b a ikA spk i tr) tr := by
  unfold KCIQuery_withoutIK KCIQueryWith; simp

abbrev KCIResistance_withoutExcuse : Prop := KCIResistanceWith KCIQuery_withoutExcuse
abbrev KCIResistance_withoutIK : Prop := KCIResistanceWith KCIQuery_withoutIK

theorem not_KCIResistance_withoutExcuse : ¬ KCIResistance_withoutExcuse := fun h => by
  let trKCI := compIkTr trIKA "bob" advIkB
  have hle : trIKA ≤ trKCI := by dsimp only [trKCI, compIkTr]; dy_le
  have hReach : trKCI.Reachable reachability :=
    compIkTr_reach (idx := 9) witIKA_bundle.1.reach (at?_mono (by
      dsimp only [trIKA, forgedBobStartTr, bobFinishTr, trIKA_pre, forgedPreKeyPrefix,
        forgedPreKeyStage2, compIkTr, advSetup]; dy_le) t4_facts.2.2.2.1)
  have hNoA : evIdx trKCI isAliceDoneAny = [] := by
    change evIdxOf PQXDHEvent _ _ = _; dsimp only [trKCI, compIkTr]; dy_ev_peel
    exact witIKA_bundle.2.2.2
  exact no_thm8Agreement_of_no_aliceDone hNoA (h trKCI hReach _ _ _ _ _ _ _ _ _ _ _
    (eventLoggedAt_mono hle witIKA_bundle.2.1) ⟨trIKA.length, append2_ev_at trIKA _ _ rfl⟩)

theorem kciResistance_withoutIK_of_real (h8 : Authentication) : KCIResistance_withoutIK :=
  fun tr hR b a ikB ikA spk pqpk opk ek ct keys i hBob hNoExc =>
    (h8 tr hR b a ikB ikA spk pqpk opk ek ct keys i hBob).elim id fun hExc => (hNoExc hExc).elim

end KCIResistance

end Symbolic.Proofs.Tests.Model.ExplanationTightness.Scope
