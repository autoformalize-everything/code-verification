/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Specifications.Security.Model
import Symbolic.Proofs.Tests.Shared.ExplanationTightness.CompromisedTraces
import Symbolic.Proofs.Tests.Shared.ExplanationTightness.HandshakeTraces

public section

set_option autoImplicit false

/-!
# Tightness of `SessionStateExposed` in Handshake Secrecy

Mutant analysis of `SessionStateExposed` in `AliceInitiatorSecrecy` and `BobResponderSecrecy`
over reachable traces of the composed model. Omitting `SessionStateExposed`, omitting the
`ExposedSpqr` or `ExposedCKr` disjuncts, omitting either branch of `HandshakeKeysAt`, or
restricting the session witness to the queried handshake index `j = i` falsifies both secrecy
properties, whereas the `ExposedCKs` and `ExposedRK` disjuncts are unreachable on handshake-initial
keys and hence equivalent to the full specification.
-/

namespace Symbolic.Proofs.Tests.Model.ExplanationTightness.Handshake

open Symbolic.Proofs.Tests.Shared.Composed.HonestSession (ikA ikB keys1)
open Symbolic.Proofs.Tests.Shared.ExplanationTightness.CompromisedTraces (
  exposedCKs_handshakeCk_dead_shared exposedRK_handshakeRk_dead_shared)
open Symbolic.Proofs.Tests.Shared.ExplanationTightness.HandshakeTraces (ExpT8Wit hs_mem
  not_thm7Excuse_of_noCompromise not_thm9Excuse_of_noCompromise trExpCkrA trExpCkrA_wit trExpSpqrA
  trExpSpqrA_wit trExpSpqrB trExpSpqrB_wit)
open DY DY.DiffieHellman DY.PQKem DY.Libsignal DY.Libsignal.Composed DY.Libsignal.Composed.Security
open DY.Libsignal.PQXDH (PQXDHEvent HandshakeKeys IsHandshakeBlock HandshakeKeysAt
  SessionStateExposed AliceHandshakeWasCompromised BobHandshakeWasCompromised
  AliceInitiatorSecrecyQuery BobResponderSecrecyQuery)
open DY.Libsignal.TripleRatchet (SessionInfo TREvent)

abbrev pqrExp (tr : ExecTrace) (s : SessionInfo) (keys : HandshakeKeys) (k : Bytes) : Prop :=
  k = keys.pqr ∧ ∃ sp r, tr.EventLogged (TREvent.ExposedSpqr s sp r)
abbrev ckrExp (tr : ExecTrace) (s : SessionInfo) (keys : HandshakeKeys) (k : Bytes) : Prop :=
  k = keys.ck ∧ ∃ n r, tr.EventLogged (TREvent.ExposedCKr s keys.ck n r)
abbrev cksExp (tr : ExecTrace) (s : SessionInfo) (keys : HandshakeKeys) (k : Bytes) : Prop :=
  k = keys.ck ∧ ∃ n r, tr.EventLogged (TREvent.ExposedCKs s keys.ck n r)
abbrev rkExp (tr : ExecTrace) (s : SessionInfo) (keys : HandshakeKeys) (k : Bytes) : Prop :=
  k = keys.rk ∧ ∃ r, tr.EventLogged (TREvent.ExposedRK s keys.rk r)
abbrev allExp (tr : ExecTrace) (s : SessionInfo) (keys : HandshakeKeys) (k : Bytes) : Prop :=
  pqrExp tr s keys k ∨ ckrExp tr s keys k ∨ cksExp tr s keys k ∨ rkExp tr s keys k

/-! ## Parameterized Secrecy Predicates -/

/-- `AliceInitiatorSecrecyQuery` parameterized by the session-exposure predicate `SSE`. -/
def ResponderSecrecyQueryWith (SSE : ExecTrace → HandshakeKeys → Bytes → Prop)
    (tr : ExecTrace) (Knows : Bytes → Prop) : Prop :=
  ∀ a b ikA ikB spk pqpk opk ek ct keys i,
    tr.EventLoggedAt (PQXDHEvent.AliceDone a b ikA ikB spk pqpk opk ek ct keys) i →
    ∀ k, IsHandshakeBlock keys k → Knows k →
    AliceHandshakeWasCompromised b ikB spk pqpk i tr ∨ SSE tr keys k

/-- `BobResponderSecrecyQuery` parameterized by the session-exposure predicate `SSE`. -/
def InitiatorSecrecyQueryWith (SSE : ExecTrace → HandshakeKeys → Bytes → Prop)
    (tr : ExecTrace) (Knows : Bytes → Prop) : Prop :=
  ∀ b a ikB ikA spk pqpk opk ek ct keys i,
    tr.EventLoggedAt (PQXDHEvent.BobDone b a ikB ikA spk pqpk opk ek ct keys) i →
    ∀ k, IsHandshakeBlock keys k → Knows k →
    BobHandshakeWasCompromised b a ikB ikA spk pqpk opk i tr ∨ SSE tr keys k

theorem responderSecrecyQueryWith_real (tr : ExecTrace) (Knows : Bytes → Prop) :
    ResponderSecrecyQueryWith SessionStateExposed tr Knows ↔ AliceInitiatorSecrecyQuery tr Knows := Iff.rfl

theorem initiatorSecrecyQueryWith_real (tr : ExecTrace) (Knows : Bytes → Prop) :
    InitiatorSecrecyQueryWith SessionStateExposed tr Knows ↔ BobResponderSecrecyQuery tr Knows := Iff.rfl

def ResponderSecrecyWith (SSE : ExecTrace → HandshakeKeys → Bytes → Prop) : Prop :=
  ∀ tr : ExecTrace, tr.Reachable reachability →
    ResponderSecrecyQueryWith SSE tr (fun t => t.AttackerKnows tr)

def InitiatorSecrecyWith (SSE : ExecTrace → HandshakeKeys → Bytes → Prop) : Prop :=
  ∀ tr : ExecTrace, tr.Reachable reachability →
    InitiatorSecrecyQueryWith SSE tr (fun t => t.AttackerKnows tr)

theorem responderSecrecyWith_real : ResponderSecrecyWith SessionStateExposed ↔ AliceInitiatorSecrecy := Iff.rfl
theorem initiatorSecrecyWith_real : InitiatorSecrecyWith SessionStateExposed ↔ BobResponderSecrecy := Iff.rfl

theorem ResponderSecrecyWith.mono {SSE SSE' : ExecTrace → HandshakeKeys → Bytes → Prop}
    (h : ∀ tr : ExecTrace, tr.Reachable reachability → ∀ keys k, SSE tr keys k → SSE' tr keys k)
    (hS : ResponderSecrecyWith SSE) : ResponderSecrecyWith SSE' :=
  fun tr hR a b ikA ikB spk pqpk opk ek ct keys i hEv k hk hK =>
    (hS tr hR a b ikA ikB spk pqpk opk ek ct keys i hEv k hk hK).elim .inl (.inr ∘ h tr hR keys k)

theorem InitiatorSecrecyWith.mono {SSE SSE' : ExecTrace → HandshakeKeys → Bytes → Prop}
    (h : ∀ tr : ExecTrace, tr.Reachable reachability → ∀ keys k, SSE tr keys k → SSE' tr keys k)
    (hS : InitiatorSecrecyWith SSE) : InitiatorSecrecyWith SSE' :=
  fun tr hR b a ikB ikA spk pqpk opk ek ct keys i hEv k hk hK =>
    (hS tr hR b a ikB ikA spk pqpk opk ek ct keys i hEv k hk hK).elim .inl (.inr ∘ h tr hR keys k)

/-! ## Exposure-Event Disjunct Mutants -/

abbrev SseOf (P : ExecTrace → SessionInfo → HandshakeKeys → Bytes → Prop)
    (tr : ExecTrace) (keys : HandshakeKeys) (k : Bytes) : Prop :=
  ∃ s j, tr.EventLogged (ComposedEvent.HandshakeSession s j) ∧ HandshakeKeysAt tr j keys ∧ P tr s keys k

private theorem sse_split_iff {Q R : ExecTrace → SessionInfo → HandshakeKeys → Bytes → Prop}
    (h : ∀ tr s keys k, allExp tr s keys k ↔ Q tr s keys k ∨ R tr s keys k)
    (tr : ExecTrace) (keys : HandshakeKeys) (k : Bytes) :
    SessionStateExposed tr keys k ↔ SseOf Q tr keys k ∨ SseOf R tr keys k :=
  ⟨fun ⟨s, j, hS, hK, hp⟩ => ((h tr s keys k).mp hp).elim
    (fun hq => .inl ⟨s, j, hS, hK, hq⟩) (fun hr => .inr ⟨s, j, hS, hK, hr⟩),
   fun hr => hr.elim (fun ⟨s, j, hS, hK, hq⟩ => ⟨s, j, hS, hK, (h tr s keys k).mpr (.inl hq)⟩)
     (fun ⟨s, j, hS, hK, hr⟩ => ⟨s, j, hS, hK, (h tr s keys k).mpr (.inr hr)⟩)⟩

/-- `SessionStateExposed` omitting the `ExposedSpqr` disjunct. -/
def SessionStateExposed_withoutPqr (tr : ExecTrace) (keys : HandshakeKeys) (k : Bytes) : Prop :=
  SseOf (fun tr s keys k => ckrExp tr s keys k ∨ cksExp tr s keys k ∨ rkExp tr s keys k) tr keys k

theorem sessionStateExposed_withoutPqr_iff (tr : ExecTrace) (keys : HandshakeKeys) (k : Bytes) :
    SessionStateExposed tr keys k ↔
      SseOf pqrExp tr keys k ∨ SessionStateExposed_withoutPqr tr keys k :=
  sse_split_iff (fun _ _ _ _ => Iff.rfl) tr keys k

/-- `SessionStateExposed` omitting the `ExposedCKr` disjunct. -/
def SessionStateExposed_withoutCkr (tr : ExecTrace) (keys : HandshakeKeys) (k : Bytes) : Prop :=
  SseOf (fun tr s keys k => pqrExp tr s keys k ∨ cksExp tr s keys k ∨ rkExp tr s keys k) tr keys k

theorem sessionStateExposed_withoutCkr_iff (tr : ExecTrace) (keys : HandshakeKeys) (k : Bytes) :
    SessionStateExposed tr keys k ↔
      SseOf ckrExp tr keys k ∨ SessionStateExposed_withoutCkr tr keys k := by
  unfold SessionStateExposed_withoutCkr; refine sse_split_iff (fun _ _ _ _ => ?_) tr keys k
  exact ⟨fun | .inl h => .inr (.inl h) | .inr (.inl h) => .inl h | .inr (.inr h) => .inr (.inr h),
    fun | .inl h => .inr (.inl h) | .inr (.inl h) => .inl h | .inr (.inr h) => .inr (.inr h)⟩

/-- `SessionStateExposed` omitting the `ExposedCKs` disjunct. -/
def SessionStateExposed_withoutCks (tr : ExecTrace) (keys : HandshakeKeys) (k : Bytes) : Prop :=
  SseOf (fun tr s keys k => pqrExp tr s keys k ∨ ckrExp tr s keys k ∨ rkExp tr s keys k) tr keys k

theorem sessionStateExposed_withoutCks_iff_real (tr : ExecTrace) (keys : HandshakeKeys) (k : Bytes) :
    SessionStateExposed tr keys k ↔
      SseOf cksExp tr keys k ∨ SessionStateExposed_withoutCks tr keys k := by
  unfold SessionStateExposed_withoutCks; refine sse_split_iff (fun _ _ _ _ => ?_) tr keys k
  exact ⟨fun | .inl h => .inr (.inl h) | .inr (.inl h) => .inr (.inr (.inl h))
             | .inr (.inr (.inl h)) => .inl h | .inr (.inr (.inr h)) => .inr (.inr (.inr h)),
         fun | .inl h => .inr (.inr (.inl h)) | .inr (.inl h) => .inl h
             | .inr (.inr (.inl h)) => .inr (.inl h) | .inr (.inr (.inr h)) => .inr (.inr (.inr h))⟩

/-- `SessionStateExposed` omitting the `ExposedRK` disjunct. -/
def SessionStateExposed_withoutRk (tr : ExecTrace) (keys : HandshakeKeys) (k : Bytes) : Prop :=
  SseOf (fun tr s keys k => pqrExp tr s keys k ∨ ckrExp tr s keys k ∨ cksExp tr s keys k) tr keys k

theorem sessionStateExposed_withoutRk_iff_real (tr : ExecTrace) (keys : HandshakeKeys) (k : Bytes) :
    SessionStateExposed tr keys k ↔
      SseOf rkExp tr keys k ∨ SessionStateExposed_withoutRk tr keys k := by
  unfold SessionStateExposed_withoutRk; refine sse_split_iff (fun _ _ _ _ => ?_) tr keys k
  exact ⟨fun | .inl h => .inr (.inl h) | .inr (.inl h) => .inr (.inr (.inl h))
             | .inr (.inr (.inl h)) => .inr (.inr (.inr h)) | .inr (.inr (.inr h)) => .inl h,
         fun | .inl h => .inr (.inr (.inr h)) | .inr (.inl h) => .inl h
             | .inr (.inr (.inl h)) => .inr (.inl h) | .inr (.inr (.inr h)) => .inr (.inr (.inl h))⟩

abbrev ResponderSecrecy_withoutPqr : Prop := ResponderSecrecyWith SessionStateExposed_withoutPqr
abbrev ResponderSecrecy_withoutCkr : Prop := ResponderSecrecyWith SessionStateExposed_withoutCkr
abbrev ResponderSecrecy_withoutCks : Prop := ResponderSecrecyWith SessionStateExposed_withoutCks
abbrev ResponderSecrecy_withoutRk : Prop := ResponderSecrecyWith SessionStateExposed_withoutRk
abbrev InitiatorSecrecy_withoutPqr : Prop := InitiatorSecrecyWith SessionStateExposed_withoutPqr
abbrev InitiatorSecrecy_withoutCkr : Prop := InitiatorSecrecyWith SessionStateExposed_withoutCkr
abbrev InitiatorSecrecy_withoutCks : Prop := InitiatorSecrecyWith SessionStateExposed_withoutCks
abbrev InitiatorSecrecy_withoutRk : Prop := InitiatorSecrecyWith SessionStateExposed_withoutRk

/-! ## Refutation of `ExposedSpqr` and `ExposedCKr` Omissions -/

private theorem not_resp_of {SSE : ExecTrace → HandshakeKeys → Bytes → Prop} {tr : ExecTrace}
    {ev₀ : TREvent} {k : Bytes} (w : ExpT8Wit tr ev₀ k) (hB : IsHandshakeBlock keys1 k)
    (hNS : ¬ SSE tr keys1 k) : ¬ ResponderSecrecyWith SSE := fun h =>
  (h tr w.reach _ _ _ _ _ _ _ _ _ _ _ w.aliceDone k hB w.knows).elim
    (not_thm7Excuse_of_noCompromise w.noComp) hNS

private theorem not_init_of {SSE : ExecTrace → HandshakeKeys → Bytes → Prop} {tr : ExecTrace}
    {ev₀ : TREvent} {k : Bytes} (w : ExpT8Wit tr ev₀ k) (hB : IsHandshakeBlock keys1 k)
    (hNS : ¬ SSE tr keys1 k) : ¬ InitiatorSecrecyWith SSE := fun h =>
  (h tr w.reach _ _ _ _ _ _ _ _ _ _ _ w.bobDone k hB w.knows).elim
    (not_thm9Excuse_of_noCompromise w.noComp) hNS

private theorem trExpSpqrA_not_sse_withoutPqr : ¬ SessionStateExposed_withoutPqr trExpSpqrA keys1 keys1.pqr := by
  rintro ⟨_, _, _, _, ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩⟩ <;>
    rcases trExpSpqrA_wit.noOtherExp h with h | h <;> cases h

private theorem trExpCkrA_not_sse_withoutCkr : ¬ SessionStateExposed_withoutCkr trExpCkrA keys1 keys1.ck := by
  rintro ⟨_, _, _, _, ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩⟩ <;>
    rcases trExpCkrA_wit.noOtherExp h with h | h <;> cases h

theorem not_ResponderSecrecy_withoutPqr : ¬ ResponderSecrecy_withoutPqr :=
  not_resp_of trExpSpqrA_wit (.inr (.inr rfl)) trExpSpqrA_not_sse_withoutPqr
theorem not_InitiatorSecrecy_withoutPqr : ¬ InitiatorSecrecy_withoutPqr :=
  not_init_of trExpSpqrA_wit (.inr (.inr rfl)) trExpSpqrA_not_sse_withoutPqr
theorem not_ResponderSecrecy_withoutCkr : ¬ ResponderSecrecy_withoutCkr :=
  not_resp_of trExpCkrA_wit (.inr (.inl rfl)) trExpCkrA_not_sse_withoutCkr
theorem not_InitiatorSecrecy_withoutCkr : ¬ InitiatorSecrecy_withoutCkr :=
  not_init_of trExpCkrA_wit (.inr (.inl rfl)) trExpCkrA_not_sse_withoutCkr

/-! ## Refutation of Omitting `SessionStateExposed` -/

def ResponderSecrecyQuery_withoutSSE (tr : ExecTrace) (Knows : Bytes → Prop) : Prop :=
  ∀ a b ikA ikB spk pqpk opk ek ct keys i,
    tr.EventLoggedAt (PQXDHEvent.AliceDone a b ikA ikB spk pqpk opk ek ct keys) i →
    ∀ k, IsHandshakeBlock keys k → Knows k → AliceHandshakeWasCompromised b ikB spk pqpk i tr

def InitiatorSecrecyQuery_withoutSSE (tr : ExecTrace) (Knows : Bytes → Prop) : Prop :=
  ∀ b a ikB ikA spk pqpk opk ek ct keys i,
    tr.EventLoggedAt (PQXDHEvent.BobDone b a ikB ikA spk pqpk opk ek ct keys) i →
    ∀ k, IsHandshakeBlock keys k → Knows k → BobHandshakeWasCompromised b a ikB ikA spk pqpk opk i tr

abbrev ResponderSecrecy_withoutSSE : Prop := ResponderSecrecyWith fun _ _ _ => False
abbrev InitiatorSecrecy_withoutSSE : Prop := InitiatorSecrecyWith fun _ _ _ => False

theorem responderSecrecyQuery_withoutSSE_iff (tr : ExecTrace) (Knows : Bytes → Prop) :
    ResponderSecrecyQueryWith (fun _ _ _ => False) tr Knows ↔ ResponderSecrecyQuery_withoutSSE tr Knows := by
  simp [ResponderSecrecyQueryWith, ResponderSecrecyQuery_withoutSSE]

theorem initiatorSecrecyQuery_withoutSSE_iff (tr : ExecTrace) (Knows : Bytes → Prop) :
    InitiatorSecrecyQueryWith (fun _ _ _ => False) tr Knows ↔ InitiatorSecrecyQuery_withoutSSE tr Knows := by
  simp [InitiatorSecrecyQueryWith, InitiatorSecrecyQuery_withoutSSE]

theorem not_ResponderSecrecy_withoutSSE : ¬ ResponderSecrecy_withoutSSE := fun h =>
  not_ResponderSecrecy_withoutCkr (h.mono fun _ _ _ _ hF => hF.elim)
theorem not_InitiatorSecrecy_withoutSSE : ¬ InitiatorSecrecy_withoutSSE := fun h =>
  not_InitiatorSecrecy_withoutCkr (h.mono fun _ _ _ _ hF => hF.elim)

/-! ## `HandshakeKeysAt` Branch Mutants -/

def SessionStateExposedWithKeysAt (HK : ExecTrace → Nat → HandshakeKeys → Prop)
    (tr : ExecTrace) (keys : HandshakeKeys) (k : Bytes) : Prop :=
  ∃ s j, tr.EventLogged (ComposedEvent.HandshakeSession s j) ∧ HK tr j keys ∧ allExp tr s keys k

theorem sessionStateExposedWithKeysAt_real (tr : ExecTrace) (keys : HandshakeKeys) (k : Bytes) :
    SessionStateExposedWithKeysAt HandshakeKeysAt tr keys k ↔ SessionStateExposed tr keys k := Iff.rfl

/-- `HandshakeKeysAt` restricted to `AliceDone` events. -/
def HandshakeKeysAt_noBobDone (tr : ExecTrace) (j : Nat) (keys : HandshakeKeys) : Prop :=
  ∃ a b ikA ikB spk pqpk opk ek ct,
    tr.EventLoggedAt (PQXDHEvent.AliceDone a b ikA ikB spk pqpk opk ek ct keys) j

/-- `HandshakeKeysAt` restricted to `BobDone` events. -/
def HandshakeKeysAt_noAliceDone (tr : ExecTrace) (j : Nat) (keys : HandshakeKeys) : Prop :=
  ∃ b a ikB ikA spk pqpk opk ek ct,
    tr.EventLoggedAt (PQXDHEvent.BobDone b a ikB ikA spk pqpk opk ek ct keys) j

theorem handshakeKeysAt_noBobDone_iff (tr : ExecTrace) (j : Nat) (keys : HandshakeKeys) :
    HandshakeKeysAt tr j keys ↔ HandshakeKeysAt_noBobDone tr j keys ∨ HandshakeKeysAt_noAliceDone tr j keys :=
  ⟨fun ⟨a, b, ikA, ikB, spk, pqpk, opk, h⟩ => h.elim
    (fun ⟨ek, ct, h⟩ => .inl ⟨a, b, ikA, ikB, spk, pqpk, opk, ek, ct, h⟩)
    (fun ⟨ek, ct, h⟩ => .inr ⟨b, a, ikB, ikA, spk, pqpk, opk, ek, ct, h⟩),
   fun h => h.elim
    (fun ⟨a, b, ikA, ikB, spk, pqpk, opk, ek, ct, h⟩ => ⟨a, b, ikA, ikB, spk, pqpk, opk, .inl ⟨ek, ct, h⟩⟩)
    (fun ⟨b, a, ikB, ikA, spk, pqpk, opk, ek, ct, h⟩ => ⟨a, b, ikA, ikB, spk, pqpk, opk, .inr ⟨ek, ct, h⟩⟩)⟩

theorem handshakeKeysAt_noAliceDone_iff (tr : ExecTrace) (j : Nat) (keys : HandshakeKeys) :
    HandshakeKeysAt tr j keys ↔ (∃ a b ikA ikB spk pqpk opk ek ct,
        tr.EventLoggedAt (PQXDHEvent.AliceDone a b ikA ikB spk pqpk opk ek ct keys) j) ∨
      HandshakeKeysAt_noAliceDone tr j keys :=
  handshakeKeysAt_noBobDone_iff tr j keys

def SessionStateExposed_noBobDoneKeys (tr : ExecTrace) (keys : HandshakeKeys) (k : Bytes) : Prop :=
  SessionStateExposedWithKeysAt HandshakeKeysAt_noBobDone tr keys k
def SessionStateExposed_noAliceDoneKeys (tr : ExecTrace) (keys : HandshakeKeys) (k : Bytes) : Prop :=
  SessionStateExposedWithKeysAt HandshakeKeysAt_noAliceDone tr keys k

abbrev ResponderSecrecy_noBobDoneKeys : Prop := ResponderSecrecyWith SessionStateExposed_noBobDoneKeys
abbrev InitiatorSecrecy_noBobDoneKeys : Prop := InitiatorSecrecyWith SessionStateExposed_noBobDoneKeys
abbrev ResponderSecrecy_noAliceDoneKeys : Prop := ResponderSecrecyWith SessionStateExposed_noAliceDoneKeys
abbrev InitiatorSecrecy_noAliceDoneKeys : Prop := InitiatorSecrecyWith SessionStateExposed_noAliceDoneKeys

private def evMe? : TREvent → Option Participant
  | .ExposedSpqr s .. | .ExposedCKr s .. | .ExposedCKs s .. | .ExposedRK s .. => some s.me
  | _ => none

private theorem no_exp_of_me_ne {tr : ExecTrace} {ev₀ : TREvent} {k : Bytes}
    (w : ExpT8Wit tr ev₀ k) {s : SessionInfo} (hne : evMe? ev₀ ≠ some s.me)
    {keys : HandshakeKeys} {k' : Bytes} (hexp : allExp tr s keys k') : False := by
  rcases hexp with ⟨_, _, _, hx⟩ | ⟨_, _, _, hx⟩ | ⟨_, _, _, hx⟩ | ⟨_, _, hx⟩ <;>
    rcases w.noOtherExp hx with h | h
  all_goals first | exact h | exact hne (by rw [← h]; rfl)

private theorem trExpSpqrB_not_sse_noBobDoneKeys (k : Bytes) :
    ¬ SessionStateExposed_noBobDoneKeys trExpSpqrB keys1 k := by
  rintro ⟨s, j, hhs, ⟨_, _, _, _, _, _, _, _, _, hAD⟩, hexp⟩
  have hmem := hs_mem trExpSpqrB_wit.sessions hhs
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hbob := trExpSpqrB_wit.bobDone
    rw [DY.Trace.EventLoggedAt_eq_1] at hAD hbob; nomatch hAD.symm.trans hbob
  · exact no_exp_of_me_ne trExpSpqrB_wit (by decide) hexp

private theorem trExpSpqrA_not_sse_noAliceDoneKeys (k : Bytes) :
    ¬ SessionStateExposed_noAliceDoneKeys trExpSpqrA keys1 k := by
  rintro ⟨s, j, hhs, ⟨_, _, _, _, _, _, _, _, _, hBD⟩, hexp⟩
  have hmem := hs_mem trExpSpqrA_wit.sessions hhs
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact no_exp_of_me_ne trExpSpqrA_wit (by decide) hexp
  · have halice := trExpSpqrA_wit.aliceDone
    rw [DY.Trace.EventLoggedAt_eq_1] at hBD halice; nomatch hBD.symm.trans halice

theorem not_ResponderSecrecy_noBobDoneKeys : ¬ ResponderSecrecy_noBobDoneKeys :=
  not_resp_of trExpSpqrB_wit (.inr (.inr rfl)) (trExpSpqrB_not_sse_noBobDoneKeys _)
theorem not_InitiatorSecrecy_noBobDoneKeys : ¬ InitiatorSecrecy_noBobDoneKeys :=
  not_init_of trExpSpqrB_wit (.inr (.inr rfl)) (trExpSpqrB_not_sse_noBobDoneKeys _)
theorem not_ResponderSecrecy_noAliceDoneKeys : ¬ ResponderSecrecy_noAliceDoneKeys :=
  not_resp_of trExpSpqrA_wit (.inr (.inr rfl)) (trExpSpqrA_not_sse_noAliceDoneKeys _)
theorem not_InitiatorSecrecy_noAliceDoneKeys : ¬ InitiatorSecrecy_noAliceDoneKeys :=
  not_init_of trExpSpqrA_wit (.inr (.inr rfl)) (trExpSpqrA_not_sse_noAliceDoneKeys _)

/-! ## Same-Handshake Index Restriction -/

def ResponderSecrecyWithAt (SSE : ExecTrace → Nat → HandshakeKeys → Bytes → Prop) : Prop :=
  ∀ tr : ExecTrace, tr.Reachable reachability → ∀ a b ikA ikB spk pqpk opk ek ct keys i,
    tr.EventLoggedAt (PQXDHEvent.AliceDone a b ikA ikB spk pqpk opk ek ct keys) i →
    ∀ k, IsHandshakeBlock keys k → k.AttackerKnows tr →
    AliceHandshakeWasCompromised b ikB spk pqpk i tr ∨ SSE tr i keys k

def InitiatorSecrecyWithAt (SSE : ExecTrace → Nat → HandshakeKeys → Bytes → Prop) : Prop :=
  ∀ tr : ExecTrace, tr.Reachable reachability → ∀ b a ikB ikA spk pqpk opk ek ct keys i,
    tr.EventLoggedAt (PQXDHEvent.BobDone b a ikB ikA spk pqpk opk ek ct keys) i →
    ∀ k, IsHandshakeBlock keys k → k.AttackerKnows tr →
    BobHandshakeWasCompromised b a ikB ikA spk pqpk opk i tr ∨ SSE tr i keys k

theorem responderSecrecyWithAt_real :
    ResponderSecrecyWithAt (fun tr _ => SessionStateExposed tr) ↔ AliceInitiatorSecrecy := Iff.rfl
theorem initiatorSecrecyWithAt_real :
    InitiatorSecrecyWithAt (fun tr _ => SessionStateExposed tr) ↔ BobResponderSecrecy := Iff.rfl

/-- `SessionStateExposed` restricted to sessions initialized by the handshake at index `i` itself. -/
def SessionStateExposed_sameHandshake (tr : ExecTrace) (i : Nat) (keys : HandshakeKeys)
    (k : Bytes) : Prop :=
  ∃ s, tr.EventLogged (ComposedEvent.HandshakeSession s i) ∧ HandshakeKeysAt tr i keys ∧ allExp tr s keys k

theorem sessionStateExposed_iff_exists_sameHandshake (tr : ExecTrace) (keys : HandshakeKeys) (k : Bytes) :
    SessionStateExposed tr keys k ↔ ∃ j, SessionStateExposed_sameHandshake tr j keys k :=
  ⟨fun ⟨s, j, h⟩ => ⟨j, s, h⟩, fun ⟨j, s, h⟩ => ⟨s, j, h⟩⟩

abbrev ResponderSecrecy_sameHandshake : Prop := ResponderSecrecyWithAt SessionStateExposed_sameHandshake
abbrev InitiatorSecrecy_sameHandshake : Prop := InitiatorSecrecyWithAt SessionStateExposed_sameHandshake

theorem not_ResponderSecrecy_sameHandshake : ¬ ResponderSecrecy_sameHandshake := fun h =>
  (h trExpSpqrB trExpSpqrB_wit.reach _ _ _ _ _ _ _ _ _ _ _ trExpSpqrB_wit.aliceDone keys1.pqr
      (.inr (.inr rfl)) trExpSpqrB_wit.knows).elim
    (not_thm7Excuse_of_noCompromise trExpSpqrB_wit.noComp) fun ⟨_, hhs, _, hexp⟩ => by
      have hmem := hs_mem trExpSpqrB_wit.sessions hhs
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false, and_true] at hmem
      exact hmem.elim (fun ⟨_, hj⟩ => absurd hj (by decide))
        (fun hs => by subst hs; exact no_exp_of_me_ne trExpSpqrB_wit (by decide) hexp)

theorem not_InitiatorSecrecy_sameHandshake : ¬ InitiatorSecrecy_sameHandshake := fun h =>
  (h trExpCkrA trExpCkrA_wit.reach _ _ _ _ _ _ _ _ _ _ _ trExpCkrA_wit.bobDone keys1.ck
      (.inr (.inl rfl)) trExpCkrA_wit.knows).elim
    (not_thm9Excuse_of_noCompromise trExpCkrA_wit.noComp) fun ⟨_, hhs, _, hexp⟩ => by
      have hmem := hs_mem trExpCkrA_wit.sessions hhs
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false, and_true] at hmem
      exact hmem.elim (fun hs => by subst hs; exact no_exp_of_me_ne trExpCkrA_wit (by decide) hexp)
        (fun ⟨_, hj⟩ => absurd hj (by decide))

/-! ## Redundancy of `ExposedCKs` and `ExposedRK` on Handshake Keys -/

theorem exposedCKs_handshakeCk_dead : ∀ tr : ExecTrace, tr.Reachable reachability →
    ¬ ∃ s j keys n r, tr.EventLogged (ComposedEvent.HandshakeSession s j) ∧
      HandshakeKeysAt tr j keys ∧ tr.EventLogged (TREvent.ExposedCKs s keys.ck n r) :=
  exposedCKs_handshakeCk_dead_shared

theorem exposedRK_handshakeRk_dead : ∀ tr : ExecTrace, tr.Reachable reachability →
    ¬ ∃ s j keys r, tr.EventLogged (ComposedEvent.HandshakeSession s j) ∧
      HandshakeKeysAt tr j keys ∧ tr.EventLogged (TREvent.ExposedRK s keys.rk r) :=
  exposedRK_handshakeRk_dead_shared

theorem sessionStateExposed_withoutCks_of_real (tr : ExecTrace) (hR : tr.Reachable reachability)
    (keys : HandshakeKeys) (k : Bytes) (h : SessionStateExposed tr keys k) :
    SessionStateExposed_withoutCks tr keys k :=
  ((sessionStateExposed_withoutCks_iff_real tr keys k).mp h).elim
    (fun ⟨s, j, hS, hK, _, n, r, hcks⟩ => (exposedCKs_handshakeCk_dead tr hR ⟨s, j, keys, n, r, hS, hK, hcks⟩).elim) id

theorem sessionStateExposed_withoutCks_iff (tr : ExecTrace) (hR : tr.Reachable reachability)
    (keys : HandshakeKeys) (k : Bytes) :
    SessionStateExposed_withoutCks tr keys k ↔ SessionStateExposed tr keys k :=
  ⟨fun h => (sessionStateExposed_withoutCks_iff_real tr keys k).mpr (.inr h),
   sessionStateExposed_withoutCks_of_real tr hR keys k⟩

theorem sessionStateExposed_withoutRk_of_real (tr : ExecTrace) (hR : tr.Reachable reachability)
    (keys : HandshakeKeys) (k : Bytes) (h : SessionStateExposed tr keys k) :
    SessionStateExposed_withoutRk tr keys k :=
  ((sessionStateExposed_withoutRk_iff_real tr keys k).mp h).elim
    (fun ⟨s, j, hS, hK, _, r, hrk⟩ => (exposedRK_handshakeRk_dead tr hR ⟨s, j, keys, r, hS, hK, hrk⟩).elim) id

theorem sessionStateExposed_withoutRk_iff (tr : ExecTrace) (hR : tr.Reachable reachability)
    (keys : HandshakeKeys) (k : Bytes) :
    SessionStateExposed_withoutRk tr keys k ↔ SessionStateExposed tr keys k :=
  ⟨fun h => (sessionStateExposed_withoutRk_iff_real tr keys k).mpr (.inr h),
   sessionStateExposed_withoutRk_of_real tr hR keys k⟩

theorem responderSecrecy_withoutCks_of_real (h : AliceInitiatorSecrecy) : ResponderSecrecy_withoutCks :=
  ResponderSecrecyWith.mono sessionStateExposed_withoutCks_of_real h
theorem responderSecrecy_withoutCks_iff : ResponderSecrecy_withoutCks ↔ AliceInitiatorSecrecy :=
  ⟨ResponderSecrecyWith.mono fun tr hR keys k h => (sessionStateExposed_withoutCks_iff tr hR keys k).mp h,
   responderSecrecy_withoutCks_of_real⟩
theorem initiatorSecrecy_withoutCks_of_real (h : BobResponderSecrecy) : InitiatorSecrecy_withoutCks :=
  InitiatorSecrecyWith.mono sessionStateExposed_withoutCks_of_real h
theorem initiatorSecrecy_withoutCks_iff : InitiatorSecrecy_withoutCks ↔ BobResponderSecrecy :=
  ⟨InitiatorSecrecyWith.mono fun tr hR keys k h => (sessionStateExposed_withoutCks_iff tr hR keys k).mp h,
   initiatorSecrecy_withoutCks_of_real⟩
theorem responderSecrecy_withoutRk_of_real (h : AliceInitiatorSecrecy) : ResponderSecrecy_withoutRk :=
  ResponderSecrecyWith.mono sessionStateExposed_withoutRk_of_real h
theorem responderSecrecy_withoutRk_iff : ResponderSecrecy_withoutRk ↔ AliceInitiatorSecrecy :=
  ⟨ResponderSecrecyWith.mono fun tr hR keys k h => (sessionStateExposed_withoutRk_iff tr hR keys k).mp h,
   responderSecrecy_withoutRk_of_real⟩
theorem initiatorSecrecy_withoutRk_of_real (h : BobResponderSecrecy) : InitiatorSecrecy_withoutRk :=
  InitiatorSecrecyWith.mono sessionStateExposed_withoutRk_of_real h
theorem initiatorSecrecy_withoutRk_iff : InitiatorSecrecy_withoutRk ↔ BobResponderSecrecy :=
  ⟨InitiatorSecrecyWith.mono fun tr hR keys k h => (sessionStateExposed_withoutRk_iff tr hR keys k).mp h,
   initiatorSecrecy_withoutRk_of_real⟩

end Symbolic.Proofs.Tests.Model.ExplanationTightness.Handshake
