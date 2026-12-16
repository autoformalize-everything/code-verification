/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Tests.Shared.Composed.PrunedSpecLemmas -- proof-setup: allow-public-import
import Symbolic.Proofs.Tests.Shared.Composed.Adversary

public section

set_option autoImplicit false

/-!
# Tightness of Composed PQXDH Handshake-Secrecy Excuses

Mutant analysis of `AliceHandshakeWasCompromised` (`AliceInitiatorSecrecy`) and
`BobHandshakeWasCompromised` (`BobResponderSecrecy`) over reachable traces of the composed
protocol: whole-branch omissions, inner KEM/OPK disjunctions, post-exchange temporal ordering,
and pre-exchange index-gap bounds.
-/

namespace Symbolic.Proofs.Tests.Model.ExplanationTightness.PQXDHSecrecy

open Symbolic.Proofs.Tests.Shared.Composed.Adversary
  (PqWit isBrokenDH isBrokenDH_imp isBrokenKEM isBrokenKEM_imp isCompIK_imp isCompIkOf isCompIkOf_imp
   isCompPQ isCompPQ_imp isCompSPK isCompSPK_imp not_atOrAfter_of_singleton not_gap_lt_of_singleton
   not_loggedBefore_of_none not_loggedBefore_of_singleton trR2 trR2_keys trR2_out witBrokenDHA_bundle
   witBrokenDHB_bundle witIKA_bundle witIKB_bundle witR2_bundle witSPKB_bundle witT7C1 witT7C3 witT9C23
   witT9C23_opk witT9C56)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession (evIdx ikA ikB not_logged opkB pqskB spkB)
open Symbolic.Proofs.Tests.Shared.Composed.PrunedSpecLemmas (Thm7Case)
open DY DY.DiffieHellman DY.PQKem DY.Libsignal DY.Libsignal.Composed DY.Libsignal.Composed.Security
  DY.Libsignal.PQXDH

abbrev ev (tr : ExecTrace) (e : PQXDHEvent) : Prop := tr.EventLogged e
abbrev evAt (tr : ExecTrace) (e : PQXDHEvent) (j : Nat) : Prop := tr.EventLoggedAt e j

/-! ## Parameterized Queries and Case Decompositions -/

def ResponderSecrecyQueryWith (E : Participant → Bytes → Bytes → Bytes → Nat → ExecTrace → Prop)
    (tr : ExecTrace) (Knows : Bytes → Prop) : Prop :=
  ∀ a b ikA ikB spk pqpk opk ek ct keys i,
    evAt tr (.AliceDone a b ikA ikB spk pqpk opk ek ct keys) i →
    ∀ k, IsHandshakeBlock keys k → Knows k → E b ikB spk pqpk i tr ∨ SessionStateExposed tr keys k

theorem responderSecrecyQueryWith_real (tr : ExecTrace) (Knows : Bytes → Prop) :
    ResponderSecrecyQueryWith AliceHandshakeWasCompromised tr Knows ↔ AliceInitiatorSecrecyQuery tr Knows := Iff.rfl

@[expose] def ResponderSecrecyWith (E : Participant → Bytes → Bytes → Bytes → Nat → ExecTrace → Prop) : Prop :=
  ∀ tr : ExecTrace, tr.Reachable reachability → ResponderSecrecyQueryWith E tr (fun t => t.AttackerKnows tr)

theorem responderSecrecyWith_real : ResponderSecrecyWith AliceHandshakeWasCompromised ↔ AliceInitiatorSecrecy := Iff.rfl
theorem responderSecrecyWith_thm7Excuse_iff :
    ResponderSecrecyWith AliceHandshakeWasCompromised ↔ AliceInitiatorSecrecy := Iff.rfl

@[expose] def InitiatorSecrecyQueryWith
    (E : Participant → Participant → Bytes → Bytes → Bytes → Bytes → Option Bytes → Nat → ExecTrace → Prop)
    (tr : ExecTrace) (Knows : Bytes → Prop) : Prop :=
  ∀ b a ikB ikA spk pqpk opk ek ct keys i,
    evAt tr (.BobDone b a ikB ikA spk pqpk opk ek ct keys) i →
    ∀ k, IsHandshakeBlock keys k → Knows k → E b a ikB ikA spk pqpk opk i tr ∨ SessionStateExposed tr keys k

theorem initiatorSecrecyQueryWith_real (tr : ExecTrace) (Knows : Bytes → Prop) :
    InitiatorSecrecyQueryWith BobHandshakeWasCompromised tr Knows ↔ BobResponderSecrecyQuery tr Knows := Iff.rfl

@[expose] def InitiatorSecrecyWith
    (E : Participant → Participant → Bytes → Bytes → Bytes → Bytes → Option Bytes → Nat → ExecTrace → Prop) : Prop :=
  ∀ tr : ExecTrace, tr.Reachable reachability → InitiatorSecrecyQueryWith E tr (fun t => t.AttackerKnows tr)

theorem initiatorSecrecyWith_real : InitiatorSecrecyWith BobHandshakeWasCompromised ↔ BobResponderSecrecy := Iff.rfl
theorem initiatorSecrecyWith_thm9Excuse_iff :
    InitiatorSecrecyWith BobHandshakeWasCompromised ↔ BobResponderSecrecy := Iff.rfl

theorem thm7Excuse_iff_exists_case (b : Participant) (ikB spk pqpk : Bytes) (i : Nat) (tr : ExecTrace) :
    AliceHandshakeWasCompromised b ikB spk pqpk i tr ↔ ∃ k : Fin 4, Thm7Case b ikB spk pqpk i tr k :=
  ⟨fun | .inl ⟨j, hj, .inl hlt⟩ => ⟨0, j, hj, hlt⟩ | .inl ⟨j, hj, .inr ⟨hS, hPQ⟩⟩ => ⟨1, ⟨j, hj⟩, hS, hPQ⟩
       | .inr ⟨j, hj, .inl hlt⟩ => ⟨2, j, hj, hlt⟩ | .inr ⟨j, hj, .inr (.inl hP)⟩ => ⟨3, ⟨j, hj⟩, .inl hP⟩
       | .inr ⟨j, hj, .inr (.inr hK)⟩ => ⟨3, ⟨j, hj⟩, .inr hK⟩,
   fun | ⟨0, j, hj, hlt⟩ => .inl ⟨j, hj, .inl hlt⟩ | ⟨1, ⟨j, hj⟩, hS, hPQ⟩ => .inl ⟨j, hj, .inr ⟨hS, hPQ⟩⟩
       | ⟨2, j, hj, hlt⟩ => .inr ⟨j, hj, .inl hlt⟩ | ⟨3, ⟨j, hj⟩, hPQ⟩ => .inr ⟨j, hj, .inr hPQ⟩⟩

/-- Seven-branch case decomposition of `BobHandshakeWasCompromised`. -/
@[expose] def Thm9Case (b a : Participant) (ikB ikA spk pqpk : Bytes) (opk : Option Bytes)
    (i : Nat) (tr : ExecTrace) : Fin 7 → Prop
  | 0 => LoggedBefore (.CompromisedIK a ikA) i tr
  | 1 => LoggedBefore (.CompromisedSPK b spk) i tr
  | 2 => ev tr (.CompromisedIK b ikB) ∧ ev tr (.CompromisedSPK b spk) ∧
      ev tr (.CompromisedPQSPK b pqpk) ∧ OPKAbsentOrCompromised b opk i tr
  | 3 => ev tr (.CompromisedIK b ikB) ∧ ev tr (.CompromisedSPK b spk) ∧
      ev tr .BrokenKEM ∧ OPKAbsentOrCompromised b opk i tr
  | 4 => LoggedBefore .BrokenDH i tr
  | 5 => ev tr .BrokenDH ∧ ev tr (.CompromisedPQSPK b pqpk)
  | 6 => ev tr .BrokenDH ∧ ev tr .BrokenKEM

theorem thm9Excuse_iff_exists_case (b a : Participant) (ikB ikA spk pqpk : Bytes)
    (opk : Option Bytes) (i : Nat) (tr : ExecTrace) :
    BobHandshakeWasCompromised b a ikB ikA spk pqpk opk i tr ↔
      ∃ k : Fin 7, Thm9Case b a ikB ikA spk pqpk opk i tr k :=
  ⟨fun | .inl (.inl h0) => ⟨0, h0⟩ | .inl (.inr (.inl h1)) => ⟨1, h1⟩ | .inl (.inr (.inr h4)) => ⟨4, h4⟩
       | .inr (.inl ⟨hI, hS, hO, .inl hP⟩) => ⟨2, hI, hS, hP, hO⟩
       | .inr (.inl ⟨hI, hS, hO, .inr hK⟩) => ⟨3, hI, hS, hK, hO⟩
       | .inr (.inr ⟨hD, .inl hP⟩) => ⟨5, hD, hP⟩ | .inr (.inr ⟨hD, .inr hK⟩) => ⟨6, hD, hK⟩,
   fun | ⟨0, h⟩ => .inl (.inl h) | ⟨1, h⟩ => .inl (.inr (.inl h)) | ⟨4, h⟩ => .inl (.inr (.inr h))
       | ⟨2, hI, hS, hP, hO⟩ => .inr (.inl ⟨hI, hS, hO, .inl hP⟩)
       | ⟨3, hI, hS, hK, hO⟩ => .inr (.inl ⟨hI, hS, hO, .inr hK⟩)
       | ⟨5, hD, hP⟩ => .inr (.inr ⟨hD, .inl hP⟩) | ⟨6, hD, hK⟩ => .inr (.inr ⟨hD, .inr hK⟩)⟩

private theorem initiatorSecrecyWith_iff {E₁ E₂}
    (h : ∀ b a ikB ikA spk pqpk opk i tr, E₁ b a ikB ikA spk pqpk opk i tr ↔ E₂ b a ikB ikA spk pqpk opk i tr) :
    InitiatorSecrecyWith E₁ ↔ InitiatorSecrecyWith E₂ :=
  ⟨fun h1 tr hR b a ikB ikA spk pqpk opk ek ct keys i hEv k hk hK =>
    (h1 tr hR b a ikB ikA spk pqpk opk ek ct keys i hEv k hk hK).imp (h _ _ _ _ _ _ _ _ _).mp id,
   fun h2 tr hR b a ikB ikA spk pqpk opk ek ct keys i hEv k hk hK =>
    (h2 tr hR b a ikB ikA spk pqpk opk ek ct keys i hEv k hk hK).imp (h _ _ _ _ _ _ _ _ _).mpr id⟩

theorem initiatorSecrecyWith_exists_thm9Case_iff : InitiatorSecrecyWith
      (fun b a ikB ikA spk pqpk opk i tr => ∃ k : Fin 7, Thm9Case b a ikB ikA spk pqpk opk i tr k) ↔
      BobResponderSecrecy :=
  initiatorSecrecyWith_iff fun b a ikB ikA spk pqpk opk i tr =>
    (thm9Excuse_iff_exists_case b a ikB ikA spk pqpk opk i tr).symm

theorem responderSecrecyWith_exists_thm7Case_iff :
    ResponderSecrecyWith (fun b ikB spk pqpk i tr => ∃ k : Fin 4, Thm7Case b ikB spk pqpk i tr k) ↔
      AliceInitiatorSecrecy :=
  ⟨fun h tr hR a b ikA ikB spk pqpk opk ek ct keys i hEv k hk hK =>
    (h tr hR a b ikA ikB spk pqpk opk ek ct keys i hEv k hk hK).imp
      (thm7Excuse_iff_exists_case b ikB spk pqpk i tr).mpr id,
   fun h tr hR a b ikA ikB spk pqpk opk ek ct keys i hEv k hk hK =>
    (h tr hR a b ikA ikB spk pqpk opk ek ct keys i hEv k hk hK).imp
      (thm7Excuse_iff_exists_case b ikB spk pqpk i tr).mp id⟩

theorem not_ResponderSecrecyWith_of_witness
    {E : Participant → Bytes → Bytes → Bytes → Nat → ExecTrace → Prop} {tr : ExecTrace}
    {a b : Participant} {ikA ikB spk pqpk : Bytes} {opk : Option Bytes} {ek ct : Bytes}
    {keys : HandshakeKeys} {i : Nat} {k : Bytes} (hR : tr.Reachable reachability)
    (hEv : evAt tr (.AliceDone a b ikA ikB spk pqpk opk ek ct keys) i)
    (hBlk : IsHandshakeBlock keys k) (hK : k.AttackerKnows tr)
    (hNoSSE : ¬ SessionStateExposed tr keys k) (hEx : ¬ E b ikB spk pqpk i tr) :
    ¬ ResponderSecrecyWith E := fun hMut =>
  (hMut tr hR a b ikA ikB spk pqpk opk ek ct keys i hEv k hBlk hK).elim hEx hNoSSE

theorem not_InitiatorSecrecyWith_of_witness
    {E : Participant → Participant → Bytes → Bytes → Bytes → Bytes → Option Bytes → Nat → ExecTrace → Prop}
    {tr : ExecTrace} {b a : Participant} {ikB ikA spk pqpk : Bytes}
    {opk : Option Bytes} {ek ct : Bytes} {keys : HandshakeKeys} {i : Nat} {k : Bytes}
    (hR : tr.Reachable reachability) (hEv : evAt tr (.BobDone b a ikB ikA spk pqpk opk ek ct keys) i)
    (hBlk : IsHandshakeBlock keys k) (hK : k.AttackerKnows tr)
    (hNoSSE : ¬ SessionStateExposed tr keys k) (hEx : ¬ E b a ikB ikA spk pqpk opk i tr) :
    ¬ InitiatorSecrecyWith E := fun hMut =>
  (hMut tr hR b a ikB ikA spk pqpk opk ek ct keys i hEv k hBlk hK).elim hEx hNoSSE

private theorem refute7_of {E tr l a b ikA ikB spk pqpk opk ek ct keys i}
    (bw : PqWit tr l ∧ evAt tr (.AliceDone a b ikA ikB spk pqpk opk ek ct keys) i ∧
      ∀ {k}, IsHandshakeBlock keys k → k.AttackerKnows tr)
    (hEx : PqWit tr l → ¬ E b ikB spk pqpk i tr) : ¬ ResponderSecrecyWith E :=
  not_ResponderSecrecyWith_of_witness bw.1.reach bw.2.1 (.inl rfl) (bw.2.2 (.inl rfl)) (bw.1.noSSE _ _) (hEx bw.1)

private theorem refute9_of {E tr l b a ikB ikA spk pqpk opk ek ct keys i}
    (bw : PqWit tr l ∧ evAt tr (.BobDone b a ikB ikA spk pqpk opk ek ct keys) i ∧
      ∀ {k}, IsHandshakeBlock keys k → k.AttackerKnows tr)
    (hEx : PqWit tr l → ¬ E b a ikB ikA spk pqpk opk i tr) : ¬ InitiatorSecrecyWith E :=
  not_InitiatorSecrecyWith_of_witness bw.1.reach bw.2.1 (.inl rfl) (bw.2.2 (.inl rfl)) (bw.1.noSSE _ _) (hEx bw.1)

/-! ## Whole-Branch Omissions -/

section WholeCases

@[expose] def Thm7ExcuseWithout (omitted : Fin 4) (b : Participant) (ikB spk pqpk : Bytes) (i : Nat)
    (tr : ExecTrace) : Prop := ∃ k : Fin 4, k ≠ omitted ∧ Thm7Case b ikB spk pqpk i tr k
@[expose] def Thm7_withoutCase (omitted : Fin 4) : Prop := ResponderSecrecyWith (Thm7ExcuseWithout omitted)

abbrev Thm7_withoutCase_ikBefore : Prop := Thm7_withoutCase 0
abbrev Thm7_withoutCase_ikAndPrekeys : Prop := Thm7_withoutCase 1
abbrev Thm7_withoutCase_brokenDHBefore : Prop := Thm7_withoutCase 2
abbrev Thm7_withoutCase_brokenDHAndPQ : Prop := Thm7_withoutCase 3

@[expose] def Thm9ExcuseWithout (omitted : Fin 7) (b a : Participant) (ikB ikA spk pqpk : Bytes)
    (opk : Option Bytes) (i : Nat) (tr : ExecTrace) : Prop :=
  ∃ k : Fin 7, k ≠ omitted ∧ Thm9Case b a ikB ikA spk pqpk opk i tr k
@[expose] def Thm9_withoutCase (omitted : Fin 7) : Prop := InitiatorSecrecyWith (Thm9ExcuseWithout omitted)

abbrev Thm9_withoutCase_ikABefore : Prop := Thm9_withoutCase 0
abbrev Thm9_withoutCase_spkBefore : Prop := Thm9_withoutCase 1
abbrev Thm9_withoutCase_bobKeysAndPQ : Prop := Thm9_withoutCase 2
abbrev Thm9_withoutCase_bobKeysAndBrokenKEM : Prop := Thm9_withoutCase 3
abbrev Thm9_withoutCase_brokenDHBefore : Prop := Thm9_withoutCase 4
abbrev Thm9_withoutCase_brokenDHAndPQ : Prop := Thm9_withoutCase 5
abbrev Thm9_withoutCase_brokenDHAndBrokenKEM : Prop := Thm9_withoutCase 6

@[expose] def ExclusiveThm7Witness (c : Fin 4) : Prop :=
  ∃ tr a b ikA ikB spk pqpk opk ek ct keys i k, tr.Reachable reachability ∧
    evAt tr (.AliceDone a b ikA ikB spk pqpk opk ek ct keys) i ∧
    IsHandshakeBlock keys k ∧ k.AttackerKnows tr ∧ ¬ SessionStateExposed tr keys k ∧
    Thm7Case b ikB spk pqpk i tr c ∧ ∀ c' : Fin 4, c' ≠ c → ¬ Thm7Case b ikB spk pqpk i tr c'

@[expose] def ExclusiveThm9Witness (c : Fin 7) : Prop :=
  ∃ tr b a ikB ikA spk pqpk opk ek ct keys i k, tr.Reachable reachability ∧
    evAt tr (.BobDone b a ikB ikA spk pqpk opk ek ct keys) i ∧
    IsHandshakeBlock keys k ∧ k.AttackerKnows tr ∧ ¬ SessionStateExposed tr keys k ∧
    Thm9Case b a ikB ikA spk pqpk opk i tr c ∧ ∀ c' : Fin 7, c' ≠ c → ¬ Thm9Case b a ikB ikA spk pqpk opk i tr c'

private theorem refute_thm7_without {c : Fin 4} (h : ExclusiveThm7Witness c) : ¬ Thm7_withoutCase c :=
  let ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hR, hEv, hBlk, hK, hNoSSE, _, hEx⟩ := h
  not_ResponderSecrecyWith_of_witness hR hEv hBlk hK hNoSSE fun ⟨c', hcNe, hc⟩ => hEx c' hcNe hc

private theorem refute_thm9_without {c : Fin 7} (h : ExclusiveThm9Witness c) : ¬ Thm9_withoutCase c :=
  let ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hR, hEv, hBlk, hK, hNoSSE, _, hEx⟩ := h
  not_InitiatorSecrecyWith_of_witness hR hEv hBlk hK hNoSSE fun ⟨c', hcNe, hc⟩ => hEx c' hcNe hc

private theorem excl7_of {c : Fin 4} {tr l a b ikA ikB spk pqpk opk ek ct keys i}
    (bw : PqWit tr l ∧ evAt tr (.AliceDone a b ikA ikB spk pqpk opk ek ct keys) i ∧
      ∀ {k}, IsHandshakeBlock keys k → k.AttackerKnows tr)
    (hC : PqWit tr l → Thm7Case b ikB spk pqpk i tr c)
    (hO : PqWit tr l → ∀ c' : Fin 4, c' ≠ c → ¬ Thm7Case b ikB spk pqpk i tr c') :
    ExclusiveThm7Witness c :=
  ⟨tr, a, b, ikA, ikB, spk, pqpk, opk, ek, ct, keys, i, keys.rk,
    bw.1.reach, bw.2.1, .inl rfl, bw.2.2 (.inl rfl), bw.1.noSSE _ _, hC bw.1, hO bw.1⟩

private theorem excl9_of {c : Fin 7} {tr l b a ikB ikA spk pqpk opk ek ct keys i}
    (bw : PqWit tr l ∧ evAt tr (.BobDone b a ikB ikA spk pqpk opk ek ct keys) i ∧
      ∀ {k}, IsHandshakeBlock keys k → k.AttackerKnows tr)
    (hC : PqWit tr l → Thm9Case b a ikB ikA spk pqpk opk i tr c)
    (hO : PqWit tr l → ∀ c' : Fin 7, c' ≠ c → ¬ Thm9Case b a ikB ikA spk pqpk opk i tr c') :
    ExclusiveThm9Witness c :=
  ⟨tr, b, a, ikB, ikA, spk, pqpk, opk, ek, ct, keys, i, keys.rk,
    bw.1.reach, bw.2.1, .inl rfl, bw.2.2 (.inl rfl), bw.1.noSSE _ _, hC bw.1, hO bw.1⟩

theorem thm7Case0_exclusive_witness : ExclusiveThm7Witness 0 :=
  excl7_of witIKB_bundle (fun w => ⟨22, w.compLogged _ (.head _), by decide⟩) fun w c hc => match c with
    | 0 => absurd rfl hc | 1 => fun ⟨_, hS, _⟩ => w.no_ev isCompSPK_imp rfl rfl hS
    | 2 => not_loggedBefore_of_none (w.evIdx_eq isBrokenDH_imp) rfl
    | 3 => fun ⟨hD, _⟩ => w.no_ev isBrokenDH_imp rfl rfl hD

theorem not_thm7_withoutCase_ikBefore : ¬ Thm7_withoutCase_ikBefore :=
  refute_thm7_without thm7Case0_exclusive_witness

theorem thm7Case1_exclusive_witness : ExclusiveThm7Witness 1 :=
  excl7_of (witT7C1 false)
    (fun w => ⟨⟨31, w.compLogged _ (.head _)⟩, ⟨33, w.compLogged _ (.tail _ (.head _))⟩,
      .inl ⟨35, w.compLogged _ (.tail _ (.tail _ (.head _)))⟩⟩) fun w c hc => match c with
    | 0 => not_loggedBefore_of_singleton (k := 31) (w.evIdx_eq isCompIK_imp) rfl (by decide)
    | 1 => absurd rfl hc | 2 => not_loggedBefore_of_none (w.evIdx_eq isBrokenDH_imp) rfl
    | 3 => fun ⟨hD, _⟩ => w.no_ev isBrokenDH_imp rfl rfl hD

theorem not_thm7_withoutCase_ikAndPrekeys : ¬ Thm7_withoutCase_ikAndPrekeys :=
  refute_thm7_without thm7Case1_exclusive_witness

theorem thm7Case2_exclusive_witness : ExclusiveThm7Witness 2 :=
  excl7_of witBrokenDHA_bundle (fun w => ⟨22, w.compLogged _ (.head _), by decide⟩) fun w c hc => match c with
    | 0 => not_loggedBefore_of_none (w.evIdx_eq isCompIK_imp) rfl
    | 1 => fun ⟨hI, _⟩ => w.no_ev isCompIK_imp rfl rfl hI | 2 => absurd rfl hc
    | 3 => fun ⟨_, h⟩ => h.elim (w.no_ev isCompPQ_imp rfl rfl) (w.no_ev isBrokenKEM_imp rfl rfl)

theorem not_thm7_withoutCase_brokenDHBefore : ¬ Thm7_withoutCase_brokenDHBefore :=
  refute_thm7_without thm7Case2_exclusive_witness

theorem thm7Case3_exclusive_witness : ExclusiveThm7Witness 3 :=
  excl7_of (witT7C3 true)
    (fun w => ⟨⟨31, w.compLogged _ (.head _)⟩, .inr ⟨34, w.compLogged _ (.tail _ (.head _))⟩⟩)
    fun w c hc => match c with
    | 0 => not_loggedBefore_of_none (w.evIdx_eq isCompIK_imp) rfl
    | 1 => fun ⟨hI, _⟩ => w.no_ev isCompIK_imp rfl rfl hI
    | 2 => not_loggedBefore_of_singleton (k := 31) (w.evIdx_eq isBrokenDH_imp) rfl (by decide)
    | 3 => absurd rfl hc

theorem not_thm7_withoutCase_brokenDHAndPQ : ¬ Thm7_withoutCase_brokenDHAndPQ :=
  refute_thm7_without thm7Case3_exclusive_witness

theorem thm9Case0_exclusive_witness : ExclusiveThm9Witness 0 :=
  excl9_of ⟨witIKA_bundle.1, witIKA_bundle.2.1, witIKA_bundle.2.2.1⟩
    (fun w => ⟨22, w.compLogged _ (.head _), by decide⟩) fun w c hc => match c with
    | 0 => absurd rfl hc | 1 => not_loggedBefore_of_none (w.evIdx_eq isCompSPK_imp) rfl
    | 2 | 3 => fun ⟨_, hS, _⟩ => w.no_ev isCompSPK_imp rfl rfl hS
    | 4 => not_loggedBefore_of_none (w.evIdx_eq isBrokenDH_imp) rfl
    | 5 | 6 => fun ⟨hD, _⟩ => w.no_ev isBrokenDH_imp rfl rfl hD

theorem not_thm9_withoutCase_ikABefore : ¬ Thm9_withoutCase_ikABefore :=
  refute_thm9_without thm9Case0_exclusive_witness

theorem thm9Case1_exclusive_witness : ExclusiveThm9Witness 1 :=
  excl9_of ⟨witSPKB_bundle.1, witSPKB_bundle.2.1, witSPKB_bundle.2.2.1⟩
    (fun w => ⟨22, w.compLogged _ (.head _), by decide⟩) fun w c hc => match c with
    | 0 => not_loggedBefore_of_none (w.evIdx_eq isCompIK_imp) rfl | 1 => absurd rfl hc
    | 2 | 3 => fun ⟨hI, _⟩ => w.no_ev isCompIK_imp rfl rfl hI
    | 4 => not_loggedBefore_of_none (w.evIdx_eq isBrokenDH_imp) rfl
    | 5 | 6 => fun ⟨hD, _⟩ => w.no_ev isBrokenDH_imp rfl rfl hD

theorem not_thm9_withoutCase_spkBefore : ¬ Thm9_withoutCase_spkBefore :=
  refute_thm9_without thm9Case1_exclusive_witness

private theorem thm9_no_other_of_case23 (useKem : Bool) {tr : ExecTrace} {opk : Option Bytes}
    (hNoIKa : evIdx tr (isCompIkOf "alice") = []) (hSPK : evIdx tr isCompSPK = [56])
    (hOtherPQ : evIdx tr (if useKem then isCompPQ else isBrokenKEM) = [])
    (hDH : evIdx tr isBrokenDH = []) {c : Fin 7} (hc : c ≠ if useKem then 3 else 2) :
    ¬ Thm9Case "bob" "alice" (dhPk ikB) (dhPk ikA) (dhPk spkB) (kemPk pqskB) opk 47 tr c := by
  cases useKem <;> match c with
  | 0 => exact not_loggedBefore_of_none hNoIKa rfl
  | 1 => exact not_loggedBefore_of_singleton hSPK rfl (by decide)
  | 2 => first | exact absurd rfl hc | exact fun ⟨_, _, hP, _⟩ => not_logged hOtherPQ rfl hP
  | 3 => first | exact absurd rfl hc | exact fun ⟨_, _, hK, _⟩ => not_logged hOtherPQ rfl hK
  | 4 => exact not_loggedBefore_of_none hDH rfl
  | 5 | 6 => exact fun ⟨hD, _⟩ => not_logged hDH rfl hD

theorem thm9Case2_exclusive_witness : ExclusiveThm9Witness 2 :=
  excl9_of (witT9C23_opk false)
    (fun w => ⟨⟨54, w.compLogged _ (.tail _ (.head _))⟩, ⟨56, w.compLogged _ (.tail _ (.tail _ (.head _)))⟩,
      ⟨58, w.compLogged _ (.tail _ (.tail _ (.tail _ (.head _))))⟩,
      .inr ⟨dhPk opkB, rfl, ⟨42, w.compLogged _ (.head _), by decide⟩⟩⟩)
    fun w _ hc => thm9_no_other_of_case23 false (w.evIdx_eq (isCompIkOf_imp "alice"))
      (w.evIdx_eq isCompSPK_imp) (w.evIdx_eq isBrokenKEM_imp) (w.evIdx_eq isBrokenDH_imp) hc

theorem not_thm9_withoutCase_bobKeysAndPQ : ¬ Thm9_withoutCase_bobKeysAndPQ :=
  refute_thm9_without thm9Case2_exclusive_witness

theorem thm9Case3_exclusive_witness : ExclusiveThm9Witness 3 :=
  excl9_of (witT9C23 true)
    (fun w => ⟨⟨54, w.compLogged _ (.head _)⟩, ⟨56, w.compLogged _ (.tail _ (.head _))⟩,
      ⟨58, w.compLogged _ (.tail _ (.tail _ (.head _)))⟩, .inl rfl⟩)
    fun w _ hc => thm9_no_other_of_case23 true (w.evIdx_eq (isCompIkOf_imp "alice"))
      (w.evIdx_eq isCompSPK_imp) (w.evIdx_eq isCompPQ_imp) (w.evIdx_eq isBrokenDH_imp) hc

theorem not_thm9_withoutCase_bobKeysAndBrokenKEM : ¬ Thm9_withoutCase_bobKeysAndBrokenKEM :=
  refute_thm9_without thm9Case3_exclusive_witness

theorem thm9Case4_exclusive_witness : ExclusiveThm9Witness 4 :=
  excl9_of ⟨witBrokenDHB_bundle.1, witBrokenDHB_bundle.2.1, witBrokenDHB_bundle.2.2.1⟩
    (fun w => ⟨22, w.compLogged _ (.head _), by decide⟩) fun w c hc => match c with
    | 0 => not_loggedBefore_of_none (w.evIdx_eq isCompIK_imp) rfl
    | 1 => not_loggedBefore_of_none (w.evIdx_eq isCompSPK_imp) rfl
    | 2 | 3 => fun ⟨hI, _⟩ => w.no_ev isCompIK_imp rfl rfl hI | 4 => absurd rfl hc
    | 5 => fun ⟨_, hP⟩ => w.no_ev isCompPQ_imp rfl rfl hP
    | 6 => fun ⟨_, hK'⟩ => w.no_ev isBrokenKEM_imp rfl rfl hK'

theorem not_thm9_withoutCase_brokenDHBefore : ¬ Thm9_withoutCase_brokenDHBefore :=
  refute_thm9_without thm9Case4_exclusive_witness

private theorem thm9Case56_exclusive (useKem : Bool) : ExclusiveThm9Witness (if useKem then 6 else 5) :=
  excl9_of (witT9C56 useKem)
    (fun w => by
      cases useKem <;> exact ⟨⟨54, w.compLogged _ (.head _)⟩, ⟨57, w.compLogged _ (.tail _ (.head _))⟩⟩)
    fun w c hc => by
      cases useKem <;> match c with
      | 0 => exact not_loggedBefore_of_none (w.evIdx_eq isCompIK_imp) rfl
      | 1 => exact not_loggedBefore_of_none (w.evIdx_eq isCompSPK_imp) rfl
      | 2 | 3 => exact fun ⟨hI, _⟩ => w.no_ev isCompIK_imp rfl rfl hI
      | 4 => exact not_loggedBefore_of_singleton (k := 54) (w.evIdx_eq isBrokenDH_imp) rfl (by decide)
      | 5 => first | exact absurd rfl hc | exact fun ⟨_, hP⟩ => w.no_ev isCompPQ_imp rfl rfl hP
      | 6 => first | exact absurd rfl hc | exact fun ⟨_, hK'⟩ => w.no_ev isBrokenKEM_imp rfl rfl hK'

theorem thm9Case5_exclusive_witness : ExclusiveThm9Witness 5 := thm9Case56_exclusive false
theorem thm9Case6_exclusive_witness : ExclusiveThm9Witness 6 := thm9Case56_exclusive true
theorem not_thm9_withoutCase_brokenDHAndPQ : ¬ Thm9_withoutCase_brokenDHAndPQ :=
  refute_thm9_without thm9Case5_exclusive_witness
theorem not_thm9_withoutCase_brokenDHAndBrokenKEM : ¬ Thm9_withoutCase_brokenDHAndBrokenKEM :=
  refute_thm9_without thm9Case6_exclusive_witness

end WholeCases

/-! ## Inner KEM Disjunctions in `AliceHandshakeWasCompromised` -/

section Thm7Inner

abbrev thm7PQ (b : Participant) (pqpk : Bytes) (tr : ExecTrace) : Prop :=
  ev tr (.CompromisedPQSPK b pqpk) ∨ ev tr .BrokenKEM

def Thm7Excuse_case1WithoutBrokenKEM (b : Participant) (ikB spk pqpk : Bytes) (i : Nat) (tr : ExecTrace) : Prop :=
  (∃ j, evAt tr (.CompromisedIK b ikB) j ∧ (j < i ∨ (ev tr (.CompromisedSPK b spk) ∧ ev tr (.CompromisedPQSPK b pqpk)))) ∨
  (∃ j, evAt tr .BrokenDH j ∧ (j < i ∨ thm7PQ b pqpk tr))

def Thm7Excuse_case1WithoutCompromisedPQSPK (b : Participant) (ikB spk pqpk : Bytes) (i : Nat) (tr : ExecTrace) : Prop :=
  (∃ j, evAt tr (.CompromisedIK b ikB) j ∧ (j < i ∨ (ev tr (.CompromisedSPK b spk) ∧ ev tr .BrokenKEM))) ∨
  (∃ j, evAt tr .BrokenDH j ∧ (j < i ∨ thm7PQ b pqpk tr))

def Thm7Excuse_case3WithoutBrokenKEM (b : Participant) (ikB spk pqpk : Bytes) (i : Nat) (tr : ExecTrace) : Prop :=
  (∃ j, evAt tr (.CompromisedIK b ikB) j ∧ (j < i ∨ (ev tr (.CompromisedSPK b spk) ∧ thm7PQ b pqpk tr))) ∨
  (∃ j, evAt tr .BrokenDH j ∧ (j < i ∨ ev tr (.CompromisedPQSPK b pqpk)))

def Thm7Excuse_case3WithoutCompromisedPQSPK (b : Participant) (ikB spk pqpk : Bytes) (i : Nat) (tr : ExecTrace) : Prop :=
  (∃ j, evAt tr (.CompromisedIK b ikB) j ∧ (j < i ∨ (ev tr (.CompromisedSPK b spk) ∧ thm7PQ b pqpk tr))) ∨
  (∃ j, evAt tr .BrokenDH j ∧ (j < i ∨ ev tr .BrokenKEM))

abbrev ResponderSecrecy_case1WithoutBrokenKEM : Prop := ResponderSecrecyWith Thm7Excuse_case1WithoutBrokenKEM
abbrev ResponderSecrecy_case1WithoutCompromisedPQSPK : Prop := ResponderSecrecyWith Thm7Excuse_case1WithoutCompromisedPQSPK
abbrev ResponderSecrecy_case3WithoutBrokenKEM : Prop := ResponderSecrecyWith Thm7Excuse_case3WithoutBrokenKEM
abbrev ResponderSecrecy_case3WithoutCompromisedPQSPK : Prop := ResponderSecrecyWith Thm7Excuse_case3WithoutCompromisedPQSPK

theorem thm7Excuse_of_mutantExcuse (b : Participant) (ikB spk pqpk : Bytes) (i : Nat) (tr : ExecTrace) :
    (Thm7Excuse_case1WithoutBrokenKEM b ikB spk pqpk i tr → AliceHandshakeWasCompromised b ikB spk pqpk i tr) ∧
    (Thm7Excuse_case1WithoutCompromisedPQSPK b ikB spk pqpk i tr → AliceHandshakeWasCompromised b ikB spk pqpk i tr) ∧
    (Thm7Excuse_case3WithoutBrokenKEM b ikB spk pqpk i tr → AliceHandshakeWasCompromised b ikB spk pqpk i tr) ∧
    (Thm7Excuse_case3WithoutCompromisedPQSPK b ikB spk pqpk i tr → AliceHandshakeWasCompromised b ikB spk pqpk i tr) :=
  ⟨fun | .inl ⟨j, hj, .inl h⟩ => .inl ⟨j, hj, .inl h⟩
       | .inl ⟨j, hj, .inr ⟨hS, hP⟩⟩ => .inl ⟨j, hj, .inr ⟨hS, .inl hP⟩⟩ | .inr h => .inr h,
   fun | .inl ⟨j, hj, .inl h⟩ => .inl ⟨j, hj, .inl h⟩
       | .inl ⟨j, hj, .inr ⟨hS, hK⟩⟩ => .inl ⟨j, hj, .inr ⟨hS, .inr hK⟩⟩ | .inr h => .inr h,
   fun | .inl h => .inl h | .inr ⟨j, hj, .inl h⟩ => .inr ⟨j, hj, .inl h⟩
       | .inr ⟨j, hj, .inr hP⟩ => .inr ⟨j, hj, .inr (.inl hP)⟩,
   fun | .inl h => .inl h | .inr ⟨j, hj, .inl h⟩ => .inr ⟨j, hj, .inl h⟩
       | .inr ⟨j, hj, .inr hK⟩ => .inr ⟨j, hj, .inr (.inr hK)⟩⟩

theorem not_ResponderSecrecy_case1WithoutBrokenKEM : ¬ ResponderSecrecy_case1WithoutBrokenKEM :=
  refute7_of (witT7C1 true) fun w => by
    rintro (⟨j, hj, hlt | ⟨_, hP⟩⟩ | ⟨j, hj, _⟩)
    · exact not_loggedBefore_of_singleton (k := 31) (w.evIdx_eq isCompIK_imp) rfl (by decide) ⟨j, hj, hlt⟩
    · exact w.no_ev isCompPQ_imp rfl rfl hP
    · exact w.no_ev isBrokenDH_imp rfl rfl ⟨j, hj⟩

theorem not_ResponderSecrecy_case1WithoutCompromisedPQSPK : ¬ ResponderSecrecy_case1WithoutCompromisedPQSPK :=
  refute7_of (witT7C1 false) fun w => by
    rintro (⟨j, hj, hlt | ⟨_, hK'⟩⟩ | ⟨j, hj, _⟩)
    · exact not_loggedBefore_of_singleton (k := 31) (w.evIdx_eq isCompIK_imp) rfl (by decide) ⟨j, hj, hlt⟩
    · exact w.no_ev isBrokenKEM_imp rfl rfl hK'
    · exact w.no_ev isBrokenDH_imp rfl rfl ⟨j, hj⟩

theorem not_ResponderSecrecy_case3WithoutBrokenKEM : ¬ ResponderSecrecy_case3WithoutBrokenKEM :=
  refute7_of (witT7C3 true) fun w => by
    rintro (⟨j, hj, _⟩ | ⟨j, hj, hlt | hP⟩)
    · exact w.no_ev isCompIK_imp rfl rfl ⟨j, hj⟩
    · exact not_loggedBefore_of_singleton (k := 31) (w.evIdx_eq isBrokenDH_imp) rfl (by decide) ⟨j, hj, hlt⟩
    · exact w.no_ev isCompPQ_imp rfl rfl hP

theorem not_ResponderSecrecy_case3WithoutCompromisedPQSPK : ¬ ResponderSecrecy_case3WithoutCompromisedPQSPK :=
  refute7_of (witT7C3 false) fun w => by
    rintro (⟨j, hj, _⟩ | ⟨j, hj, hlt | hK'⟩)
    · exact w.no_ev isCompIK_imp rfl rfl ⟨j, hj⟩
    · exact not_loggedBefore_of_singleton (k := 31) (w.evIdx_eq isBrokenDH_imp) rfl (by decide) ⟨j, hj, hlt⟩
    · exact w.no_ev isBrokenKEM_imp rfl rfl hK'

end Thm7Inner

/-! ## Inner OPK Disjunctions in `BobHandshakeWasCompromised` -/

section Thm9Inner

abbrev hasOpkComp (b : Participant) (opk : Option Bytes) (i : Nat) (tr : ExecTrace) : Prop :=
  ∃ o, opk = some o ∧ LoggedBefore (.CompromisedOPK b o) i tr

def Thm9Excuse_case2WithoutCompromisedOPK (b a : Participant) (ikB ikA spk pqpk : Bytes)
    (opk : Option Bytes) (i : Nat) (tr : ExecTrace) : Prop :=
  (∃ k : Fin 7, k ≠ 2 ∧ Thm9Case b a ikB ikA spk pqpk opk i tr k) ∨
  (ev tr (.CompromisedIK b ikB) ∧ ev tr (.CompromisedSPK b spk) ∧ ev tr (.CompromisedPQSPK b pqpk) ∧ opk = none)

def Thm9Excuse_case2WithoutAbsentOPK (b a : Participant) (ikB ikA spk pqpk : Bytes)
    (opk : Option Bytes) (i : Nat) (tr : ExecTrace) : Prop :=
  (∃ k : Fin 7, k ≠ 2 ∧ Thm9Case b a ikB ikA spk pqpk opk i tr k) ∨
  (ev tr (.CompromisedIK b ikB) ∧ ev tr (.CompromisedSPK b spk) ∧ ev tr (.CompromisedPQSPK b pqpk) ∧
    hasOpkComp b opk i tr)

def Thm9Excuse_case3WithoutCompromisedOPK (b a : Participant) (ikB ikA spk pqpk : Bytes)
    (opk : Option Bytes) (i : Nat) (tr : ExecTrace) : Prop :=
  (∃ k : Fin 7, k ≠ 3 ∧ Thm9Case b a ikB ikA spk pqpk opk i tr k) ∨
  (ev tr (.CompromisedIK b ikB) ∧ ev tr (.CompromisedSPK b spk) ∧ ev tr .BrokenKEM ∧ opk = none)

def Thm9Excuse_case3WithoutAbsentOPK (b a : Participant) (ikB ikA spk pqpk : Bytes)
    (opk : Option Bytes) (i : Nat) (tr : ExecTrace) : Prop :=
  (∃ k : Fin 7, k ≠ 3 ∧ Thm9Case b a ikB ikA spk pqpk opk i tr k) ∨
  (ev tr (.CompromisedIK b ikB) ∧ ev tr (.CompromisedSPK b spk) ∧ ev tr .BrokenKEM ∧ hasOpkComp b opk i tr)

abbrev InitiatorSecrecy_case2WithoutCompromisedOPK : Prop := InitiatorSecrecyWith Thm9Excuse_case2WithoutCompromisedOPK
abbrev InitiatorSecrecy_case2WithoutAbsentOPK : Prop := InitiatorSecrecyWith Thm9Excuse_case2WithoutAbsentOPK
abbrev InitiatorSecrecy_case3WithoutCompromisedOPK : Prop := InitiatorSecrecyWith Thm9Excuse_case3WithoutCompromisedOPK
abbrev InitiatorSecrecy_case3WithoutAbsentOPK : Prop := InitiatorSecrecyWith Thm9Excuse_case3WithoutAbsentOPK

theorem thm9Excuse_of_mutantExcuse (b a : Participant) (ikB ikA spk pqpk : Bytes)
    (opk : Option Bytes) (i : Nat) (tr : ExecTrace) :
    (Thm9Excuse_case2WithoutCompromisedOPK b a ikB ikA spk pqpk opk i tr → BobHandshakeWasCompromised b a ikB ikA spk pqpk opk i tr) ∧
    (Thm9Excuse_case2WithoutAbsentOPK b a ikB ikA spk pqpk opk i tr → BobHandshakeWasCompromised b a ikB ikA spk pqpk opk i tr) ∧
    (Thm9Excuse_case3WithoutCompromisedOPK b a ikB ikA spk pqpk opk i tr → BobHandshakeWasCompromised b a ikB ikA spk pqpk opk i tr) ∧
    (Thm9Excuse_case3WithoutAbsentOPK b a ikB ikA spk pqpk opk i tr → BobHandshakeWasCompromised b a ikB ikA spk pqpk opk i tr) :=
  let to9 := (thm9Excuse_iff_exists_case b a ikB ikA spk pqpk opk i tr).mpr
  ⟨fun | .inl ⟨k, _, h⟩ => to9 ⟨k, h⟩ | .inr ⟨hI, hS, hP, hO⟩ => to9 ⟨2, hI, hS, hP, .inl hO⟩,
   fun | .inl ⟨k, _, h⟩ => to9 ⟨k, h⟩ | .inr ⟨hI, hS, hP, hO⟩ => to9 ⟨2, hI, hS, hP, .inr hO⟩,
   fun | .inl ⟨k, _, h⟩ => to9 ⟨k, h⟩ | .inr ⟨hI, hS, hK, hO⟩ => to9 ⟨3, hI, hS, hK, .inl hO⟩,
   fun | .inl ⟨k, _, h⟩ => to9 ⟨k, h⟩ | .inr ⟨hI, hS, hK, hO⟩ => to9 ⟨3, hI, hS, hK, .inr hO⟩⟩

theorem not_InitiatorSecrecy_case2WithoutCompromisedOPK : ¬ InitiatorSecrecy_case2WithoutCompromisedOPK :=
  refute9_of (witT9C23_opk false) fun w => fun
    | .inl ⟨_, hk, hCase⟩ => thm9_no_other_of_case23 false (w.evIdx_eq (isCompIkOf_imp "alice"))
        (w.evIdx_eq isCompSPK_imp) (w.evIdx_eq isBrokenKEM_imp) (w.evIdx_eq isBrokenDH_imp) hk hCase
    | .inr ⟨_, _, _, h⟩ => nomatch h

theorem not_InitiatorSecrecy_case2WithoutAbsentOPK : ¬ InitiatorSecrecy_case2WithoutAbsentOPK :=
  refute9_of (witT9C23 false) fun w => fun
    | .inl ⟨_, hk, hCase⟩ => thm9_no_other_of_case23 false (w.evIdx_eq (isCompIkOf_imp "alice"))
        (w.evIdx_eq isCompSPK_imp) (w.evIdx_eq isBrokenKEM_imp) (w.evIdx_eq isBrokenDH_imp) hk hCase
    | .inr ⟨_, _, _, _, h, _⟩ => nomatch h

theorem not_InitiatorSecrecy_case3WithoutCompromisedOPK : ¬ InitiatorSecrecy_case3WithoutCompromisedOPK :=
  refute9_of (witT9C23_opk true) fun w => fun
    | .inl ⟨_, hk, hCase⟩ => thm9_no_other_of_case23 true (w.evIdx_eq (isCompIkOf_imp "alice"))
        (w.evIdx_eq isCompSPK_imp) (w.evIdx_eq isCompPQ_imp) (w.evIdx_eq isBrokenDH_imp) hk hCase
    | .inr ⟨_, _, _, h⟩ => nomatch h

theorem not_InitiatorSecrecy_case3WithoutAbsentOPK : ¬ InitiatorSecrecy_case3WithoutAbsentOPK :=
  refute9_of (witT9C23 true) fun w => fun
    | .inl ⟨_, hk, hCase⟩ => thm9_no_other_of_case23 true (w.evIdx_eq (isCompIkOf_imp "alice"))
        (w.evIdx_eq isCompSPK_imp) (w.evIdx_eq isCompPQ_imp) (w.evIdx_eq isBrokenDH_imp) hk hCase
    | .inr ⟨_, _, _, _, h, _⟩ => nomatch h

end Thm9Inner

/-! ## Post-Exchange Temporal Ordering in `BobHandshakeWasCompromised` -/

section R2

def LoggedAtOrAfter (ev : PQXDHEvent) (i : Nat) (tr : ExecTrace) : Prop := ∃ j, evAt tr ev j ∧ i ≤ j

def Thm9CaseAfter (After : PQXDHEvent → Nat → ExecTrace → Prop)
    (b a : Participant) (ikB ikA spk pqpk : Bytes) (opk : Option Bytes) (i : Nat) (tr : ExecTrace) : Fin 7 → Prop
  | 0 => LoggedBefore (.CompromisedIK a ikA) i tr
  | 1 => LoggedBefore (.CompromisedSPK b spk) i tr
  | 2 => After (.CompromisedIK b ikB) i tr ∧ After (.CompromisedSPK b spk) i tr ∧
      After (.CompromisedPQSPK b pqpk) i tr ∧ OPKAbsentOrCompromised b opk i tr
  | 3 => After (.CompromisedIK b ikB) i tr ∧ After (.CompromisedSPK b spk) i tr ∧
      After .BrokenKEM i tr ∧ OPKAbsentOrCompromised b opk i tr
  | 4 => LoggedBefore .BrokenDH i tr
  | 5 => After .BrokenDH i tr ∧ After (.CompromisedPQSPK b pqpk) i tr
  | 6 => After .BrokenDH i tr ∧ After .BrokenKEM i tr

def Thm9ExcuseAfter (After : PQXDHEvent → Nat → ExecTrace → Prop)
    (b a : Participant) (ikB ikA spk pqpk : Bytes) (opk : Option Bytes) (i : Nat) (tr : ExecTrace) : Prop :=
  ∃ k, Thm9CaseAfter After b a ikB ikA spk pqpk opk i tr k

theorem thm9CaseAfter_real (b a : Participant) (ikB ikA spk pqpk : Bytes)
    (opk : Option Bytes) (i : Nat) (tr : ExecTrace) (k : Fin 7) :
    Thm9CaseAfter (fun ev _ tr => tr.EventLogged ev) b a ikB ikA spk pqpk opk i tr k ↔
      Thm9Case b a ikB ikA spk pqpk opk i tr k := match k with | 0 | 1 | 2 | 3 | 4 | 5 | 6 => Iff.rfl

theorem thm9ExcuseAfter_real (b a : Participant) (ikB ikA spk pqpk : Bytes)
    (opk : Option Bytes) (i : Nat) (tr : ExecTrace) :
    Thm9ExcuseAfter (fun ev _ tr => tr.EventLogged ev) b a ikB ikA spk pqpk opk i tr ↔
      BobHandshakeWasCompromised b a ikB ikA spk pqpk opk i tr :=
  (exists_congr (thm9CaseAfter_real b a ikB ikA spk pqpk opk i tr)).trans
    (thm9Excuse_iff_exists_case b a ikB ikA spk pqpk opk i tr).symm

theorem initiatorSecrecyAfter_real :
    InitiatorSecrecyWith (Thm9ExcuseAfter (fun ev _ tr => tr.EventLogged ev)) ↔ BobResponderSecrecy :=
  initiatorSecrecyWith_iff thm9ExcuseAfter_real

abbrev Thm9Case_strictAfter : Participant → Participant → Bytes → Bytes → Bytes → Bytes →
    Option Bytes → Nat → ExecTrace → Fin 7 → Prop := Thm9CaseAfter LoggedAtOrAfter
abbrev Thm9Excuse_strictAfter : Participant → Participant → Bytes → Bytes → Bytes → Bytes →
    Option Bytes → Nat → ExecTrace → Prop := Thm9ExcuseAfter LoggedAtOrAfter
abbrev InitiatorSecrecyQuery_strictAfter (tr : ExecTrace) (Knows : Bytes → Prop) : Prop :=
  InitiatorSecrecyQueryWith Thm9Excuse_strictAfter tr Knows
abbrev Thm9_strictAfter : Prop := InitiatorSecrecyWith Thm9Excuse_strictAfter

theorem splitCompromise_refutesStrictAfterThm9 : (∃ tr b a ikB ikA spk pqpk opk ek ct keys i k,
      tr.Reachable reachability ∧ evAt tr (.BobDone b a ikB ikA spk pqpk opk ek ct keys) i ∧
      IsHandshakeBlock keys k ∧ k.AttackerKnows tr ∧ ¬ SessionStateExposed tr keys k ∧
      BobHandshakeWasCompromised b a ikB ikA spk pqpk opk i tr ∧
      ¬ InitiatorSecrecyQuery_strictAfter tr (fun t => t.AttackerKnows tr)) ∧ ¬ Thm9_strictAfter := by
  obtain ⟨w, hEv, hK⟩ := witR2_bundle
  have hNoStrict :
      ¬ Thm9Excuse_strictAfter "bob" "alice" (dhPk ikB) (dhPk ikA) (dhPk spkB) (kemPk pqskB) none 42 trR2 := by
    rintro ⟨c, hc⟩; revert hc; match c with
    | 0 => exact not_loggedBefore_of_none (w.evIdx_eq (isCompIkOf_imp "alice")) rfl
    | 1 => exact not_loggedBefore_of_singleton (k := 49) (w.evIdx_eq isCompSPK_imp) rfl (by decide)
    | 2 | 3 => exact fun ⟨⟨_, hj, hle⟩, _⟩ =>
        not_atOrAfter_of_singleton (k := 22) hj (w.evIdx_eq (isCompIkOf_imp "bob")) rfl (by decide) hle
    | 4 => exact not_loggedBefore_of_none (w.evIdx_eq isBrokenDH_imp) rfl
    | 5 | 6 => exact fun ⟨⟨j, hj, _⟩, _⟩ => w.no_ev isBrokenDH_imp rfl rfl ⟨j, hj⟩
  have hNoQuery : ¬ InitiatorSecrecyQuery_strictAfter trR2 (fun t => t.AttackerKnows trR2) := fun hq =>
    (hq "bob" "alice" (dhPk ikB) (dhPk ikA) (dhPk spkB) (kemPk pqskB) none trR2_out.ek trR2_out.ct
      trR2_keys 42 hEv trR2_keys.rk (.inl rfl) (hK (.inl rfl))).elim hNoStrict (w.noSSE _ _)
  exact ⟨⟨trR2, "bob", "alice", dhPk ikB, dhPk ikA, dhPk spkB, kemPk pqskB, none, trR2_out.ek,
      trR2_out.ct, trR2_keys, 42, trR2_keys.rk, w.reach, hEv, .inl rfl, hK (.inl rfl), w.noSSE _ _,
      .inr (.inl ⟨⟨22, w.compLogged _ (.head _)⟩, ⟨49, w.compLogged _ (.tail _ (.head _))⟩,
        .inl rfl, .inl ⟨51, w.compLogged _ (.tail _ (.tail _ (.head _)))⟩⟩),
      hNoQuery⟩, fun hAll => hNoQuery (hAll trR2 w.reach)⟩

theorem not_Thm9_strictAfter : ¬ Thm9_strictAfter := splitCompromise_refutesStrictAfterThm9.2

end R2

/-! ## Pre-Exchange Index-Gap Bounds -/

section BoundsGap

def LoggedBeforeGap (g : Nat) (ev : PQXDHEvent) (i : Nat) (tr : ExecTrace) : Prop :=
  ∃ j, evAt tr ev j ∧ j + g < i

theorem loggedBeforeGap_zero (ev : PQXDHEvent) (i : Nat) (tr : ExecTrace) :
    LoggedBeforeGap 0 ev i tr ↔ LoggedBefore ev i tr := Iff.rfl

def Thm7ExcuseGap (gIK gDH : Nat) (b : Participant) (ikB spk pqpk : Bytes) (i : Nat) (tr : ExecTrace) : Prop :=
  (∃ j, evAt tr (.CompromisedIK b ikB) j ∧ (j + gIK < i ∨ (ev tr (.CompromisedSPK b spk) ∧ thm7PQ b pqpk tr))) ∨
  (∃ j, evAt tr .BrokenDH j ∧ (j + gDH < i ∨ thm7PQ b pqpk tr))

def ResponderSecrecyGap (gIK gDH : Nat) : Prop := ResponderSecrecyWith (Thm7ExcuseGap gIK gDH)
theorem responderSecrecyGap_zero : ResponderSecrecyGap 0 0 ↔ AliceInitiatorSecrecy := Iff.rfl

def Thm9CaseGap (gIKA gSPK gDH : Nat) (b a : Participant) (ikB ikA spk pqpk : Bytes)
    (opk : Option Bytes) (i : Nat) (tr : ExecTrace) : Fin 7 → Prop
  | 0 => LoggedBeforeGap gIKA (.CompromisedIK a ikA) i tr
  | 1 => LoggedBeforeGap gSPK (.CompromisedSPK b spk) i tr
  | 2 => ev tr (.CompromisedIK b ikB) ∧ ev tr (.CompromisedSPK b spk) ∧
      ev tr (.CompromisedPQSPK b pqpk) ∧ OPKAbsentOrCompromised b opk i tr
  | 3 => ev tr (.CompromisedIK b ikB) ∧ ev tr (.CompromisedSPK b spk) ∧
      ev tr .BrokenKEM ∧ OPKAbsentOrCompromised b opk i tr
  | 4 => LoggedBeforeGap gDH .BrokenDH i tr
  | 5 => ev tr .BrokenDH ∧ ev tr (.CompromisedPQSPK b pqpk)
  | 6 => ev tr .BrokenDH ∧ ev tr .BrokenKEM

def Thm9ExcuseGap (gIKA gSPK gDH : Nat) (b a : Participant) (ikB ikA spk pqpk : Bytes)
    (opk : Option Bytes) (i : Nat) (tr : ExecTrace) : Prop :=
  ∃ k, Thm9CaseGap gIKA gSPK gDH b a ikB ikA spk pqpk opk i tr k

def InitiatorSecrecyGap (gIKA gSPK gDH : Nat) : Prop := InitiatorSecrecyWith (Thm9ExcuseGap gIKA gSPK gDH)

theorem thm9CaseGap_zero (b a : Participant) (ikB ikA spk pqpk : Bytes)
    (opk : Option Bytes) (i : Nat) (tr : ExecTrace) (k : Fin 7) :
    Thm9CaseGap 0 0 0 b a ikB ikA spk pqpk opk i tr k ↔ Thm9Case b a ikB ikA spk pqpk opk i tr k :=
  match k with | 0 | 1 | 2 | 3 | 4 | 5 | 6 => Iff.rfl

theorem initiatorSecrecyGap_zero : InitiatorSecrecyGap 0 0 0 ↔ BobResponderSecrecy :=
  initiatorSecrecyWith_iff fun b a ikB ikA spk pqpk opk i tr =>
    (exists_congr (thm9CaseGap_zero b a ikB ikA spk pqpk opk i tr)).trans
      (thm9Excuse_iff_exists_case b a ikB ikA spk pqpk opk i tr).symm

private theorem not_loggedBeforeGap_of_singleton {tr : ExecTrace} {p : PQXDHEvent → Bool}
    {e : PQXDHEvent} {g i k : Nat} (hidx : evIdx tr p = [k]) (hp : p e = true) (hg : i - k ≤ g) :
    ¬ LoggedBeforeGap g e i tr := fun ⟨_, hj, hlt⟩ => not_gap_lt_of_singleton hj hidx hp hg hlt

private theorem not_loggedBeforeGap_of_none {tr : ExecTrace} {p : PQXDHEvent → Bool}
    {e : PQXDHEvent} {g i : Nat} (hidx : evIdx tr p = []) (hp : p e = true) :
    ¬ LoggedBeforeGap g e i tr := fun ⟨j, hj, _⟩ => not_logged hidx hp ⟨j, hj⟩

theorem not_ResponderSecrecyGap_ik : ¬ ResponderSecrecyGap 11 0 :=
  refute7_of witIKB_bundle fun w => by
    rintro (⟨j, hj, hlt | ⟨hS, _⟩⟩ | ⟨j, hj, _⟩)
    · exact not_gap_lt_of_singleton (k := 22) hj (w.evIdx_eq isCompIK_imp) rfl (by decide) hlt
    · exact w.no_ev isCompSPK_imp rfl rfl hS
    · exact w.no_ev isBrokenDH_imp rfl rfl ⟨j, hj⟩

theorem not_ResponderSecrecyGap_dh : ¬ ResponderSecrecyGap 0 11 :=
  refute7_of witBrokenDHA_bundle fun w => by
    rintro (⟨j, hj, _⟩ | ⟨j, hj, hlt | hP | hK'⟩)
    · exact w.no_ev isCompIK_imp rfl rfl ⟨j, hj⟩
    · exact not_gap_lt_of_singleton (k := 22) hj (w.evIdx_eq isBrokenDH_imp) rfl (by decide) hlt
    · exact w.no_ev isCompPQ_imp rfl rfl hP
    · exact w.no_ev isBrokenKEM_imp rfl rfl hK'

theorem not_InitiatorSecrecyGap_ikA : ¬ InitiatorSecrecyGap 7 0 0 :=
  refute9_of ⟨witIKA_bundle.1, witIKA_bundle.2.1, witIKA_bundle.2.2.1⟩ fun w => by
    rintro ⟨k, hk⟩; revert hk; match k with
    | 0 => exact not_loggedBeforeGap_of_singleton (k := 22) (w.evIdx_eq isCompIK_imp) rfl (by decide)
    | 1 => exact not_loggedBeforeGap_of_none (w.evIdx_eq isCompSPK_imp) rfl
    | 2 | 3 => exact fun ⟨_, hS, _⟩ => w.no_ev isCompSPK_imp rfl rfl hS
    | 4 => exact not_loggedBeforeGap_of_none (w.evIdx_eq isBrokenDH_imp) rfl
    | 5 | 6 => exact fun ⟨hD, _⟩ => w.no_ev isBrokenDH_imp rfl rfl hD

theorem not_InitiatorSecrecyGap_spk : ¬ InitiatorSecrecyGap 0 7 0 :=
  refute9_of ⟨witSPKB_bundle.1, witSPKB_bundle.2.1, witSPKB_bundle.2.2.1⟩ fun w => by
    rintro ⟨k, hk⟩; revert hk; match k with
    | 0 => exact not_loggedBeforeGap_of_none (w.evIdx_eq isCompIK_imp) rfl
    | 1 => exact not_loggedBeforeGap_of_singleton (k := 22) (w.evIdx_eq isCompSPK_imp) rfl (by decide)
    | 2 | 3 => exact fun ⟨hI, _⟩ => w.no_ev isCompIK_imp rfl rfl hI
    | 4 => exact not_loggedBeforeGap_of_none (w.evIdx_eq isBrokenDH_imp) rfl
    | 5 | 6 => exact fun ⟨hD, _⟩ => w.no_ev isBrokenDH_imp rfl rfl hD

theorem not_InitiatorSecrecyGap_dh : ¬ InitiatorSecrecyGap 0 0 7 :=
  refute9_of ⟨witBrokenDHB_bundle.1, witBrokenDHB_bundle.2.1, witBrokenDHB_bundle.2.2.1⟩ fun w => by
    rintro ⟨k, hk⟩; revert hk; match k with
    | 0 => exact not_loggedBeforeGap_of_none (w.evIdx_eq isCompIK_imp) rfl
    | 1 => exact not_loggedBeforeGap_of_none (w.evIdx_eq isCompSPK_imp) rfl
    | 2 | 3 => exact fun ⟨hI, _⟩ => w.no_ev isCompIK_imp rfl rfl hI
    | 4 => exact not_loggedBeforeGap_of_singleton (k := 22) (w.evIdx_eq isBrokenDH_imp) rfl (by decide)
    | 5 => exact fun ⟨_, hP⟩ => w.no_ev isCompPQ_imp rfl rfl hP
    | 6 => exact fun ⟨_, hK'⟩ => w.no_ev isBrokenKEM_imp rfl rfl hK'

end BoundsGap

end Symbolic.Proofs.Tests.Model.ExplanationTightness.PQXDHSecrecy
