/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.COMPOSED.CompTrace -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.UA.ClassicalBridge -- proof-setup: allow-public-import
import Symbolic.Proofs.DyWP.CompStepWP
public import Symbolic.Proofs.LegacyFromInit.AsmSecure
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Actions.ProtocolEvent

/-!
# CLI-Level Excuse Coverage on Break-Free Traces

Characterizes which model compromise excuses and queries remain active on CLI-explained traces
without quantum break or inversion events (`BreakFree evs`). Every `Explains` witness of a
`BreakFree` CLI trace satisfies `NoBreak` (`noBreak_explains`), eliminating all `BrokenDH`,
`BrokenKEM`, and dishonest `IdentityRegistered` disjuncts from the PQXDH and Triple Ratchet
compromise predicates and making `HNDLQuery` follow from `ForwardSecrecyQuery`
(`asmSecure_iff_without_hndl`).
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Tests.Model.ExplanationTightness.CliCoverage

open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal.HwEvents (CliEvent)
open Symbolic.Proofs.DyWP.CompStepWP (
  preserves_aliceStart preserves_bobStart preserves_compromiseIK preserves_compromiseOPK
  preserves_compromisePQSPK preserves_compromiseSPK preserves_exposeKey preserves_exposeSkipped
  preserves_exposeSpqr preserves_genOneTimePrekey preserves_genPQPrekey preserves_genSignedPrekey
  preserves_messageDecrypt preserves_messageDecryptSkipped preserves_messageEncrypt
  preserves_messageEncryptAbort preserves_registerIdentity preserves_sendMessage)
open Symbolic.Proofs.Swarm.UA.ClassicalBridge (BreakFree breakFree_of_cons breakFree_append)
open Symbolic.Swarm.COMPOSED.CompTrace (Preserves CEvE NetE PQEvE PQStE PQXDHEntry RndE TREvE TRStE
  eventLogged_append_other_iff eventLogged_append_same_iff)
open DY DY.Libsignal DY.Libsignal.TripleRatchet DY.Libsignal.PQXDH
open DY.Libsignal.Composed DY.Libsignal.Composed.Refinement

/-! ## `NoBreak` Invariant -/

/-- True on quantum-break (`BrokenDH`, `BrokenKEM`) and dishonest `IdentityRegistered` events. -/
def isBreak : PQXDHEvent → Bool
  | .BrokenDH | .BrokenKEM | .IdentityRegistered _ _ _ false => true
  | _ => false

/-- No `BrokenDH`, `BrokenKEM`, or dishonest `IdentityRegistered` event is logged in `tr`. -/
def NoBreak (tr : ExecTrace) : Prop := ∀ ev : PQXDHEvent, tr.EventLogged ev → isBreak ev = false

theorem noBreak_nil : NoBreak (Trace.nil : ExecTrace) := by
  rintro _ ⟨_, h⟩
  simp only [DY.Trace.EventLoggedAt_eq_1, DY.Trace.at?, DY.Trace.nil_length_not_lt, ↓reduceDIte,
    reduceCtorEq] at h

theorem noBreak_append_other {E : Type} [ExecTraceTypes.Has E] {tr : ExecTrace} (hok : NoBreak tr)
    (e : E) (hnone : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option PQXDHEntry) = none) :
    NoBreak (tr.append e) := fun ev h => hok ev ((eventLogged_append_other_iff hnone).1 h)

theorem noBreak_append_pqEv {tr : ExecTrace} (hok : NoBreak tr) (ev₀ : PQXDHEvent)
    (hev : isBreak ev₀ = false) : NoBreak (tr.append (PQEvE ev₀)) := fun ev h =>
  (eventLogged_append_same_iff.1 h).elim (hok ev) (fun h' => h' ▸ hev)

/-! ## Non-Break Transitions Preserve `NoBreak` -/

private theorem nb_net (tr : ExecTrace) (m : Bytes) (h : NoBreak tr) :
    NoBreak (tr.append (NetE m)) := noBreak_append_other h (NetE m) rfl
private theorem nb_rnd (tr : ExecTrace) (k : Nat) (h : NoBreak tr) :
    NoBreak (tr.append (RndE k)) := noBreak_append_other h (RndE k) rfl
private theorem nb_pqSt (tr : ExecTrace) (p : Participant) (s : PQXDHState) (h : NoBreak tr) :
    NoBreak (tr.append (PQStE p s)) := noBreak_append_other h (PQStE p s) rfl
private theorem nb_trEv (tr : ExecTrace) (e : TREvent) (h : NoBreak tr) :
    NoBreak (tr.append (TREvE e)) := noBreak_append_other h (TREvE e) rfl
private theorem nb_cEv (tr : ExecTrace) (e : ComposedEvent) (h : NoBreak tr) :
    NoBreak (tr.append (CEvE e)) := noBreak_append_other h (CEvE e) rfl
private theorem nb_trSt (tr : ExecTrace) (p : Participant) (s : TRState) (h : NoBreak tr) :
    NoBreak (tr.append (TRStE p s)) := noBreak_append_other h (TRStE p s) rfl

/-! ## Unconstrained `Step` vs CLI-Allowed Steps -/

private theorem not_noBreak_runTrace_break {r : ProtocolSetup} {s : Step} {ev : PQXDHEvent}
    (hb : isBreak ev = true)
    (hstep : reachability.step s.toInput = ⟨Unit, ProtocolEvent.logEvent ev⟩) :
    ¬ NoBreak (runTrace r [s]) := fun h => by
  have htr : runTrace r [s] = (setupTrace r).append (PQEvE ev) := by
    dsimp only [runTrace, runSteps, Step.next, stepIn]; rw [hstep]
    rw [DY.ProtocolEvent.logEvent_eq_1, DY.appendEntry_eq_1,
      DY.Traceful.run_bind, DY.Traceful.run_mk]
    dsimp only; rw [DY.Traceful.run_pure]
  have hlog : (runTrace r [s]).EventLogged ev := htr ▸ eventLogged_append_same_iff.2 (.inr rfl)
  rw [h ev hlog] at hb; cases hb

theorem not_noBreak_runTrace_breakDH (r : ProtocolSetup) : ¬ NoBreak (runTrace r [.breakDH]) :=
  not_noBreak_runTrace_break (ev := .BrokenDH) rfl (by
    dsimp only [Step.toInput]
    exact (DY.ReachabilityConfig.HasStep.pf_step (config1 := PQXDH.breakDH.reachability)
      (config2 := reachability) ()).symm)

theorem not_noBreak_runTrace_breakKEM (r : ProtocolSetup) : ¬ NoBreak (runTrace r [.breakKEM]) :=
  not_noBreak_runTrace_break (ev := .BrokenKEM) rfl (by
    dsimp only [Step.toInput]
    exact (DY.ReachabilityConfig.HasStep.pf_step (config1 := PQXDH.breakKEM.reachability)
      (config2 := reachability) ()).symm)

/-- Post-setup steps permitted by `MatchesEvents` on `BreakFree` CLI events. -/
def Step.CliAllowed (s : Step) : Prop := s.cls = .invisible ∨ s.cls = .party ∨ s.IsLeak

theorem Step.preserves_noBreak (s : Step) (hs : s.cls = .setup ∨ Step.CliAllowed s) :
    Preserves NoBreak (reachability.step s.toInput).2 := by
  cases s with
  | network m => exact preserves_sendMessage nb_net m
  | registerIdentity p =>
    exact preserves_registerIdentity nb_net nb_rnd
      (fun _ _ _ _ h => noBreak_append_pqEv h _ rfl) (fun _ p _ h => nb_pqSt _ p _ h) p
  | genSignedPrekey b i =>
    exact preserves_genSignedPrekey nb_net nb_rnd
      (fun _ _ _ h => noBreak_append_pqEv h _ rfl) (fun _ p _ h => nb_pqSt _ p _ h) b i
  | genPQPrekey b i =>
    exact preserves_genPQPrekey nb_net nb_rnd
      (fun _ _ _ h => noBreak_append_pqEv h _ rfl) (fun _ p _ h => nb_pqSt _ p _ h) b i
  | genOneTimePrekey b =>
    exact preserves_genOneTimePrekey nb_net nb_rnd
      (fun _ _ _ h => noBreak_append_pqEv h _ rfl) (fun _ p _ h => nb_pqSt _ p _ h) b
  | aliceStart a b i r h =>
    exact preserves_aliceStart nb_net nb_rnd
      (fun _ _ _ _ _ _ _ _ _ _ _ h => noBreak_append_pqEv h _ rfl) nb_trEv nb_cEv nb_trSt a b i r h
  | bobStart b a kh r mh p s =>
    exact preserves_bobStart nb_net nb_rnd
      (fun _ _ _ h => noBreak_append_pqEv h _ rfl)
      (fun _ _ _ _ _ _ _ _ _ _ _ h => noBreak_append_pqEv h _ rfl) nb_trEv nb_cEv nb_trSt
      b a kh r mh p s
  | messageEncrypt m s c p => exact preserves_messageEncrypt nb_net nb_rnd nb_trEv nb_trSt m s c p
  | messageEncryptAbort m s => exact preserves_messageEncryptAbort nb_rnd m s
  | messageDecrypt m s msg p sp =>
    exact preserves_messageDecrypt nb_net nb_rnd nb_trEv nb_trSt m s msg p sp
  | messageDecryptSkipped m s msg sk p sp =>
    exact preserves_messageDecryptSkipped nb_net nb_trEv nb_trSt m s msg sk p sp
  | exposeKey m s k => exact preserves_exposeKey nb_net nb_trEv m s k
  | exposeSpqr m s => exact preserves_exposeSpqr nb_net nb_trEv m s
  | exposeSkipped sk => exact preserves_exposeSkipped nb_net nb_trEv sk
  | compromiseIK p i =>
    exact preserves_compromiseIK nb_net (fun _ _ _ h => noBreak_append_pqEv h _ rfl) p i
  | compromiseSPK b i =>
    exact preserves_compromiseSPK nb_net (fun _ _ _ h => noBreak_append_pqEv h _ rfl) b i
  | compromisePQSPK b i =>
    exact preserves_compromisePQSPK nb_net (fun _ _ _ h => noBreak_append_pqEv h _ rfl) b i
  | compromiseOPK b i =>
    exact preserves_compromiseOPK nb_net (fun _ _ _ h => noBreak_append_pqEv h _ rfl) b i
  | registerCorruptIdentity _ _ | breakDH | breakKEM | invertDH _ | invertKEM _ =>
    simp [Step.CliAllowed, Step.cls, Step.IsLeak] at hs

theorem NoBreak.preserves_setupAct (a b : Participant) (withOpk : Bool) :
    Preserves NoBreak (Refinement.setupAct a b withOpk) := by
  unfold Refinement.setupAct
  refine Preserves.bind (Step.preserves_noBreak (.registerIdentity a) (.inl rfl)) fun _ =>
    Preserves.bind (Step.preserves_noBreak (.registerIdentity b) (.inl rfl)) fun hB =>
    Preserves.bind (Step.preserves_noBreak (.genSignedPrekey b hB) (.inl rfl)) fun _ =>
    Preserves.bind (Step.preserves_noBreak (.genPQPrekey b hB) (.inl rfl)) fun _ => ?_
  cases withOpk
  · exact Preserves.pure _
  · exact Preserves.bind (Step.preserves_noBreak (.genOneTimePrekey b) (.inl rfl))
      fun _ => Preserves.pure _

theorem noBreak_setupTrace (r : ProtocolSetup) : NoBreak (setupTrace r) :=
  NoBreak.preserves_setupAct r.alice r.bob r.withOpk Trace.nil noBreak_nil

theorem NoBreak.next {tr : ExecTrace} {s : Step} (hs : s.cls = .setup ∨ Step.CliAllowed s)
    (h : NoBreak tr) : NoBreak (s.next tr) := Step.preserves_noBreak s hs tr h

/-! ## `NoBreak` Holds on Every CLI-Explained Run -/

theorem noBreak_runSteps : ∀ (ss : List Step) {tr : ExecTrace},
    (∀ s ∈ ss, s.cls = .setup ∨ Step.CliAllowed s) → NoBreak tr → NoBreak (runSteps ss tr)
  | [], _, _, h => h
  | s :: ss, _, hss, h =>
    noBreak_runSteps ss (fun x hx => hss x (List.mem_cons_of_mem s hx))
      (NoBreak.next (hss s List.mem_cons_self) h)

theorem noBreak_runTrace_of_allowed (r : ProtocolSetup) {ss : List Step}
    (hss : ∀ s ∈ ss, Step.CliAllowed s) : NoBreak (runTrace r ss) :=
  noBreak_runSteps ss (fun s hs => .inr (hss s hs)) (noBreak_setupTrace r)

theorem MatchesEventsAt.cliAllowed {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost}
    {initIds : Option DY.Libsignal.Composed.Refinement.BundlePreKeyIds}
    {tr : ExecTrace} {ss : List Step} {evs : List CliEvent} {vis : List VisEntry}
    (hm : DY.Libsignal.Composed.Refinement.MatchesEventsAt interp r S g initIds tr ss evs vis)
    (hbf : BreakFree evs) : ∀ s ∈ ss, Step.CliAllowed s := by
  revert hbf
  induction hm with
  | nil hpre => intro _ x hx; exact .inl (hpre x hx)
  | run1 hpre hrun _ ih =>
    intro hbf x hx; rcases List.mem_append.1 hx with hx | hx
    · exact .inl (hpre x hx)
    · exact (List.mem_cons.1 hx).elim (fun h => h ▸ .inr (.inl hrun.1)) (ih (breakFree_of_cons hbf) x)
  | run0 hpre _ _ ih =>
    intro hbf x hx; exact (List.mem_append.1 hx).elim (.inl ∘ hpre x) (ih (breakFree_of_cons hbf) x)
  | env hpre henv _ ih =>
    intro hbf; cases ‹DY.Libsignal.HwEvents.EnvEvent› with
    | leak p k =>
      intro x hx; rcases List.mem_append.1 hx with hx | hx
      · exact .inl (hpre x hx)
      · exact (List.mem_cons.1 hx).elim (fun h => h ▸ .inr (.inr henv.2.1)) (ih (breakFree_of_cons hbf) x)
    | breakDH | breakKEM | invertDH _ _ | invertKEM _ _ =>
      exact (hbf _ (List.mem_cons_self ..) trivial).elim
    | registerCorrupt _ _ => exact False.elim henv

theorem MatchesEvents.cliAllowed {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {tr : ExecTrace} {ss : List Step}
    {evs : List CliEvent} {vis : List VisEntry}
    (hm : MatchesEvents interp r S g tr ss evs vis) (hbf : BreakFree evs) :
    ∀ s ∈ ss, Step.CliAllowed s := MatchesEventsAt.cliAllowed hm hbf

theorem noBreak_matchesEvents {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {tr : ExecTrace} {ss : List Step}
    {evs : List CliEvent} {vis : List VisEntry} (htr : NoBreak tr)
    (hm : MatchesEvents interp r S g tr ss evs vis) (hbf : BreakFree evs) :
    NoBreak (runSteps ss tr) :=
  noBreak_runSteps ss (fun x hx => .inr (MatchesEvents.cliAllowed hm hbf x hx)) htr

theorem noBreak_explains {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List Step} {vis : List VisEntry}
    {evs : List CliEvent} (hex : Explains interp r S g ss vis evs) (hbf : BreakFree evs) :
    NoBreak (runTrace r ss) :=
  noBreak_runTrace_of_allowed r (MatchesEvents.cliAllowed hex.2.2.2 hbf)

/-! ## Which Events Never Fire -/

theorem NoBreak.not_logged {tr : ExecTrace} (h : NoBreak tr) {ev : PQXDHEvent}
    (hb : isBreak ev = true) : ¬ tr.EventLogged ev := fun hl => by
  rw [h ev hl] at hb; exact Bool.false_ne_true hb

theorem NoBreak.not_brokenDH {tr : ExecTrace} (h : NoBreak tr) : ¬ tr.EventLogged PQXDHEvent.BrokenDH :=
  h.not_logged rfl
theorem NoBreak.not_brokenDH_at {tr : ExecTrace} (h : NoBreak tr) (j : Nat) :
    ¬ tr.EventLoggedAt PQXDHEvent.BrokenDH j := fun hj => h.not_brokenDH ⟨j, hj⟩
theorem NoBreak.not_brokenKEM {tr : ExecTrace} (h : NoBreak tr) : ¬ tr.EventLogged PQXDHEvent.BrokenKEM :=
  h.not_logged rfl
theorem NoBreak.not_corruptIdentity {tr : ExecTrace} (h : NoBreak tr) (p : Participant)
    (ikPk vk : Bytes) : ¬ tr.EventLogged (PQXDHEvent.IdentityRegistered p ikPk vk false) :=
  h.not_logged rfl

theorem ne_runTrace_of_break {tr : ExecTrace} {ev : PQXDHEvent} (hb : isBreak ev = true)
    (hl : tr.EventLogged ev) {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List Step} {vis : List VisEntry}
    {evs : List CliEvent} (hex : Explains interp r S g ss vis evs) (hbf : BreakFree evs) :
    tr ≠ runTrace r ss := fun h => (noBreak_explains hex hbf).not_logged hb (h ▸ hl)

theorem not_explains_of_break {ev : PQXDHEvent} (hb : isBreak ev = true)
    {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {ss : List Step} {vis : List VisEntry} {evs : List CliEvent}
    (hl : (runTrace r ss).EventLogged ev) (hbf : BreakFree evs) :
    ¬ Explains interp r S g ss vis evs :=
  fun hex => (noBreak_explains hex hbf).not_logged hb hl

/-! ## Compromise Predicates and Premises on `NoBreak` Traces -/

abbrev thm7NB (b : Participant) (ikB spk pqpk : Bytes) (i : Nat) (tr : ExecTrace) : Prop :=
  ∃ j, tr.EventLoggedAt (PQXDHEvent.CompromisedIK b ikB) j ∧
    (j < i ∨ (tr.EventLogged (PQXDHEvent.CompromisedSPK b spk) ∧ tr.EventLogged (PQXDHEvent.CompromisedPQSPK b pqpk)))

abbrev thm9NB (b a : Participant) (ikB ikA spk pqpk : Bytes) (opk : Option Bytes) (i : Nat)
    (tr : ExecTrace) : Prop :=
  LoggedBefore (PQXDHEvent.CompromisedIK a ikA) i tr ∨ LoggedBefore (PQXDHEvent.CompromisedSPK b spk) i tr ∨
  (tr.EventLogged (PQXDHEvent.CompromisedIK b ikB) ∧ tr.EventLogged (PQXDHEvent.CompromisedSPK b spk) ∧
    OPKAbsentOrCompromised b opk i tr ∧ tr.EventLogged (PQXDHEvent.CompromisedPQSPK b pqpk))

abbrev thm8NB (b a : Participant) (ikA spk : Bytes) (i : Nat) (tr : ExecTrace) : Prop :=
  LoggedBefore (PQXDHEvent.CompromisedIK a ikA) i tr ∨ LoggedBefore (PQXDHEvent.CompromisedSPK b spk) i tr

abbrev compNB (tr : ExecTrace) (k : Bytes) : Prop :=
  (∃ s i, tr.EventLogged (TREvent.ExposedRK s k i)) ∨
  (∃ s i, tr.EventLogged (TREvent.ExposedDHs s k i)) ∨
  (∃ s ns i, tr.EventLogged (TREvent.ExposedCKs s k ns i)) ∨
  (∃ s nr i, tr.EventLogged (TREvent.ExposedCKr s k nr i)) ∨
  (∃ s n i, tr.EventLogged (TREvent.ExposedMK s k n i)) ∨ Cheval.HandshakeRootCompromised tr k

abbrev hndlNB (a b : Participant) (ikA ikB spk pqpk : Bytes) (tr : ExecTrace) : Prop :=
  ¬ tr.EventLogged (PQXDHEvent.CompromisedIK a ikA) ∧ ¬ tr.EventLogged (PQXDHEvent.CompromisedIK b ikB) ∧
  ¬ tr.EventLogged (PQXDHEvent.CompromisedSPK b spk) ∧ ¬ tr.EventLogged (PQXDHEvent.CompromisedPQSPK b pqpk)

theorem NoBreak.thm7Excuse_iff {tr : ExecTrace} (h : NoBreak tr) {b : Participant}
    {ikB spk pqpk : Bytes} {i : Nat} :
    AliceHandshakeWasCompromised b ikB spk pqpk i tr ↔ thm7NB b ikB spk pqpk i tr :=
  ⟨fun | .inl ⟨j, hj, .inl hlt⟩ => ⟨j, hj, .inl hlt⟩
       | .inl ⟨j, hj, .inr ⟨hs, .inl hpq⟩⟩ => ⟨j, hj, .inr ⟨hs, hpq⟩⟩
       | .inl ⟨_, _, .inr ⟨_, .inr hkem⟩⟩ => absurd hkem h.not_brokenKEM
       | .inr ⟨j, hj, _⟩ => absurd hj (h.not_brokenDH_at j),
   fun ⟨j, hj, hc⟩ => .inl ⟨j, hj, hc.elim .inl fun ⟨hs, hpq⟩ => .inr ⟨hs, .inl hpq⟩⟩⟩

theorem NoBreak.thm9Excuse_iff {tr : ExecTrace} (h : NoBreak tr) {b a : Participant}
    {ikB ikA spk pqpk : Bytes} {opk : Option Bytes} {i : Nat} :
    BobHandshakeWasCompromised b a ikB ikA spk pqpk opk i tr ↔ thm9NB b a ikB ikA spk pqpk opk i tr :=
  ⟨fun | .inl (.inl h0) => .inl h0 | .inl (.inr (.inl h1)) => .inr (.inl h1)
       | .inl (.inr (.inr ⟨j, hj, _⟩)) => absurd hj (h.not_brokenDH_at j)
       | .inr (.inl ⟨hIK, hSPK, hOPK, .inl hPQ⟩) => .inr (.inr ⟨hIK, hSPK, hOPK, hPQ⟩)
       | .inr (.inl ⟨_, _, _, .inr hKEM⟩) => absurd hKEM h.not_brokenKEM
       | .inr (.inr ⟨hDH, _⟩) => absurd hDH h.not_brokenDH,
   fun hc => hc.elim (.inl ∘ .inl) fun hc =>
     hc.elim (.inl ∘ .inr ∘ .inl) fun ⟨hIK, hSPK, hOPK, hPQ⟩ => .inr (.inl ⟨hIK, hSPK, hOPK, .inl hPQ⟩)⟩

theorem NoBreak.thm8Excuse_iff {tr : ExecTrace} (h : NoBreak tr) {b a : Participant}
    {ikA spk : Bytes} {i : Nat} : HandshakeAuthWasCompromised b a ikA spk i tr ↔ thm8NB b a ikA spk i tr :=
  ⟨fun | .inl h0 => .inl h0 | .inr (.inl h1) => .inr h1
       | .inr (.inr ⟨j, hj, _⟩) => absurd hj (h.not_brokenDH_at j),
   fun hc => hc.elim .inl (.inr ∘ .inl)⟩

theorem NoBreak.compromised_iff {tr : ExecTrace} (h : NoBreak tr) (k : Bytes) :
    Cheval.CompromisedKey tr k ↔ compNB tr k :=
  or_congr_right <| or_congr_right <| or_congr_right <| or_congr_right <| or_congr_right
    ⟨fun hc => hc.elim id fun ⟨_, hb⟩ => absurd hb h.not_brokenDH, Or.inl⟩

theorem NoBreak.hndlPremise_iff {tr : ExecTrace} (h : NoBreak tr) {a b : Participant}
    {ikA ikB spk pqpk : Bytes} {i : Nat} :
    HNDLPremise a b ikA ikB spk pqpk i tr ↔ hndlNB a b ikA ikB spk pqpk tr :=
  ⟨fun ⟨_, _, hrest⟩ => hrest, fun hrest => ⟨fun j hj => (h.not_brokenDH_at j hj).elim, h.not_brokenKEM, hrest⟩⟩

theorem NoBreak.fsPremise_of_hndlPremise {tr : ExecTrace} (h : NoBreak tr) {a b : Participant}
    {ikA ikB spk pqpk : Bytes} {i : Nat} (hp : HNDLPremise a b ikA ikB spk pqpk i tr) :
    FSPremise a b ikA ikB spk pqpk i tr :=
  let ⟨_, _, hIKA, hIKB, hSPK, hPQ⟩ := hp
  ⟨fun j hj => absurd ⟨j, hj⟩ hIKA, fun j hj => absurd ⟨j, hj⟩ hIKB,
   hSPK, hPQ, h.not_brokenDH, h.not_brokenKEM⟩

theorem NoBreak.hndlQuery_of_forwardSecrecyQuery {tr : ExecTrace} (h : NoBreak tr)
    {Knows : Bytes → Prop} (hfs : ForwardSecrecyQuery tr Knows) : HNDLQuery tr Knows :=
  fun a b ikA ikB spk pqpk opk keys i hcomp hp =>
    hfs a b ikA ikB spk pqpk opk keys i hcomp (h.fsPremise_of_hndlPremise hp)

/-! ## Consequences for `Explains`, `AllSecurityQueriesHoldOnHwTrace`, and Collisions -/

section
variable {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
  {ss : List Step} {vis : List VisEntry} {evs : List CliEvent}

theorem thm7Excuse_runTrace_iff (hex : Explains interp r S g ss vis evs) (hbf : BreakFree evs)
    {b : Participant} {ikB spk pqpk : Bytes} {i : Nat} :
    AliceHandshakeWasCompromised b ikB spk pqpk i (runTrace r ss) ↔ thm7NB b ikB spk pqpk i (runTrace r ss) :=
  (noBreak_explains hex hbf).thm7Excuse_iff

theorem thm9Excuse_runTrace_iff (hex : Explains interp r S g ss vis evs) (hbf : BreakFree evs)
    {b a : Participant} {ikB ikA spk pqpk : Bytes} {opk : Option Bytes} {i : Nat} :
    BobHandshakeWasCompromised b a ikB ikA spk pqpk opk i (runTrace r ss) ↔
      thm9NB b a ikB ikA spk pqpk opk i (runTrace r ss) := (noBreak_explains hex hbf).thm9Excuse_iff

theorem thm8Excuse_runTrace_iff (hex : Explains interp r S g ss vis evs) (hbf : BreakFree evs)
    {b a : Participant} {ikA spk : Bytes} {i : Nat} :
    HandshakeAuthWasCompromised b a ikA spk i (runTrace r ss) ↔ thm8NB b a ikA spk i (runTrace r ss) :=
  (noBreak_explains hex hbf).thm8Excuse_iff

theorem compromised_runTrace_iff (hex : Explains interp r S g ss vis evs) (hbf : BreakFree evs)
    (k : Bytes) : Cheval.CompromisedKey (runTrace r ss) k ↔ compNB (runTrace r ss) k :=
  (noBreak_explains hex hbf).compromised_iff k

theorem hndlPremise_runTrace_iff (hex : Explains interp r S g ss vis evs) (hbf : BreakFree evs)
    {a b : Participant} {ikA ikB spk pqpk : Bytes} {i : Nat} :
    HNDLPremise a b ikA ikB spk pqpk i (runTrace r ss) ↔ hndlNB a b ikA ikB spk pqpk (runTrace r ss) :=
  (noBreak_explains hex hbf).hndlPremise_iff

theorem fsPremise_of_hndlPremise_runTrace (hex : Explains interp r S g ss vis evs)
    (hbf : BreakFree evs) {a b : Participant} {ikA ikB spk pqpk : Bytes} {i : Nat}
    (hp : HNDLPremise a b ikA ikB spk pqpk i (runTrace r ss)) :
    FSPremise a b ikA ikB spk pqpk i (runTrace r ss) :=
  (noBreak_explains hex hbf).fsPremise_of_hndlPremise hp

theorem hndlQuery_of_forwardSecrecyQuery_runTrace (hex : Explains interp r S g ss vis evs)
    (hbf : BreakFree evs) {Knows : Bytes → Prop}
    (hfs : ForwardSecrecyQuery (runTrace r ss) Knows) : HNDLQuery (runTrace r ss) Knows :=
  (noBreak_explains hex hbf).hndlQuery_of_forwardSecrecyQuery hfs

theorem asmSecure_iff_without_hndl (interp : ExternInterpretation) (r : ProtocolSetup)
    (S : OpaqueSymbolSemantics) (evs : List CliEvent) (hbf : BreakFree evs) :
    AllSecurityQueriesHoldOnHwTrace interp r S evs ↔ ∀ g ss vis, Explains interp r S g ss vis evs →
        let tr := runTrace r ss
        let Knows := HwAttackerKnows r vis
        Cheval.FSQuery tr Knows ∧ Cheval.PCSQuery tr Knows ∧
        AliceInitiatorSecrecyQuery tr Knows ∧ BobResponderSecrecyQuery tr Knows ∧
        AuthenticationQuery tr ∧ PeerAuthenticationQuery tr ∧
        ForwardSecrecyQuery tr Knows ∧ KCIQuery tr ∧ SessionIndependenceQuery tr Knows :=
  ⟨fun h g ss vis hex => let ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, _⟩ := h g ss vis hex
     ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩,
   fun h g ss vis hex => let ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h g ss vis hex
     ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hndlQuery_of_forwardSecrecyQuery_runTrace hex hbf h7⟩⟩

theorem exists_noBreak_prefix_of_collisionAtCli {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {evs : List CliEvent}
    (hcol : Cli.CollisionAfterExplainedPrefix interp r S evs) (hbf : BreakFree evs) :
    ∃ evs₁ ev evs₂ g ss vis, evs = evs₁ ++ .run ev :: evs₂ ∧ Explains interp r S g ss vis evs₁ ∧
      NoBreak (runTrace r ss) := by
  obtain ⟨evs₁, ev, evs₂, g, ss, vis, heq, hex, _⟩ := hcol
  exact ⟨evs₁, ev, evs₂, g, ss, vis, heq, hex, noBreak_explains hex (breakFree_append.mp (heq ▸ hbf)).1⟩

end

end Symbolic.Proofs.Tests.Model.ExplanationTightness.CliCoverage
