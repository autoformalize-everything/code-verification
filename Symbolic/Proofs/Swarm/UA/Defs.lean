/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.Coinsplit.Lift.Defs
public import Symbolic.Proofs.Swarm.CREF.Cli.RetiredClassical -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalE2E.PqxdhInputs
public import LibsignalBinary.Specifications.SignalSession.Run
public import Symbolic.Proofs.Swarm.CREF.Cli.RetiredModelTraces -- proof-setup: allow-public-import
public import Symbolic.Proofs.LegacyFromInit.CliSetup
public import Symbolic.Proofs.LegacyFromInit.Statement
import Symbolic.Proofs.Refinement.Composed.Cli.Model
public import Symbolic.Proofs.Refinement.Composed.Cli.ParD3RpkSlot -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.HooksBridge -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.RetiredStatement -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.RetiredTraceExplanation -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Sem -- proof-setup: allow-public-import

/-!
# CLI Refinement Invariant and Parametric Slot Contracts

Defines event flattening (`flatEvents`, `callsOf`, `SchedFits`), the two-mode tag
`UAMode` unifying classical (`RetiredClassical`) and full break/invert (`Statement`)
predicates, the combined CLI invariant (`UAInvM`), per-slot contracts (`UALeakSpecM`,
`UAEnvSpecB`, `UASlot*SpecM`, `UAInitWSpecM`), and translation
contracts (`XlateInvSpecM`, `XlateExcWSpecM`, `XlateExcPSpecM`), together with
definitionally-equal `.classical` and `.full` abbreviations.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Swarm.UA.Defs

open CryptoProofLib.Refinement (ExternInterpretation)
open _root_.DY (Participant ExecTrace)
open _root_.DY.Libsignal (HwBytes)
open _root_.DY.Libsignal.HwEvents (MachineEvent RunEvent EnvEvent CliEvent)
open _root_.DY.Libsignal.Composed
open _root_.DY.Libsignal.Composed.Refinement
open _root_.DY.Libsignal.Composed.Refinement.Cli
open _root_.DY.Libsignal.Composed.Refinement.Cli.ParD3
open _root_.DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open CryptoVerification.E2E (PEParams initiateTapeLen)
open CryptoVerification.SignalSession (Inputs bundleDir Address)
open CryptoGames.LibsignalSessionApi (Session PendingPreKey PendingKyberPreKey)
open Symbolic.Swarm.CREF (compSemOf SemReady)
open Symbolic.Swarm.CREF.TR.Pure (slots_RecordCanonical_Q slots_NonEmptyV1Q)
open Symbolic.Swarm.CREF.Cli (interpOfParams)
open Symbolic.Swarm.Coinsplit.Lift (CliLiveAtCli)

/-! ## Event Flattening and Schedules -/

/-- Whether a CLI run event exited with code `0`. -/
@[expose] def runOk (ev : RunEvent) : Bool :=
  match ev.exit with
  | some (0, _) => true
  | _ => false

/-- Entry `MachineEvent`s of a run: its input followed by `.rng ev.coins`. -/
@[expose] def flatEntry (ev : RunEvent) : List MachineEvent :=
  (match ev.cmd with
   | .send _ => [.pt ev.input]
   | _ => [.recv ev.input]) ++ [.rng ev.coins]

/-- Exit `MachineEvent`s of a run: `.send out` or `.accept out` on exit `0`,
empty otherwise. -/
@[expose] def flatExit (ev : RunEvent) : List MachineEvent :=
  match ev.exit, ev.cmd with
  | some (0, out), .send _ => [.send out]
  | some (0, out), .recv _ => [.accept out]
  | _, _ => []

/-- Whether `ev` is a `send` run that did not exit with code `0`; such runs flatten
to `[]` and make no call in `callsOf`. -/
@[expose] def failedSend (ev : RunEvent) : Bool :=
  match ev.cmd with
  | .send _ => !runOk ev
  | _ => false

/-- Flattened `MachineEvent`s of a single CLI event. -/
@[expose] def flatEvent : CliEvent → List MachineEvent
  | .run ev => if failedSend ev then [] else flatEntry ev ++ flatExit ev
  | .env (.leak _ k) => [.leak k]
  | .env _ => []

/-- Flattened `MachineEvent`s of a list of CLI events. -/
@[expose] def flatEvents (evs : List CliEvent) : List MachineEvent :=
  evs.flatMap flatEvent

/-- Caller and exit-`0` status for each non-failed-`send` run event in `evs`. -/
@[expose] def callsOf : List CliEvent → List (Participant × Bool)
  | [] => []
  | .run ev :: evs =>
    if failedSend ev then callsOf evs else (ev.party, runOk ev) :: callsOf evs
  | .env _ :: evs => callsOf evs

/-- The schedule `(who, ok)` extends the caller sequence of `calls` and agrees with
every call's exit-`0` status. -/
@[expose] def SchedFits (calls : List (Participant × Bool))
    (who : List Participant) (ok : Nat → Bool) : Prop :=
  calls.map Prod.fst <+: who ∧ ∀ k p b, calls[k]? = some (p, b) → ok k = b

/-! ## Mode Tag and Parametric Trace-Explanation Predicates -/

/-- Refinement mode: `.full` includes break/invert environment events (`Statement`),
while `.classical` restricts environment events to `leak` (`RetiredClassical`). -/
inductive UAMode where
  | full
  | classical
deriving DecidableEq

@[expose] def EnvMatchesM : UAMode → ExternInterpretation → ProtocolSetup →
    OpaqueSymbolSemantics → Ghost → ExecTrace → Step → EnvEvent →
    List VisEntry → Prop
  | .full => EnvMatches
  | .classical => EnvMatchesClassical

@[expose] def MatchesEventsAtM : UAMode → ExternInterpretation → ProtocolSetup →
    OpaqueSymbolSemantics → Ghost → Option BundlePreKeyIds → ExecTrace →
    List Step → List CliEvent → List VisEntry → Prop
  | .full => MatchesEventsAt
  | .classical => MatchesEventsClassicalAt

abbrev MatchesEventsM (m : UAMode) (interp : ExternInterpretation)
    (r : ProtocolSetup) (S : OpaqueSymbolSemantics) (g : Ghost) :
    ExecTrace → List Step → List CliEvent → List VisEntry → Prop :=
  MatchesEventsAtM m interp r S g none

@[expose] def ExplainsM : UAMode → ExternInterpretation → ProtocolSetup →
    OpaqueSymbolSemantics → Ghost → List Step → List VisEntry →
    List CliEvent → Prop
  | .full => Explains
  | .classical => ExplainsClassical

@[expose] def ReadCollisionCliM : UAMode → ExternInterpretation → ProtocolSetup →
    OpaqueSymbolSemantics → Ghost → List Step → List CliEvent → Prop
  | .full => ReadCollisionCli
  | .classical => ReadCollisionCliClassical

@[expose] def ModelAcceptsTermAfterAttackerSendsM : UAMode → ExternInterpretation →
    ProtocolSetup → OpaqueSymbolSemantics → Ghost → List Step →
    List CliEvent → RunEvent → _root_.DY.Bytes → Prop
  | .full => ModelAcceptsTermAfterAttackerSends
  | .classical => ModelAcceptsTermAfterAttackerSendsClassical

@[expose] def RepresentationsCollideOrAcceptedCollideM : UAMode →
    ExternInterpretation → ProtocolSetup → OpaqueSymbolSemantics →
    List CliEvent → Ghost → List Step → List VisEntry →
    RunEvent → HwBytes → Prop
  | .full => RepresentationsCollideOrAcceptedCollide
  | .classical => RepresentationsCollideOrAcceptedCollideClassical

@[expose] def SignalMsgAcceptedOnlyViaCollisionM : UAMode →
    ExternInterpretation → ProtocolSetup → OpaqueSymbolSemantics → Ghost →
    List Step → List CliEvent → RunEvent → HwBytes → Prop
  | .full => SignalMsgAcceptedOnlyViaCollision
  | .classical => SignalMsgAcceptedOnlyViaCollisionClassical

@[expose] def PreKeyStartCollidesOrRejectsM : UAMode → ExternInterpretation →
    ProtocolSetup → OpaqueSymbolSemantics → Ghost → List Step →
    List CliEvent → HwBytes → PreKeyFields → Prop
  | .full => PreKeyStartCollidesOrRejects
  | .classical => PreKeyStartCollidesOrRejectsClassical

@[expose] def PrefixExplainingGhostsM : UAMode → ExternInterpretation →
    ProtocolSetup → OpaqueSymbolSemantics → Ghost → List Step →
    List CliEvent → Set Ghost
  | .full => PrefixExplainingGhosts
  | .classical => PrefixExplainingGhostsClassical

@[expose] def NextEventCollidesM : UAMode → ExternInterpretation → ProtocolSetup →
    OpaqueSymbolSemantics → Ghost → List Step → List VisEntry →
    List CliEvent → RunEvent → Prop
  | .full => NextEventCollides
  | .classical => NextEventCollidesClassical

@[expose] def CollisionAfterExplainedPrefixM : UAMode → ExternInterpretation →
    ProtocolSetup → OpaqueSymbolSemantics → List CliEvent → Prop
  | .full => CollisionAfterExplainedPrefix
  | .classical => CollisionAfterExplainedPrefixClassical

/-! ## Combined Invariant -/

/-- Every current `alice` snapshot on `tr` has `pendingPreKey` items `(ek, ct)` with
serialized base key `bk` and Kyber ciphertext `kct`. -/
@[expose] def AlicePendingKeysOn (interp' : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (alice : Participant)
    (tr : ExecTrace) (bk kct : HwBytes) : Prop :=
  ∀ (stateIdx : Nat) (st : _root_.DY.Libsignal.TripleRatchet.TRState),
    ((_root_.DY.PersistentLocalState.getLocalState alice stateIdx :
        _root_.DY.Traceful _root_.DY.Libsignal.TripleRatchet.TRState).run tr).1 =
      some st →
    _root_.DY.Libsignal.TripleRatchet.isCurrentSnapshot tr stateIdx = true →
    ∃ ek ct, pendingPreKey tr stateIdx = some (ek, ct) ∧
      bk = ecKey (gamma interp' S g ek) ∧ kct = kyberKey (gamma interp' S g ct)

/-- Every current `alice` snapshot on `tr` has `pendingPreKey tr stateIdx = none`. -/
@[expose] def AliceNotPendingOn (alice : Participant) (tr : ExecTrace) : Prop :=
  ∀ (stateIdx : Nat) (st : _root_.DY.Libsignal.TripleRatchet.TRState),
    ((_root_.DY.PersistentLocalState.getLocalState alice stateIdx :
        _root_.DY.Traceful _root_.DY.Libsignal.TripleRatchet.TRState).run tr).1 =
      some st →
    _root_.DY.Libsignal.TripleRatchet.isCurrentSnapshot tr stateIdx = true →
    pendingPreKey tr stateIdx = none

/-- Alice's leaked session record in `records` agrees with `initIds` and the
`pendingPreKey` state of every current Alice snapshot on `tr`. -/
@[expose] def AliceRecordPendingInSession (interp' : ExternInterpretation)
    (r : ProtocolSetup) (S : OpaqueSymbolSemantics) (g : Ghost) (tr : ExecTrace)
    (records : Participant → Option HwBytes)
    (initIds : Option BundlePreKeyIds := none) : Prop :=
  ∀ (rec : HwBytes) (sess : Session (List (BitVec 8))),
    records r.alice = some rec →
    slots_RecordCanonical_Q slots_NonEmptyV1Q rec sess →
    (∀ (items : PendingPreKey) (kpk : PendingKyberPreKey),
      sess.pendingPreKey = some items →
      sess.pendingKyberPreKey = some kpk →
      initIds = some (items.preKeyId, items.signedPreKeyId, kpk.preKeyId) ∧
        AlicePendingKeysOn interp' S g r.alice tr
          items.baseKey.serialize kpk.ciphertext) ∧
    (sess.pendingPreKey = none → AliceNotPendingOn r.alice tr)

/-- Combined CLI invariant after `evs` in mode `m`. -/
@[expose] def UAInvM (m : UAMode) (interp' : ExternInterpretation)
    (r : ProtocolSetup) (S : OpaqueSymbolSemantics) (who : List Participant)
    (ok : Nat → Bool) (t_clean : CliTurn) (accepted : List HwBytes)
    (evs : List CliEvent) : Prop :=
  CollisionAfterExplainedPrefixM m interp' r S evs ∨
    (CliLiveAtCli interp' r S who ok t_clean accepted (flatEvents evs) ∧
      (∀ g ss vis, ExplainsM m interp' r S g ss vis evs →
        ¬ ReadCollisionCliM m interp' r S g ss evs →
        AliceRecordPendingInSession interp' r S g (runTrace r ss)
          (t_clean.leakRecords r) (activeBundleIds evs)) ∧
      ∃ g ss vis, ExplainsM m interp' r S g ss vis evs ∧
        ¬ ReadCollisionCliM m interp' r S g ss evs)

/-- Per-call postcondition preserving `PqTurnSim1A` and advancing `UAInvM m` across
a single CLI call. -/
@[expose] def UASlotPostM (m : UAMode) (interp : ExternInterpretation)
    (P : PEParams) (r : ProtocolSetup) (t t_clean : CliTurn) (c : CliCall)
    (code : Nat) (out : HwBytes) (files : DirectorySnapshot)
    (accepted : List HwBytes) (evs_pre : List CliEvent) : Prop :=
  let interp' := interpOfParams interp P
  let S := compSemOf interp' r
  let evs := evs_pre ++ [.run (runEventOf c (some (code, out)))]
  ∃ (t_clean' : CliTurn) (accepted' : List HwBytes),
    PqTurnSim1A interp' P r (CliTurn.after t r c code out files) t_clean' accepted' ∧
    ∀ (who : List Participant) (ok : Nat → Bool),
      SchedFits (callsOf evs) who ok →
      UAInvM m interp' r S who ok t_clean accepted evs_pre →
      UAInvM m interp' r S who ok t_clean' accepted' evs

/-! ## Parametric Slot Contracts -/

/-- Environment leak events (`LeaksFrom`) preserve `UAInvM m`. -/
@[expose] def UALeakSpecM (m : UAMode) : Prop :=
  ∀ (interp : ExternInterpretation) (P : PEParams) (r : ProtocolSetup),
    ExternContractsHoldCli interp → ModelAgree interp P → ProtocolSetupWF r →
    ∀ {t t_clean : CliTurn} {accepted : List HwBytes} {evs leaks : List CliEvent}
      {who : List Participant} {ok : Nat → Bool},
      PqTurnSim1A (interpOfParams interp P) P r t t_clean accepted →
      LeaksFrom r t leaks →
      SchedFits (callsOf evs) who ok →
      UAInvM m (interpOfParams interp P) r (compSemOf (interpOfParams interp P) r)
        who ok t_clean accepted evs →
      UAInvM m (interpOfParams interp P) r (compSemOf (interpOfParams interp P) r)
        who ok t_clean accepted (evs ++ leaks)

/-- A guarded break or invert environment event preserves `UAInvM .full`. -/
@[expose] def UAEnvSpecB : Prop :=
  ∀ (interp : ExternInterpretation) (P : PEParams) (r : ProtocolSetup),
    ExternContractsHoldCli interp → ModelAgree interp P → ProtocolSetupWF r →
    ∀ {t t_clean : CliTurn} {accepted : List HwBytes} {evs : List CliEvent}
      {e : EnvEvent} {who : List Participant} {ok : Nat → Bool},
      PqTurnSim1A (interpOfParams interp P) P r t t_clean accepted →
      e.IsBreakInvert →
      InvertsGuarded interp r (evs ++ [.env e]) →
      SchedFits (callsOf evs) who ok →
      UAInvM .full (interpOfParams interp P) r (compSemOf (interpOfParams interp P) r)
        who ok t_clean accepted evs →
      UAInvM .full (interpOfParams interp P) r (compSemOf (interpOfParams interp P) r)
        who ok t_clean accepted (evs ++ [.env e])

/-- Contract for Alice's `init` CLI slot in mode `m`. -/
@[expose] def UASlotInitSpecM (m : UAMode) : Prop :=
  ∀ (interp : ExternInterpretation) (P : PEParams) (r : ProtocolSetup),
    ExternContractsHoldCli interp → ModelAgree interp P → ProtocolSetupWF r →
    ∀ {t t_clean : CliTurn} {c : CliCall} {i : Inputs}
      {code : Nat} {out : HwBytes} {files : DirectorySnapshot}
      {accepted : List HwBytes} {evs_pre : List CliEvent},
      PqTurnSim1A (interpOfParams interp P) P r t t_clean accepted →
      c.party = r.alice →
      c.cmd = .init (peerOf r r.alice) bundleDir →
      c.stdin = [] →
      c.coins.length = initiateTapeLen →
      t.records r r.alice = none →
      BundleFilesFlat c.bundle →
      HonestBundleFiles interp r c.bundle →
      InputsFor c (t.dirs c.party) i →
      PqModelRel interp P i (some (.exited code out files)) →
      UASlotPostM m interp P r t t_clean c code out files accepted evs_pre

/-- Contract for the `send` CLI slot in mode `m`. -/
@[expose] def UASlotSendSpecM (m : UAMode) : Prop :=
  ∀ (interp : ExternInterpretation) (P : PEParams) (r : ProtocolSetup),
    ExternContractsHoldCli interp → ModelAgree interp P → ProtocolSetupWF r →
    ∀ {t t_clean : CliTurn} {c : CliCall} {i : Inputs}
      {code : Nat} {out : HwBytes} {files : DirectorySnapshot}
      {accepted : List HwBytes} {evs_pre : List CliEvent},
      PqTurnSim1A (interpOfParams interp P) P r t t_clean accepted →
      (c.party = r.alice ∨ c.party = r.bob) →
      c.cmd = .send (peerOf r c.party) →
      c.bundle = [] →
      c.coins.length = 64 →
      c.stdin.length < 2 ^ 32 →
      FilesBounded (t.dirs c.party) →
      BobCallAllowed r t c →
      t.sent.length < 2 ^ 32 - 1 →
      t.records r c.party ≠ none →
      InputsFor c (t.dirs c.party) i →
      PqModelRel interp P i (some (.exited code out files)) →
      UASlotPostM m interp P r t t_clean c code out files accepted evs_pre

/-- Contract for the whisper `recv` CLI slot in mode `m`. -/
@[expose] def UASlotRecvWSpecM (m : UAMode) : Prop :=
  ∀ (interp : ExternInterpretation) (P : PEParams) (r : ProtocolSetup),
    ExternContractsHoldCli interp → ModelAgree interp P → ProtocolSetupWF r →
    ∀ {t t_clean : CliTurn} {c : CliCall} {i : Inputs} {body : HwBytes}
      {code : Nat} {out : HwBytes} {files : DirectorySnapshot}
      {accepted : List HwBytes} {evs_pre : List CliEvent},
      PqTurnSim1A (interpOfParams interp P) P r t t_clean accepted →
      (c.party = r.alice ∨ c.party = r.bob) →
      c.cmd = .recv (peerOf r c.party) →
      c.bundle = [] →
      c.coins.length = 32 →
      c.stdin = wireWhisperTag :: body →
      body.length < 2 ^ 32 →
      FilesBounded (t.dirs c.party) →
      BobCallAllowed r t c →
      t.records r c.party ≠ none →
      PqFromHonest t.sent body →
      InputsFor c (t.dirs c.party) i →
      PqModelRel interp P i (some (.exited code out files)) →
      UASlotPostM m interp P r t t_clean c code out files accepted evs_pre

/-- Contract for Bob's non-promote `recv` CLI slot in mode `m`. -/
@[expose] def UASlotRpkNOSpecM (m : UAMode) : Prop :=
  ∀ (interp : ExternInterpretation) (P : PEParams) (r : ProtocolSetup),
    ExternContractsHoldCli interp → ModelAgree interp P → ProtocolSetupWF r →
    ∀ {t t_clean : CliTurn} {c : CliCall} {i : Inputs}
      {code : Nat} {out : HwBytes} {files : DirectorySnapshot}
      {accepted : List HwBytes} {evs_pre : List CliEvent},
      PqTurnSim1A (interpOfParams interp P) P r t t_clean accepted →
      c.party = r.bob →
      c.cmd = .recv (peerOf r r.bob) →
      c.bundle = [] →
      c.coins.length = 32 →
      StdinBounded c →
      FilesBounded (t.dirs c.party) →
      BobCallAllowed r t c →
      (c.stdin.head? ≠ some wireWhisperTag ∨ t.records r r.bob = none) →
      (∀ q, parsePreKeyWire c.stdin = some q → PqFromHonest t.sent q.message) →
      (∀ rec_ q, t.records r r.bob = some rec_ → parsePreKeyWire c.stdin = some q →
        ¬ EligibleForSessionPromotion rec_ c.stdin) →
      InputsFor c (t.dirs c.party) i →
      PqModelRel interp P i (some (.exited code out files)) →
      UASlotPostM m interp P r t t_clean c code out files accepted evs_pre

/-- Contract for Bob's session-promotion `recv` CLI slot in mode `m`. -/
@[expose] def UASlotRpkPromSpecM (m : UAMode) : Prop :=
  ∀ (interp : ExternInterpretation) (P : PEParams) (r : ProtocolSetup),
    ExternContractsHoldCli interp → ModelAgree interp P → ProtocolSetupWF r →
    ∀ {t t_clean : CliTurn} {c : CliCall} {i : Inputs}
      {rec_ : HwBytes} {q : PreKeyFields}
      {code : Nat} {out : HwBytes} {files : DirectorySnapshot}
      {accepted : List HwBytes} {evs_pre : List CliEvent},
      PqTurnSim1A (interpOfParams interp P) P r t t_clean accepted →
      c.party = r.bob →
      c.cmd = .recv (peerOf r r.bob) →
      c.bundle = [] →
      c.coins.length = 32 →
      StdinBounded c →
      FilesBounded (t.dirs c.party) →
      BobCallAllowed r t c →
      t.records r r.bob = some rec_ →
      parsePreKeyWire c.stdin = some q →
      EligibleForSessionPromotion rec_ c.stdin →
      (∀ q₀, parsePreKeyWire c.stdin = some q₀ → PqFromHonest t.sent q₀.message) →
      InputsFor c (t.dirs c.party) i →
      PqModelRel interp P i (some (.exited code out files)) →
      UASlotPostM m interp P r t t_clean c code out files accepted evs_pre

/-- Clean explanation existence for the empty CLI event list in mode `m`. -/
@[expose] def UAInitWSpecM (m : UAMode) : Prop :=
  ∀ {interp' : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics},
    ProtocolSetupWF r → SemReady interp' r S →
    ∃ g ss vis, ExplainsM m interp' r S g ss vis [] ∧
      ¬ ReadCollisionCliM m interp' r S g ss []

/-! ## Translation Contracts -/

/-- Every clean `ExplainsM m` witness on `evs` translates to a clean `ExplainsCli`
move run on `flatEvents evs` with matching trace, candidate salts, `prefixTerms`,
and `plaintextTerms`. -/
@[expose] def XlateInvSpecM (m : UAMode) : Prop :=
  ∀ {interp' : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool}
    {evs : List CliEvent} {g : Ghost} {ss : List Step} {vis : List VisEntry},
    ProtocolSetupWF r → SemReady interp' r S →
    SchedFits (callsOf evs) who ok →
    ExplainsM m interp' r S g ss vis evs →
    ¬ ReadCollisionCliM m interp' r S g ss evs →
    ∃ τ ms, ExplainsCli interp' r S who ok (flatEvents evs) τ g ms ∧
      ¬ ReadCollision interp' r S g ms τ ∧
      runTraceMoves r ms = runTrace r ss ∧
      honestSalts r ms = honestSaltsOf r ss ∧
      prefixTerms r (runTrace r ss) (runVis r ms) = prefixTerms r (runTrace r ss) vis ∧
      plaintextTerms (runVis r ms) = plaintextTerms vis

/-- Absence of `CollisionAfterExplainedPrefixM m` at an accepted whisper or
known-base-key pre-key `recv` run refutes `SignalMsgAcceptedOnlyViaCollisionMoves`
on every clean move explanation of `flatEvents evs`. -/
@[expose] def XlateExcWSpecM (m : UAMode) : Prop :=
  ∀ {interp' : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool}
    {evs : List CliEvent} {ev : RunEvent} {g₀ : Ghost} {ss₀ : List Step}
    {vis₀ : List VisEntry} {peer : Address} {out b : HwBytes}
    {t_clean : CliTurn} {accepted : List HwBytes},
    ProtocolSetupWF r → SemReady interp' r S →
    SchedFits (callsOf (evs ++ [.run ev])) who ok →
    CliLiveAtCli interp' r S who ok t_clean accepted (flatEvents evs) →
    ExplainsM m interp' r S g₀ ss₀ vis₀ evs →
    ¬ ReadCollisionCliM m interp' r S g₀ ss₀ evs →
    ev.cmd = .recv peer → ev.exit = some (0, out) → ev.coins.length = 32 →
    (∃ t, t ∈ recvRepresentationsOn interp' S g₀ (runTrace r ss₀) b) →
    ((∃ body, ev.input = wireWhisperTag :: body ∧ b = body) ∨
      ∃ p, parsePreKeyWire ev.input = some p ∧ b = p.message ∧
        p.version = 4 ∧
        p.identityKey.take 33 = ecKey (pubBytes interp' (secretBytes r 0)) ∧
        KnownBaseKeyOn interp' S g₀ (runTrace r ss₀) p) →
    ¬ CollisionAfterExplainedPrefixM m interp' r S (evs ++ [.run ev]) →
    ∀ τ₁ g ms, ExplainsCli interp' r S who ok (flatEvents evs) τ₁ g ms →
      ¬ ReadCollision interp' r S g ms τ₁ →
      ¬ SignalMsgAcceptedOnlyViaCollisionMoves interp' r S who ok g ms
          (flatEvents evs) (.recv ev.input) [.rng ev.coins, .accept out] b

/-- Absence of `CollisionAfterExplainedPrefixM m` at an accepted pre-key `recv`
run on an unknown base key refutes `PreKeyStartCollidesOrRejectsMoves` on every
clean move explanation of `flatEvents evs`. -/
@[expose] def XlateExcPSpecM (m : UAMode) : Prop :=
  ∀ {interp' : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool}
    {evs : List CliEvent} {ev : RunEvent} {g₀ : Ghost} {ss₀ : List Step}
    {vis₀ : List VisEntry} {peer : Address} {out : HwBytes} {p : PreKeyFields}
    {t_clean : CliTurn} {accepted : List HwBytes},
    ProtocolSetupWF r → SemReady interp' r S →
    SchedFits (callsOf (evs ++ [.run ev])) who ok →
    CliLiveAtCli interp' r S who ok t_clean accepted (flatEvents evs) →
    ExplainsM m interp' r S g₀ ss₀ vis₀ evs →
    ¬ ReadCollisionCliM m interp' r S g₀ ss₀ evs →
    ev.cmd = .recv peer → ev.exit = some (0, out) →
    parsePreKeyWire ev.input = some p →
    ¬ KnownBaseKeyOn interp' S g₀ (runTrace r ss₀) p →
    (∃ x, x ∈ preKeyRepresentationsOn interp' r S g₀ (runTrace r ss₀) ev.input) →
    ¬ CollisionAfterExplainedPrefixM m interp' r S (evs ++ [.run ev]) →
    ∀ τ₁ g ms, ExplainsCli interp' r S who ok (flatEvents evs) τ₁ g ms →
      ¬ ReadCollision interp' r S g ms τ₁ →
      ¬ PreKeyStartCollidesOrRejectsMoves interp' r S who ok g ms
          (flatEvents evs) ev.input p

/-! ## Classical (`.classical`) and Break/Invert (`.full`) Abbreviations -/

abbrev UAInv := UAInvM .classical
abbrev UASlotPost := UASlotPostM .classical
abbrev UASlotInitSpec := UASlotInitSpecM .classical
abbrev UASlotSendSpec := UASlotSendSpecM .classical
abbrev UASlotRecvWSpec := UASlotRecvWSpecM .classical
abbrev UASlotRpkNOSpec := UASlotRpkNOSpecM .classical
abbrev UASlotRpkPromSpec := UASlotRpkPromSpecM .classical
abbrev XlateInvSpec := XlateInvSpecM .classical
abbrev XlateExcWSpec := XlateExcWSpecM .classical
abbrev XlateExcPSpec := XlateExcPSpecM .classical

abbrev UAInvB := UAInvM .full
abbrev UALeakSpecB := UALeakSpecM .full

end Symbolic.Proofs.Swarm.UA.Defs
