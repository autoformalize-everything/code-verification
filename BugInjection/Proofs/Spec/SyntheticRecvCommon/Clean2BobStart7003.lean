/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticRecvCommon.Dag7003States
public import BugInjection.Proofs.Spec.SyntheticRecvCommon.MacLaws7003
public import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeSteps
public import Symbolic.Proofs.Tests.CliNonvacuity.RecvNoCollision
public import Symbolic.Proofs.Tests.CliNonvacuity.SessionCollisionsAux
import DY.Bytes.Basic
import DY.Trace.Basic
import DY.Trace.Monad
import DY.Trace.Manipulation
import DY.Actions.Random
import DY.Actions.Network
import DY.Actions.ProtocolEvent
import DY.Actions.PersistentLocalState
import DY.Actions.PersistentGlobalState
import Symbolic.Proofs.Swarm.UA.BI.Step
import Symbolic.Proofs.Swarm.UA.XlateSteps
import Symbolic.Proofs.Tests.Shared.Composed.PrunedSpecLemmas
import Symbolic.Proofs.Tests.CliNonvacuity.Defs
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Actions.Random
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.PersistentGlobalState

/-!
# Clean 2-Step Prefix & `bobStart` Non-Collision for Seed 7003 (`Clean2BobStart7003.lean`)

Provides reusable trace-append combinators, the parametric clean 2-step prefix
`(gClean7003 mode cl₁ cl₃, ssClean2 cl₁, visClean2 cl₁)`, `Explains` on `[.run ev0, .run (ev1Of mode)]`,
and `not_nextEventCollides_ev2_m1` / `not_nextEventCollides_ev2_m2`.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Clean2BobStart7003

unseal DY.Bytes

open ByteSpecs (hmacWith)
open scoped DY.Libsignal.Composed
open DY (Traceful ExecTrace)
open DY.DiffieHellman (dhPk)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (RunEvent CliEvent)
open DY.Libsignal.PQXDH (PQXDHState PQXDHEvent serializedIk)
open DY.Libsignal.PQXDH.Refinement (wirePrekeyTag preKeyBundleByteLength)
open DY.Libsignal.TripleRatchet
  (TRState TREvent TRSignalMsg kdfCk trMsgKeys computeMac createChain
   consumeMessageKey skippedSeeds parseTrSignalMsg spqrA2B spqrB2A u32Max)
open DY.Libsignal.Composed (reachability)
open DY.Libsignal.Composed.Refinement
  (ProtocolSetup ProtocolSetupWF OpaqueSymbolSemantics Ghost Step VisEntry VisEventKind
   BundlePreKeyIds PreKeyFields PreKeyRep TrialCtx
   gamma gamma' ecKey kyberKey pubBytes secretBytes slice preKeyWire parsePreKeyWire preKeySpqrIndex
   randTerm setupTrace setupRandoms setupRandomsAt setupSecret setupPublic
   runSteps runTrace newIndices newRandoms lastSent pendingPreKey received
   rngEntry kyberCoinEntries aliceDraws aliceVis encDraws encSendEntry
   pqExposureAt trExposureAt exposures stepView honestKeysOf
   storedSecrets storedStates honestSaltsOf plaintextTerms trialTerms bobTrials
   spqrHeaded getMessageSentAt_attackerKnows preKeyRepresentationsOn
   GhostAndSemMatchSetup GhostWF ModelRunWF FaithfulInner PreKeyRecvMatches
   BytesMatchEntry DrawsMatch OutputsMatch RunMatches MatchesEventsAt Explains
   BobSessionStartCollidesOrImplicitRejectsOn KnownBaseKeyOn bobDoneBaseKeys)
open DY.Libsignal.Composed.Refinement.Cli (NextEventCollides serializeAddresses aliceUuid bobUuid)
open Symbolic.Proofs.Swarm.UA.XlateSteps (stepIn_next stepIn_ok)
open Symbolic.Swarm.CREF
  (b1_setupTr1 b1_setupTr2 b1_setupTr3 b1_setupTr4 b1_RndE b1_NetE b1_EvE b1_StE
   b1_setupPublic_5 b1_setupPublic_6 b1_setupPublic_7)
open Symbolic.Proofs.Tests.Shared.Composed
open Symbolic.Proofs.Tests.Shared.Composed.Runs
  (Runs rnd RndE NetE EvP EvT EvC StP StT encMsg encSig encSt parse_encMsg)
open Symbolic.Proofs.Tests.CliNonvacuity.Witness (mkRecords)
open Symbolic.Proofs.Tests.CliNonvacuity.Defs (matchesEvents_run1)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeSteps
  (m0Of setupTrace_false_eq m0_ok_false m0_next_false vis_m0_false vis_m1_false
   visStep visEncStep modelRunWF_msPrefix2)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
  (bytesTag view_pack_none length_append_entry_eq getEventAt_eq_at? getMessageSentAt_eq_at?
   setupPublic_0_bridge setupPublic_2_bridge)
open Symbolic.Proofs.Tests.CliNonvacuity.Table.MkTerm (tRnd)
open Symbolic.Proofs.Tests.CliNonvacuity.RecvNoCollision
  (not_preKeyStartCollidesOrRejects_of_clean not_nextEventCollides_accepted_prekey)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.CompI7003 (compPubOfIdx)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.TraceEvents7003
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.PrefixPins7003
  (encTrCl if_pos' if_neg' getMessageSentAt_of_at?_net
   at?_append_other_eq at?_append_same_eq at?_nil_eq length_append_eq)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003Data
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003Nodes
  (isAliceWire isAliceWire_tTrW_dhPk_rnd gClean7003 gClean7003_σ_length
   o1Pure o1_eq_pure stA0Pure stA0_eq_pure key0Pure spqrSend_stA0_key
   pqMsg1Pure stA1Pure encMsg1Pure encSig1Pure)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003States
  (symDec_symEnc_mem_eq pqSecrets7003)

attribute [local irreducible] Symbolic.BugInjection.hexBytes
attribute [local irreducible] ByteSpecs.hmacWith

/-! ## 1. Setup Normalization (`r` vs `r0 := mkRecords false`) -/

abbrev r0 : ProtocolSetup := mkRecords false

theorem setupTrace_eq_r0 {r : ProtocolSetup}
    (ha : r.alice = "alice") (hb : r.bob = "bob") (hopk : r.withOpk = false) :
    setupTrace r = setupTrace r0 := by
  unfold setupTrace r0 mkRecords; rw [ha, hb, hopk]

theorem setupTrace_eq_t4 {r : ProtocolSetup}
    (ha : r.alice = "alice") (hb : r.bob = "bob") (hopk : r.withOpk = false) :
    setupTrace r = HonestSession.t4 := by
  rw [setupTrace_eq_r0 ha hb hopk, setupTrace_false_eq]

theorem setupRandoms_eq_r0 {r : ProtocolSetup}
    (ha : r.alice = "alice") (hb : r.bob = "bob") (hopk : r.withOpk = false) :
    setupRandoms r = setupRandoms r0 := by
  unfold setupRandoms; rw [setupTrace_eq_r0 ha hb hopk]

theorem setupSecret_eq_r0 {r : ProtocolSetup}
    (ha : r.alice = "alice") (hb : r.bob = "bob") (hopk : r.withOpk = false) (k : Nat) :
    setupSecret r k = setupSecret r0 k := by
  unfold setupSecret; rw [setupRandoms_eq_r0 ha hb hopk]

theorem runTrace_eq_r0 {r : ProtocolSetup}
    (ha : r.alice = "alice") (hb : r.bob = "bob") (hopk : r.withOpk = false) (ss : List Step) :
    runTrace r ss = runTrace r0 ss := by
  unfold runTrace; rw [setupTrace_eq_r0 ha hb hopk]

theorem storedStates_eq_r0 {r : ProtocolSetup}
    (ha : r.alice = "alice") (hb : r.bob = "bob") (hopk : r.withOpk = false) (tr : ExecTrace) :
    storedStates r tr = storedStates r0 tr := by
  unfold storedStates; rw [setupTrace_eq_r0 ha hb hopk]

theorem honestSaltsOf_eq_r0 {r : ProtocolSetup}
    (ha : r.alice = "alice") (hb : r.bob = "bob") (hopk : r.withOpk = false) (ss : List Step) :
    honestSaltsOf r ss = honestSaltsOf r0 ss := by
  unfold honestSaltsOf; rw [setupTrace_eq_r0 ha hb hopk]

theorem modelRunWF_iff_r0 {r : ProtocolSetup}
    (ha : r.alice = "alice") (hb : r.bob = "bob") (hopk : r.withOpk = false) (ss : List Step) :
    ModelRunWF r ss ↔ ModelRunWF r0 ss := by
  have hr0 : r0.withOpk = false := rfl
  have hsf : DY.Libsignal.Composed.Refinement.StepsStateFaithful r ss ↔
      DY.Libsignal.Composed.Refinement.StepsStateFaithful r0 ss := by
    unfold DY.Libsignal.Composed.Refinement.StepsStateFaithful
    simp only [runTrace_eq_r0 ha hb hopk]
  unfold ModelRunWF
  rw [setupRandoms_eq_r0 ha hb hopk, setupTrace_eq_r0 ha hb hopk, hopk, hr0, hsf]

/-! ## 2. Reusable Sealed-Trace `.append` & `messageEncrypt` Helpers -/

theorem at?_append_of_lt {E1 E2 : Type}
    [DY.ExecTraceTypes.Has E1] [DY.ExecTraceTypes.Has E2]
    (tr : ExecTrace) (e : E1) {i : Nat} (hi : i < tr.length) :
    ((tr.append e).at? i : Option E2) = (tr.at? i : Option E2) := by
  have hi' : i < (tr.append e).length := by rw [length_append_entry_eq]; omega
  simp only [DY.Trace.at?, hi, hi', ↓reduceDIte]
  rw [← DY.Trace.at_le tr (tr.append e) i hi (DY.Trace.append_le tr e)]

theorem at?_append_self {E1 E2 : Type}
    [DY.ExecTraceTypes.Has E1] [DY.ExecTraceTypes.Has E2]
    (tr : ExecTrace) (e : E1) :
    ((tr.append e).at? tr.length : Option E2) =
      (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) : Option E2) := by
  rw [DY.Trace.append_eq_1]
  have hlt : tr.length < (tr.snoc (DY.TraceEntryHas.inj e)).length := by
    rw [DY.Trace.length_eq_2]; omega
  simp only [DY.Trace.at?, hlt, DY.Trace.at_eq_2, ↓reduceDIte]

theorem at?_append_eq_self {E1 E2 : Type}
    [DY.ExecTraceTypes.Has E1] [DY.ExecTraceTypes.Has E2]
    (tr : ExecTrace) (e : E1) {i : Nat} (hi : i = tr.length) :
    ((tr.append e).at? i : Option E2) =
      (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) : Option E2) :=
  hi ▸ at?_append_self tr e

theorem range_filterMap_at?_append {E1 E2 α : Type}
    [DY.ExecTraceTypes.Has E1] [DY.ExecTraceTypes.Has E2]
    (tr : ExecTrace) (e : E1) (f : Option E2 → Option α) :
    ((List.range (tr.append e).length).filterMap fun i => f ((tr.append e).at? i)) =
      ((List.range tr.length).filterMap fun i => f (tr.at? i)) ++
      (f (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry))).toList := by
  rw [length_append_entry_eq, List.range_succ, List.filterMap_append, List.filterMap_cons,
    List.filterMap_nil, at?_append_self]
  refine congrArg (· ++ _) (List.filterMap_congr fun i hi => ?_)
  rw [at?_append_of_lt tr e (List.mem_range.mp hi)]

theorem newIndices_filterMap_at?_append {E1 E2 α : Type}
    [DY.ExecTraceTypes.Has E1] [DY.ExecTraceTypes.Has E2]
    (tr₀ tr : ExecTrace) (e : E1) (f : Nat → Option E2 → Option α)
    (hle : tr₀.length ≤ tr.length) :
    ((newIndices tr₀ (tr.append e)).filterMap fun i => f i ((tr.append e).at? i)) =
      ((newIndices tr₀ tr).filterMap fun i => f i (tr.at? i)) ++
      (f tr.length (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry))).toList := by
  unfold newIndices
  rw [length_append_entry_eq, show tr.length + 1 - tr₀.length = (tr.length - tr₀.length) + 1 by omega,
    List.range'_concat, show tr₀.length + 1 * (tr.length - tr₀.length) = tr.length by omega,
    List.filterMap_append, List.filterMap_cons, List.filterMap_nil, at?_append_self]
  refine congrArg (· ++ _) (List.filterMap_congr fun i hi => ?_)
  have hi' := List.mem_range'_1.mp hi
  rw [at?_append_of_lt tr e (by omega)]

theorem newRandoms_self (tr : ExecTrace) : newRandoms tr tr = [] := by
  simp [newRandoms, newIndices]

theorem newRandoms_append {E1 : Type} [DY.ExecTraceTypes.Has E1]
    (tr₀ tr : ExecTrace) (e : E1) (hle : tr₀.length ≤ tr.length) :
    newRandoms tr₀ (tr.append e) =
      newRandoms tr₀ tr ++
      (((DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
          Option DY.Random.ExecEntryT)).map fun r => (randTerm tr.length r.length, r.length)).toList := by
  unfold newRandoms
  exact newIndices_filterMap_at?_append (E2 := DY.Random.ExecEntryT) tr₀ tr e
    (fun i (o : Option DY.Random.ExecEntryT) => o.map fun r => (randTerm i r.length, r.length)) hle

def isPqCompromise : PQXDHEvent → Bool
  | .CompromisedIK .. | .CompromisedSPK .. | .CompromisedOPK .. | .CompromisedPQSPK .. => true
  | _ => false

def optNoPqCompromise (o : Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) : Bool :=
  match o with | some ⟨ev⟩ => !isPqCompromise ev | none => true

def isTrExposure : TREvent → Bool
  | .ExposedRK .. | .ExposedDHs .. | .ExposedCKs .. | .ExposedCKr ..
  | .ExposedMK .. | .ExposedSpqr .. => true
  | _ => false

def optNoTrExposure (o : Option (DY.ProtocolEvent.ExecEntryT TREvent)) : Bool :=
  match o with | some ⟨ev⟩ => !isTrExposure ev | none => true

def NoNewExposures (tr₀ tr : ExecTrace) : Prop :=
  ∀ i ∈ newIndices tr₀ tr,
    optNoPqCompromise (tr.at? i) = true ∧ optNoTrExposure (tr.at? i) = true

theorem noNewExposures_self (tr : ExecTrace) : NoNewExposures tr tr := by
  simp [NoNewExposures, newIndices]

theorem noNewExposures_append {E1 : Type} [DY.ExecTraceTypes.Has E1]
    {tr₀ tr : ExecTrace} {e : E1} (hle : tr₀.length ≤ tr.length)
    (hpq : optNoPqCompromise (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry)) = true)
    (htr : optNoTrExposure (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry)) = true)
    (hprev : NoNewExposures tr₀ tr) :
    NoNewExposures tr₀ (tr.append e) := by
  intro i hi
  unfold newIndices at hi
  rw [length_append_entry_eq, show tr.length + 1 - tr₀.length = (tr.length - tr₀.length) + 1 by omega,
    List.range'_concat, show tr₀.length + 1 * (tr.length - tr₀.length) = tr.length by omega,
    List.mem_append, List.mem_singleton] at hi
  rcases hi with hi | rfl
  · have hi_lt : i < tr.length := by have := List.mem_range'_1.mp hi; omega
    rw [at?_append_of_lt tr e hi_lt, at?_append_of_lt tr e hi_lt]
    exact hprev i hi
  · rw [at?_append_self, at?_append_self]; exact ⟨hpq, htr⟩

theorem exposures_eq_nil_of_noNewExposures {tr₀ tr : ExecTrace}
    (h : NoNewExposures tr₀ tr) : exposures tr₀ tr = [] := by
  unfold exposures; rw [List.append_eq_nil_iff]
  refine ⟨List.filterMap_eq_nil_iff.mpr fun i hi => ?_, List.filterMap_eq_nil_iff.mpr fun i hi => ?_⟩
  · have hp := (h i hi).1
    unfold pqExposureAt; rw [getEventAt_eq_at? PQXDHEvent]
    rcases hat : (tr.at? i : Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) with _ | ⟨⟨ev⟩⟩
    · rfl
    · rw [hat] at hp; cases ev <;> simp_all [optNoPqCompromise, isPqCompromise]
  · have ht := (h i hi).2
    unfold trExposureAt; rw [getEventAt_eq_at? TREvent]
    rcases hat : (tr.at? i : Option (DY.ProtocolEvent.ExecEntryT TREvent)) with _ | ⟨⟨ev⟩⟩
    · rfl
    · rw [hat] at ht; cases ev <;> simp_all [optNoTrExposure, isTrExposure]

theorem storedSecrets_append {E1 : Type} [DY.ExecTraceTypes.Has E1]
    (tr : ExecTrace) (e : E1) :
    storedSecrets (tr.append e) =
      storedSecrets tr ++
      (((DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
          Option (DY.PersistentGlobalState.State.ExecEntryT
            (DY.PersistentLocalState.LocalState PQXDHState)))).map
        fun x => DY.Comparse.serialize x.st).toList := by
  unfold storedSecrets DY.ExecTrace.getLocalStateAt
  simp only [Option.map_map]
  exact range_filterMap_at?_append tr e
    (fun (o : Option (DY.PersistentGlobalState.State.ExecEntryT
      (DY.PersistentLocalState.LocalState PQXDHState))) => o.map (DY.Comparse.serialize ∘ (·.st)))

theorem storedStates_self (r : ProtocolSetup) : storedStates r (setupTrace r) = [] := by
  simp [storedStates]

theorem storedStates_append {E1 : Type} [DY.ExecTraceTypes.Has E1]
    (r : ProtocolSetup) (tr : ExecTrace) (e : E1) (hle : (setupTrace r).length ≤ tr.length) :
    storedStates r (tr.append e) =
      storedStates r tr ++
      (((DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
          Option (DY.PersistentGlobalState.State.ExecEntryT
            (DY.PersistentLocalState.LocalState TRState)))).map (·.st)).toList := by
  unfold storedStates
  exact newIndices_filterMap_at?_append (setupTrace r) tr e
    (fun _ (o : Option (DY.PersistentGlobalState.State.ExecEntryT
      (DY.PersistentLocalState.LocalState TRState))) => o.map (·.st)) hle

theorem getMessageSentAt_le {tr₁ tr₂ : ExecTrace} {i : Nat} {m : DY.Bytes}
    (hle : tr₁ ≤ tr₂) (h : tr₁.getMessageSentAt i = some m) :
    tr₂.getMessageSentAt i = some m := by
  rw [getMessageSentAt_eq_at?] at h ⊢
  rcases hat : (tr₁.at? i : Option DY.Network.ExecEntryT) with _ | ⟨x⟩ <;> rw [hat] at h
  · cases h
  · injection h with hx
    rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_le_some hle hat]
    exact congrArg some hx

theorem forall₂_append {α β : Type} {R : α → β → Prop} {l₁ l₂ : List α} {m₁ m₂ : List β}
    (h₁ : List.Forall₂ R l₁ m₁) (h₂ : List.Forall₂ R l₂ m₂) :
    List.Forall₂ R (l₁ ++ l₂) (m₁ ++ m₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons h _ ih => exact .cons h ih

theorem stepIn_preCond_iff (c : DY.ReachabilityConfig)
    [inst : DY.ReachabilityConfig.HasStep c reachability]
    (x : c.Input) (tr : ExecTrace) :
    reachability.PreCond (DY.Libsignal.Composed.Refinement.stepIn c x) tr ↔ c.PreCond x tr :=
  (inst.pf_pre x tr).symm.to_iff

theorem spqrHeaded_computeMac (mk pIk mIk w : DY.Bytes) :
    spqrHeaded (computeMac mk pIk mIk w) = false := by
  unfold spqrHeaded computeMac
  dsimp only [DY.Trunc.trunc8]
  rw [view_pack_none, view_pack_none, view_pack_none, view_pack_none,
      view_pack_none, view_pack_none, view_pack_none]
  rfl

theorem encTrCl_props {tr : ExecTrace} {me : DY.Participant} {stH pqH : Nat} {st : TRState} (cl : Nat)
    (hat_st : tr.at? stH = some (StT me st)) (hcur : stH + 1 = tr.length)
    (hpqH : pqH = tr.length + 2) (hns : st.ns ≠ u32Max) :
    (Step.messageEncrypt me stH cl pqH).PreCond tr ∧
    (Step.messageEncrypt me stH cl pqH).ok tr = true ∧
    (Step.messageEncrypt me stH cl pqH).next tr = encTrCl tr me stH st cl ∧
    (encTrCl tr me stH st cl).length = tr.length + 7 ∧
    tr ≤ encTrCl tr me stH st cl ∧
    (encTrCl tr me stH st cl).getMessageSentAt pqH =
      some (DY.Spqr.spqrSend st.spqr (randTerm (tr.length + 1) cl)).2.1 ∧
    lastSent tr (encTrCl tr me stH st cl) =
      some (encMsg st (randTerm (tr.length + 1) cl)
        (DY.Spqr.spqrSend st.spqr (randTerm (tr.length + 1) cl)).2.1
        (randTerm tr.length 32)) ∧
    exposures tr (encTrCl tr me stH st cl) = [] ∧
    newRandoms tr (encTrCl tr me stH st cl) =
      [(randTerm tr.length 32, 32), (randTerm (tr.length + 1) cl, cl)] := by
  subst hpqH
  have hpre : (Step.messageEncrypt me stH cl (tr.length + 2)).PreCond tr := by
    unfold Step.PreCond Step.toInput; dsimp only
    rw [stepIn_preCond_iff DY.Libsignal.TripleRatchet.messageEncrypt.reachability
      (me, stH, cl, tr.length + 2) tr]
    dsimp only [DY.Libsignal.TripleRatchet.messageEncrypt.reachability,
      DY.Libsignal.TripleRatchet.isCurrentSnapshot,
      DY.Libsignal.TripleRatchet.getStoredLocalStateAt?]
    rw [hat_st, hcur, Nat.sub_self]; rfl
  have hlen1 : (tr.append (RndE 32)).length = tr.length + 1 := length_append_entry_eq _ _
  have hrnd : ∀ t n, rnd t n = randTerm t n := fun _ _ => rfl
  have hpq_at : (((tr.append (RndE 32)).append (RndE cl)).append
      (NetE (DY.Spqr.spqrSend st.spqr (randTerm (tr.length + 1) cl)).2.1)).at? (tr.length + 2) =
      some (NetE (DY.Spqr.spqrSend st.spqr (randTerm (tr.length + 1) cl)).2.1) := by
    rw [at?_append_eq_self _ _ (by simp [length_append_entry_eq, Nat.add_assoc])]; rfl
  have hruns : Runs (DY.Libsignal.TripleRatchet.messageEncrypt me stH cl (tr.length + 2)) tr
      (tr.length + 6) (encTrCl tr me stH st cl) := by
    unfold DY.Libsignal.TripleRatchet.messageEncrypt
    refine Runs.bind (Runs.getLocalState hat_st) ?_
    refine Runs.bind (Runs.guard _ hns) ?_
    refine Runs.bind (Runs.genRand _ _) ?_
    refine Runs.bind (Runs.genRand _ _) ?_
    refine Runs.bind (Runs.sendMessage _ _) ?_
    rw [hlen1, hrnd, hrnd]
    refine Runs.bind (Runs.receiveMessage hpq_at) ?_
    refine Runs.bind (Runs.logEvent _ _) ?_
    refine Runs.bind (Runs.logMessageKeyAndStore _ _ _ _ _ _ _ _ _ _) ?_
    refine ⟨?_, ?_⟩
    · rw [(Runs.sendMessage _ _).1]
      simp [NetE, EvT, StT, length_append_entry_eq, Nat.add_assoc]
    · rw [(Runs.sendMessage _ _).2]
      simp only [encTrCl, encSt, encMsg, RndE, NetE, EvT, StT]
      dsimp only [kdfCk, DY.Spqr.spqrSend, rnd]
  have hok : (Step.messageEncrypt me stH cl (tr.length + 2)).ok tr = true := by
    unfold Step.ok Step.toInput; erw [stepIn_ok, hruns.1]; rfl
  have hnext : (Step.messageEncrypt me stH cl (tr.length + 2)).next tr = encTrCl tr me stH st cl := by
    unfold Step.next Step.toInput; erw [stepIn_next]; exact hruns.2
  have hlen : (encTrCl tr me stH st cl).length = tr.length + 7 := by
    simp only [encTrCl, length_append_entry_eq, Nat.add_assoc]
  have hle : tr ≤ encTrCl tr me stH st cl := by
    unfold encTrCl
    exact DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _)
      (DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _)
        (DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _)
          (DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _)
            (DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _)
              (DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _) (DY.Trace.append_le _ _))))))
  have hpq_sent : (encTrCl tr me stH st cl).getMessageSentAt (tr.length + 2) =
      some (DY.Spqr.spqrSend st.spqr (randTerm (tr.length + 1) cl)).2.1 := by
    refine getMessageSentAt_le ?_ (getMessageSentAt_of_at?_net hpq_at)
    unfold encTrCl
    exact DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _)
      (DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _)
        (DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _) (DY.Trace.append_le _ _)))
  have hls : lastSent tr (encTrCl tr me stH st cl) =
      some (encMsg st (randTerm (tr.length + 1) cl)
        (DY.Spqr.spqrSend st.spqr (randTerm (tr.length + 1) cl)).2.1
        (randTerm tr.length 32)) := by
    unfold lastSent
    rw [hlen, if_pos' (by omega), show tr.length + 7 - 1 = tr.length + 6 by omega]
    apply getMessageSentAt_of_at?_net
    unfold encTrCl
    rw [at?_append_eq_self _ _ (by simp [length_append_entry_eq, Nat.add_assoc])]; rfl
  have hexp : exposures tr (encTrCl tr me stH st cl) = [] := by
    apply exposures_eq_nil_of_noNewExposures
    unfold encTrCl; dsimp only
    iterate 7 refine (noNewExposures_append
        (by simp -failIfUnchanged only [length_append_entry_eq]; omega) rfl rfl ?_)
    exact noNewExposures_self tr
  have hnr : newRandoms tr (encTrCl tr me stH st cl) =
      [(randTerm tr.length 32, 32), (randTerm (tr.length + 1) cl, cl)] := by
    unfold encTrCl; dsimp only
    repeat rw [newRandoms_append _ _ _ (by simp -failIfUnchanged only [length_append_entry_eq]; omega)]
    rw [newRandoms_self]; simp only [length_append_entry_eq, Nat.add_assoc]; rfl
  exact ⟨hpre, hok, hnext, hlen, hle, hpq_sent, hls, hexp, hnr⟩

/-! ## 3. Clean 2-Step Prefix `(gClean7003, ssClean2, visClean2)` -/

def out1Of (mode : Bool) : HwBytes := if mode then out1M2Bytes else out1M1Bytes

theorem out1Of_parses (mode : Bool) : (parsePreKeyWire (out1Of mode)).isSome = true := by
  cases mode <;> decide +kernel

def p1Of (mode : Bool) : PreKeyFields := (parsePreKeyWire (out1Of mode)).get (out1Of_parses mode)

theorem parse_out1Of (mode : Bool) : parsePreKeyWire (out1Of mode) = some (p1Of mode) :=
  (Option.some_get (out1Of_parses mode)).symm

def m1Clean (cl₁ : Nat) : Step := .messageEncrypt "alice" 30 cl₁ 33
def ssClean2 (cl₁ : Nat) : List Step := [m0Of false, m1Clean cl₁]
def t6Clean (cl₁ : Nat) : ExecTrace := encTrCl HonestSession.t5 "alice" 30 stA0Pure cl₁
def xClean (cl₁ : Nat) : PreKeyRep := ⟨o1Pure.ek, o1Pure.ct, encMsg1Pure cl₁⟩
def visClean2 (cl₁ : Nat) : List VisEntry :=
  stepView (m0Of false) HonestSession.t4 false ++ stepView (m1Clean cl₁) HonestSession.t5 true

theorem t5_at_30_stA0 : HonestSession.t5.at? 30 = some (StT "alice" stA0Pure) := by
  rw [← stA0_eq_pure]
  unfold HonestSession.t5 Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceTr
    Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceTrOpt
  dsimp only
  rw [at?_append_eq_self _ _ (by simp [length_append_entry_eq, HonestSession.t4_length])]
  simp only [HonestSession.stA0, HonestSession.o1, HonestSession.dhsA,
    Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceOut,
    Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOut, HonestSession.t4_length]
  rfl

theorem m1Clean_props (cl₁ : Nat) :
    (m1Clean cl₁).PreCond HonestSession.t5 ∧
    (m1Clean cl₁).ok HonestSession.t5 = true ∧
    (m1Clean cl₁).next HonestSession.t5 = t6Clean cl₁ ∧
    (t6Clean cl₁).length = HonestSession.t5.length + 7 ∧
    HonestSession.t5 ≤ t6Clean cl₁ ∧
    (t6Clean cl₁).getMessageSentAt 33 =
      some (DY.Spqr.spqrSend stA0Pure.spqr (randTerm (HonestSession.t5.length + 1) cl₁)).2.1 ∧
    lastSent HonestSession.t5 (t6Clean cl₁) =
      some (encMsg stA0Pure (randTerm (HonestSession.t5.length + 1) cl₁)
        (DY.Spqr.spqrSend stA0Pure.spqr (randTerm (HonestSession.t5.length + 1) cl₁)).2.1
        (randTerm HonestSession.t5.length 32)) ∧
    exposures HonestSession.t5 (t6Clean cl₁) = [] ∧
    newRandoms HonestSession.t5 (t6Clean cl₁) =
      [(randTerm HonestSession.t5.length 32, 32), (randTerm (HonestSession.t5.length + 1) cl₁, cl₁)] :=
  encTrCl_props (tr := HonestSession.t5) (me := "alice") (stH := 30) (pqH := 33)
    (st := stA0Pure) cl₁ t5_at_30_stA0 (by rw [HonestSession.t5_length])
    (by rw [HonestSession.t5_length]) (by decide)

theorem runTrace_ssClean2 {r : ProtocolSetup}
    (ha : r.alice = "alice") (hb : r.bob = "bob") (hopk : r.withOpk = false) (cl₁ : Nat) :
    runTrace r (ssClean2 cl₁) = t6Clean cl₁ := by
  unfold runTrace ssClean2
  rw [setupTrace_eq_t4 ha hb hopk]
  dsimp only [runSteps]
  rw [m0_next_false, (m1Clean_props cl₁).2.2.1]

theorem lastSent_t5_t6Clean (cl₁ : Nat) :
    lastSent HonestSession.t5 (t6Clean cl₁) = some (encMsg1Pure cl₁) := by
  have h := (m1Clean_props cl₁).2.2.2.2.2.2.1
  have hr : ∀ t n, randTerm t n = tRnd t n := fun _ _ => rfl
  have h32 : HonestSession.t5.length + 1 = 32 := by rw [HonestSession.t5_length]
  rw [h32, HonestSession.t5_length, hr, hr, spqrSend_stA0_key] at h
  exact h

theorem exposures_t4_t5 : exposures HonestSession.t4 HonestSession.t5 = [] := by
  apply exposures_eq_nil_of_noNewExposures
  unfold HonestSession.t5 Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceTr
    Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceTrOpt
  dsimp only
  iterate 9 refine (noNewExposures_append
      (by simp -failIfUnchanged only [length_append_entry_eq, HonestSession.t4_length]; omega) rfl rfl ?_)
  exact noNewExposures_self HonestSession.t4

theorem newRandoms_t4_t5 :
    newRandoms HonestSession.t4 HonestSession.t5 =
      [(randTerm 22 32, 32), (randTerm 23 32, 32), (randTerm 24 32, 32)] := by
  unfold HonestSession.t5 Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceTr
    Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceTrOpt
  dsimp only
  repeat rw [newRandoms_append _ _ _
    (by simp -failIfUnchanged only [length_append_entry_eq, HonestSession.t4_length]; omega)]
  rw [newRandoms_self, HonestSession.t4_length]
  simp only [length_append_entry_eq, HonestSession.t4_length]; rfl

theorem newRandoms_t5_t6Clean (cl₁ : Nat) :
    newRandoms HonestSession.t5 (t6Clean cl₁) = [(randTerm 31 32, 32), (randTerm 32 cl₁, cl₁)] := by
  simpa [t6Clean, HonestSession.t5_length] using (m1Clean_props cl₁).2.2.2.2.2.2.2.2

theorem exposures_t5_t6Clean (cl₁ : Nat) : exposures HonestSession.t5 (t6Clean cl₁) = [] :=
  (m1Clean_props cl₁).2.2.2.2.2.2.2.1

theorem pendingPreKey_t5_eq :
    pendingPreKey HonestSession.t5 30 = some (o1Pure.ek, o1Pure.ct) := by
  have hv32 := vis_m1_false
  have hm1_eq : Symbolic.Proofs.Tests.CliNonvacuity.HandshakeSteps.m1Of false = m1Clean 32 := rfl
  have ht6_eq : HonestSession.t6 = t6Clean 32 :=
    Symbolic.Proofs.Tests.CliNonvacuity.HandshakeSteps.m1_next_false.symm.trans
      (by rw [hm1_eq]; exact (m1Clean_props 32).2.2.1)
  rw [hm1_eq, ht6_eq, o1_eq_pure] at hv32
  unfold stepView visEncStep at hv32
  rw [(m1Clean_props 32).2.1] at hv32
  dsimp only [m1Clean, ↓reduceIte] at hv32
  have hv_mid : encDraws (newRandoms HonestSession.t5 ((m1Clean 32).next HonestSession.t5)) ++
      encSendEntry HonestSession.t5 ((m1Clean 32).next HonestSession.t5) 30 true ++
      exposures HonestSession.t5 ((m1Clean 32).next HonestSession.t5) =
      (encDraws (newRandoms HonestSession.t5 (t6Clean 32)) ++
        match lastSent HonestSession.t5 (t6Clean 32) with
        | some w => [⟨.send, [o1Pure.ek, o1Pure.ct, w], .preKeySend, none⟩]
        | none => []) ++
      exposures HonestSession.t5 (t6Clean 32) := hv32
  rw [(m1Clean_props 32).2.2.1] at hv_mid
  have h1 := List.append_cancel_left (List.append_cancel_right hv_mid)
  unfold encSendEntry at h1
  rw [lastSent_t5_t6Clean 32] at h1; dsimp only at h1
  rcases hppk : pendingPreKey HonestSession.t5 30 with _ | ⟨ek, ct⟩ <;> rw [hppk] at h1
  · cases h1
  · simp only [List.cons.injEq, VisEntry.mk.injEq, true_and, and_true] at h1
    rcases h1 with ⟨rfl, rfl⟩; rfl

theorem vis_m1Clean (cl₁ : Nat) :
    stepView (m1Clean cl₁) HonestSession.t5 true =
      visEncStep HonestSession.t5 (t6Clean cl₁) o1Pure.ek o1Pure.ct := by
  unfold stepView visEncStep
  rw [(m1Clean_props cl₁).2.1]
  dsimp only [m1Clean, ↓reduceIte]
  change encDraws (newRandoms HonestSession.t5 ((m1Clean cl₁).next HonestSession.t5)) ++
      encSendEntry HonestSession.t5 ((m1Clean cl₁).next HonestSession.t5) 30 true ++
      exposures HonestSession.t5 ((m1Clean cl₁).next HonestSession.t5) = _
  rw [(m1Clean_props cl₁).2.2.1]
  unfold encSendEntry
  rw [pendingPreKey_t5_eq]
  cases lastSent HonestSession.t5 (t6Clean cl₁) <;> rfl

theorem ghostWF_clean2 (mode : Bool) (cl₁ cl₃ : Nat) :
    GhostWF (gClean7003 mode cl₁ cl₃) (visClean2 cl₁) := by
  refine ⟨?_, fun t => by
    unfold gClean7003; dsimp only
    by_cases h : isAliceWire t
    · rw [if_pos' h]; exact Or.inr addr1_eq_serialized
    · rw [if_neg' h]; exact Or.inl rfl, ?_⟩
  · intro v hv hvk ts n _ hmem
    have hts : ts = 22 ∨ ts = 23 ∨ ts = 24 ∨ ts = 32 := by
      unfold visClean2 at hv
      rcases List.mem_append.mp hv with hv0 | hv1
      · rw [vis_m0_false] at hv0; unfold visStep at hv0
        rw [exposures_t4_t5, List.append_nil] at hv0
        dsimp only [m0Of, Bool.false_eq_true, ↓reduceIte, aliceVis] at hv0
        have hnr0 : (newRandoms HonestSession.t4 HonestSession.t5).map (·.1) =
            [randTerm 22 32, randTerm 23 32, randTerm 24 32] := by rw [newRandoms_t4_t5]; rfl
        rw [hnr0] at hv0
        dsimp only [aliceDraws, kyberCoinEntries, List.drop, List.take,
          List.cons_append, List.nil_append] at hv0
        simp only [List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at hv0
        rcases hv0 with rfl | rfl | ⟨_, _, rfl⟩ | ⟨_, rfl, rfl⟩
        · cases hvk
        · simp only [rngEntry, List.mem_singleton] at hmem
          exact Or.inl (Symbolic.Swarm.COMPOSED.CompTrace.mkRand_inj hmem).1
        · simp only [List.mem_singleton] at hmem
          exact Or.inr (Or.inl (Symbolic.Swarm.COMPOSED.CompTrace.mkRand_inj hmem).1)
        · simp only [rngEntry, List.mem_singleton] at hmem
          exact Or.inr (Or.inr (Or.inl (Symbolic.Swarm.COMPOSED.CompTrace.mkRand_inj hmem).1))
      · rw [vis_m1Clean, visEncStep, newRandoms_t5_t6Clean, lastSent_t5_t6Clean,
            exposures_t5_t6Clean, List.append_nil] at hv1
        rcases List.mem_append.mp hv1 with hdr | hsnd
        · unfold encDraws at hdr
          by_cases hcl0 : cl₁ = 0 <;> simp [hcl0, rngEntry] at hdr
          · subst hdr; cases hvk
          · rcases hdr with rfl | rfl
            · cases hvk
            · simp only [List.mem_singleton] at hmem
              exact Or.inr (Or.inr (Or.inr (Symbolic.Swarm.COMPOSED.CompTrace.mkRand_inj hmem).1))
        · simp only [List.mem_singleton] at hsnd; subst hsnd; cases hvk
    exact gClean7003_σ_length (by omega) (by omega)
  · intro v hv hvk
    have hv_eq : v = ⟨.send, [o1Pure.ek, o1Pure.ct, encMsg1Pure cl₁], .preKeySend, none⟩ := by
      unfold visClean2 at hv
      rcases List.mem_append.mp hv with hv0 | hv1
      · rw [vis_m0_false] at hv0; unfold visStep at hv0
        rw [exposures_t4_t5, List.append_nil] at hv0
        dsimp only [m0Of, Bool.false_eq_true, ↓reduceIte, aliceVis] at hv0
        have hnr0 : (newRandoms HonestSession.t4 HonestSession.t5).map (·.1) =
            [randTerm 22 32, randTerm 23 32, randTerm 24 32] := by rw [newRandoms_t4_t5]; rfl
        rw [hnr0] at hv0
        dsimp only [aliceDraws, kyberCoinEntries, List.drop, List.take,
          List.cons_append, List.nil_append] at hv0
        simp only [List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at hv0
        rcases hv0 with rfl | rfl | ⟨_, _, rfl⟩ | ⟨_, rfl, rfl⟩ <;> cases hvk
      · rw [vis_m1Clean, visEncStep, newRandoms_t5_t6Clean, lastSent_t5_t6Clean,
            exposures_t5_t6Clean, List.append_nil] at hv1
        rcases List.mem_append.mp hv1 with hdr | hsnd
        · unfold encDraws at hdr
          by_cases hcl0 : cl₁ = 0 <;> simp [hcl0, rngEntry] at hdr
          · subst hdr; cases hvk
          · rcases hdr with rfl | rfl <;> cases hvk
        · exact List.mem_singleton.mp hsnd
    subst hv_eq
    refine ⟨fun _ ek ct msg pm hterms hpm => ?_, fun hwh => nomatch hwh⟩
    simp only [List.cons.injEq, and_true] at hterms
    rcases hterms with ⟨_, _, rfl⟩
    unfold encMsg1Pure at hpm
    rw [parse_encMsg] at hpm; injection hpm with hpm; subst hpm
    dsimp only [gClean7003, encSig, DY.Libsignal.TripleRatchet.trHonestWireMsg, stA0Pure,
      Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceSt]
    erw [isAliceWire_tTrW_dhPk_rnd]; exact addr1_eq_serialized

theorem modelRunWF_clean2 {r : ProtocolSetup}
    (ha : r.alice = "alice") (hb : r.bob = "bob") (hopk : r.withOpk = false) (cl₁ : Nat)
    (hcl₁ : cl₁ = 0 ∨ cl₁ = 32 ∨ cl₁ = 64) :
    ModelRunWF r (ssClean2 cl₁) := by
  rw [modelRunWF_iff_r0 ha hb hopk]
  obtain ⟨hiscur0, hdom0, ⟨hm0_ok, hm0_loc, _⟩, _⟩ := modelRunWF_msPrefix2 false
  refine ⟨hiscur0, hdom0, ?_, ?_⟩
  · dsimp only [ssClean2, DY.Libsignal.Composed.Refinement.StepsWF]
    refine ⟨hm0_ok, hm0_loc, ?_⟩
    rw [show setupTrace r0 = HonestSession.t4 from setupTrace_false_eq, m0_next_false]
    exact ⟨(m1Clean_props cl₁).1, ⟨hcl₁, Or.inl (by unfold DY.Libsignal.Composed.Refinement.encryptOwnSpqrKeyIdx; rw [HonestSession.t5_length])⟩, trivial⟩
  · intro i j si sj p k b hij hmi hmj hli _ _
    rcases i with _ | _ | i
    · simp only [ssClean2, List.getElem?_cons_zero, Option.some.injEq] at hmi
      subst hmi; cases hli
    · rcases j with _ | _ | j <;> try omega
      simp [ssClean2] at hmj
    · simp [ssClean2] at hmi

/-! ## 4. Closed-Form Prefix & Trial Lists on `t6Clean` and `visClean2` -/

theorem storedSecrets_t5 : storedSecrets HonestSession.t5 = pqSecrets7003 := by
  have h3 : storedSecrets HonestSession.t7 = storedSecrets HonestSession.t5 := by
    unfold HonestSession.t7 HonestSession.t6 Symbolic.Proofs.Tests.Shared.Composed.Runs.encTr
    simp only [storedSecrets_append]; repeat erw [List.append_nil]
  exact h3.symm.trans Symbolic.Proofs.Tests.CliNonvacuity.SessionCollisionsAux.storedSecrets_trAt_3

theorem storedSecrets_t6Clean (cl₁ : Nat) : storedSecrets (t6Clean cl₁) = pqSecrets7003 := by
  have hc : storedSecrets (t6Clean cl₁) = storedSecrets HonestSession.t5 := by
    unfold t6Clean encTrCl; simp only [storedSecrets_append]; repeat erw [List.append_nil]
  exact hc.trans storedSecrets_t5

theorem storedStates_t5 {r : ProtocolSetup}
    (ha : r.alice = "alice") (hb : r.bob = "bob") (hopk : r.withOpk = false) :
    storedStates r HonestSession.t5 = [⟨"alice", stA0Pure⟩] := by
  rw [storedStates_eq_r0 ha hb hopk]
  have ht4 : (setupTrace r0).length = 22 := by
    rw [show setupTrace r0 = HonestSession.t4 from setupTrace_false_eq, HonestSession.t4_length]
  unfold HonestSession.t5 Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceTr
    Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceTrOpt
  dsimp only
  repeat rw [storedStates_append _ _ _
    (by simp -failIfUnchanged only [length_append_entry_eq, ht4, HonestSession.t4_length]; omega)]
  rw [← (show setupTrace r0 = HonestSession.t4 from setupTrace_false_eq), storedStates_self,
      show setupTrace r0 = HonestSession.t4 from setupTrace_false_eq, HonestSession.t4_length,
      ← stA0_eq_pure]
  rfl

theorem storedStates_t6Clean {r : ProtocolSetup}
    (ha : r.alice = "alice") (hb : r.bob = "bob") (hopk : r.withOpk = false) (cl₁ : Nat) :
    storedStates r (t6Clean cl₁) = [⟨"alice", stA0Pure⟩, ⟨"alice", stA1Pure cl₁⟩] := by
  have ht4 : (setupTrace r).length = 22 := by
    rw [setupTrace_eq_t4 ha hb hopk, HonestSession.t4_length]
  unfold t6Clean encTrCl; dsimp only
  repeat rw [storedStates_append _ _ _
    (by simp -failIfUnchanged only [length_append_entry_eq, ht4, HonestSession.t5_length]; omega)]
  rw [storedStates_t5 ha hb hopk, HonestSession.t5_length]
  rfl

theorem honestSaltsOf_ssClean2 {r : ProtocolSetup}
    (ha : r.alice = "alice") (hb : r.bob = "bob") (hopk : r.withOpk = false) (cl₁ : Nat) :
    honestSaltsOf r (ssClean2 cl₁) = [DY.Spqr.zeroKey, key0Pure] := by
  rw [honestSaltsOf_eq_r0 ha hb hopk]
  have hnext : (Step.messageEncrypt "alice" 30 cl₁ 33).next HonestSession.t5 = t6Clean cl₁ :=
    (m1Clean_props cl₁).2.2.1
  unfold honestSaltsOf ssClean2 m0Of m1Clean
  simp only [Bool.false_eq_true, ↓reduceIte, honestKeysOf,
    Step.publishedSpqrKey?, DY.Libsignal.Composed.Refinement.encryptOwnSpqrKeyIdx,
    DY.Libsignal.Composed.Refinement.encryptAbortAfterSpqrIdx]
  rw [show setupTrace r0 = HonestSession.t4 from setupTrace_false_eq,
      show (Step.aliceStart "alice" "bob" 4 6 HonestSession.bh1).next HonestSession.t4 =
        HonestSession.t5 from m0_next_false,
      hnext, HonestSession.t5_length]
  have hpq : (t6Clean cl₁).getMessageSentAt 33 = some key0Pure := by
    have h := (m1Clean_props cl₁).2.2.2.2.2.1
    have hr : ∀ t n, randTerm t n = tRnd t n := fun _ _ => rfl
    have h32 : HonestSession.t5.length + 1 = 32 := by rw [HonestSession.t5_length]
    rw [h32, hr, spqrSend_stA0_key] at h
    exact h
  simp only [Nat.reduceAdd, hpq]
  rfl

theorem filter_kind_vis0 (k : VisEventKind)
    (hrecv : (.recv == k) = false) (hrng : (.rng == k) = false) :
    (visStep (m0Of false) HonestSession.t4 HonestSession.t5 false).filter (·.kind == k) = [] := by
  unfold visStep; rw [exposures_t4_t5, List.append_nil]
  dsimp only [m0Of, Bool.false_eq_true, ↓reduceIte, aliceVis]
  have hnr0 : (newRandoms HonestSession.t4 HonestSession.t5).map (·.1) =
      [randTerm 22 32, randTerm 23 32, randTerm 24 32] := by rw [newRandoms_t4_t5]; rfl
  rw [hnr0, List.filter_eq_nil_iff]
  intro v hv
  dsimp only [aliceDraws, kyberCoinEntries, rngEntry, List.drop, List.take,
    List.cons_append, List.nil_append] at hv
  simp only [List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | ⟨_, _, rfl⟩ | ⟨_, rfl, rfl⟩
  · exact Bool.eq_false_iff.mp hrecv
  · exact Bool.eq_false_iff.mp hrng
  · exact Bool.eq_false_iff.mp hrng
  · exact Bool.eq_false_iff.mp hrng

theorem plaintextTerms_visClean2 (cl₁ : Nat) :
    plaintextTerms (visClean2 cl₁) = [tRnd 31 32] := by
  unfold plaintextTerms visClean2
  rw [vis_m0_false, vis_m1Clean, visEncStep, newRandoms_t5_t6Clean, lastSent_t5_t6Clean,
      exposures_t5_t6Clean, List.filter_append, filter_kind_vis0 .pt rfl rfl,
      List.nil_append, List.append_nil, List.filter_append]
  unfold encDraws
  by_cases hcl0 : cl₁ = 0 <;> simp [hcl0, rngEntry, tRnd, randTerm]

theorem sendTerms_visClean2 (cl₁ : Nat) :
    (((visClean2 cl₁).filter (·.kind == .send)).flatMap (·.terms)) =
      [o1Pure.ek, o1Pure.ct, encMsg1Pure cl₁] := by
  unfold visClean2
  rw [vis_m0_false, vis_m1Clean, visEncStep, newRandoms_t5_t6Clean, lastSent_t5_t6Clean,
      exposures_t5_t6Clean, List.filter_append, filter_kind_vis0 .send rfl rfl,
      List.nil_append, List.append_nil, List.filter_append]
  unfold encDraws
  by_cases hcl0 : cl₁ = 0 <;> simp [hcl0, rngEntry]

theorem setupPublic_eq_r0 {r : ProtocolSetup}
    (ha : r.alice = "alice") (hb : r.bob = "bob") (hopk : r.withOpk = false) (k : Nat) :
    setupPublic r k = setupPublic r0 k := by
  unfold setupPublic DY.Libsignal.Composed.Refinement.setupSent
  rw [setupTrace_eq_r0 ha hb hopk]

theorem bobTrials_clean2_exists {r : ProtocolSetup}
    (ha : r.alice = "alice") (hb : r.bob = "bob") (hopk : r.withOpk = false)
    (tr : ExecTrace) (mode : Bool) (cl₁ : Nat) :
    ∃ own : List DY.Bytes,
      bobTrials r tr (p1Of mode) (xClean cl₁) (encSig1Pure cl₁).2 =
        [{ peerIk := stA0Pure.myIk
           myIk := stA0Pure.peerIk
           extra := [o1Pure.keys.rk, o1Pure.keys.ck, o1Pure.keys.pqr,
                     stA0Pure.cks, (stA1Pure cl₁).cks]
           ownSalts := own
           seed? := some (kdfCk stA0Pure.cks).2 }] := by
  have hp_opk : (p1Of mode).preKeyId = none := by cases mode <;> decide +kernel
  unfold bobTrials DY.Libsignal.Composed.Refinement.ProtocolSetup.ikAPubTerm
    DY.Libsignal.Composed.Refinement.ProtocolSetup.ikBPubTerm
    DY.Libsignal.Composed.Refinement.ProtocolSetup.ikBSecTerm
    DY.Libsignal.Composed.Refinement.ProtocolSetup.spkSecTerm
    DY.Libsignal.Composed.Refinement.ProtocolSetup.pqskSecTerm
  rw [hp_opk,
      setupSecret_eq_r0 ha hb hopk 1, setupSecret_eq_r0 ha hb hopk 2,
      setupSecret_eq_r0 ha hb hopk 4,
      setupPublic_eq_r0 ha hb hopk 0, setupPublic_eq_r0 ha hb hopk 2]
  have hp0 : setupPublic r0 0 = dhPk (tRnd 0 32) :=
    setupPublic_0_bridge r0 (by show "alice" ≠ "bob"; decide)
  have hp2 : setupPublic r0 2 = dhPk (tRnd 5 32) :=
    setupPublic_2_bridge r0 (by show "alice" ≠ "bob"; decide)
  have hsr := Symbolic.Swarm.CREF.TR.setupRandoms_eq r0 (by show "alice" ≠ "bob"; decide)
  have hs1 : setupSecret r0 1 = tRnd 5 32 := by unfold setupSecret; rw [hsr]; rfl
  have hs2 : setupSecret r0 2 = tRnd 10 32 := by unfold setupSecret; rw [hsr]; rfl
  have hs4 : setupSecret r0 4 = tRnd 16 64 := by unfold setupSecret; rw [hsr]; rfl
  dsimp only
  rw [hp0, hp2, hs1, hs2, hs4]
  have hct : (xClean cl₁).ct = (DY.PQKem.kemEncap (DY.PQKem.kemPk (tRnd 16 64)) (tRnd 23 32)).1 := rfl
  have hss : (DY.Libsignal.PQXDH.errToOption
      (DY.PQKem.kemDecap (tRnd 16 64) (xClean cl₁).ct)).getD
      (DY.PQKem.kemRejKey (tRnd 16 64) (xClean cl₁).ct) =
      (DY.PQKem.kemEncap (DY.PQKem.kemPk (tRnd 16 64)) (tRnd 23 32)).2 := by
    rw [hct, Symbolic.Proofs.Tests.Shared.Composed.Runs.kemDecap_kemEncap]; rfl
  rw [hss]
  have hkeys : DY.Libsignal.PQXDH.pqxdhKdf (DY.Libsignal.PQXDH.pqxdhIkm
      (DY.X25519.agree (dhPk (tRnd 0 32)) (tRnd 10 32))
      (DY.X25519.agree (xClean cl₁).ek (tRnd 5 32))
      (DY.X25519.agree (xClean cl₁).ek (tRnd 10 32))
      (Option.map (fun x => DY.X25519.agree (xClean cl₁).ek x) none)
      (DY.PQKem.kemEncap (DY.PQKem.kemPk (tRnd 16 64)) (tRnd 23 32)).2) = o1Pure.keys := by
    dsimp only [xClean, o1Pure, Option.map_none, DY.Libsignal.PQXDH.aliceAgreement]
    rw [Symbolic.Proofs.Tests.Shared.Composed.Runs.agree_comm (tRnd 0 32) (tRnd 10 32),
        Symbolic.Proofs.Tests.Shared.Composed.Runs.agree_comm (tRnd 22 32) (tRnd 5 32),
        Symbolic.Proofs.Tests.Shared.Composed.Runs.agree_comm (tRnd 22 32) (tRnd 10 32)]
  rw [hkeys]
  have hc : (createChain o1Pure.keys.rk (encSig1Pure cl₁).2.ratchetKey (tRnd 10 32)).2 =
      stA0Pure.cks := by
    show (createChain o1Pure.keys.rk (dhPk (tRnd 24 32)) (tRnd 10 32)).2 =
      (createChain o1Pure.keys.rk (dhPk (tRnd 10 32)) (tRnd 24 32)).2
    rw [Symbolic.Proofs.Tests.Shared.Composed.Runs.createChain_comm]
  rw [hc]
  have hcnt : (encSig1Pure cl₁).2.counter = 0 := rfl
  have hv_var : ∀ sk : DY.Bytes, ((dhPk sk).view? DY.X25519.Variant.SubF) = none := fun sk =>
    DY.BytesView.view?_pack_eq_none DY.X25519.Variant.SubF
      ({ sk := sk } : DY.DiffieHellman.DhPk.SubF DY.Bytes)
  have hv_lit : ∀ sk : DY.Bytes, ((dhPk sk).view? DY.Literal.Literal.SubF) = none := fun sk =>
    DY.BytesView.view?_pack_eq_none DY.Literal.Literal.SubF
      ({ sk := sk } : DY.DiffieHellman.DhPk.SubF DY.Bytes)
  have hlow_dhPk : ∀ sk : DY.Bytes, DY.X25519.x25519LowOrder (dhPk sk) = false := fun sk => by
    simp only [DY.X25519.x25519LowOrder, DY.X25519.normalizeX25519Key,
      hv_var, DY.Literal.bytesToLiteral, DY.Literal.CanMkLiteral.bytesToLiteral, hv_lit]
  have hpb1 : decide (DY.X25519.leValue
      (List.map BitVec.toNat (List.drop 1 (List.take 33 (p1Of mode).baseKey))) < DY.X25519.p25519) = true := by
    cases mode <;> decide +kernel
  have hpb2 : DY.X25519.isLowOrderKey
      (List.map BitVec.toNat (List.drop 1 (List.take 33 (p1Of mode).baseKey))) = false := by
    cases mode <;> decide +kernel
  have hpb3 : DY.X25519.isLowOrderKey
      (List.map BitVec.toNat (p1Of mode).inner.senderRatchetKey.bytes.toList) = false := by
    cases mode <;> decide +kernel
  have hek_lo : DY.X25519.x25519LowOrder (xClean cl₁).ek = false := hlow_dhPk (tRnd 22 32)
  have hrk_lo : DY.X25519.x25519LowOrder (encSig1Pure cl₁).2.ratchetKey = false := hlow_dhPk (tRnd 24 32)
  have hver : decide ((encSig1Pure cl₁).2.version = DY.Libsignal.TripleRatchet.messageVersion) = true := rfl
  have hcmk : consumeMessageKey
      { ratchetKey := (encSig1Pure cl₁).2.ratchetKey, chainKey := stA0Pure.cks, index := 0, rIdx := 2 } 0 =
      some ((kdfCk stA0Pure.cks).2,
        { ratchetKey := (encSig1Pure cl₁).2.ratchetKey, chainKey := (stA1Pure cl₁).cks, index := 1, rIdx := 2 }) := rfl
  have hsk : skippedSeeds
      { ratchetKey := (encSig1Pure cl₁).2.ratchetKey, chainKey := stA0Pure.cks, index := 0, rIdx := 2 } 0 = [] := rfl
  rw [hpb1, hpb2, hek_lo, hver, hpb3, hrk_lo, hcnt, hcmk, hsk]
  dsimp only [Option.all, Bool.not_false, Bool.not_true, Bool.and_self, Bool.false_eq_true, ↓reduceIte, List.append_nil]
  exact ⟨_, rfl⟩

theorem t5_sent_25_26 :
    HonestSession.t5.getMessageSentAt 25 = some o1Pure.ek ∧
    HonestSession.t5.getMessageSentAt 26 = some o1Pure.ct := by
  have hat25 : (HonestSession.t5.at? 25 : Option DY.Network.ExecEntryT) = some (NetE o1Pure.ek) := by
    rw [← o1_eq_pure]
    unfold HonestSession.t5 Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceTr
      Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceTrOpt
    dsimp only
    iterate 5 rw [at?_append_of_lt _ _ (by simp only [length_append_entry_eq, HonestSession.t4_length]; omega)]
    rw [at?_append_eq_self _ _ (by simp [length_append_entry_eq, HonestSession.t4_length])]; rfl
  have hat26 : (HonestSession.t5.at? 26 : Option DY.Network.ExecEntryT) = some (NetE o1Pure.ct) := by
    rw [← o1_eq_pure]
    unfold HonestSession.t5 Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceTr
      Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceTrOpt
    dsimp only
    iterate 4 rw [at?_append_of_lt _ _ (by simp only [length_append_entry_eq, HonestSession.t4_length]; omega)]
    rw [at?_append_eq_self _ _ (by simp [length_append_entry_eq, HonestSession.t4_length])]; rfl
  exact ⟨getMessageSentAt_of_at?_net hat25, getMessageSentAt_of_at?_net hat26⟩

theorem ev0_nextBundleIds :
    DY.Libsignal.Composed.Refinement.nextBundleIds none ev0 =
      some ((none, 7#32, 9#32) : BundlePreKeyIds) := by
  unfold DY.Libsignal.Composed.Refinement.nextBundleIds
  dsimp only [ev0]; rw [bun0Raw_eq]; decide +kernel

theorem eq_cons_tail_of_head? {α : Type} {l : List α} {x : α} (h : l.head? = some x) :
    l = x :: l.tail := by
  cases l with
  | nil => cases h
  | cons a as => injection h with h; exact congrArg (· :: as) h

end Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Clean2BobStart7003
