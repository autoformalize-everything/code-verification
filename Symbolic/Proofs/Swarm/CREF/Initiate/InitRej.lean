/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.Cli.RetiredTraceExplanation -- proof-setup: allow-public-import
public import Symbolic.Specifications.Concrete.ImageSymbols
import DY.Bytes.Basic
import DY.ALaCarte.Basic
import DY.Trace.Basic
import DY.Trace.Monad
import DY.Trace.Manipulation
import DY.Actions.Network
import DY.Actions.Random
import DY.Actions.ProtocolEvent
import DY.Actions.PersistentLocalState
import DY.Actions.PersistentGlobalState
import Batteries.Data.List.Lemmas
import Mathlib.Data.List.Forall2
import Mathlib.Data.Set.Operations
import Symbolic.Proofs.Swarm.CREF.ModelBridge
import Symbolic.Proofs.Swarm.CREF.ModelMono
import Symbolic.Proofs.Swarm.CREF.TR.PQModelRunNil
import Symbolic.Proofs.Swarm.CREF.TRView
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.ALaCarte.Basic
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.Random
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.PersistentGlobalState

/-!
# `session_initiate` Reject Explanations, `Runs` Calculus, and `gamma` Unfolding

Defines bundle OPK acceptance (`BundleOpkAccepted`) and Kyber entropy reconstruction
(`entropyBytes`), proves `MatchedPrefix` extension across `Move.reject`, and provides `Runs` monad
evaluators and `gamma` unfolding equations for `session_initiate`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Swarm.CREF

open DY DY.Comparse
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed DY.Libsignal.Composed.Refinement
open DY.Libsignal.HwEvents (MachineEvent)
open DY.Libsignal.PQXDH (PQXDHState PQXDHEvent KeyKind)
open DY.Libsignal.TripleRatchet (TRState TREvent x25519LowOrder)
open DY.Libsignal.Refinement (x25519PublicKeySymbol)
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Bytes.PartialFunction (combine_eq)
open DY.ProtocolEvent (logEvent_eq_1)

/-! ## Bundle OPK acceptance and Kyber entropy reconstruction -/

/-- Sequence of 34 RNG draw byte lengths in `session_initiate`. -/
@[expose] def initiateFullDrawLengths : List Nat :=
  [32] ++ List.replicate 32 4 ++ [32]

theorem initiateFullDrawLengths_getD_succ {j : Nat} (hj : j < 32) :
    initiateFullDrawLengths.getD (j + 1) 0 = 4 := by
  unfold initiateFullDrawLengths; revert j hj; decide

abbrev compHwLit (bs : HwBytes) : DY.Bytes := litOf bs

/-- A bundle's OPK field passes libsignal's `session_initiate` parsing and non-zero DH4 check. -/
@[expose] def BundleOpkAccepted (bundle : HwBytes) : Prop :=
  bundle[4]? = some 0#8 ∨ (bundle[4]? = some 1#8 ∧ bundle[9]? = some 5#8 ∧
      x25519LowOrder (litOf (slice bundle 10 32)) = false)

/-- Reconstructs the 32-byte Kyber encapsulation `entropy` from the 34 hardware draws `ds`. -/
@[expose] def entropyBytes (ds : List HwBytes) : HwBytes :=
  (List.range 32).map fun j => (ds.getD (j + 1) []).getD 0 0#8

@[simp] theorem length_entropyBytes (ds : List HwBytes) : (entropyBytes ds).length = 32 := by
  simp [entropyBytes]

theorem getElem?_entropyBytes (ds : List HwBytes) {j : Nat} (hj : j < 32)
    (hd : (ds.getD (j + 1) []).length = 4) :
    (entropyBytes ds)[j]? = (ds.getD (j + 1) [])[0]? := by
  unfold entropyBytes; rw [List.getElem?_map, List.getElem?_range hj, Option.map_some]
  cases h : ds.getD (j + 1) [] with
  | nil => rw [h] at hd; simp at hd
  | cons _ _ => simp [List.getD]

theorem length_getD_of_map_length {ds : List HwBytes} {ns : List Nat}
    (h : ds.map List.length = ns) (i : Nat) :
    (ds.getD i []).length = ns.getD i 0 := by
  subst h; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases ds[i]? <;> rfl

theorem forall₂_of_getElem? {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (hlen : xs.length = ys.length)
    (h : ∀ (i : Nat) x y, xs[i]? = some x → ys[i]? = some y → R x y) :
    List.Forall₂ R xs ys :=
  List.forall₂_iff_get.2 ⟨hlen, fun i hi1 hi2 =>
    h i _ _ (List.getElem?_eq_getElem hi1) (List.getElem?_eq_getElem hi2)⟩

/-! ## `runMoves`, `runVis`, and `Move.reject` algebra -/

theorem runTrace_eq_setup (r : ProtocolSetup) (ms : List Move) :
    runTraceMoves r ms = (runMoves ms (setupTrace r)).1 := by
  simp [runTraceMoves, setupMove_next_nil, runMoves]

theorem setupTrace_le_runTrace (r : ProtocolSetup) (ms : List Move) :
    setupTrace r ≤ runTraceMoves r ms :=
  runTrace_eq_setup r ms ▸ runMoves_le ms (setupTrace r)

@[simp] theorem next_reject (draws : List Nat) (tr : ExecTrace) :
    (Move.reject draws).next tr = tr := b5_reject_next draws tr

@[simp] theorem anchored_reject (draws : List Nat) (tr : ExecTrace) :
    (Move.reject draws).LogsSessionCompletion tr = True := rfl

@[simp] theorem vis_reject (draws : List Nat) (tr : ExecTrace) : (Move.reject draws).vis tr =
      (⟨.recv, [], .unconstrained, none⟩ : VisEntry) ::
        draws.map fun n => (⟨.rng, [], .fresh n, none⟩ : VisEntry) := by
  simp [Move.vis, next_reject]

@[simp] theorem runTrace_snoc_reject (r : ProtocolSetup) (ms : List Move) (draws : List Nat) :
    runTraceMoves r (ms ++ [.reject draws]) = runTraceMoves r ms := by
  rw [runTrace_snoc, next_reject]

theorem ini_forall₂_rng_fresh (interpretation : ExternInterpretation) (r : ProtocolSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (ds : List HwBytes) :
    List.Forall₂ (EventMatchesEntry interpretation r S g) (ds.map MachineEvent.rng)
      ((ds.map List.length).map fun n => (⟨.rng, [], .fresh n, none⟩ : VisEntry)) := by
  induction ds with
  | nil => exact .nil
  | cons d _ ih => exact .cons (by simp [EventMatchesEntry, eventKind, eventBytes]) ih

/-! ## Faithfulness combinators and `matchedPrefix_append_reject` -/

theorem callStarts_rng_map (ds : List HwBytes) : callStarts (ds.map MachineEvent.rng) = [] := by
  induction ds with | nil => rfl | cons _ _ ih => exact ih

@[simp] theorem callStarts_initiate_block (b : HwBytes) (ds : List HwBytes) :
    callStarts (.recv b :: ds.map MachineEvent.rng) = [.recv b] := by
  unfold callStarts
  simp only [List.filter_cons, eventKind, beq_self_eq_true, Bool.true_or, ↓reduceIte]
  exact congrArg (MachineEvent.recv b :: ·) (callStarts_rng_map ds)

/-- Every move in `ms` carrying `prekeyPath? = some promote` sits at a call index strictly below
`(callStarts acc).length`. -/
@[expose] def PrekeyPathsInBounds (r : ProtocolSetup) (ms : List Move) (acc : List MachineEvent) :
    Prop :=
  ∀ (i : Nat) (m : Move) (promote : Bool), ms[i]? = some m → m.prekeyPath? = some promote →
    callCount (runVis r (ms.take i)) < (callStarts acc).length

theorem pathFaithful_snoc_initiate_of_prekeyPath_none {interpretation : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {ms : List Move}
    {acc : List MachineEvent} {m₀ : Move} (b : HwBytes) (ds : List HwBytes)
    (hm₀ : m₀.prekeyPath? = none) (hb : PrekeyPathsInBounds r ms acc)
    (hpf : PathFaithful interpretation r S g ms acc) :
    PathFaithful interpretation r S g (ms ++ [m₀]) (acc ++ (.recv b :: ds.map MachineEvent.rng)) := by
  intro i m promote b' p hi hpath hcall hparse
  rcases Nat.lt_or_ge i ms.length with hlt | hge
  · rw [List.getElem?_append_left hlt] at hi
    rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at hcall ⊢
    rw [callStarts_append, callStarts_initiate_block,
      List.getElem?_append_left (hb i m promote hi hpath)] at hcall
    exact hpf i m promote b' p hi hpath hcall hparse
  · rw [List.getElem?_append_right hge] at hi
    rcases h : i - ms.length with _ | _ <;> rw [h] at hi <;> simp at hi
    subst hi; simp [hm₀] at hpath

/-- Extends a `MatchedPrefix` explanation across a rejected `session_initiate` call. -/
theorem matchedPrefix_append_reject {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {g : Ghost} {ms : List Move}
    {τ : List MachineEvent} (hM : MatchedPrefix interpretation r S who g ms τ)
    (hb : PrekeyPathsInBounds r ms τ) (bundle : HwBytes) (ds : List HwBytes) :
    MatchedPrefix interpretation r S who g (ms ++ [Move.reject (ds.map List.length)])
      (τ ++ (.recv bundle :: ds.map MachineEvent.rng)) := by
  obtain ⟨hcompat, hrun, hrole, hpath, hread, hvis⟩ := hM
  refine ⟨hcompat, modelRun_snoc_reject hrun (ds.map List.length), fun i m p hi hp => ?_,
    pathFaithful_snoc_initiate_of_prekeyPath_none bundle ds rfl hb hpath, fun ev hev hkind => ?_, ?_⟩
  · rcases Nat.lt_or_ge i ms.length with hlt | hge
    · rw [List.getElem?_append_left hlt] at hi; rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]
      exact hrole i m p hi hp
    · rw [List.getElem?_append_right hge] at hi
      rcases h : i - ms.length with _ | _ <;> rw [h] at hi <;> simp at hi
      subst hi; cases hp
  · rw [runVis_snoc, vis_reject, List.zip_append hvis.length_eq, List.mem_append] at hev
    rcases hev with hev_pre | hev_blk
    · have hprev := hread ev hev_pre hkind
      revert hprev; cases ev.2.layout <;>
        simp [recvRepresentations, preKeyRepresentations, runTrace_snoc_reject]
    · rcases List.mem_cons.1 hev_blk with rfl | hev_tail
      · trivial
      · obtain ⟨_, _, hv⟩ := List.mem_map.mp (List.of_mem_zip hev_tail).2
        rw [← hv] at hkind; cases hkind
  · rw [runVis_snoc, vis_reject]
    exact List.rel_append hvis (.cons (by simp [EventMatchesEntry, eventKind])
      (ini_forall₂_rng_fresh interpretation r S g ds))

/-! ## `Runs` monad evaluators and `attackerSend` -/

/-- `x : Traceful α` evaluates on `tr` to `some a` with post-trace `tr'`. -/
@[expose] def Runs {α : Type} (x : Traceful α) (tr : ExecTrace) (a : α) (tr' : ExecTrace) : Prop :=
  (x.run tr).1 = some a ∧ (x.run tr).2.val = tr'

theorem Runs.bind {α β : Type} {x : Traceful α} {f : α → Traceful β}
    {tr tr₁ tr₂ : ExecTrace} {a : α} {b : β} (hx : Runs x tr a tr₁) (hf : Runs (f a) tr₁ b tr₂) :
    Runs (x >>= f) tr b tr₂ := TR.Runs.bind hx hf

theorem Runs.pure {α : Type} (a : α) (tr : ExecTrace) : Runs (Pure.pure a) tr a tr :=
  TR.Runs.pure a tr

theorem Runs.getEntry {E : Type} [ExecTraceTypes.Has E] {tr : ExecTrace} {i : Nat} {e : E}
    (h : (tr.at? i : Option E) = some e) : Runs (DY.getEntry i : Traceful E) tr e tr :=
  TR.Runs.getEntry h

theorem Runs.appendEntry {E : Type} [ExecTraceTypes.Has E] (tr : ExecTrace) (e : E) :
    Runs (DY.appendEntry e) tr tr.length (tr.append e) := TR.Runs.appendEntry tr e

theorem Runs.guard {p : Prop} [Decidable p] (tr : ExecTrace) (h : p) : Runs (_root_.guard p) tr () tr :=
  TR.Runs.guard tr h

theorem Runs.ini_traceLength (tr : ExecTrace) :
    Runs DY.Libsignal.TripleRatchet.traceLength tr tr.length tr := by
  unfold Runs DY.Libsignal.TripleRatchet.traceLength; simp [DY.Traceful.run_mk]

abbrev ini_EvE (ev : PQXDHEvent) : DY.ProtocolEvent.ExecEntryT PQXDHEvent := ⟨ev⟩
abbrev ini_TREvE (ev : TREvent) : DY.ProtocolEvent.ExecEntryT TREvent := ⟨ev⟩
abbrev ini_CEvE (ev : ComposedEvent) : DY.ProtocolEvent.ExecEntryT ComposedEvent := ⟨ev⟩
abbrev ini_NetE (b : DY.Bytes) : DY.Network.ExecEntryT := ⟨b⟩
abbrev ini_RndE (n : Nat) : DY.Random.ExecEntryT := ⟨n⟩
abbrev ini_StE (me : DY.Participant) (st : PQXDHState) :
    DY.PersistentGlobalState.State.ExecEntryT (DY.PersistentLocalState.LocalState PQXDHState) :=
  ⟨{ participant := me, state := st }⟩
abbrev ini_TRStE (me : DY.Participant) (st : TRState) :
    DY.PersistentGlobalState.State.ExecEntryT (DY.PersistentLocalState.LocalState TRState) :=
  ⟨{ participant := me, state := st }⟩

theorem Runs.logPQEvent (tr : ExecTrace) (ev : PQXDHEvent) :
    Runs (DY.ProtocolEvent.logEvent ev) tr () (tr.append (ini_EvE ev)) := TR.Runs.logEvent tr ev

theorem Runs.logTREvent (tr : ExecTrace) (ev : TREvent) :
    Runs (DY.ProtocolEvent.logEvent ev) tr () (tr.append (ini_TREvE ev)) := by
  rw [logEvent_eq_1]; exact Runs.bind (Runs.appendEntry tr _) (Runs.pure _ _)

theorem Runs.logCEvent (tr : ExecTrace) (ev : ComposedEvent) :
    Runs (DY.ProtocolEvent.logEvent ev) tr () (tr.append (ini_CEvE ev)) := by
  rw [logEvent_eq_1]; exact Runs.bind (Runs.appendEntry tr _) (Runs.pure _ _)

theorem Runs.genRand (tr : ExecTrace) (n : Nat) :
    Runs (DY.Random.genRand n) tr (randTerm tr.length n) (tr.append (ini_RndE n)) := TR.Runs.genRand tr n

theorem Runs.sendMessage (tr : ExecTrace) (b : DY.Bytes) :
    Runs (DY.Network.sendMessage b) tr tr.length (tr.append (ini_NetE b)) := TR.Runs.sendMessage tr b

theorem Runs.ini_receiveMessage {tr : ExecTrace} {i : Nat} {b : DY.Bytes}
    (h : tr.at? i = some (ini_NetE b)) : Runs (DY.Network.receiveMessage i) tr b tr := by
  rw [DY.Network.receiveMessage_eq_1]; exact Runs.bind (Runs.getEntry h) (Runs.pure _ _)

theorem Runs.storeTRState (tr : ExecTrace) (me : DY.Participant) (st : TRState) :
    Runs (DY.PersistentLocalState.storeLocalState me st) tr tr.length (tr.append (ini_TRStE me st)) := by
  rw [DY.PersistentLocalState.storeLocalState_eq_1, DY.PersistentGlobalState.storeGlobalState_eq_1]
  exact Runs.appendEntry _ _

theorem Runs.getKey {tr : ExecTrace} {me : DY.Participant} {h : Nat}
    {kind : KeyKind} {sk : DY.Bytes} (hst : tr.at? h = some (ini_StE me { kind, sk })) :
    Runs (DY.Libsignal.PQXDH.getKey me h kind) tr sk tr := TR.Runs.getKey hst

theorem Runs.ini_lookupIdentity {tr : ExecTrace} {p : DY.Participant} {i : Nat}
    {ikPk vkPk : DY.Bytes} {honest : Bool}
    (h : tr.at? i = some (ini_EvE (.IdentityRegistered p ikPk vkPk honest))) :
    Runs (DY.Libsignal.PQXDH.lookupIdentity p i) tr (ikPk, vkPk) tr :=
  Runs.bind (Runs.getEntry h) (Runs.bind (Runs.guard (p := p = p) _ rfl) (Runs.pure _ _))

theorem Runs.requireTracePredicate {p : ExecTrace → Bool} {tr : ExecTrace} (h : p tr = true) :
    Runs (DY.Libsignal.PQXDH.guardTrace p) tr () tr := TR.Runs.requireTracePredicate h

/-- Optional network-handle lookup predicate used by `aliceHandshake` / `aliceStart`. -/
@[expose] def NetOpt (tr : ExecTrace) : Option Nat → Option DY.Bytes → Prop
  | none, none => True
  | some i, some o => tr.at? i = some (ini_NetE o)
  | _, _ => False

theorem at?_append_self {T : Type} [ExecTraceTypes.Has T] (tr : ExecTrace) (x : T) :
    ((tr.append x).at? tr.length : Option T) = some x := DY.Trace.at?_append tr x

theorem at?_append_of_lt {T S : Type} [ExecTraceTypes.Has T] [ExecTraceTypes.Has S]
    (tr : ExecTrace) (x : S) {i : Nat} (hlt : i < tr.length) :
    ((tr.append x).at? i : Option T) = (tr.at? i : Option T) :=
  TR.at?_append_of_lt tr x hlt

theorem at?_append_eq_of_eq {T S : Type} [ExecTraceTypes.Has T] [ExecTraceTypes.Has S]
    (tr : ExecTrace) (x : S) {i : Nat} (hi : i = tr.length) :
    ((tr.append x).at? i : Option T) = TraceEntryHas.proj (TraceEntryHas.inj x : ExecTrace.Entry) :=
  TR.at?_append_eq_of_proj tr x hi _ rfl

theorem getMessageSentAt_of_at? {tr : ExecTrace} {i : Nat} {b : DY.Bytes}
    (h : (tr.at? i : Option DY.Network.ExecEntryT) = some (ini_NetE b)) :
    tr.getMessageSentAt i = some b := by
  simp only [DY.Trace.getMessageSentAt_eq_1]; rw [h]

theorem getMessageSentAt_attackerSend (tr : ExecTrace) (msg : DY.Bytes) :
    ((Move.attackerSend msg).next tr).getMessageSentAt tr.length = some msg := by
  rw [b5_attackerSend_next]; exact getMessageSentAt_of_at? (at?_append_self tr (ini_NetE msg))

theorem attackerSend_reachable {tr : ExecTrace} (hreach : tr.Reachable reachability)
    {msg : DY.Bytes} (hknow : msg.AttackerKnows tr) :
    ((Move.attackerSend msg).next tr).Reachable reachability :=
  b5_attackerSend_reachable hreach msg hknow

/-! ## Concretization `gamma` unfolding lemmas -/

section GammaLemmas

unseal DY.Bytes in
local instance (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost) :
    DY.Bytes.SubFunction (concretizeRandom g) (concretizeAll i S g) :=
  @DY.Bytes.SubFunction.mk _ _ _ _ _ _ _ ⟨fun _ _ => by simp only [concretizeAll, allFuns, combine_eq]; rfl⟩

unseal DY.Bytes in
local instance (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost) :
    DY.Bytes.SubFunction concretizeLit (concretizeAll i S g) :=
  @DY.Bytes.SubFunction.mk _ _ _ _ _ _ _ ⟨fun _ _ => by simp only [concretizeAll, allFuns, litFuns, combine_eq]; rfl⟩

unseal DY.Bytes in
local instance (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost) :
    DY.Bytes.SubFunction (concretizeDhPk i) (concretizeAll i S g) :=
  @DY.Bytes.SubFunction.mk _ _ _ _ _ _ _ ⟨fun _ _ => by simp only [concretizeAll, allFuns, dhFuns, combine_eq]; rfl⟩

theorem gamma_randTerm (interpretation : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (i n : Nat) :
    gamma interpretation S g (randTerm i n) = if n = 0 then [] else g.σ i n := by
  unfold gamma gamma' randTerm
  rw [DY.Bytes.rec_eq (concretizeRandom g) (concretizeAll interpretation S g)]
  unfold concretizeRandom node; split <;> rfl

theorem gamma_litOf (interpretation : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (bs : HwBytes) :
    gamma interpretation S g (litOf bs) = bs := by
  unfold gamma gamma' litOf
  rw [DY.Bytes.rec_eq concretizeLit (concretizeAll interpretation S g)]
  unfold concretizeLit node ofByteArray
  simp only [List.map_map]; exact List.map_id'' (fun _ => rfl) bs

theorem gamma_compHwLit (interpretation : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (bs : HwBytes) :
    gamma interpretation S g (compHwLit bs) = bs :=
  gamma_litOf interpretation S g bs

theorem ini_gamma_dhPk (interpretation : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (sk : DY.Bytes) :
    gamma interpretation S g (DY.DiffieHellman.dhPk sk) =
      (interpretation x25519PublicKeySymbol [clamp (gamma interpretation S g sk)]).getD [] := by
  unfold gamma gamma'
  show ((({ sk } : DY.DiffieHellman.DhPk.SubF DY.Bytes).pack).rec
    (concretizeAll interpretation S g)).bytes = _
  rw [DY.Bytes.rec_eq (concretizeDhPk interpretation) (concretizeAll interpretation S g)]; rfl

end GammaLemmas

theorem ecKey_inj {a b : HwBytes} (h : ecKey a = ecKey b) : a = b := by injection h
theorem kyberKey_inj {a b : HwBytes} (h : kyberKey a = kyberKey b) : a = b := by injection h

end Symbolic.Swarm.CREF
