/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.Stage1Kyber -- shake: keep -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.GhostsPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.GammaBridge -- proof-setup: allow-public-import
import DY.ALaCarte.Basic
import DY.ALaCarte.Ordering
import DY.Actions.PersistentGlobalState
import DY.Actions.PersistentLocalState
import DY.Actions.Random
import DY.Bytes.AttackerKnowledge
import DY.Bytes.Basic
import DY.EquationalTheory.Concat
import DY.EquationalTheory.DiffieHellman
import DY.EquationalTheory.KdfExtract
import DY.EquationalTheory.Literal
import DY.EquationalTheory.Sign
import DY.Trace.BaseAttackerKnowledge
import DY.Trace.Basic
import DY.Trace.Manipulation
import DY.Trace.Monad
import DyLeanLemmas.DY.ALaCarte.Basic
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.Random
import DyLeanLemmas.DY.Bytes.AttackerKnowledge
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.EquationalTheory.Concat
import DyLeanLemmas.DY.EquationalTheory.DiffieHellman
import DyLeanLemmas.DY.EquationalTheory.KdfExtract
import DyLeanLemmas.DY.EquationalTheory.Literal
import DyLeanLemmas.DY.EquationalTheory.Sign
import DyLeanLemmas.DY.Trace.BaseAttackerKnowledge
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.Monad
import Symbolic.Proofs.DyWP.ComposedWP
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.SymEnc
import Symbolic.Proofs.SpecLemmas.Refinement.Composed.ModelTraces
import Symbolic.Proofs.Swarm.COMPOSED.CompTrace
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Specifications.Model.EquationalTheory.Kem
import Symbolic.Specifications.Model.EquationalTheory.Spqr
import Symbolic.Specifications.Model.EquationalTheory.SymEnc
import Symbolic.Specifications.Model.EquationalTheory.TrWireMsg
import Symbolic.Specifications.Model.EquationalTheory.Trunc
import Symbolic.Specifications.Model.EquationalTheory.X25519

/-!
# Fresh-Ghost Invariance for the Composed Model

Invariance of concretization (`gamma'` and `gamma`), session state relations, and visible-entry
matching under `updateFreshAt` at timestamps beyond `MemoStampsLt` / `StampsLt`.
-/

public section

cref_hide_foreign_instances
set_option autoImplicit false

namespace Symbolic.Swarm.CREF.TR.FreshSigma

open DY.Bytes.PartialProof2 (combine)

cref_open
open Symbolic.Swarm.CREF.TR
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal.HwEvents (MachineEvent)
open DY.Libsignal.Rust (RecordRec)
open DY.Libsignal.TripleRatchet (TRState TREvent trMsgKeys trHonestWireMsg
  hmac hkdfBlock1 hkdfBlock2 hkdfBlock3 lit createChain kdfCk kdfRk chainKeyAt computeMac)
open DY.Libsignal.PQXDH (PQXDHState PQXDHEvent)

abbrev StEntry := PersistentGlobalState.State.ExecEntryT (PersistentLocalState.LocalState TRState)
abbrev TREntry := DY.ProtocolEvent.ExecEntryT TREvent
abbrev PQStEntry := PersistentGlobalState.State.ExecEntryT (PersistentLocalState.LocalState PQXDHState)
abbrev PQEvEntry := DY.ProtocolEvent.ExecEntryT PQXDHEvent
abbrev CEvEntry := DY.ProtocolEvent.ExecEntryT ComposedEvent

/-! ## `Traceful` and `getLocalState` helpers -/

theorem run_bind_fst {α β : Type} (x : Traceful α) (f : α → Traceful β) (tr : ExecTrace) :
    ((x >>= f).run tr).1 = match (x.run tr).1 with
      | some a => ((f a).run (x.run tr).2.val).1 | none => none :=
  Symbolic.Swarm.COMPOSED.CompTrace.run_bind_fst x f tr

theorem run_bind_snd {α β : Type} (x : Traceful α) (f : α → Traceful β) (tr : ExecTrace) :
    ((x >>= f).run tr).2.val = match (x.run tr).1 with
      | some a => ((f a).run (x.run tr).2.val).2.val | none => (x.run tr).2.val :=
  Symbolic.Swarm.COMPOSED.CompTrace.run_bind_snd x f tr

theorem getLocalState_fst (me : Participant) (stH : Nat) (tr : ExecTrace) :
    ((PersistentLocalState.getLocalState me stH : Traceful TRState).run tr).1 =
      match (tr.at? stH : Option StEntry) with
      | some ⟨⟨p, st⟩⟩ => if p = me then some st else none | none => none :=
  Symbolic.Swarm.COMPOSED.CompTrace.getLocalState_tr_fst me stH tr

theorem at?_eq_some_of_getLocalState_some {p : Participant} {stateIdx : Nat}
    {tr : ExecTrace} {st : TRState}
    (hst : ((PersistentLocalState.getLocalState p stateIdx : Traceful TRState).run tr).1 = some st) :
    (tr.at? stateIdx : Option StEntry) = some ⟨⟨p, st⟩⟩ := by
  rw [getLocalState_fst] at hst
  rcases h : (tr.at? stateIdx : Option StEntry) with _ | ⟨⟨me, st'⟩⟩
  · rw [h] at hst; cases hst
  · rw [h] at hst; dsimp only at hst
    split at hst
    · next hme => subst hme; cases hst; rfl
    · cases hst

/-! ## `updateFreshAt` and `MemoStampsLt` / `StampsLt` -/

@[expose] def updateFreshAt (σ : Nat → Nat → DY.Libsignal.HwBytes) (ts n : Nat)
    (m : DY.Libsignal.HwBytes) : Nat → Nat → DY.Libsignal.HwBytes :=
  fun i k => if i = ts ∧ k = n then m else σ i k

@[simp] theorem updateFreshAt_self (σ : Nat → Nat → HwBytes) (ts n : Nat) (m : HwBytes) :
    updateFreshAt σ ts n m ts n = m := by simp [updateFreshAt]

theorem setupTrace_le_runTrace (r₀ : ProtocolSetup) (ms : List Move) :
    setupTrace r₀ ≤ runTraceMoves r₀ ms := runMoves_le ms (setupTrace r₀)

@[expose] def MemoStampsLt (ts : Nat) (g : ConcretizedTerm) : Prop :=
  ∀ (t sh : DY.Bytes) (v : HwBytes) (r : DY.Random.Random DY.Bytes),
    (t, sh, v) ∈ g.memo → t.view? DY.Random.Random = some r → r.timestamp < ts

@[expose] def StampsLt (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (ts : Nat) (b : DY.Bytes) : Prop :=
  MemoStampsLt ts (gamma' i S g b)

theorem memoStampsLt_of_mem {ts : Nat} {v : HwBytes} {self sh : DY.Bytes}
    {cs : List ConcretizedTerm} (h : MemoStampsLt ts (node v self sh cs))
    {c : ConcretizedTerm} (hc : c ∈ cs) : MemoStampsLt ts c :=
  fun t sh' val r hmem hview =>
    h t sh' val r (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c, hc, hmem⟩)) hview

private theorem memoStampsLt_of_spqrNode {ts : Nat} {v : HwBytes} {cs : List ConcretizedTerm}
    (h : MemoStampsLt ts (spqrNode v cs)) {c : ConcretizedTerm} (hc : c ∈ cs) :
    MemoStampsLt ts c :=
  fun t sh' val r hmem hview => h t sh' val r (List.mem_flatMap.mpr ⟨c, hc, hmem⟩) hview

@[expose] def MemoRel (ts : Nat) (p : ConcretizedTerm × ConcretizedTerm) : Prop :=
  MemoStampsLt ts p.1 → p.2 = p.1

private theorem pp2_1 {F : Type → Type} [DY.SubBytesFunctor F] {ts : Nat}
    {f g : DY.Bytes.PartialFunction F ConcretizedTerm} {rec1 rec2 : DY.Bytes → ConcretizedTerm}
    (a : F DY.Bytes → DY.Bytes)
    (heq : ∀ x, rec2 (a x) = rec1 (a x) →
      g x (fun y _ => rec2 y) = f x (fun y _ => rec1 y))
    (hmem : ∀ x, MemoStampsLt ts (f x (fun y _ => rec1 y)) → MemoStampsLt ts (rec1 (a x)) := by
      intro _ h; first | exact memoStampsLt_of_mem h (by simp) | exact memoStampsLt_of_spqrNode h (by simp))
    (hsz : ∀ x, sizeOf (a x) ≤ DY.ALaCarte.FunctorSizeOf.sizeOf x := by
      intro x; cases x; simp +arith [DY.ALaCarte.FunctorSizeOf.sizeOf]) :
    DY.Bytes.PartialProof2 f g rec1 rec2 (MemoRel ts) :=
  fun x ih h => heq x (ih (a x) (hsz x) (hmem x h))

private theorem pp2_2 {F : Type → Type} [DY.SubBytesFunctor F] {ts : Nat}
    {f g : DY.Bytes.PartialFunction F ConcretizedTerm} {rec1 rec2 : DY.Bytes → ConcretizedTerm}
    (a b : F DY.Bytes → DY.Bytes)
    (heq : ∀ x, rec2 (a x) = rec1 (a x) → rec2 (b x) = rec1 (b x) →
      g x (fun y _ => rec2 y) = f x (fun y _ => rec1 y))
    (hmema : ∀ x, MemoStampsLt ts (f x (fun y _ => rec1 y)) → MemoStampsLt ts (rec1 (a x)) := by
      intro _ h; first | exact memoStampsLt_of_mem h (by simp) | exact memoStampsLt_of_spqrNode h (by simp))
    (hmemb : ∀ x, MemoStampsLt ts (f x (fun y _ => rec1 y)) → MemoStampsLt ts (rec1 (b x)) := by
      intro _ h; first | exact memoStampsLt_of_mem h (by simp) | exact memoStampsLt_of_spqrNode h (by simp))
    (hsza : ∀ x, sizeOf (a x) ≤ DY.ALaCarte.FunctorSizeOf.sizeOf x := by
      intro x; cases x; simp +arith [DY.ALaCarte.FunctorSizeOf.sizeOf])
    (hszb : ∀ x, sizeOf (b x) ≤ DY.ALaCarte.FunctorSizeOf.sizeOf x := by
      intro x; cases x; simp +arith [DY.ALaCarte.FunctorSizeOf.sizeOf]) :
    DY.Bytes.PartialProof2 f g rec1 rec2 (MemoRel ts) :=
  fun x ih h => heq x (ih (a x) (hsza x) (hmema x h)) (ih (b x) (hszb x) (hmemb x h))

private theorem pp2_3 {F : Type → Type} [DY.SubBytesFunctor F] {ts : Nat}
    {f g : DY.Bytes.PartialFunction F ConcretizedTerm} {rec1 rec2 : DY.Bytes → ConcretizedTerm}
    (a b c : F DY.Bytes → DY.Bytes)
    (heq : ∀ x, rec2 (a x) = rec1 (a x) → rec2 (b x) = rec1 (b x) → rec2 (c x) = rec1 (c x) →
      g x (fun y _ => rec2 y) = f x (fun y _ => rec1 y))
    (hmema : ∀ x, MemoStampsLt ts (f x (fun y _ => rec1 y)) → MemoStampsLt ts (rec1 (a x)) := by
      intro _ h; first | exact memoStampsLt_of_mem h (by simp) | exact memoStampsLt_of_spqrNode h (by simp))
    (hmemb : ∀ x, MemoStampsLt ts (f x (fun y _ => rec1 y)) → MemoStampsLt ts (rec1 (b x)) := by
      intro _ h; first | exact memoStampsLt_of_mem h (by simp) | exact memoStampsLt_of_spqrNode h (by simp))
    (hmemc : ∀ x, MemoStampsLt ts (f x (fun y _ => rec1 y)) → MemoStampsLt ts (rec1 (c x)) := by
      intro _ h; first | exact memoStampsLt_of_mem h (by simp) | exact memoStampsLt_of_spqrNode h (by simp))
    (hsza : ∀ x, sizeOf (a x) ≤ DY.ALaCarte.FunctorSizeOf.sizeOf x := by
      intro x; cases x; simp +arith [DY.ALaCarte.FunctorSizeOf.sizeOf])
    (hszb : ∀ x, sizeOf (b x) ≤ DY.ALaCarte.FunctorSizeOf.sizeOf x := by
      intro x; cases x; simp +arith [DY.ALaCarte.FunctorSizeOf.sizeOf])
    (hszc : ∀ x, sizeOf (c x) ≤ DY.ALaCarte.FunctorSizeOf.sizeOf x := by
      intro x; cases x; simp +arith [DY.ALaCarte.FunctorSizeOf.sizeOf]) :
    DY.Bytes.PartialProof2 f g rec1 rec2 (MemoRel ts) :=
  fun x ih h =>
    heq x (ih (a x) (hsza x) (hmema x h)) (ih (b x) (hszb x) (hmemb x h))
      (ih (c x) (hszc x) (hmemc x h))

theorem gConcat0_pp2 (ts : Nat) (rec1 rec2 : DY.Bytes → ConcretizedTerm) :
    DY.Bytes.PartialProof2 concretizeConcat concretizeConcat rec1 rec2 (MemoRel ts) :=
  pp2_2 (·.lhs) (·.rhs) (fun _ ha hb => by simp [concretizeConcat, ha, hb])
theorem gDhPk_pp2 (i : ExternInterpretation) (ts : Nat) (rec1 rec2 : DY.Bytes → ConcretizedTerm) :
    DY.Bytes.PartialProof2 (concretizeDhPk i) (concretizeDhPk i) rec1 rec2 (MemoRel ts) :=
  pp2_1 (·.sk) (fun _ ha => by simp [concretizeDhPk, ha])
theorem gDh_pp2 (i : ExternInterpretation) (ts : Nat) (rec1 rec2 : DY.Bytes → ConcretizedTerm) :
    DY.Bytes.PartialProof2 (concretizeDh i) (concretizeDh i) rec1 rec2 (MemoRel ts) :=
  pp2_2 (·.pk) (·.sk) (fun _ ha hb => by simp [concretizeDh, ha, hb])
theorem gKdf0_pp2 (i : ExternInterpretation) (ts : Nat) (rec1 rec2 : DY.Bytes → ConcretizedTerm) :
    DY.Bytes.PartialProof2 (concretizeKdf i) (concretizeKdf i) rec1 rec2 (MemoRel ts) :=
  pp2_2 (·.salt) (·.ikm) (fun _ ha hb => by simp [concretizeKdf, ha, hb])
theorem gSym0_pp2 (i : ExternInterpretation) (ts : Nat) (rec1 rec2 : DY.Bytes → ConcretizedTerm) :
    DY.Bytes.PartialProof2 (concretizeSym i) (concretizeSym i) rec1 rec2 (MemoRel ts) :=
  pp2_3 (·.key) (·.iv) (·.msg) (fun _ ha hb hc => by simp [concretizeSym, ha, hb, hc])
theorem gTrunc0_pp2 (ts : Nat) (rec1 rec2 : DY.Bytes → ConcretizedTerm) :
    DY.Bytes.PartialProof2 concretizeTrunc concretizeTrunc rec1 rec2 (MemoRel ts) :=
  pp2_1 (·.input) (fun _ ha => by simp [concretizeTrunc, ha])
theorem gVariant0_pp2 {i : ExternInterpretation} (ts : Nat) (rec1 rec2 : DY.Bytes → ConcretizedTerm) :
    DY.Bytes.PartialProof2 (concretizeVariant i) (concretizeVariant i) rec1 rec2 (MemoRel ts) :=
  pp2_1 (·.key) (fun _ ha => by simp [concretizeVariant, ha])
theorem gKemPk_pp2 (S : OpaqueSymbolSemantics) (ts : Nat) (rec1 rec2 : DY.Bytes → ConcretizedTerm) :
    DY.Bytes.PartialProof2 (concretizeKemPk S) (concretizeKemPk S) rec1 rec2 (MemoRel ts) :=
  pp2_1 (·.sk) (fun _ ha => by simp [concretizeKemPk, ha])
theorem gKemEncap_pp2 (i : ExternInterpretation) (ts : Nat) (rec1 rec2 : DY.Bytes → ConcretizedTerm) :
    DY.Bytes.PartialProof2 (concretizeKemEncap i) (concretizeKemEncap i) rec1 rec2 (MemoRel ts) :=
  pp2_2 (·.pk) (·.entropy) (fun _ ha hb => by simp [concretizeKemEncap, ha, hb])
    (fun _ h => by
      dsimp only [concretizeKemEncap] at h
      split at h <;> first | exact memoStampsLt_of_mem h (by simp) | exact memoStampsLt_of_spqrNode h (by simp))
    (fun _ h => by
      dsimp only [concretizeKemEncap] at h
      split at h <;> first | exact memoStampsLt_of_mem h (by simp) | exact memoStampsLt_of_spqrNode h (by simp))
theorem gKemSS_pp2 (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (ts : Nat)
    (rec1 rec2 : DY.Bytes → ConcretizedTerm) :
    DY.Bytes.PartialProof2 (concretizeKemSS i S) (concretizeKemSS i S) rec1 rec2 (MemoRel ts) :=
  pp2_2 (·.pk) (·.entropy) (fun _ ha hb => by simp [concretizeKemSS, ha, hb])
    (fun _ h => by
      dsimp only [concretizeKemSS] at h
      split at h <;> first | exact memoStampsLt_of_mem h (by simp) | exact memoStampsLt_of_spqrNode h (by simp))
    (fun _ h => by
      dsimp only [concretizeKemSS] at h
      split at h <;> first | exact memoStampsLt_of_mem h (by simp) | exact memoStampsLt_of_spqrNode h (by simp))
theorem gKemRej_pp2 (S : OpaqueSymbolSemantics) (ts : Nat) (rec1 rec2 : DY.Bytes → ConcretizedTerm) :
    DY.Bytes.PartialProof2 (concretizeKemRej S) (concretizeKemRej S) rec1 rec2 (MemoRel ts) :=
  pp2_2 (·.sk) (·.cipher) (fun _ ha hb => by simp [concretizeKemRej, ha, hb])
theorem gVk_pp2 (S : OpaqueSymbolSemantics) (ts : Nat) (rec1 rec2 : DY.Bytes → ConcretizedTerm) :
    DY.Bytes.PartialProof2 (concretizeVk S) (concretizeVk S) rec1 rec2 (MemoRel ts) :=
  pp2_1 (·.sk) (fun _ ha => by simp [concretizeVk, ha])
theorem gSign_pp2 (S : OpaqueSymbolSemantics) (ts : Nat) (rec1 rec2 : DY.Bytes → ConcretizedTerm) :
    DY.Bytes.PartialProof2 (concretizeSign S) (concretizeSign S) rec1 rec2 (MemoRel ts) :=
  pp2_3 (·.sk) (·.msg) (·.nonce) (fun _ ha hb hc => by simp [concretizeSign, ha, hb, hc])
theorem gTrWire0_pp2 (g : Ghost) (ts n : Nat) (m : HwBytes) (rec1 rec2 : DY.Bytes → ConcretizedTerm) :
    DY.Bytes.PartialProof2 (concretizeTrWire g)
      (concretizeTrWire { g with σ := updateFreshAt g.σ ts n m }) rec1 rec2 (MemoRel ts) :=
  pp2_3 (·.senderRatchetKey) (·.ciphertext) (·.pqRatchet)
    (fun _ ha hb hc => by simp [concretizeTrWire, ha, hb, hc])
theorem gSpqrInit_pp2 (S : OpaqueSymbolSemantics) (ts : Nat) (rec1 rec2 : DY.Bytes → ConcretizedTerm) :
    DY.Bytes.PartialProof2 (concretizeSpqrInit S) (concretizeSpqrInit S) rec1 rec2 (MemoRel ts) :=
  pp2_2 (·.authKey) (·.params) (fun _ ha hb => by simp [concretizeSpqrInit, ha, hb])
theorem gSpqrSendState_pp2 (S : OpaqueSymbolSemantics) (ts : Nat) (rec1 rec2 : DY.Bytes → ConcretizedTerm) :
    DY.Bytes.PartialProof2 (concretizeSpqrSendState S) (concretizeSpqrSendState S) rec1 rec2 (MemoRel ts) :=
  pp2_2 (·.st) (·.coins) (fun _ ha hb => by simp [concretizeSpqrSendState, ha, hb])
theorem gSpqrSendKey_pp2 (S : OpaqueSymbolSemantics) (ts : Nat) (rec1 rec2 : DY.Bytes → ConcretizedTerm) :
    DY.Bytes.PartialProof2 (concretizeSpqrSendKey S) (concretizeSpqrSendKey S) rec1 rec2 (MemoRel ts) :=
  pp2_2 (·.st) (·.coins) (fun _ ha hb => by simp [concretizeSpqrSendKey, ha, hb])
theorem gSpqrSendMsg_pp2 (S : OpaqueSymbolSemantics) (ts : Nat) (rec1 rec2 : DY.Bytes → ConcretizedTerm) :
    DY.Bytes.PartialProof2 (concretizeSpqrSendMsg S) (concretizeSpqrSendMsg S) rec1 rec2 (MemoRel ts) :=
  pp2_2 (·.st) (·.coins) (fun _ ha hb => by simp [concretizeSpqrSendMsg, ha, hb])
theorem gSpqrRecvState_pp2 (S : OpaqueSymbolSemantics) (ts : Nat) (rec1 rec2 : DY.Bytes → ConcretizedTerm) :
    DY.Bytes.PartialProof2 (concretizeSpqrRecvState S) (concretizeSpqrRecvState S) rec1 rec2 (MemoRel ts) :=
  pp2_2 (·.st) (·.msg) (fun _ ha hb => by simp [concretizeSpqrRecvState, ha, hb])
theorem gSpqrRecvKey_pp2 (S : OpaqueSymbolSemantics) (ts : Nat) (rec1 rec2 : DY.Bytes → ConcretizedTerm) :
    DY.Bytes.PartialProof2 (concretizeSpqrRecvKey S) (concretizeSpqrRecvKey S) rec1 rec2 (MemoRel ts) :=
  pp2_2 (·.st) (·.msg) (fun _ ha hb => by simp [concretizeSpqrRecvKey, ha, hb])
theorem gSpqrChainKey_pp2 (S : OpaqueSymbolSemantics) (ts : Nat) (rec1 rec2 : DY.Bytes → ConcretizedTerm) :
    DY.Bytes.PartialProof2 (concretizeSpqrChainKey S) (concretizeSpqrChainKey S) rec1 rec2 (MemoRel ts) :=
  pp2_3 (·.authKey) (·.params) (·.idx) (fun _ ha hb hc => by simp [concretizeSpqrChainKey, ha, hb, hc])

theorem gamma'_updateFreshAt_of_stampsLt (i : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (ts n : Nat) (m : HwBytes) (b : DY.Bytes) :
    StampsLt i S g ts b →
    gamma' i S { g with σ := updateFreshAt g.σ ts n m } b = gamma' i S g b := by
  have hpf : DY.Bytes.Proof2 (concretizeAll i S g)
      (concretizeAll i S { g with σ := updateFreshAt g.σ ts n m }) (MemoRel ts) := by
    refine combine fun id => ?_
    match id with
    | ⟨0, _⟩ =>
      dsimp only [allFuns, DY.Libsignal.Composed.SubF.internal]
      intro x _ h; dsimp only [concretizeRandom, MemoRel] at h ⊢; split
      · rfl
      · next hsz =>
        simp only [hsz, ↓reduceIte] at h
        have hlt := h x.pack x.pack (g.σ x.timestamp x.size) x
          (List.mem_cons_self ..) (BytesView.view_pack x)
        have hne : x.timestamp ≠ ts := by omega
        simp [updateFreshAt, hne]
    | ⟨1, _⟩ => dsimp only [allFuns]; exact combine fun ⟨0, _⟩ _ _ _ => rfl
    | ⟨2, _⟩ => dsimp only [allFuns]; exact combine fun ⟨0, _⟩ => gConcat0_pp2 ts _ _
    | ⟨3, _⟩ => dsimp only [allFuns]; exact combine fun
      | ⟨0, _⟩ => gDhPk_pp2 i ts _ _ | ⟨1, _⟩ => gDh_pp2 i ts _ _
    | ⟨4, _⟩ => dsimp only [allFuns]; exact combine fun ⟨0, _⟩ => gKdf0_pp2 i ts _ _
    | ⟨5, _⟩ => dsimp only [allFuns]; exact combine fun ⟨0, _⟩ => gSym0_pp2 i ts _ _
    | ⟨6, _⟩ => dsimp only [allFuns]; exact combine fun ⟨0, _⟩ => gTrunc0_pp2 ts _ _
    | ⟨7, _⟩ => dsimp only [allFuns]; exact combine fun ⟨0, _⟩ => gVariant0_pp2 ts _ _
    | ⟨8, _⟩ => dsimp only [allFuns]; exact combine fun
      | ⟨0, _⟩ => gKemPk_pp2 S ts _ _ | ⟨1, _⟩ => gKemEncap_pp2 i ts _ _
      | ⟨2, _⟩ => gKemSS_pp2 i S ts _ _ | ⟨3, _⟩ => gKemRej_pp2 S ts _ _
    | ⟨9, _⟩ => dsimp only [allFuns]; exact combine fun
      | ⟨0, _⟩ => gVk_pp2 S ts _ _ | ⟨1, _⟩ => gSign_pp2 S ts _ _
    | ⟨10, _⟩ => dsimp only [allFuns]; exact combine fun
      | ⟨0, _⟩ => gSpqrInit_pp2 S ts _ _ | ⟨1, _⟩ => gSpqrSendState_pp2 S ts _ _
      | ⟨2, _⟩ => gSpqrSendKey_pp2 S ts _ _ | ⟨3, _⟩ => gSpqrSendMsg_pp2 S ts _ _
      | ⟨4, _⟩ => gSpqrRecvState_pp2 S ts _ _ | ⟨5, _⟩ => gSpqrRecvKey_pp2 S ts _ _
      | ⟨6, _⟩ => gSpqrChainKey_pp2 S ts _ _
    | ⟨11, _⟩ => dsimp only [allFuns]; exact combine fun ⟨0, _⟩ => gTrWire0_pp2 g ts n m _ _
  exact hpf.prove b

theorem gamma_updateFreshAt_of_stampsLt (i : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (ts n : Nat) (m : HwBytes) (b : DY.Bytes) (h : StampsLt i S g ts b) :
    gamma i S { g with σ := updateFreshAt g.σ ts n m } b = gamma i S g b :=
  congrArg ConcretizedTerm.bytes (gamma'_updateFreshAt_of_stampsLt i S g ts n m b h)

theorem stampsLt_mono {i : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {ts₁ ts₂ : Nat} {b : DY.Bytes} (hle : ts₁ ≤ ts₂) (h : StampsLt i S g ts₁ b) :
    StampsLt i S g ts₂ b :=
  fun t sh v r hmem hview => Nat.lt_of_lt_of_le (h t sh v r hmem hview) hle

theorem stampsLt_updateFreshAt_iff {i : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ts n : Nat} {m : HwBytes} {b : DY.Bytes} (h : StampsLt i S g ts b) :
    StampsLt i S { g with σ := updateFreshAt g.σ ts n m } ts b := by
  unfold StampsLt; rw [gamma'_updateFreshAt_of_stampsLt i S g ts n m b h]; exact h

private theorem memoStampsLt_node {ts : Nat} {v : HwBytes} {self sh : DY.Bytes}
    {cs : List ConcretizedTerm} (hself : self.view? DY.Random.Random = none) :
    MemoStampsLt ts (node v self sh cs) ↔ ∀ c ∈ cs, MemoStampsLt ts c := by
  refine ⟨fun h c hc => memoStampsLt_of_mem h hc, fun h t sh' val r hmem hview => ?_⟩
  rcases List.mem_cons.mp hmem with ⟨rfl, rfl, rfl⟩ | hrest
  · rw [hself] at hview; cases hview
  · obtain ⟨c, hc, hcmem⟩ := List.mem_flatMap.mp hrest
    exact h c hc t sh' val r hcmem hview

private theorem memoStampsLt_spqrNode {ts : Nat} {v : HwBytes} {cs : List ConcretizedTerm} :
    MemoStampsLt ts (spqrNode v cs) ↔ ∀ c ∈ cs, MemoStampsLt ts c :=
  ⟨fun h _ hc => memoStampsLt_of_spqrNode h hc, fun h t sh' val r hmem hview =>
    let ⟨c, hc, hcmem⟩ := List.mem_flatMap.mp hmem; h c hc t sh' val r hcmem hview⟩

/-! ## Constructor lemmas for `StampsLt` -/

section UnsealedStamps
unseal DY.Bytes

variable (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)

theorem stampsLt_rand_of_lt {ts t : Nat} (n : Nat) (hlt : t < ts) :
    StampsLt i S g ts (randTerm t n) := by
  unfold StampsLt gamma' randTerm
  rw [DY.Bytes.rec_eq (concretizeRandom g) (concretizeAll i S g)]
  dsimp only [concretizeRandom, node, MemoStampsLt]; split
  · intro _ _ _ _ hmem; cases hmem
  · intro b sh val r hmem hview
    rcases List.mem_singleton.mp hmem with ⟨rfl, rfl, rfl⟩
    rw [BytesView.view_pack ({ timestamp := t, size := n } : DY.Random.Random DY.Bytes)] at hview
    cases hview; exact hlt

private theorem stampsLt_node_iff {F : Type → Type} [DY.SubBytesFunctor F] [DY.BytesFunctor.Has F]
    (pf : DY.Bytes.PartialFunction F ConcretizedTerm) [DY.Bytes.SubFunction pf (concretizeAll i S g)]
    (ts : Nat) (x : F DY.Bytes) {v : HwBytes} {sh : DY.Bytes} {cs : List ConcretizedTerm}
    (hpf : pf x (fun y _ => gamma' i S g y) = node v (DY.BytesView.pack x) sh cs := by rfl)
    (hnone : (DY.BytesView.pack x).view? DY.Random.Random = none := by
      exact DY.BytesView.view?_pack_eq_none _ _) :
    StampsLt i S g ts (DY.BytesView.pack x) ↔ ∀ c ∈ cs, MemoStampsLt ts c := by
  unfold StampsLt gamma'; rw [DY.Bytes.rec_eq pf (concretizeAll i S g)]
  change MemoStampsLt ts (pf x (fun y _ => gamma' i S g y)) ↔ _
  rw [hpf, memoStampsLt_node hnone]

private theorem stampsLt_spqr_iff {F : Type → Type} [DY.SubBytesFunctor F] [DY.BytesFunctor.Has F]
    (pf : DY.Bytes.PartialFunction F ConcretizedTerm) [DY.Bytes.SubFunction pf (concretizeAll i S g)]
    (ts : Nat) (x : F DY.Bytes) {v : HwBytes} {cs : List ConcretizedTerm}
    (hpf : pf x (fun y _ => gamma' i S g y) = spqrNode v cs := by rfl) :
    StampsLt i S g ts (DY.BytesView.pack x) ↔ ∀ c ∈ cs, MemoStampsLt ts c := by
  unfold StampsLt gamma'; rw [DY.Bytes.rec_eq pf (concretizeAll i S g)]
  change MemoStampsLt ts (pf x (fun y _ => gamma' i S g y)) ↔ _
  rw [hpf, memoStampsLt_spqrNode]

theorem stampsLt_literalToBytes (ts : Nat) (b : ByteArray) :
    StampsLt i S g ts (DY.Literal.literalToBytes b) :=
  (stampsLt_node_iff i S g concretizeLit ts ⟨b⟩).mpr (by simp)
theorem stampsLt_spqrParams (ts : Nat) (dir : DY.Spqr.Direction) :
    StampsLt i S g ts (DY.Spqr.encodeSpqrDirectionParams dir) := stampsLt_literalToBytes i S g ts _
theorem stampsLt_zeroKey (ts : Nat) :
    StampsLt i S g ts DY.Spqr.zeroKey := stampsLt_literalToBytes i S g ts _
@[simp] theorem stampsLt_concat_pack (ts : Nat) (x : DY.Concat.Concat.SubF DY.Bytes) :
    StampsLt i S g ts x.pack ↔ StampsLt i S g ts x.lhs ∧ StampsLt i S g ts x.rhs := by
  rw [stampsLt_node_iff i S g concretizeConcat ts x]; simp [StampsLt]
@[simp] theorem stampsLt_dhPk_pack (ts : Nat) (x : DY.DiffieHellman.DhPk.SubF DY.Bytes) :
    StampsLt i S g ts x.pack ↔ StampsLt i S g ts x.sk := by
  rw [stampsLt_node_iff i S g (concretizeDhPk i) ts x]; simp [StampsLt]
@[simp] theorem stampsLt_dh_pack (ts : Nat) (x : DY.DiffieHellman.Dh.SubF DY.Bytes) :
    StampsLt i S g ts x.pack ↔ StampsLt i S g ts x.pk ∧ StampsLt i S g ts x.sk := by
  rw [stampsLt_node_iff i S g (concretizeDh i) ts x]; simp [StampsLt]
@[simp] theorem stampsLt_kdf_pack (ts : Nat) (x : DY.KdfExtract.KdfExtract.SubF DY.Bytes) :
    StampsLt i S g ts x.pack ↔ StampsLt i S g ts x.salt ∧ StampsLt i S g ts x.ikm := by
  rw [stampsLt_node_iff i S g (concretizeKdf i) ts x]; simp [StampsLt]
private theorem stampsLt_sym_pack (ts : Nat) (x : DY.SymEnc.Enc.SubF DY.Bytes) :
    StampsLt i S g ts x.pack ↔
      StampsLt i S g ts x.key ∧ StampsLt i S g ts x.iv ∧ StampsLt i S g ts x.msg := by
  rw [stampsLt_node_iff i S g (concretizeSym i) ts x]; simp [StampsLt]
@[simp] theorem stampsLt_trunc_pack (ts : Nat) (x : DY.Trunc.Trunc8.SubF DY.Bytes) :
    StampsLt i S g ts x.pack ↔ StampsLt i S g ts x.input := by
  rw [stampsLt_node_iff i S g concretizeTrunc ts x]; simp [StampsLt]
private theorem stampsLt_variant_pack (ts : Nat) (x : DY.X25519.Variant.SubF DY.Bytes) :
    StampsLt i S g ts x.pack ↔ StampsLt i S g ts x.key := by
  rw [stampsLt_node_iff i S g (concretizeVariant i) ts x]; simp [StampsLt]
@[simp] theorem stampsLt_kemPk_pack (ts : Nat) (x : DY.PQKem.Pk.SubF DY.Bytes) :
    StampsLt i S g ts x.pack ↔ StampsLt i S g ts x.sk := by
  rw [stampsLt_spqr_iff i S g (concretizeKemPk S) ts x]; simp [StampsLt]
@[simp] theorem stampsLt_kemEncap_pack (ts : Nat) (x : DY.PQKem.Encap.SubF DY.Bytes) :
    StampsLt i S g ts x.pack ↔ StampsLt i S g ts x.pk ∧ StampsLt i S g ts x.entropy := by
  unfold StampsLt gamma'; rw [DY.Bytes.rec_eq (concretizeKemEncap i) (concretizeAll i S g)]
  dsimp only [concretizeKemEncap]
  split <;> [rw [memoStampsLt_node (self := x.pack) (DY.BytesView.view?_pack_eq_none _ _)];
             rw [memoStampsLt_spqrNode]] <;> simp
private theorem stampsLt_kemSS_pack (ts : Nat) (x : DY.PQKem.SharedSecret.SubF DY.Bytes) :
    StampsLt i S g ts x.pack ↔ StampsLt i S g ts x.pk ∧ StampsLt i S g ts x.entropy := by
  unfold StampsLt gamma'; rw [DY.Bytes.rec_eq (concretizeKemSS i S) (concretizeAll i S g)]
  dsimp only [concretizeKemSS]
  split <;> [rw [memoStampsLt_node (self := x.pack) (DY.BytesView.view?_pack_eq_none _ _)];
             rw [memoStampsLt_spqrNode]] <;> simp
private theorem stampsLt_spqrInit_pack (ts : Nat) (x : DY.Spqr.InitState.SubF DY.Bytes) :
    StampsLt i S g ts x.pack ↔ StampsLt i S g ts x.authKey ∧ StampsLt i S g ts x.params := by
  rw [stampsLt_spqr_iff i S g (concretizeSpqrInit S) ts x]; simp [StampsLt]
private theorem stampsLt_spqrSendState_pack (ts : Nat) (x : DY.Spqr.SendState.SubF DY.Bytes) :
    StampsLt i S g ts x.pack ↔ StampsLt i S g ts x.st ∧ StampsLt i S g ts x.coins := by
  rw [stampsLt_spqr_iff i S g (concretizeSpqrSendState S) ts x]; simp [StampsLt]
private theorem stampsLt_spqrRecvState_pack (ts : Nat) (x : DY.Spqr.RecvState.SubF DY.Bytes) :
    StampsLt i S g ts x.pack ↔ StampsLt i S g ts x.st ∧ StampsLt i S g ts x.msg := by
  rw [stampsLt_spqr_iff i S g (concretizeSpqrRecvState S) ts x]; simp [StampsLt]
@[simp] theorem stampsLt_spqrRecvKey_pack (ts : Nat) (x : DY.Spqr.RecvKey.SubF DY.Bytes) :
    StampsLt i S g ts x.pack ↔ StampsLt i S g ts x.st ∧ StampsLt i S g ts x.msg := by
  rw [stampsLt_spqr_iff i S g (concretizeSpqrRecvKey S) ts x]; simp [StampsLt]
private theorem stampsLt_spqrChainKey_pack (ts : Nat) (x : DY.Spqr.ChainKey.SubF DY.Bytes) :
    StampsLt i S g ts x.pack ↔
      StampsLt i S g ts x.authKey ∧ StampsLt i S g ts x.params ∧ StampsLt i S g ts x.idx := by
  rw [stampsLt_spqr_iff i S g (concretizeSpqrChainKey S) ts x]; simp [StampsLt]
@[simp] theorem stampsLt_trWire_pack (ts : Nat) (x : DY.TrWire.TrWireMsg.SubF DY.Bytes) :
    StampsLt i S g ts x.pack ↔
      StampsLt i S g ts x.senderRatchetKey ∧ StampsLt i S g ts x.ciphertext ∧
      StampsLt i S g ts x.pqRatchet := by
  rw [stampsLt_node_iff i S g (concretizeTrWire g) ts x]; simp [StampsLt]

end UnsealedStamps

section StampsDerived
unseal DY.Bytes
variable {i : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost} {ts : Nat}

theorem stampsLt_x25519Key {pk : DY.Bytes} (h : StampsLt i S g ts pk) :
    StampsLt i S g ts (DY.X25519.normalizeX25519Key pk) := by
  have hpv := DY.Bytes.pack_view? DY.X25519.Variant.SubF pk
  unfold DY.X25519.normalizeX25519Key; split
  · next x hx => rw [hx] at hpv; rw [← hpv] at h; exact (stampsLt_variant_pack i S g ts x).mp h
  · exact h

theorem stampsLt_dh {pk sk : DY.Bytes} (hpk : StampsLt i S g ts pk) (hsk : StampsLt i S g ts sk) :
    StampsLt i S g ts (DY.DiffieHellman.dh pk sk) := by
  have hpv := DY.Bytes.pack_view? DY.DiffieHellman.DhPk.SubF pk
  dsimp [DY.DiffieHellman.dh, DY.DiffieHellman.CanDH.dh]; split
  · next sk2 hx =>
    rw [hx] at hpv; rw [← hpv] at hpk
    have hsk2 := (stampsLt_dhPk_pack i S g ts ⟨sk2⟩).mp hpk
    split
    · exact (stampsLt_dh_pack i S g ts ⟨_, sk⟩).mpr ⟨(stampsLt_dhPk_pack i S g ts ⟨sk2⟩).mpr hsk2, hsk⟩
    · exact (stampsLt_dh_pack i S g ts ⟨_, sk2⟩).mpr ⟨(stampsLt_dhPk_pack i S g ts ⟨sk⟩).mpr hsk, hsk2⟩
  · exact (stampsLt_dh_pack i S g ts ⟨pk, sk⟩).mpr ⟨hpk, hsk⟩

theorem stampsLt_concat {a b : DY.Bytes} (ha : StampsLt i S g ts a) (hb : StampsLt i S g ts b) :
    StampsLt i S g ts (DY.Concat.concat a b) := (stampsLt_concat_pack i S g ts ⟨a, b⟩).mpr ⟨ha, hb⟩
theorem stampsLt_dhPk {sk : DY.Bytes} (hsk : StampsLt i S g ts sk) :
    StampsLt i S g ts (DY.DiffieHellman.dhPk sk) := (stampsLt_dhPk_pack i S g ts ⟨sk⟩).mpr hsk
theorem stampsLt_kemPk {sk : DY.Bytes} (hsk : StampsLt i S g ts sk) :
    StampsLt i S g ts (DY.PQKem.kemPk sk) := (stampsLt_kemPk_pack i S g ts ⟨sk⟩).mpr hsk
theorem stampsLt_kemEncap {pk e : DY.Bytes} (hpk : StampsLt i S g ts pk) (he : StampsLt i S g ts e) :
    StampsLt i S g ts (DY.PQKem.kemEncap pk e).1 ∧ StampsLt i S g ts (DY.PQKem.kemEncap pk e).2 :=
  ⟨(stampsLt_kemEncap_pack i S g ts ⟨pk, e⟩).mpr ⟨hpk, he⟩,
   (stampsLt_kemSS_pack i S g ts ⟨pk, e⟩).mpr ⟨hpk, he⟩⟩
theorem stampsLt_kemDecap {sk ct ss : DY.Bytes}
    (hdec : DY.PQKem.kemDecap sk ct = some ss) (hct : StampsLt i S g ts ct) : StampsLt i S g ts ss := by
  obtain ⟨e, rfl, rfl⟩ := Symbolic.Proofs.Swarm.Leaves.IC13_Stage1Kyber.kemDecap_eq_some_iff.mp hdec
  exact (stampsLt_kemSS_pack i S g ts ⟨_, e⟩).mpr ((stampsLt_kemEncap_pack i S g ts ⟨_, e⟩).mp hct)
theorem stampsLt_kemRejKey {sk ct : DY.Bytes} (hsk : StampsLt i S g ts sk)
    (hct : StampsLt i S g ts ct) : StampsLt i S g ts (DY.PQKem.kemRejKey sk ct) :=
  (stampsLt_node_iff i S g (concretizeKemRej S) ts ⟨sk, ct⟩).mpr (by simp; exact ⟨hsk, hct⟩)
theorem stampsLt_vk {sk : DY.Bytes} (hsk : StampsLt i S g ts sk) :
    StampsLt i S g ts (DY.Signature.vk sk) :=
  (stampsLt_spqr_iff i S g (concretizeVk S) ts ⟨sk⟩).mpr (by simp; exact hsk)
theorem stampsLt_sign {sk n m : DY.Bytes} (hsk : StampsLt i S g ts sk)
    (hn : StampsLt i S g ts n) (hm : StampsLt i S g ts m) :
    StampsLt i S g ts (DY.Signature.sign sk n m) :=
  (stampsLt_spqr_iff i S g (concretizeSign S) ts ⟨sk, n, m⟩).mpr (by simp; exact ⟨hsk, hn, hm⟩)
theorem stampsLt_symEnc {k iv m : DY.Bytes} (hk : StampsLt i S g ts k)
    (hiv : StampsLt i S g ts iv) (hm : StampsLt i S g ts m) :
    StampsLt i S g ts (DY.SymEnc.symEnc k iv m) :=
  (stampsLt_sym_pack i S g ts ⟨k, iv, m⟩).mpr ⟨hk, hiv, hm⟩
theorem stampsLt_symDec {k iv ct m : DY.Bytes}
    (hdec : DY.SymEnc.symDec k iv ct = some m) (hct : StampsLt i S g ts ct) : StampsLt i S g ts m := by
  rw [DY.SymEnc.symDec_eq_some k iv ct m hdec] at hct
  exact ((stampsLt_sym_pack i S g ts ⟨k, iv, m⟩).mp hct).2.2
theorem stampsLt_spqrInit {authKey params : DY.Bytes} (ha : StampsLt i S g ts authKey)
    (hp : StampsLt i S g ts params) : StampsLt i S g ts (DY.Spqr.spqrInit authKey params) :=
  (stampsLt_spqrInit_pack i S g ts ⟨authKey, params⟩).mpr ⟨ha, hp⟩

theorem stampsLt_spqrSend {st coins : DY.Bytes}
    (hst : StampsLt i S g ts st) (hc : StampsLt i S g ts coins) :
    StampsLt i S g ts (DY.Spqr.spqrSend st coins).1 ∧
    StampsLt i S g ts (DY.Spqr.spqrSend st coins).2.1 ∧
    StampsLt i S g ts (DY.Spqr.spqrSend st coins).2.2 := by
  refine ⟨(stampsLt_spqrSendState_pack i S g ts ⟨st, coins⟩).mpr ⟨hst, hc⟩, ?_,
    (stampsLt_spqr_iff i S g (concretizeSpqrSendMsg S) ts ⟨st, coins⟩).mpr (by simp; exact ⟨hst, hc⟩)⟩
  have hpv := DY.Bytes.pack_view? DY.Spqr.InitState.SubF st
  unfold DY.Spqr.spqrSend; dsimp only; split
  · next authKey params hx =>
    rw [hx] at hpv; rw [← hpv] at hst
    obtain ⟨ha, hp⟩ := (stampsLt_spqrInit_pack i S g ts ⟨authKey, params⟩).mp hst
    exact (stampsLt_spqrChainKey_pack i S g ts ⟨authKey, params, _⟩).mpr
      ⟨ha, hp, stampsLt_literalToBytes i S g ts _⟩
  · exact (stampsLt_spqr_iff i S g (concretizeSpqrSendKey S) ts ⟨st, coins⟩).mpr
      (by simp; exact ⟨hst, hc⟩)

theorem stampsLt_spqrRecv {st msg st' key : DY.Bytes} {idx : UInt32}
    (hst : StampsLt i S g ts st) (hmsg : StampsLt i S g ts msg)
    (hrecv : DY.Spqr.spqrRecv st msg idx = some (st', key)) :
    StampsLt i S g ts st' ∧ StampsLt i S g ts key := by
  have hpv := DY.Bytes.pack_view? DY.Spqr.InitState.SubF st
  unfold DY.Spqr.spqrRecv at hrecv; split at hrecv
  · cases hrecv
  · dsimp only at hrecv; split at hrecv
    · next authKey params hx =>
      have hst' := hst; rw [hx] at hpv; rw [← hpv] at hst'
      obtain ⟨ha, _⟩ := (stampsLt_spqrInit_pack i S g ts ⟨authKey, params⟩).mp hst'
      split at hrecv
      · next dir _ =>
        cases hrecv
        refine ⟨(stampsLt_spqrRecvState_pack i S g ts ⟨st, msg⟩).mpr ⟨hst, hmsg⟩, ?_⟩
        split
        · exact stampsLt_zeroKey i S g ts
        · exact (stampsLt_spqrChainKey_pack i S g ts ⟨authKey, _, _⟩).mpr
            ⟨ha, stampsLt_spqrParams i S g ts dir.flip, stampsLt_literalToBytes i S g ts _⟩
      · cases hrecv
    · cases hrecv
      exact ⟨(stampsLt_spqrRecvState_pack i S g ts ⟨st, msg⟩).mpr ⟨hst, hmsg⟩,
        (stampsLt_spqrRecvKey_pack i S g ts ⟨st, msg⟩).mpr ⟨hst, hmsg⟩⟩

theorem attackerKnows_stampsLt {tr : ExecTrace}
    (hbase : ∀ m, tr.BaseAttackerKnows m → StampsLt i S g ts m)
    {b : DY.Bytes} (hkn : b.AttackerKnows tr) : StampsLt i S g ts b := by
  refine DY.Bytes.AttackerKnows.is_least_fixpoint (StampsLt i S g ts) b tr
    (Symbolic.Proofs.DyWP.ComposedWP.attackerKnowledge_implies_of_ops (Q := StampsLt i S g ts)
      { lit := fun lit _ => stampsLt_literalToBytes i S g ts lit
        concat := fun _ _ _ _ _ => stampsLt_concat
        splitLeft := fun b r _ _ h => ((stampsLt_concat_pack i S g ts ⟨b, r⟩).mp h).1
        splitRight := fun l b _ _ h => ((stampsLt_concat_pack i S g ts ⟨l, b⟩).mp h).2
        dhPk := fun _ _ _ => stampsLt_dhPk
        dh := fun _ _ _ _ _ => stampsLt_dh
        kdf := fun _ _ _ _ _ ha hb => (stampsLt_kdf_pack i S g ts ⟨_, _⟩).mpr ⟨ha, hb⟩
        symEnc := fun _ _ _ _ _ _ _ => stampsLt_symEnc
        symDec := fun _ _ _ _ hdec _ _ _ _ _ _ => stampsLt_symDec hdec
        trunc := fun _ _ _ ha => (stampsLt_trunc_pack i S g ts ⟨_⟩).mpr ha
        x25519Var := fun key v t _ _ hk => by
          have hk' := stampsLt_x25519Key hk; dsimp only [DY.X25519.x25519TorsionVariant]; split
          · exact hk'
          · exact (stampsLt_variant_pack i S g ts ⟨_, v, t⟩).mpr hk'
        x25519Unvar := fun x _ _ hx => (stampsLt_variant_pack i S g ts x).mp hx
        kemPk := fun _ _ _ => stampsLt_kemPk
        kemEncapFst := fun _ _ _ _ _ hpk he => (stampsLt_kemEncap hpk he).1
        kemEncapSnd := fun _ _ _ _ _ hpk he => (stampsLt_kemEncap hpk he).2
        kemDecap := fun _ _ _ hdec _ _ _ _ => stampsLt_kemDecap hdec
        kemRej := fun _ _ _ _ _ => stampsLt_kemRejKey
        vk := fun _ _ _ => stampsLt_vk
        sign := fun _ _ _ _ _ _ _ => stampsLt_sign
        spqrInit := fun _ _ _ _ _ => stampsLt_spqrInit
        spqrChainKey := fun _ _ _ _ _ _ _ ha hp hi =>
          (stampsLt_spqrChainKey_pack i S g ts ⟨_, _, _⟩).mpr ⟨ha, hp, hi⟩
        spqrSendState := fun _ _ _ _ _ hst hc => (stampsLt_spqrSend hst hc).1
        spqrSendKey := fun _ _ _ _ _ hst hc => (stampsLt_spqrSend hst hc).2.1
        spqrSendMsg := fun _ _ _ _ _ hst hc => (stampsLt_spqrSend hst hc).2.2
        spqrRecvState := fun _ _ _ _ hrecv _ _ _ hst hmsg => (stampsLt_spqrRecv hst hmsg hrecv).1
        spqrRecvKey := fun _ _ _ _ hrecv _ _ _ hst hmsg => (stampsLt_spqrRecv hst hmsg hrecv).2
        spqrInitProj := fun x _ hx => (stampsLt_spqrInit_pack i S g ts x).mp hx
        spqrSendProj := fun x _ hx => (stampsLt_spqrSendState_pack i S g ts x).mp hx
        spqrRecvProj := fun x _ hx => (stampsLt_spqrRecvState_pack i S g ts x).mp hx
        trWire := fun x _ _ _ _ hrk hct hpq => (stampsLt_trWire_pack i S g ts x).mpr ⟨hrk, hct, hpq⟩
        trWireProj := fun x _ hx => (stampsLt_trWire_pack i S g ts x).mp hx })
    (fun m hm => by
      simp only [DY.Bytes.AttackerKnows.baseKnowledge_eq_1, DY.SubAttackerKnowledge.fromPred] at hm
      exact hbase m hm) hkn

theorem stampsLt_hmac {k m : DY.Bytes} (hk : StampsLt i S g ts k) (hm : StampsLt i S g ts m) :
    StampsLt i S g ts (hmac k m) := (stampsLt_kdf_pack i S g ts ⟨k, m⟩).mpr ⟨hk, hm⟩
theorem stampsLt_hkdfBlock1 {prk info : DY.Bytes} (hprk : StampsLt i S g ts prk)
    (hinfo : StampsLt i S g ts info) : StampsLt i S g ts (hkdfBlock1 prk info) :=
  stampsLt_hmac hprk (stampsLt_concat hinfo (stampsLt_literalToBytes i S g ts _))
theorem stampsLt_hkdfBlock2 {prk info : DY.Bytes} (hprk : StampsLt i S g ts prk)
    (hinfo : StampsLt i S g ts info) : StampsLt i S g ts (hkdfBlock2 prk info) :=
  stampsLt_hmac hprk (stampsLt_concat (stampsLt_hkdfBlock1 hprk hinfo)
    (stampsLt_concat hinfo (stampsLt_literalToBytes i S g ts _)))
theorem stampsLt_hkdfBlock3 {prk info : DY.Bytes} (hprk : StampsLt i S g ts prk)
    (hinfo : StampsLt i S g ts info) : StampsLt i S g ts (hkdfBlock3 prk info) :=
  stampsLt_hmac hprk (stampsLt_concat (stampsLt_hkdfBlock2 hprk hinfo)
    (stampsLt_concat hinfo (stampsLt_literalToBytes i S g ts _)))
theorem stampsLt_createChain {rk pk sk : DY.Bytes} (hrk : StampsLt i S g ts rk)
    (hpk : StampsLt i S g ts pk) (hsk : StampsLt i S g ts sk) :
    StampsLt i S g ts (createChain rk pk sk).1 ∧ StampsLt i S g ts (createChain rk pk sk).2 :=
  let hp := stampsLt_hmac hrk (stampsLt_dh (stampsLt_x25519Key hpk) hsk)
  ⟨stampsLt_hkdfBlock1 hp (stampsLt_literalToBytes i S g ts _),
   stampsLt_hkdfBlock2 hp (stampsLt_literalToBytes i S g ts _)⟩
theorem stampsLt_kdfCk {ck : DY.Bytes} (hck : StampsLt i S g ts ck) :
    StampsLt i S g ts (kdfCk ck).1 ∧ StampsLt i S g ts (kdfCk ck).2 :=
  ⟨stampsLt_hmac hck (stampsLt_literalToBytes i S g ts _),
   stampsLt_hmac hck (stampsLt_literalToBytes i S g ts _)⟩
theorem stampsLt_chainKeyAt :
    ∀ {ck : DY.Bytes} (n : Nat), StampsLt i S g ts ck → StampsLt i S g ts (chainKeyAt ck n)
  | _, 0, hck => hck
  | _, n + 1, hck => stampsLt_chainKeyAt n (stampsLt_kdfCk hck).1
theorem stampsLt_trMsgKeys {pqSalt seed : DY.Bytes}
    (hpq : StampsLt i S g ts pqSalt) (hs : StampsLt i S g ts seed) :
    StampsLt i S g ts (trMsgKeys pqSalt seed).cipherKey ∧
    StampsLt i S g ts (trMsgKeys pqSalt seed).macKey ∧
    StampsLt i S g ts (trMsgKeys pqSalt seed).iv :=
  let hp := stampsLt_hmac hpq hs
  let hi := stampsLt_literalToBytes i S g ts ("WhisperMessageKeys".toUTF8)
  ⟨stampsLt_hkdfBlock1 hp hi, stampsLt_hkdfBlock2 hp hi, stampsLt_hkdfBlock3 hp hi⟩
theorem stampsLt_computeMac {mk sik rik w : DY.Bytes} (hmk : StampsLt i S g ts mk)
    (hsik : StampsLt i S g ts sik) (hrik : StampsLt i S g ts rik) (hw : StampsLt i S g ts w) :
    StampsLt i S g ts (computeMac mk sik rik w) :=
  (stampsLt_trunc_pack i S g ts ⟨_⟩).mpr (stampsLt_hmac hmk (stampsLt_concat hsik (stampsLt_concat hrik hw)))
theorem stampsLt_trHonestWireMsg {rk ct pq : DY.Bytes} (hrk : StampsLt i S g ts rk) (c pc : UInt32)
    (hct : StampsLt i S g ts ct) (hpq : StampsLt i S g ts pq) :
    StampsLt i S g ts (trHonestWireMsg rk c pc ct pq) :=
  (stampsLt_trWire_pack i S g ts ⟨_, rk, c, pc, ct, pq, _⟩).mpr ⟨hrk, hct, hpq⟩

end StampsDerived

/-! ## State, visible-entry, and trace-entry stamp predicates -/

@[expose] def StateStampsLt (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (ts : Nat) (st : TRState) : Prop :=
  StampsLt i S g ts st.myIk ∧ StampsLt i S g ts st.peerIk ∧ StampsLt i S g ts st.rk ∧
  StampsLt i S g ts st.dhs ∧ StampsLt i S g ts st.cks ∧ StampsLt i S g ts st.spqr ∧
  ∀ c ∈ st.recv, StampsLt i S g ts c.ratchetKey ∧ StampsLt i S g ts c.chainKey

theorem stateRel_updateFreshAt_of_stampsLt (i : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (ts n : Nat) (m : HwBytes) (st : TRState) (rec : RecordRec)
    (h : StateStampsLt i S g ts st) :
    StateRel i S { g with σ := updateFreshAt g.σ ts n m } st rec ↔ StateRel i S g st rec := by
  rcases h with ⟨hmy, hpeer, hrk, hdhs, hcks, hspqr, hrecv⟩
  unfold StateRel sessionOf; dsimp only
  rw [gamma_updateFreshAt_of_stampsLt i S g ts n m st.dhs hdhs,
      gamma_updateFreshAt_of_stampsLt i S g ts n m st.myIk hmy,
      gamma_updateFreshAt_of_stampsLt i S g ts n m st.peerIk hpeer,
      gamma_updateFreshAt_of_stampsLt i S g ts n m st.rk hrk,
      gamma_updateFreshAt_of_stampsLt i S g ts n m st.cks hcks,
      gamma_updateFreshAt_of_stampsLt i S g ts n m st.spqr hspqr,
      List.map_congr_left (g := fun c => _) fun c hc => by
        rw [gamma_updateFreshAt_of_stampsLt i S g ts n m c.ratchetKey (hrecv c hc).1,
            gamma_updateFreshAt_of_stampsLt i S g ts n m c.chainKey (hrecv c hc).2]]

theorem trKeyShape_updateFreshAt_of_stampsLt {i : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ts n : Nat} {m : HwBytes} {st : TRState} (hlt : StateStampsLt i S g ts st)
    (h : TRKeyShape i S g st) : TRKeyShape i S { g with σ := updateFreshAt g.σ ts n m } st := by
  obtain ⟨hmy, hpeer, _, hdhs, hcks, _, _⟩ := hlt
  exact ⟨by rw [gamma_updateFreshAt_of_stampsLt i S g ts n m _ hdhs]; exact h.dhs_len,
    by rw [gamma_updateFreshAt_of_stampsLt i S g ts n m _ hcks]; exact h.cks_len,
    by rw [gamma_updateFreshAt_of_stampsLt i S g ts n m _ hmy]; exact h.myIk_ser,
    by rw [gamma_updateFreshAt_of_stampsLt i S g ts n m _ hpeer]; exact h.peerIk_ser⟩

@[expose] def layoutKeys : VisByteLayout → List DY.Bytes
  | .preKeyInner eks => eks
  | _ => []

@[expose] def VisStampsLt (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (ts : Nat) (v : VisEntry) : Prop :=
  (∀ t ∈ v.terms, StampsLt i S g ts t) ∧ ∀ t ∈ layoutKeys v.layout, StampsLt i S g ts t

theorem visStampsLt_of_terms {i : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {ts : Nat} {v : VisEntry} (hl : layoutKeys v.layout = [])
    (h : ∀ t ∈ v.terms, StampsLt i S g ts t) : VisStampsLt i S g ts v :=
  ⟨h, fun _ ht => by rw [hl] at ht; cases ht⟩

theorem preKeyRecvMatches_updateFreshAt_of_visStampsLt (i : ExternInterpretation) (r : ProtocolSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (ts n : Nat) (m b : HwBytes) (terms : List DY.Bytes)
    (hv : ∀ t ∈ terms, StampsLt i S g ts t) :
    PreKeyRecvMatches i r S { g with σ := updateFreshAt g.σ ts n m } b terms ↔
      PreKeyRecvMatches i r S g b terms := by
  match terms with
  | [ek, ct, msg] =>
    simp only [PreKeyRecvMatches,
      gamma_updateFreshAt_of_stampsLt i S g ts n m ek (hv ek (by simp)),
      gamma_updateFreshAt_of_stampsLt i S g ts n m ct (hv ct (by simp)),
      gamma_updateFreshAt_of_stampsLt i S g ts n m msg (hv msg (by simp))]
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => rfl

theorem eventMatchesEntry_updateFreshAt_of_visStampsLt (i : ExternInterpretation) (r : ProtocolSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (ts n : Nat) (m : HwBytes) (e : MachineEvent)
    (v : VisEntry) (hv : VisStampsLt i S g ts v) :
    EventMatchesEntry i r S { g with σ := updateFreshAt g.σ ts n m } e v ↔
      EventMatchesEntry i r S g e v := by
  have hmap : v.terms.map (gamma i S { g with σ := updateFreshAt g.σ ts n m }) =
      v.terms.map (gamma i S g) :=
    List.map_congr_left fun t ht => gamma_updateFreshAt_of_stampsLt i S g ts n m t (hv.1 t ht)
  obtain ⟨hv, hkeys⟩ := hv
  have hg : ∀ t, t ∈ v.terms →
      gamma i S { g with σ := updateFreshAt g.σ ts n m } t = gamma i S g t :=
    fun t ht => gamma_updateFreshAt_of_stampsLt i S g ts n m t (hv t ht)
  have hg1 : ∀ {t}, v.terms = [t] →
      gamma i S { g with σ := updateFreshAt g.σ ts n m } t = gamma i S g t :=
    fun ht => hg _ (by simp [ht])
  unfold EventMatchesEntry; apply and_congr_right; intro _; dsimp only
  cases hl : v.layout with
  | single => rw [hmap]
  | whisper => exact exists_congr fun _ => and_congr_right fun ht => by rw [hg1 ht]
  | bundle =>
    match htm : v.terms with
    | [spk, spkSig, pqpk, pqpkSig] =>
      simp only [PreKeyBundleLayoutMatches, BundleSignedKeysMatch,
        hg spk (by simp [htm]), hg spkSig (by simp [htm]),
        hg pqpk (by simp [htm]), hg pqpkSig (by simp [htm])]
    | [spk, spkSig, pqpk, pqpkSig, opk] =>
      simp only [PreKeyBundleLayoutMatches, BundleSignedKeysMatch,
        hg spk (by simp [htm]), hg spkSig (by simp [htm]), hg pqpk (by simp [htm]),
        hg pqpkSig (by simp [htm]), hg opk (by simp [htm])]
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ => rfl
  | preKeySend =>
    refine exists_congr fun _ => ?_
    match htm : v.terms with
    | [ek, ct, msg] =>
      simp only [SendMatches, hg ek (by simp [htm]), hg ct (by simp [htm]), hg msg (by simp [htm])]
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => rfl
  | preKeyRecv =>
    match htm : v.terms with
    | [ek, ct, msg] =>
      exact and_congr_left fun _ => preKeyRecvMatches_updateFreshAt_of_visStampsLt i r S g ts n m _
        [ek, ct, msg] (fun t ht => hv t (by rw [htm]; exact ht))
    | [ek, ct, msg, _] =>
      exact and_congr_left fun _ => preKeyRecvMatches_updateFreshAt_of_visStampsLt i r S g ts n m _
        [ek, ct, msg] (fun t ht => hv t (by rw [htm]; simp at ht ⊢; tauto))
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ :: _ => rfl
  | preKeyInner eks =>
    rw [hl] at hkeys
    refine exists_congr fun _ => exists_congr fun _ => and_congr_right fun ht =>
      and_congr_right fun _ => ?_
    rw [hg1 ht]
    exact and_congr_left fun _ => exists_congr fun ek => and_congr_right fun hek => by
      rw [gamma_updateFreshAt_of_stampsLt i S g ts n m ek (hkeys ek hek)]
  | fresh _ | unconstrained => rfl
  | kyberCoin _ =>
    exact and_congr_right fun _ =>
      exists_congr fun _ => and_congr_right fun ht => by rw [hg1 ht]
  | leakPq pq => cases pq <;> simp [hmap]
  | leakRecord => exact exists_congr fun _ => and_congr_right fun ht => by rw [hg1 ht]

@[expose] def EventStampsLt (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (ts : Nat) : TREvent → Prop
  | .SkippedKeyStored _ pk _ seed _ _ => StampsLt i S g ts seed ∧ StampsLt i S g ts pk
  | .ExposedMK _ seed _ _ => StampsLt i S g ts seed
  | .ExposedSpqr _ spqr _ => StampsLt i S g ts spqr
  | .Received _ _ _ _ m => StampsLt i S g ts m
  | _ => True

@[expose] def PQEventStampsLt (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (ts : Nat) : PQXDHEvent → Prop
  | .IdentityRegistered _ ikPk vk _ => StampsLt i S g ts ikPk ∧ StampsLt i S g ts vk
  | .BobDone _ _ _ _ _ _ _ ek _ _ => StampsLt i S g ts ek
  | _ => True

@[expose] def CEventStampsLt (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (ts : Nat) : ComposedEvent → Prop
  | .HandshakeSession s _ => StampsLt i S g ts s.sid

@[expose] def EntryStampsLt (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (ts : Nat) (ent : ExecTrace.Entry) : Prop :=
  (∀ e : Network.ExecEntryT, TraceEntryHas.proj ent = some e → StampsLt i S g ts e.msg) ∧
  (∀ e : StEntry, TraceEntryHas.proj ent = some e → StateStampsLt i S g ts e.st.state) ∧
  (∀ e : TREntry, TraceEntryHas.proj ent = some e → EventStampsLt i S g ts e.ev) ∧
  (∀ e : PQStEntry, TraceEntryHas.proj ent = some e → StampsLt i S g ts e.st.state.sk) ∧
  (∀ e : PQEvEntry, TraceEntryHas.proj ent = some e → PQEventStampsLt i S g ts e.ev) ∧
  (∀ e : CEvEntry, TraceEntryHas.proj ent = some e → CEventStampsLt i S g ts e.ev)

@[expose] def TraceEntriesLt (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (ts : Nat) (tr : ExecTrace) : Prop :=
  (∀ b, tr.BaseAttackerKnows b → StampsLt i S g ts b) ∧
  (∀ j (hj : j < tr.length), EntryStampsLt i S g ts (tr.at j hj))

theorem traceEntriesLt_nil (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (ts : Nat) : TraceEntriesLt i S g ts (DY.Trace.nil : ExecTrace) :=
  ⟨fun _ h => False.elim ((DY.Trace.BaseAttackerKnows_eq_1 _).mp h),
   fun _ hj => by simp [DY.Trace.length_eq_1] at hj⟩

section TraceEntries
variable {i : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost} {ts : Nat}

theorem traceEntriesLt_knows {tr : ExecTrace} (htr : TraceEntriesLt i S g ts tr) {b : DY.Bytes}
    (hkn : b.AttackerKnows tr) : StampsLt i S g ts b := attackerKnows_stampsLt htr.1 hkn

theorem traceEntriesLt_append {E : Type} [ExecTraceTypes.Has E] {tr : ExecTrace} {e : E}
    (hbase : ∀ b, (tr.append e).BaseAttackerKnows b → StampsLt i S g ts b)
    (hent : EntryStampsLt i S g ts (TraceEntryHas.inj e)) (htr : TraceEntriesLt i S g ts tr) :
    TraceEntriesLt i S g ts (tr.append e) := by
  refine ⟨hbase, fun j hj => ?_⟩
  by_cases hlt : j < tr.length
  · rw [← DY.Trace.at_le tr (tr.append e) j hlt (DY.Trace.append_le tr e)]; exact htr.2 j hlt
  · have : j = tr.length := by simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2] at hj; omega
    subst this
    simpa [DY.Trace.append_eq_1, DY.Trace.snoc, DY.Trace.at_eq_2, DY.Trace.nil_length_not_lt,
      DY.Trace.length_eq_1, DY.Trace.length_eq_2] using hent

private theorem traceEntriesLt_at?_of {E : Type} [ExecTraceTypes.Has E] {P : E → Prop}
    {tr : ExecTrace} (htr : TraceEntriesLt i S g ts tr)
    (hp : ∀ ent, EntryStampsLt i S g ts ent → ∀ e : E, TraceEntryHas.proj ent = some e → P e)
    {j : Nat} {e : E} (h : (tr.at? j : Option E) = some e) : P e := by
  unfold DY.Trace.at? at h; split at h
  · next hj => exact hp _ (htr.2 j hj) e h
  · cases h

theorem traceEntriesLt_at?_net {tr : ExecTrace} (htr : TraceEntriesLt i S g ts tr) {j : Nat}
    {e : Network.ExecEntryT} (h : (tr.at? j : Option Network.ExecEntryT) = some e) :
    StampsLt i S g ts e.msg := traceEntriesLt_at?_of htr (fun _ h => h.1) h
theorem traceEntriesLt_at?_st {tr : ExecTrace} (htr : TraceEntriesLt i S g ts tr) {j : Nat}
    {e : StEntry} (h : (tr.at? j : Option StEntry) = some e) :
    StateStampsLt i S g ts e.st.state := traceEntriesLt_at?_of htr (fun _ h => h.2.1) h
theorem traceEntriesLt_at?_tr {tr : ExecTrace} (htr : TraceEntriesLt i S g ts tr) {j : Nat}
    {e : TREntry} (h : (tr.at? j : Option TREntry) = some e) :
    EventStampsLt i S g ts e.ev := traceEntriesLt_at?_of htr (fun _ h => h.2.2.1) h
theorem traceEntriesLt_at?_pqst {tr : ExecTrace} (htr : TraceEntriesLt i S g ts tr) {j : Nat}
    {e : PQStEntry} (h : (tr.at? j : Option PQStEntry) = some e) :
    StampsLt i S g ts e.st.state.sk := traceEntriesLt_at?_of htr (fun _ h => h.2.2.2.1) h
theorem traceEntriesLt_at?_pqev {tr : ExecTrace} (htr : TraceEntriesLt i S g ts tr) {j : Nat}
    {e : PQEvEntry} (h : (tr.at? j : Option PQEvEntry) = some e) :
    PQEventStampsLt i S g ts e.ev := traceEntriesLt_at?_of htr (fun _ h => h.2.2.2.2.1) h
theorem traceEntriesLt_at?_cev {tr : ExecTrace} (htr : TraceEntriesLt i S g ts tr) {j : Nat}
    {e : CEvEntry} (h : (tr.at? j : Option CEvEntry) = some e) :
    CEventStampsLt i S g ts e.ev := traceEntriesLt_at?_of htr (fun _ h => h.2.2.2.2.2) h

end TraceEntries

end Symbolic.Swarm.CREF.TR.FreshSigma
