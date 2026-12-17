/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.TR.FreshSigmaReach -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.COMPOSED.CompTrace -- proof-setup: allow-public-import
import Comparse.Basic
import DY.Comparse
import DY.Trace.Basic
import DY.Actions.ProtocolEvent
import Symbolic.Proofs.Swarm.COMPOSED.CompRatchet
import Symbolic.Proofs.Swarm.CREF.CBadG2.StampsReachBob
import Symbolic.Proofs.Swarm.CREF.Prelude
import DyLeanLemmas.Comparse.Basic
import DyLeanLemmas.DY.Comparse
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.BaseAttackerKnowledge
import DyLeanLemmas.DY.Actions.ProtocolEvent

/-!
# Stamp Bounds for Stored Terms on Reachable Traces

Proves that on any reachable composed trace `tr` with `tr.length ≤ n`, all fresh values in
serialized stored session states (`storedStates`), serialized stored PQXDH secrets
(`storedSecrets`), and `BobDone` base keys (`bobDoneBaseKeys`) have timestamps below `n`.
-/

public section

cref_hide_foreign_instances
set_option autoImplicit false

namespace Symbolic.Swarm.CREF

cref_open
open CryptoProofLib.Refinement (ExternInterpretation)
open Symbolic.Swarm.CREF.TR.FreshSigma (StampsLt VisStampsLt StateStampsLt TraceEntriesLt)
open DY.Libsignal.TripleRatchet (TRState)
open DY.Libsignal.PQXDH (PQXDHState PQXDHEvent)

/-! ## Serialization compatibility -/

instance g2s_stampsLt_compat (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost) (n : Nat) :
    Comparse.BytesCompatiblePred (StampsLt i S g n) where
  pred_empty := by simp only [Comparse.BytesLike.empty]; exact TR.FreshSigma.stampsLt_literalToBytes i S g n _
  pred_concat := by
    simp only [Comparse.BytesLike.concat]; intro _ _ h1 h2; exact TR.FreshSigma.stampsLt_concat h1 h2
  pred_split := by
    intro buf j hbuf; simp only [Comparse.BytesLike.split]
    rcases hsp : DY.Concat.split buf j with _ | ⟨b1, b2⟩
    · trivial
    · rw [← DY.Concat.concat_split buf j b1 b2 hsp] at hbuf
      exact (TR.FreshSigma.stampsLt_concat_pack i S g n ⟨b1, b2⟩).mp hbuf
  pred_fromByteArray := fun b => by
    simp only [Comparse.BytesLike.fromByteArray]; exact TR.FreshSigma.stampsLt_literalToBytes i S g n b

theorem g2s_stampsLt_serialize_tr (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost) {n : Nat}
    (ls : PersistentLocalState.LocalState TRState)
    (hst : StateStampsLt i S g n ls.state) (hsid : StampsLt i S g n ls.state.sid) :
    StampsLt i S g n (serialize ls) := by
  rw [DY.Comparse.serialize_eq_1, ← Comparse.ExtensibleMessageFormat.wf_eq _ (StampsLt i S g n) ls]
  obtain ⟨hmy, hpeer, hrk, hdhs, hcks, hspqr, hrecv⟩ := hst
  simp [Comparse.ParseableSerializeable.mf, Comparse.ParseableSerializeableNE.mf]
  exact ⟨hmy, hpeer, hrk, hdhs, hcks, hsid, hspqr, hrecv⟩

theorem g2s_stampsLt_serialize_pq (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost) {n : Nat}
    (ls : PersistentLocalState.LocalState PQXDHState) (hsk : StampsLt i S g n ls.state.sk) :
    StampsLt i S g n (serialize ls) := by
  rw [DY.Comparse.serialize_eq_1, ← Comparse.ExtensibleMessageFormat.wf_eq _ (StampsLt i S g n) ls]
  simp [Comparse.ParseableSerializeable.mf]; exact hsk

/-! ## Stored session identifiers and reachability invariant via `CompStepWP` -/

private def g2s_SidLt (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost) (ts : Nat)
    (tr : ExecTrace) : Prop :=
  ∀ j (e : TR.FreshSigma.StEntry), (tr.at? j : Option TR.FreshSigma.StEntry) = some e →
    StampsLt i S g ts e.st.state.sid

@[expose] def g2s_HSLt (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost) (ts : Nat)
    (tr : ExecTrace) : Prop :=
  ∀ s d, tr.EventLogged (ComposedEvent.HandshakeSession s d) → StampsLt i S g ts s.sid

@[expose] def g2s_Inv (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost) (tr : ExecTrace) : Prop :=
  ∀ ts, tr.length ≤ ts → TraceEntriesLt i S g ts tr → g2s_HSLt i S g ts tr

theorem g2s_tel_of_le {i : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost} {ts : Nat}
    {tr tr' : ExecTrace} (hle : tr ≤ tr') (h : TraceEntriesLt i S g ts tr') :
    TraceEntriesLt i S g ts tr := by
  have hbase : ∀ {t₁ t₂ : ExecTrace}, t₁ ≤ t₂ → ∀ b, t₁.BaseAttackerKnows b → t₂.BaseAttackerKnows b := by
    intro t₁ t₂ h12 b hb
    induction h12 with
    | equal => exact hb
    | extend _ _ _ ih => rw [DY.Trace.BaseAttackerKnows_eq_2]; exact Or.inr ih
  refine ⟨fun b hb => h.1 b (hbase hle b hb), fun j hj => ?_⟩
  rw [DY.Trace.at_le tr tr' j hj hle]; exact h.2 j _

theorem g2s_inv_of_reachable (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    {tr : ExecTrace} (_hreach : tr.Reachable reachability) : g2s_Inv i S g tr :=
  fun _ _ htel _ _ ⟨_, hev⟩ =>
    TR.FreshSigma.traceEntriesLt_at?_cev htel ((DY.Trace.EventLoggedAt_eq_1 _ _ _).mp hev)

private theorem g2s_sidLt_of_reachable (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (ts : Nat) {tr : ExecTrace} (hreach : tr.Reachable reachability) (hlen : tr.length ≤ ts) :
    g2s_SidLt i S g ts tr := by
  have hhs := g2s_inv_of_reachable i S g hreach ts hlen
    (TR.FreshSigma.traceEntriesLt_of_reachable i S g ts hreach hlen)
  have horig := Symbolic.Swarm.COMPOSED.CompRatchet.compSessionOriginInv_reachable hreach
  intro j ⟨⟨p, st⟩⟩ he
  obtain ⟨_, _, ⟨doneIdx, _, hev, _⟩, _⟩ := horig.storedOK p st j he
  exact hhs _ doneIdx hev

/-- All `prefixTerms` of a reachable trace of length `≤ n` have timestamps below `n` when its
visible entries do. -/
theorem cbadG2_stampsLt_prefixTerms (interpretation : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (r : ProtocolSetup) {tr : ExecTrace} {vis : List VisEntry} {n : Nat}
    (hreach : tr.Reachable reachability) (hlen : tr.length ≤ n)
    (hvis : ∀ v ∈ vis, VisStampsLt interpretation S g n v) :
    ∀ t ∈ prefixTerms r tr vis, StampsLt interpretation S g n t := by
  have htr := TR.FreshSigma.traceEntriesLt_of_reachable interpretation S g n hreach hlen
  have hx := g2s_sidLt_of_reachable interpretation S g n hreach hlen
  intro t ht
  simp only [prefixTerms, principalTerms, plaintextTerms, storedSecrets, storedStates,
    DY.ExecTrace.getLocalStateAt, Option.map_map, List.mem_append, List.mem_flatMap,
    List.mem_filter, List.mem_map, List.mem_filterMap, Option.map_eq_some_iff] at ht
  rcases ht with ((⟨v, ⟨hv, _⟩, ht⟩ | ⟨ls, ⟨j, _, e, he, rfl⟩, rfl⟩) | ⟨j, _, e, he, rfl⟩) | ⟨v, ⟨hv, _⟩, ht⟩
  · exact (hvis v hv).1 t ht
  · exact g2s_stampsLt_serialize_tr _ _ _ _ (TR.FreshSigma.traceEntriesLt_at?_st htr he) (hx j e he)
  · exact g2s_stampsLt_serialize_pq _ _ _ _ (TR.FreshSigma.traceEntriesLt_at?_pqst htr he)
  · exact (hvis v hv).1 t ht

theorem cbadG2_stampsLt_bobDoneBaseKeys_of_reachable (interpretation : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) {tr : ExecTrace} {n : Nat}
    (hreach : tr.Reachable reachability) (hlen : tr.length ≤ n) :
    ∀ ek ∈ bobDoneBaseKeys tr, StampsLt interpretation S g n ek := by
  have hx := g2b_bobDoneEk_stampsLt_of_reachable interpretation S g n hreach hlen
  intro ek hek
  simp only [bobDoneBaseKeys, List.mem_filterMap] at hek
  obtain ⟨j, _, hj⟩ := hek
  split at hj
  · next hev => cases hj; exact hx j _ _ _ _ _ _ _ _ _ _ hev
  · cases hj

end Symbolic.Swarm.CREF
