/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.SendWire.ModelSteps -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.GhostsPure -- proof-setup: allow-public-import
import DY.Trace.Basic
import DY.Actions.PersistentLocalState
import DY.Actions.ProtocolEvent
import DY.Actions.Random
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.TR.PQGamma
import Symbolic.Proofs.Swarm.CREF.TR.RecvDec
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Actions.ProtocolEvent
import Symbolic.Proofs.Swarm.SharedTactics

/-!
# Model State, Bookkeeping, and Snapshot Invariance for `SendWire`

Proves `TRKeyShape`, `isCurrentSnapshot`, `TRNsBound`, `bobDoneBaseKeys`, and visible-entry
lemmas across `Move.encryptAbort` and `Move.encrypt` (with or without prekey wrapping).
-/

public section

cref_hide_foreign_instances
set_option autoImplicit false

namespace Symbolic.Swarm.CREF.SendWire

cref_open
open DY DY.Libsignal
open DY.Libsignal.TripleRatchet (TRState TREvent isCurrentSnapshot)
open CryptoProofLib.Refinement (ExternInterpretation)
open Symbolic.Swarm.CREF.TR
open Symbolic.Swarm.CREF.TR.RecvDec (at?_append_of_lt at?_append_non_entry
  isCurrentSnapshot_append_non_st)

theorem gamma_hmac_eq (interpretation : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (s m : DY.Bytes) :
    gamma interpretation S g (DY.Libsignal.TripleRatchet.hmac s m) =
      ByteSpecs.hmacWith (DY.Libsignal.Refinement.sha256CompressFunction interpretation)
        (gamma interpretation S g s) (gamma interpretation S g m) :=
  TR.gamma_hmac interpretation S g s m

theorem trKeyShape_encSt {interpretation : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {st : TRState} (hks : TRKeyShape interpretation S g st) (coinsLen ts : Nat) :
    TRKeyShape interpretation S g (encSt st coinsLen ts) :=
  ⟨hks.dhs_len, by dsimp only [encSt]; rw [TR.gamma_kdfCk_fst]; exact TR.length_hmacWith _ _ _,
    hks.myIk_ser, hks.peerIk_ser⟩

theorem eventLoggedAt_encTr_of_lt (tr : ExecTrace) (me : Participant)
    (stateIdx coinsLen : Nat) (st : TRState) {ev : TREvent} {i : Nat} (hi : i < tr.length) :
    (encTr tr me stateIdx coinsLen st).EventLoggedAt ev i ↔ tr.EventLoggedAt ev i := by
  simp only [DY.Trace.EventLoggedAt_eq_1, at?_encTr_of_lt _ _ _ _ _ hi]

theorem getLocalState_fst_encTr_of_lt (tr : ExecTrace) (me q : Participant)
    (stateIdx coinsLen : Nat) (st : TRState) {i : Nat} (hi : i < tr.length) :
    ((PersistentLocalState.getLocalState q i : Traceful TRState).run
        (encTr tr me stateIdx coinsLen st)).1 =
      ((PersistentLocalState.getLocalState q i : Traceful TRState).run tr).1 := by
  rw [getLocalState_fst, getLocalState_fst, at?_encTr_of_lt _ _ _ _ _ hi]

theorem getLocalState_fst_encTr_new (tr : ExecTrace) (me : Participant)
    (stateIdx coinsLen : Nat) (st : TRState) :
    ((PersistentLocalState.getLocalState me (tr.length + 5) : Traceful TRState).run
        (encTr tr me stateIdx coinsLen st)).1 =
      some (encSt st coinsLen tr.length) := by
  rw [getLocalState_fst]; unfold encTr; dsimp only
  rw [at?_append_of_lt _ _ (by simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega),
      at?_append_eq_some _ _ (by simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2])]
  simp

theorem getLocalState_fst_encTr_cases (tr : ExecTrace) (me q : Participant)
    (stateIdx coinsLen : Nat) (st st_q : TRState) (i : Nat)
    (h : ((PersistentLocalState.getLocalState q i : Traceful TRState).run
      (encTr tr me stateIdx coinsLen st)).1 = some st_q) :
    ((PersistentLocalState.getLocalState q i : Traceful TRState).run tr).1 = some st_q ∨
      st_q = encSt st coinsLen tr.length := by
  rw [getLocalState_fst] at h; unfold encTr at h; dsimp only at h
  rw [at?_append_non_entry _ _ rfl] at h
  by_cases hlt : i < tr.length + 5
  · rw [at?_append_of_lt _ _ (by simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega)] at h
    repeat rw [at?_append_non_entry _ _ rfl] at h
    exact Or.inl (by rw [getLocalState_fst]; exact h)
  · by_cases heq : i = tr.length + 5
    · rw [at?_append_eq_some _ _
        (by simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega)] at h
      dsimp only at h; split at h
      · exact Or.inr (Option.some.inj h).symm
      · cases h
    · rw [at?_eq_none_of_not_lt _
        (by simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega)] at h; cases h

theorem isCurrentSnapshot_encTr_new (tr : ExecTrace) (me : Participant)
    (stateIdx coinsLen : Nat) (st : TRState) :
    isCurrentSnapshot (encTr tr me stateIdx coinsLen st) (tr.length + 5) = true := by
  unfold encTr; dsimp only; rw [isCurrentSnapshot_append_non_st _ _ rfl]
  convert TR.RecvDec.isCurrentSnapshot_append_stEntry_at_length _ me _ using 2
  simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]

theorem isCurrentSnapshot_encTr_of_ne (tr : ExecTrace) (me q : Participant)
    (stateIdx coinsLen : Nat) (st st_q : TRState) (idx : Nat) (hq : q ≠ me)
    (ht : (tr.at? idx : Option StEntry) = some ⟨⟨q, st_q⟩⟩)
    (hcur : isCurrentSnapshot tr idx = true) :
    isCurrentSnapshot (encTr tr me stateIdx coinsLen st) idx = true := by
  have hlt : idx < tr.length := by
    have := Trace.at?_eq_some_implies_length_le (EntryT := StEntry) tr idx; rw [ht] at this; exact this
  unfold encTr; dsimp only; rw [isCurrentSnapshot_append_non_st _ _ rfl]
  set tr5 :=
    (((((tr.append (⟨32⟩ : DY.Random.ExecEntryT)).append (⟨coinsLen⟩ : DY.Random.ExecEntryT)).append
      (⟨(Spqr.spqrSend st.spqr (randTerm (tr.length + 1) coinsLen)).2.1⟩ : Network.ExecEntryT)).append
      (⟨TREvent.Sent me st.peer (DY.DiffieHellman.dhPk st.dhs) st.ns (randTerm tr.length 32)⟩ :
        TREntry)).append
      (⟨TREvent.MessageKey (st.sessionInfo me) .sender (TripleRatchet.kdfCk st.cks).2
        (Spqr.spqrSend st.spqr (randTerm (tr.length + 1) coinsLen)).2.1 st.ns st.rIdx stateIdx⟩ :
        TREntry))
  have hcur5 : isCurrentSnapshot tr5 idx = true := by
    dsimp only [tr5]
    repeat rw [isCurrentSnapshot_append_non_st _ _ rfl]
    exact hcur
  have ht5 : (tr5.at? idx : Option StEntry) = some ⟨⟨q, st_q⟩⟩ := by
    dsimp only [tr5]
    repeat rw [at?_append_of_lt _ _ (by simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega)]
    rw [at?_append_of_lt _ _ hlt]; exact ht
  have hlt5 : idx < tr5.length := by
    have := Trace.at?_eq_some_implies_length_le (EntryT := StEntry) tr5 idx; rw [ht5] at this; exact this
  sym_zeta_simp [DY.Libsignal.TripleRatchet.isCurrentSnapshot_eq_at?] at hcur5 ⊢
  rw [at?_append_of_lt _ _ hlt5]; rw [ht5] at hcur5 ⊢; dsimp only at hcur5 ⊢
  rw [show (tr5.append (⟨⟨me, encSt st coinsLen tr.length⟩⟩ : StEntry)).length - (idx + 1) =
        (tr5.length - (idx + 1)) + 1 by simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega,
      List.range'_concat, show idx + 1 + 1 * (tr5.length - (idx + 1)) = tr5.length by omega,
      List.all_append, List.all_cons, List.all_nil, at?_append_eq_some _ _ rfl]
  dsimp only
  rw [bne_iff_ne.mpr (Ne.symm hq), Bool.true_or, Bool.and_true, Bool.and_true, List.all_eq_true]
  intro j hj
  rw [at?_append_of_lt _ _ (by rw [List.mem_range'_1] at hj; omega)]
  exact List.all_eq_true.mp hcur5 j hj

theorem trNsBound_snoc_encrypt_wrap {r₀ : ProtocolSetup} {ms₁ : List Move} {sent : List HwBytes}
    {p : Participant} {stateIdx coinsLen : Nat} {wrap : Option (Nat × Nat)} {st : TRState}
    (body : HwBytes) (hnsBound : TRNsBound r₀ ms₁ sent)
    (hst : ((PersistentLocalState.getLocalState p stateIdx : Traceful TRState).run
      (runTraceMoves r₀ ms₁)).1 = some st)
    (hns : st.ns ≠ TripleRatchet.u32Max) :
    TRNsBound r₀
      (ms₁ ++ [Move.encrypt p stateIdx coinsLen ((runTraceMoves r₀ ms₁).length + 2) wrap])
      (sent ++ [body]) := by
  intro q idx st_q hst_q
  rw [TR.runTrace_snoc, encrypt_wrap_next_of_some (wrap := wrap) hst hns] at hst_q
  simp only [List.length_append, List.length_singleton]
  rcases getLocalState_fst_encTr_cases _ p q stateIdx coinsLen st st_q idx hst_q with h1 | rfl
  · have hb := hnsBound q idx st_q h1; omega
  · have hb := hnsBound p stateIdx st hst
    have hlt_max : st.ns.toNat < 4294967295 := by
      have hlt : st.ns.toNat < 4294967296 := st.ns.toBitVec.isLt
      have hne : st.ns.toNat ≠ 4294967295 := fun heq =>
        hns (by cases h : st.ns; congr 1; apply BitVec.eq_of_toNat_eq; simpa [h] using heq)
      omega
    have hadd : (st.ns + 1).toNat = st.ns.toNat + 1 :=
      Nat.mod_eq_of_lt (show st.ns.toNat + 1 < 4294967296 by omega)
    dsimp only [encSt]; omega

theorem bobDoneBaseKeys_snoc_encrypt_wrap {r₀ : ProtocolSetup} {ms : List Move}
    {p : Participant} {stateIdx coinsLen : Nat} {wrap : Option (Nat × Nat)} {st : TRState}
    (hst : ((PersistentLocalState.getLocalState p stateIdx : Traceful TRState).run
      (runTraceMoves r₀ ms)).1 = some st)
    (hns : st.ns ≠ TripleRatchet.u32Max) :
    bobDoneBaseKeys (runTraceMoves r₀
      (ms ++ [Move.encrypt p stateIdx coinsLen ((runTraceMoves r₀ ms).length + 2) wrap])) =
      bobDoneBaseKeys (runTraceMoves r₀ ms) := by
  rw [TR.runTrace_snoc, encrypt_wrap_next_of_some (wrap := wrap) hst hns]
  have hstep : ∀ {E : Type} [ExecTraceTypes.Has E] (tr : ExecTrace) (e : E),
      (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) :
        Option (ProtocolEvent.ExecEntryT PQXDH.PQXDHEvent)) = none →
      bobDoneBaseKeys (tr.append e) = bobDoneBaseKeys tr := fun tr e hnone => by
    unfold bobDoneBaseKeys
    rw [show (tr.append e).length = tr.length + 1 by
          simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2],
        List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
    simp only [DY.Trace.getEventAt_eq_1, at?_append_non_entry tr e hnone,
      at?_eq_none_of_not_lt tr (Nat.lt_irrefl _), List.append_nil]
  unfold encTr; dsimp only; repeat rw [hstep _ _ rfl]

end Symbolic.Swarm.CREF.SendWire
