/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.Sem -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepSpqrPureA -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.RecvHistStepTR2 -- proof-setup: allow-public-import
import DyLeanLemmas.DY.Bytes.Basic
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.Spqr
import Symbolic.Proofs.Swarm.CREF.GammaBridge
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.SHARED.HmacLen
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptRecSizePure

/-!
# SPQR Receive-Step State and Key Agreement

Proves composed-trace preservation of `SpqrInitDirOK` across protocol moves and
relates `spqrModelOf.recv` outputs to symbolic `DY.Spqr.spqrRecv` states and keys.
-/

public section

set_option autoImplicit false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep
open Symbolic.Swarm.CREF.TR hiding PureBinCanonSession PureRecordRepr
  runMoves_append runTrace_append runTrace_snoc runVis_append runVis_snoc
open Symbolic.Swarm.CREF.TR.RecvHistStep2
open Symbolic.Swarm.TRREF.SpqrSemOf (spqrModelOf saltToBytes)

cref_open
cref_open_tr
open DY DY.Libsignal DY.Libsignal.TripleRatchet DY.Libsignal.HwEvents DY.Libsignal.Rust
open DY.Libsignal.Refinement (ExternCryptoLawsHold)
open CryptoGames CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open CryptoVerification CryptoVerification.LibsignalProtoCodec
open CryptoVerification.E2E.Pqxdh.WireEntries.SymP3 (RecvWireGhost)
open CryptoProofLib.Refinement (ExternInterpretation)
open Symbolic.Swarm.CREF Symbolic.Swarm.CREF.CliPure
  Symbolic.Swarm.CREF.CliPure.TR Symbolic.Swarm.CREF.TR.Pure

/-- Any `InitState.SubF` view of `b` has a valid `spqrParamsDir?`. -/
@[expose] def SpqrInitDirOK (b : DY.Bytes) : Prop :=
  ∀ authKey params, b.view? DY.Spqr.InitState.SubF = some ⟨authKey, params⟩ →
    (DY.Spqr.spqrParamsDir? params).isSome = true

private theorem spqrInitDirOK_spqrInit (authKey : DY.Bytes) (dir : DY.Spqr.Direction) :
    SpqrInitDirOK (DY.Spqr.spqrInit authKey (DY.Spqr.encodeSpqrDirectionParams dir)) := by
  intro a p hview
  unfold DY.Spqr.spqrInit at hview
  rw [DY.BytesView.view_pack] at hview
  injection hview with hview; cases hview
  rw [DY.Spqr.spqrParamsDir?_spqrParams]; rfl

private theorem spqrInitDirOK_of_spqrRecv {st msg spqr' key : DY.Bytes} {idx : UInt32}
    (h : DY.Spqr.spqrRecv st msg idx = some (spqr', key)) : SpqrInitDirOK spqr' := by
  have hst' := DY.Spqr.spqrRecv_state st msg idx (spqr', key) h
  dsimp only at hst'; subst hst'
  intro _ _ hview
  rw [DY.BytesView.view?_pack_eq_none _ _] at hview
  cases hview

/-! ## Composed-trace preservation of `SpqrInitDirOK` -/

theorem traceStatesP_dir_move_next (m : Move) (tr : ExecTrace)
    (htr : TraceStatesP (fun st => SpqrInitDirOK st.spqr) tr) :
    TraceStatesP (fun st => SpqrInitDirOK st.spqr) (m.next tr) :=
  traceStatesP_move_next (P := fun st => SpqrInitDirOK st.spqr)
    (fun _ _ _ _ _ _ _ pqr _ => spqrInitDirOK_spqrInit pqr .a2b)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hspqr => spqrInitDirOK_of_spqrRecv hspqr)
    (fun st coins _ _ _ hview => by
      unfold DY.Spqr.spqrSend at hview; dsimp only at hview
      rw [DY.BytesView.view?_pack_eq_none _ _] at hview; cases hview)
    (fun _ _ _ _ _ hst _ _ => hst)
    (fun _ _ _ _ _ _ _ hspqr => spqrInitDirOK_of_spqrRecv hspqr)
    (fun _ _ _ _ _ _ hspqr => spqrInitDirOK_of_spqrRecv hspqr)
    m tr htr

/-- Every `st` retrieved via `getLocalState p stateIdx` on `runTraceMoves r₀ ms` satisfies
`SpqrInitDirOK st.spqr`. -/
theorem spqrInitDirOK_of_getLocalState {r₀ : ProtocolSetup} {ms : List Move}
    {p : Participant} {stateIdx : Nat} {st : TRState}
    (hst : ((PersistentLocalState.getLocalState p stateIdx : Traceful TRState).run
      (runTraceMoves r₀ ms)).1 = some st) :
    SpqrInitDirOK st.spqr :=
  traceStatesP_of_getLocalState (traceStatesP_runTraceMoves traceStatesP_dir_move_next r₀ ms) hst

theorem gamma_spqrRecvState (interpretation : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (st msg : DY.Bytes) :
    gamma interpretation S g
        (({ st := st, msg := msg } : DY.Spqr.RecvState.SubF DY.Bytes).pack) =
      S.recvState (gamma interpretation S g st) (gamma interpretation S g msg) := by
  unfold gamma gamma'
  rw [DY.Bytes.rec_eq (concretizeSpqrRecvState S) (concretizeAll interpretation S g)]; rfl

theorem gamma_spqrRecvKey (interpretation : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (st msg : DY.Bytes) :
    gamma interpretation S g
        (({ st := st, msg := msg } : DY.Spqr.RecvKey.SubF DY.Bytes).pack) =
      spqrKeyBytes (S.recvKey (gamma interpretation S g st) (gamma interpretation S g msg)) := by
  unfold gamma gamma'
  rw [DY.Bytes.rec_eq (concretizeSpqrRecvKey S) (concretizeAll interpretation S g)]; rfl

theorem spqrRecv_step_gamma_state_and_key
    (interpretation : ExternInterpretation) (hceh : ExternCryptoLawsHold interpretation)
    (r₀ : ProtocolSetup) (S : OpaqueSymbolSemantics) (hS : S = compSemOf interpretation r₀)
    (g : Ghost) (ms₁ : List Move) (body : HwBytes) (st_in : TRState) (g_rw : RecvWireGhost)
    (t : DY.Bytes) (msg : TRSignalMsg) (m : SignalMessage)
    (newPqrState : HwBytes) (pqrKey : HKDF.Salt)
    (hpq_pre : g_rw.sess.state.pqRatchetState = gamma interpretation S g st_in.spqr)
    (ht_rep : t ∈ recvRepresentations interpretation r₀ S g ms₁ body)
    (hparse : parseTrSignalMsg t = some msg)
    (htry : SignalMessage.tryFrom protoSignalCodec body = .ok m)
    (hrecv_spqr : (spqrModelOf interpretation).recv
        g_rw.sess.state.pqRatchetState m.pqRatchet = .ok (newPqrState, pqrKey)) :
    gamma interpretation S g
        (({ st := st_in.spqr, msg := msg.pqRatchet } : DY.Spqr.RecvState.SubF DY.Bytes).pack) =
        newPqrState ∧
    gamma interpretation S g
        (({ st := st_in.spqr, msg := msg.pqRatchet } : DY.Spqr.RecvKey.SubF DY.Bytes).pack) =
        spqrKeyBytes (saltToBytes pqrKey) := by
  have hlen := Symbolic.Swarm.SHARED.HmacLen.hmacLen_of_ceh hceh
  obtain ⟨hst_of, hkey_of⟩ := spqrRecvOf_of_recv_ok interpretation hrecv_spqr
  have hpq_msg : gamma interpretation S g msg.pqRatchet = m.pqRatchet :=
    ((ht_rep.2.2.2 msg hparse).2.2.2 m htry).2.2.1
  rw [gamma_spqrRecvState, gamma_spqrRecvKey, ← hpq_pre, hpq_msg, hS]
  dsimp only [compSemOf, Symbolic.Swarm.SHARED.SpqrBytes.spqrRecvStateOf,
    Symbolic.Swarm.SHARED.SpqrBytes.spqrRecvKeyOf]
  rw [← Symbolic.Swarm.TRREF.MacFormBridge.spqrRecvStateOf_spqrSemOf_eq_spqrBytes
        interpretation hlen,
      ← Symbolic.Swarm.TRREF.MacFormBridge.spqrRecvKeyOf_spqrSemOf_eq_spqrBytes
        interpretation hlen,
      hst_of, hkey_of]
  exact ⟨rfl, rfl⟩

theorem spqrRecv_step_bridge_of_not_empty_pending
    (interpretation : ExternInterpretation) (hceh : ExternCryptoLawsHold interpretation)
    (r₀ : ProtocolSetup) (S : OpaqueSymbolSemantics) (hS : S = compSemOf interpretation r₀)
    (g : Ghost) (ms₁ : List Move) (p : Participant) (stateIdx : Nat) (recBytes body : HwBytes)
    (rec : RecordRec) (st st_in : TRState) (g_rw : RecvWireGhost)
    (t : DY.Bytes) (msg : TRSignalMsg) (m : SignalMessage)
    (newPqrState : HwBytes) (pqrKey : HKDF.Salt)
    (hst : ((PersistentLocalState.getLocalState p stateIdx : Traceful TRState).run
      (runTraceMoves r₀ ms₁)).1 = some st)
    (hrecBytes : recBytes = recordBytes rec) (hrel : StateRel interpretation S g st rec)
    (hspqr_eq : st_in.spqr = st.spqr)
    (hcanon_q : Pure.slots_RecordCanonical_Q Pure.slots_NonEmptyV1Q recBytes g_rw.sess)
    (ht_rep : t ∈ recvRepresentations interpretation r₀ S g ms₁ body)
    (hparse : parseTrSignalMsg t = some msg)
    (htry : SignalMessage.tryFrom protoSignalCodec body = .ok m)
    (hempty : DY.Spqr.spqrEmptyMsg msg.pqRatchet = false)
    (hrecv_spqr : (spqrModelOf interpretation).recv
        g_rw.sess.state.pqRatchetState m.pqRatchet = .ok (newPqrState, pqrKey)) :
    g_rw.sess.state.pqRatchetState = gamma interpretation S g st_in.spqr ∧
    SpqrRecvStepOut interpretation S g st_in msg newPqrState pqrKey := by
  obtain ⟨_, _, _, hpq_in, hpre_eq, _, _⟩ :=
    pqRatchetState_eq_gamma_pending interpretation S g recBytes rec st st_in g_rw
      hrecBytes hrel hcanon_q hspqr_eq
  obtain ⟨hgam_st, hgam_key⟩ :=
    spqrRecv_step_gamma_state_and_key interpretation hceh r₀ S hS g ms₁ body st_in g_rw
      t msg m newPqrState pqrKey hpq_in ht_rep hparse htry hrecv_spqr
  have hinit_in : SpqrInitDirOK st_in.spqr := hspqr_eq ▸ spqrInitDirOK_of_getLocalState hst
  obtain ⟨spqr', key, hstep⟩ := spqrRecv_zero_isSome_of_not_empty_of_initDir hempty hinit_in
  have hst' := DY.Spqr.spqrRecv_state st_in.spqr msg.pqRatchet 0 (spqr', key) hstep
  dsimp only at hst'
  exact ⟨hpq_in, ⟨hpre_eq, 0, spqr', key, hstep, hst' ▸ hgam_st, hgam_key⟩⟩

end Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep
