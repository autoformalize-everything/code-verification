/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.RoleSnapshots -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.GhostsPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.SpecLemmas.Refinement.Composed.ModelTraces -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.RecvWire.AcceptNewRecTieSeedShapePure

/-!
# Snapshot, Block-Visibility, and Receive-Chain Pinning Lemmas

Forwards `a2b_currentSnapshot_unique`, `a2b_currentSnapshot_unique_of_role`,
`a2b_invisible_vis_nil`, `a2b_block_vis`, and `a2b_recvChain_eq_of_gamma` from
`RecvWire.AcceptNewRecTieSeedShapePure`.
-/

public section

cref_hide_foreign_instances

set_option autoImplicit false

namespace Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep
open Symbolic.Swarm.CREF.TR hiding runMoves_append runTrace_append runTrace_snoc runVis_append runVis_snoc

cref_open
open DY DY.Libsignal DY.Libsignal.TripleRatchet
open CryptoProofLib.Refinement (ExternInterpretation)
open Symbolic.Swarm.CREF Symbolic.Swarm.CREF.CliPure Symbolic.Swarm.CREF.CliPure.TR

/-- Two current snapshots of `p` with the same `initiator` flag occur at the same trace index. -/
theorem a2b_currentSnapshot_unique {tr : ExecTrace} {p : Participant} {i j : Nat}
    {st₁ st₂ : TRState}
    (h₁ : ((PersistentLocalState.getLocalState p i : Traceful TRState).run tr).1 = some st₁)
    (h₂ : ((PersistentLocalState.getLocalState p j : Traceful TRState).run tr).1 = some st₂)
    (hc₁ : isCurrentSnapshot tr i = true) (hc₂ : isCurrentSnapshot tr j = true)
    (hinit : st₁.initiator = st₂.initiator) : i = j :=
  Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepTiePure.a2b_currentSnapshot_unique h₁ h₂ hc₁ hc₂ hinit

/-- Under `RoleSnapshots`, two current snapshots of `p` occur at the same trace index. -/
theorem a2b_currentSnapshot_unique_of_role {r : ProtocolSetup} {tr : ExecTrace} {p : Participant}
    {i j : Nat} {st₁ st₂ : TRState} (hrole : RoleSnapshots r tr)
    (h₁ : ((PersistentLocalState.getLocalState p i : Traceful TRState).run tr).1 = some st₁)
    (h₂ : ((PersistentLocalState.getLocalState p j : Traceful TRState).run tr).1 = some st₂)
    (hc₁ : isCurrentSnapshot tr i = true) (hc₂ : isCurrentSnapshot tr j = true) : i = j :=
  Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepTiePure.a2b_currentSnapshot_unique_of_role
    hrole h₁ h₂ hc₁ hc₂

theorem a2b_invisible_vis_nil :
    ∀ (δ : List Move) (tr : ExecTrace), MovesFrom InvisibleNoEffect tr δ → (runMoves δ tr).2 = [] :=
  Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepTiePure.a2b_invisible_vis_nil

/-- A move `m` framed by `InvisibleNoEffect` prefixes and suffixes accounts for the entire
visible event list of an `XplBlock`. -/
theorem a2b_block_vis {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {g : Ghost}
    {ms₀ pre post : List Move} {m : Move} {acc blk : List MachineEvent}
    (hB : XplBlock interpretation r S who g ms₀ (pre ++ m :: post) acc blk)
    (hpre : MovesFrom InvisibleNoEffect (runTraceMoves r ms₀) pre)
    (hpost : MovesFrom InvisibleNoEffect (m.next (runMoves pre (runTraceMoves r ms₀)).1) post) :
    List.Forall₂ (EventMatchesEntry interpretation r S g) blk (m.vis (runTraceMoves r (ms₀ ++ pre))) :=
  Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepTiePure.a2b_block_vis hB hpre hpost

/-- Under `StateRel` with duplicate-free receiver ratchet keys in `rec`, two chains in `st.recv`
whose ratchet keys concretize to the same bytes are equal. -/
theorem a2b_recvChain_eq_of_gamma {interpretation : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {st : TRState} {rec : RecordRec} (hrel : StateRel interpretation S g st rec)
    (hnd : (rec.current.receiverChains.map ChainRec.senderRatchetKey).Nodup)
    {c₁ c₂ : RecvChain} (h₁ : c₁ ∈ st.recv) (h₂ : c₂ ∈ st.recv)
    (hγ : gamma interpretation S g c₁.ratchetKey = gamma interpretation S g c₂.ratchetKey) :
    c₁ = c₂ :=
  Symbolic.Swarm.CREF.CliPureRcv.TR.RecvDecStepTiePure.a2b_recvChain_eq_of_gamma hrel hnd h₁ h₂ hγ

end Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep
