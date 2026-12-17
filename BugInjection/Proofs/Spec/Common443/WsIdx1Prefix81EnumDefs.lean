/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Common443.WsIdx1PrefDefs

@[expose] public section
set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.Common443.WsIdx1Prefix81EnumDefs

open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (MachineEvent)
open DY DY.Libsignal.Composed DY.Libsignal.Composed.Refinement
open Symbolic.BugInjection Symbolic.BugInjection.Disproofs.Hyp.FrozenSSC.Interp0
open Symbolic.BugInjection.Witnesses.Cheval26WeakStateIdx1
open Symbolic.BugInjection.Proofs.Common443.Census443Defs
open Symbolic.BugInjection.Proofs.Common443.WsIdx1CensusDefs
open Symbolic.BugInjection.Proofs.Common443.WsIdx1PrefDefs

abbrev serAlice (r : Records) (st : DY.Libsignal.TripleRatchet.TRState) :
    DY.Bytes :=
  Comparse.serialize
    (⟨r.alice, st⟩ :
      DY.PersistentLocalState.LocalState DY.Libsignal.TripleRatchet.TRState)

abbrev serBob (r : Records) (st : DY.Libsignal.TripleRatchet.TRState) :
    DY.Bytes :=
  Comparse.serialize
    (⟨r.bob, st⟩ :
      DY.PersistentLocalState.LocalState DY.Libsignal.TripleRatchet.TRState)

def bobRng41Bytes : HwBytes :=
  match ((Witnesses.Cheval26WeakStateIdx1.trace)[41]? : Option MachineEvent) with
  | some (.rng b) => b
  | _ => []

def bobSt81 (r : Records) (o₁ : DY.Libsignal.PQXDH.AliceHandshakeOut)
    (tr_bob : ExecTrace) (rt₂ spqr₂' : DY.Bytes) (ctr₂ : UInt32) :
    DY.Libsignal.TripleRatchet.TRState :=
  let (rk1, ck1) :=
    DY.Libsignal.TripleRatchet.createChain o₁.keys.rk rt₂ (setupSecret r 2)
  let (rk2, cks) :=
    DY.Libsignal.TripleRatchet.createChain rk1 rt₂ (randTerm tr_bob.length 32)
  let ckNext :=
    (DY.Libsignal.TripleRatchet.kdfCk
      (DY.Libsignal.TripleRatchet.chainKeyAt ck1 ctr₂.toNat)).1
  { peer := r.alice
    myIk := DY.Libsignal.PQXDH.serializedIk (setupPublic r 2)
    peerIk := DY.Libsignal.PQXDH.serializedIk (setupPublic r 0)
    rk := rk2
    dhs := randTerm tr_bob.length 32
    cks := cks
    ns := 0
    pn := 0
    sid := DY.Concat.concat (DY.X25519.x25519Key rt₂) o₁.keys.rk
    initiator := false
    rIdx := 2
    recv := [{ ratchetKey := rt₂, chainKey := ckNext, index := ctr₂ + 1, rIdx := 2 }]
    spqr := spqr₂' }

end Symbolic.BugInjection.Proofs.Common443.WsIdx1Prefix81EnumDefs
