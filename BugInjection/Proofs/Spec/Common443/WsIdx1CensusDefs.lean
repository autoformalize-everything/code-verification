/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.LegacyFromInit.Statement
public import BugInjection.Proofs.Spec.Common.CompFitsPin
public import BugInjection.Proofs.Spec.Fixtures.Cheval26WeakStateIdx1
public import BugInjection.Proofs.Spec.Common443.Census443Defs

@[expose] public section
set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.Common443.WsIdx1CensusDefs

open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (MachineEvent)
open DY DY.Libsignal.Composed DY.Libsignal.Composed.Refinement Symbolic.BugInjection
open Symbolic.BugInjection.Witnesses.Cheval26WeakStateIdx1
open Symbolic.BugInjection.Proofs.Common443.Census443Defs

abbrev wsIdx1Trace : List MachineEvent := Witnesses.Cheval26WeakStateIdx1.trace

def recvAt (n : Nat) : HwBytes :=
  match ((Witnesses.Cheval26WeakStateIdx1.trace)[n]? : Option MachineEvent) with
  | some (.recv b) => b
  | _ => []

def ptAt (n : Nat) : HwBytes :=
  match ((Witnesses.Cheval26WeakStateIdx1.trace)[n]? : Option MachineEvent) with
  | some (.pt b) => b
  | _ => []

def sendAt (n : Nat) : HwBytes :=
  match ((Witnesses.Cheval26WeakStateIdx1.trace)[n]? : Option MachineEvent) with
  | some (.send b) => b
  | _ => []

abbrev wire3Idx1Bytes : HwBytes := recvAt 40
abbrev wire6Idx1Bytes : HwBytes := recvAt 81

def x40Idx1 (r : Records) (tr₁ tr₂ tr₃ : ExecTrace) (cl₁ cl₂ : Nat) : PreKeyRep :=
  let o₁ := iniAliceOut tr₁ (setupSecret r 0) (setupPublic r 2)
    (setupPublic r 4) (setupPublic r 6) none
  let stA₁' := encSt tr₂ (iniAliceStartState tr₁ r.bob o₁) cl₁
  ⟨o₁.ek, o₁.ct, encOut tr₃ stA₁' cl₂ (tr₃.length + 2)⟩

def x81Idx1 (r : Records) (tr₁ tr₂ tr₄ : ExecTrace) (cl₁ : Nat) : PreKeyRep :=
  let o₁ := iniAliceOut tr₁ (setupSecret r 0) (setupPublic r 2)
    (setupPublic r 4) (setupPublic r 6) none
  let stA₁ := iniAliceStartState tr₁ r.bob o₁
  let o₂ := iniAliceOut tr₄ (setupSecret r 0) (setupPublic r 2)
    (setupPublic r 4) (setupPublic r 6) none
  ⟨o₂.ek, o₂.ct, encOut tr₂ stA₁ cl₁ (tr₂.length + 2)⟩

def hexDigit (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat else c.toLower.toNat - 'a'.toNat + 10

def ek1PubKey : HwBytes :=
  hexBytes.go hexDigit
    ['8', 'f', '0', '7', '7', 'b', '9', '9', 'c', 'f', '1', '8', '8', '2', '1', 'e',
     'e', '2', 'a', 'e', '9', '6', '5', 'c', '8', '1', 'e', '4', '8', '9', 'c', '1',
     '7', 'b', 'e', '9', '2', 'f', '1', 'e', 'e', '6', '9', '8', '2', '4', '6', '8',
     '8', '5', '2', 'd', 'a', 'a', '2', '5', 'f', '2', 'd', '0', '7', '6', '3', '8']

def ek2PubKey : HwBytes :=
  hexBytes.go hexDigit
    ['9', '7', 'a', '8', '5', 'f', 'f', 'b', '6', 'd', '6', '2', 'c', 'c', '5', 'f',
     '2', '1', 'b', '0', 'a', '4', '8', '1', '8', '0', '1', '2', '2', '4', '9', 'f',
     'c', '4', '6', 'f', 'c', 'b', '2', '5', 'e', 'e', '2', 'd', '1', '8', '9', '6',
     'e', 'c', 'c', 'c', '2', 'e', '3', '5', 'f', '5', '3', '3', '1', '9', '1', '9']

def cliCoins2Fast : HwBytes :=
  hexBytes.go hexDigit
    ['6', '7', '6', '9', 'f', '5', 'a', '2', '6', 'b', '9', '7', '2', 'f', 'f', 'c',
     'b', '5', 'e', 'c', 'b', 'c', 'd', 'b', '5', 'c', 'b', '2', '5', '7', '7', '3',
     'b', 'c', '2', 'f', '2', 'b', 'a', 'd', '9', '3', 'f', '9', '0', 'a', 'c', '9',
     '5', 'a', '0', '8', '3', '7', 'b', '8', '3', '1', 'd', 'b', 'c', '2', '2', 'b',
     'f', 'd', '0', '8', '6', 'e', 'b', '7', '3', '1', 'e', '0', '6', '5', '6', '9',
     '7', '7', 'e', '4', '8', '1', '5', '9', 'f', '2', '7', '3', '3', '5', '9', 'c',
     'b', '6', '5', '2', '1', '8', '7', '0', 'f', '8', '2', '7', '0', 'd', '3', '1',
     'c', '7', 'e', '8', 'f', 'c', '0', 'a', 'd', '6', 'c', '7', '2', 'a', '2', '7']

def seg38SplitSrc : List MachineEvent :=
  [.pt (ptAt 38), .rng cliCoins2Fast, .send (sendAt 39)]

end Symbolic.BugInjection.Proofs.Common443.WsIdx1CensusDefs
