/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Mutants.Synthetic.Bug09.Witness
public import BugInjection.Proofs.Spec.SyntheticImplicitRejectMac.Defs

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.Defs

open CryptoProofLib.Refinement (ExternInterpretation)
open DY
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (MachineEvent CliEvent RunEvent)
open DY.Libsignal.Composed DY.Libsignal.Composed.Refinement DY.Libsignal.Composed.Refinement.Cli
open Symbolic.Proofs.Swarm.UA.Defs
open Symbolic.BugInjection
open Symbolic.BugInjection.Synthetic
open Symbolic.BugInjection.Disproofs.Hyp.FrozenSSC.Interp0
open Symbolic.BugInjection.Proofs.Common443
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge
  (evInit evSend rngMsg39 rngMsg39_eq_hex)

export Symbolic.BugInjection.Proofs.SyntheticImplicitRejectMac.Defs
  (drop_sub_eight_append gamma_computeMac_length parseTrSignalMsg_gamma_drop8)

def macZbk8 : HwBytes :=
  [0xfe#8, 0x52#8, 0x0a#8, 0x62#8, 0x82#8, 0x58#8, 0xd2#8, 0x5a#8]

def ctZbk16 : HwBytes :=
  [0x95#8, 0x0e#8, 0x0a#8, 0x35#8, 0x2b#8, 0x10#8, 0x2b#8, 0xba#8,
   0xbf#8, 0xd4#8, 0x95#8, 0x96#8, 0xe8#8, 0x25#8, 0x84#8, 0x58#8]

def addrZbk36 : HwBytes :=
  [0x00#8, 0x8a#8, 0x6f#8, 0x1c#8, 0x2e#8, 0x3b#8, 0x4d#8, 0x4e#8,
   0x5f#8, 0x9a#8, 0x0b#8, 0x1c#8, 0x2d#8, 0x3e#8, 0x4f#8, 0x5a#8,
   0x6b#8, 0x01#8, 0x00#8, 0x5d#8, 0x3e#8, 0x2f#8, 0x10#8, 0x7a#8,
   0x8b#8, 0x4c#8, 0x9d#8, 0x8e#8, 0x0f#8, 0xa1#8, 0xb2#8, 0xc3#8,
   0xd4#8, 0xe5#8, 0xf6#8, 0x01#8]

def forgedPt9 : HwBytes := hexBytes "666f72676564212121"

def msg38_zbk : HwBytes :=
  match (Witnesses.ZeroBaseKeyPqxdhCli.trace[2]? : Option CliEvent) with
  | some (.run ev) => ev.input
  | _ => []

section FastZbkWire

attribute [local irreducible] Symbolic.BugInjection.hexBytes

local elab "chars_of_hex_zbk" id:ident : term => do
  let e := Lean.mkConst (← Lean.resolveGlobalConstNoOverload id)
  let eWhnf ← Lean.Meta.whnf e
  let args := eWhnf.getAppArgs
  let sLit ← Lean.Meta.whnf args[0]!
  match sLit with
  | .lit (.strVal s) => return Lean.toExpr s.toList
  | _ => throwError "not strVal: {sLit}"

local elab "str_of_hex_zbk" id:ident : term => do
  let e := Lean.mkConst (← Lean.resolveGlobalConstNoOverload id)
  let eWhnf ← Lean.Meta.whnf e
  let args := eWhnf.getAppArgs
  let sLit ← Lean.Meta.whnf args[0]!
  return sLit

def msg38ZbkChars : List Char := chars_of_hex_zbk msg38_zbk

theorem msg38_zbk_head_eq : msg38_zbk = hexBytes (str_of_hex_zbk msg38_zbk) := rfl

theorem msg38_zbk_str_eq : (str_of_hex_zbk msg38_zbk) = String.ofList msg38ZbkChars := rfl

def msg38ZbkFast : HwBytes := hexBytes.go CompRPlantWire.hexDigit msg38ZbkChars

end FastZbkWire

theorem msg38_zbk_eq_fast : msg38_zbk = msg38ZbkFast := by
  change msg38_zbk = hexBytes.go CompRPlantWire.hexDigit msg38ZbkChars
  rw [msg38_zbk_head_eq, msg38_zbk_str_eq, CompRPlantWire.hexBytes_ofList]

attribute [local irreducible] Symbolic.BugInjection.hexBytes

def evRecvZbk : RunEvent :=
  { party := "bob"
    cmd := .recv ⟨"8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b", 1⟩
    input := msg38_zbk
    coins := rngMsg39
    exit := some (0, forgedPt9) }

def cliEventsZbk : List CliEvent := [.run evInit, .run evSend, .run evRecvZbk]

theorem cliEventsZbk_eq : cliEventsZbk = Witnesses.ZeroBaseKeyPqxdhCli.trace := by
  unfold cliEventsZbk evInit evSend evRecvZbk msg38_zbk forgedPt9
    Symbolic.BugInjection.Proofs.Common443.CliCoinSplitClose.cliCoins0
    Witnesses.ZeroBaseKeyPqxdhCli.trace
  dsimp only [List.getElem?_cons_succ, List.getElem?_cons_zero]
  rw [CompRX0SS38.bunBytes_eq_hex, CompRX0SS38.ptB_eq_hex, CompRX0SS38.cB_eq_hex,
    CompRX0SS38.sentWireBytes_eq_hex, rngMsg39_eq_hex,
    Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge.nil_eq_hexBytes]

theorem compFits_hb_of_zbk {i : ExternInterpretation} {r : Records}
    (h : SetupMatches Witnesses.ZeroBaseKeyPqxdhCli.setup i r) :
    SetupMatches Witnesses.Cheval26SmallSubgroupHighBitComp.setup i r := by
  simpa [SetupMatches, Witnesses.ZeroBaseKeyPqxdhCli.setup,
    Witnesses.Cheval26SmallSubgroupHighBitComp.setup,
    Witnesses.Cheval26SmallSubgroupHighBitCli.setup] using h

theorem compFitsPinned_hb_of_zbk {i : ExternInterpretation} {r : Records}
    (h : compFitsPinned Witnesses.ZeroBaseKeyPqxdhCli.setup i r) :
    compFitsPinned Witnesses.Cheval26SmallSubgroupHighBitComp.setup i r :=
  ⟨compFits_hb_of_zbk h.1, h.2⟩

theorem rowDigests_take8_ne_macZbk8 :
    ∀ d ∈ CompRI0TermInj.rowDigests, d.take 8 ≠ macZbk8 := by
  decide +kernel

theorem compTag4_ne_macZbk4 : compTag4 ≠ macZbk8.take 4 := by decide

theorem gamma_computeMac_ne_macZbk8 (S : Sem) (g : Ghost) (mk peerIk myIk wire : DY.Bytes) :
    gamma compI0 S g (DY.Libsignal.TripleRatchet.computeMac mk peerIk myIk wire) ≠ macZbk8 :=
  SyntheticImplicitRejectMac.Defs.gamma_computeMac_ne
    compTag4_ne_macZbk4 rowDigests_take8_ne_macZbk8 S g mk peerIk myIk wire

private theorem msg38ZbkFast_props :
    msg38ZbkFast.head? ≠ some DY.Libsignal.TripleRatchet.Refinement.wireWhisperTag ∧
    (parsePreKeyWire msg38ZbkFast).isSome = true ∧
    (parsePreKeyWire msg38ZbkFast).map (fun p => p.message.drop (p.message.length - 8)) =
      some macZbk8 ∧
    (parsePreKeyWire msg38ZbkFast).map (fun p => p.preKeyId) = some none := by
  decide +kernel

theorem msg38_zbk_props :
    msg38_zbk.head? ≠ some DY.Libsignal.TripleRatchet.Refinement.wireWhisperTag ∧
    (parsePreKeyWire msg38_zbk).isSome = true ∧
    (parsePreKeyWire msg38_zbk).map (fun p => p.message.drop (p.message.length - 8)) =
      some macZbk8 ∧
    (parsePreKeyWire msg38_zbk).map (fun p => p.preKeyId) = some none := by
  rw [msg38_zbk_eq_fast]
  exact msg38ZbkFast_props

theorem not_matchedPrefix_zbk_tail {r : Records} {S : Sem} {g : Ghost}
    {ms : List Move} {b0 b1 rest : List MachineEvent}
    {bun pt sw : HwBytes} {rs0 : List MachineEvent} {tail1 : List MachineEvent}
    (hb0 : b0 = .recv bun :: rs0) (hrs0 : ∀ e ∈ rs0, eventKind e = .rng)
    (hb1 : b1 = .pt pt :: tail1) (htail1 : ∀ e ∈ tail1, eventKind e = .rng ∨ eventKind e = .send)
    (hrest_ne : ∀ e ∈ rest, eventKind e ≠ .recv ∧ eventKind e ≠ .pt ∧ eventKind e ≠ .leak)
    (hacc : ∃ e ∈ rest, eventKind e = .accept)
    (hnoleak : ∀ e ∈ (b0 ++ b1) ++ (.recv msg38_zbk :: rest), eventKind e ≠ .leak)
    (hmp : Symbolic.Swarm.CREF.MatchedPrefix compI0 r S g ms
      ((b0 ++ b1) ++ (.recv msg38_zbk :: rest))) : False :=
  let _ := sw
  let ⟨hhead_ne, hq_some, hmac_z, _⟩ := msg38_zbk_props
  SyntheticImplicitRejectMac.Defs.not_matchedPrefix_badMac_tail_gen
    (gamma_computeMac_ne_macZbk8 S g)
    hb0 hrs0 hb1 htail1 hhead_ne hq_some hmac_z hrest_ne hacc hnoleak hmp

end Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.Defs
