/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Tests.CliNonvacuity.SessionCollisionsAux -- proof-setup: allow-public-import
public import Symbolic.Proofs.Tests.CliNonvacuity.RecvNoCollision -- proof-setup: allow-public-import
import all DY.Bytes.Basic
import all DY.ALaCarte.Basic
import all DY.ALaCarte.Ordering
import all DY.Misc.Instances
import all Comparse.Basic
import all Comparse.Formats.Basic
import all Comparse.Formats.Derived
import all DY.Comparse
import all DY.Trace.Basic
import all DY.Trace.Monad
import all DY.Trace.Manipulation
import all DY.Actions.Network
import all DY.Actions.PersistentLocalState
import all DY.Actions.PersistentGlobalState
import all DY.Actions.ProtocolEvent
import all DY.Actions.Random
import all Init.Data.Array.Attach
import Symbolic.Proofs.Tests.CliNonvacuity.Table.Checkers
import Symbolic.Proofs.Tests.CliNonvacuity.Table.Cli

/-!
# Multi-Turn Session Collision Refutations (Calls 3, 4, 6, 8)

Discharges all session-start, byte-chain reselection, and receiver whisper collision checks
(`not_bobStartCollides_call3`, `noBobStartCollision_call4`, `bobDoneBaseKey_call4`,
`noReselectCollision_call{4,6,8}`, `noRecvCollision_call{4,6,8}`) from the pre-certified
`Table.Cli.cliTable` and `cliGamma`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Tests.CliNonvacuity.SessionCollisionsRecv4

set_option maxRecDepth 200000

open scoped DY.Libsignal.Composed
open DY
open DY.PQKem (kemDecap kemRejKey)
open DY.Spqr (spqrRecv spqrInit)
open DY.Libsignal.PQXDH (agree errToOption pqxdhKdf pqxdhIkm serializedIk)
open DY.Libsignal.PQXDH.Refinement (wirePrekeyTag)
open DY.Libsignal.TripleRatchet (TRSignalMsg RecvChain createChain consumeMessageKey skippedSeeds spqrB2A)
open DY.Libsignal.Composed.Refinement
  (setupPublic setupSecret runTrace honestSaltsOf PreKeyFields PreKeyRep
   parsePreKeyWire preKeySpqrIndex bobDoneBaseKeys availableStates ownKeys
   bobTrials whisperTrials trialTerms BobSessionStartCollidesOrImplicitRejectsOn gamma)
open DY.Libsignal.Composed.Refinement.ProtocolSetup
  (ikAPubTerm ikBPubTerm ikBSecTerm spkSecTerm pqskSecTerm)
open Symbolic.Proofs.Tests.Refinement.Cli.NonVacuityHelpers
  (decide_nvVec3168_self decide_nvEk1152_self decide_nvDk2400_self
   decide_nvEk1152_nvDk2400 decide_nvDk2400_nvEk1152)
open Symbolic.Proofs.Tests.CliNonvacuity.Witness (myInterp)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
  (trStateProxyRoots macTerms r0Comp r0_eq_comp S0Comp S0_eq_comp myGhostComp myGhost_eq_comp)
open Symbolic.Proofs.Tests.CliNonvacuity.RecvNoCollision
  (extractMacSeed? noBobStartCollisionBool noReselectCollisionBool noRecvCollisionBool
   not_bobSessionStartCollidesOrImplicitRejectsOn_check)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDefs (r0 S0 myGhost msExposed)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionCliModel04 (pkMsg0 pkMsg1)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionStepsAux
  (msPre3 msPre4 msPre6 msPre8 trAt visAt saltsAt runTrace_take_eq honestSalts_take_eq)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionSteps
  (msg0Sig msg1Term msg1Sig msgReply0Term msg2Term x3Rep x4Rep parse_msg0Term parse_msg1Term
   parse_msgReply0Term parse_msg2Term kemDecap_eq_fast symDec_eq_fast ite_sessionInfo_eq_fast
   ite_bytes_composed_eq_fast ite_bytes_tr_eq_fast)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionCollisionsAux
  (decide_bytes_composed_eq_fast decide_bytes_tr_eq_fast decide_bytes_pq_eq_fast
   setupPublic_r0Comp_0 setupPublic_r0Comp_2
   setupSecret_r0Comp_1 setupSecret_r0Comp_2 setupSecret_r0Comp_4
   saltsAt_3_eq saltsAt_4_eq saltsAt_6_eq saltsAt_10_eq
   sendTerms_visAt_3 sendTerms_visAt_4 sendTerms_visAt_6 sendTerms_visAt_10
   plaintextTerms_visAt_3 plaintextTerms_visAt_4 plaintextTerms_visAt_6 plaintextTerms_visAt_10
   pqSecretsList storedStates_trAt_3 storedStates_trAt_4 storedStates_trAt_6 storedStates_trAt_10
   storedSecrets_trAt_3 storedSecrets_trAt_4 storedSecrets_trAt_6 storedSecrets_trAt_10
   bobDoneBaseKeys_trAt_4 storedRatchetKeysNoSkipped
   storedRatchetKeys_trAt_4 storedRatchetKeys_trAt_6 storedRatchetKeys_trAt_10
   whisperTrialsNoSkipped whisperTrials_trAt_4 whisperTrials_trAt_6 whisperTrials_trAt_10)
open Symbolic.Proofs.Tests.CliNonvacuity.Table.Checkers
  (noMemoCollisionHsTableBool noMemoCollisionTableBool noMacForgeryTableBool
   noBobStartCollisionBool_of_table noReselectCollisionTableBool
   noReselectCollisionBool_of_table noRecvCollisionBool_of_table)
open Symbolic.Proofs.Tests.CliNonvacuity.Table.Cli
  (cliTable cliTable_sound cliGamma gamma_comp_eq_cliGamma)

-- Keep `cliGamma`, `cliTable`, `cliIdTree`, and `tableGamma` OUT of `dsimp`/`unfold`.
local macro "close_eval_table" : tactic =>
  `(tactic| (
    try simp (config := { zeta := false }) only [gamma_comp_eq_cliGamma]
    try unfold trialTerms
    try dsimp (config := { zeta := false }) only [
      noMemoCollisionTableBool, noMemoCollisionHsTableBool, noMacForgeryTableBool,
      noReselectCollisionTableBool,
      trStateProxyRoots, pqSecretsList, macTerms, extractMacSeed?, ownKeys,
      DY.Libsignal.TripleRatchet.recvChainFor, DY.Libsignal.TripleRatchet.findRecvChain,
      DY.Spqr.spqrRecv, DY.Spqr.spqrEmptyMsg, DY.Spqr.spqrParamsDir?,
      List.contains, List.elem, BEq.beq, instBEqOfDecidableEq]
    try simp (config := { zeta := false }) only [
      kemDecap_eq_fast, symDec_eq_fast,
      ite_sessionInfo_eq_fast, ite_bytes_composed_eq_fast, ite_bytes_tr_eq_fast,
      decide_bytes_composed_eq_fast, decide_bytes_tr_eq_fast, decide_bytes_pq_eq_fast,
      decide_nvVec3168_self, decide_nvEk1152_self, decide_nvDk2400_self,
      decide_nvEk1152_nvDk2400, decide_nvDk2400_nvEk1152]
    decide +kernel))

private theorem bobTrials_r0Comp_or_nil (tr : ExecTrace) {p : PreKeyFields}
    (xRep : PreKeyRep) (sig : TRSignalMsg) (hp_id : p.preKeyId = none) :
    bobTrials r0Comp tr p xRep sig = [] ∨
    bobTrials r0Comp tr p xRep sig =
      (let pqsk := setupSecret r0Comp 4
       let ss := (errToOption (kemDecap pqsk xRep.ct)).getD (kemRejKey pqsk xRep.ct)
       let keys := pqxdhKdf (pqxdhIkm (agree (setupPublic r0Comp 0) (setupSecret r0Comp 2))
         (agree xRep.ek (setupSecret r0Comp 1)) (agree xRep.ek (setupSecret r0Comp 2)) none ss)
       let c : RecvChain := RecvChain.mk sig.ratchetKey
         (createChain keys.rk sig.ratchetKey (setupSecret r0Comp 2)).2 0 2
       let peerIk := serializedIk (setupPublic r0Comp 0)
       let myIk := serializedIk (setupPublic r0Comp 2)
       match consumeMessageKey c sig.counter with
       | none => [{ peerIk, myIk, extra := [keys.rk, keys.ck, keys.pqr, c.chainKey], ownSalts := [], seed? := none }]
       | some (seed, c') =>
         let own := ((spqrRecv (spqrInit keys.pqr spqrB2A) sig.pqRatchet (preKeySpqrIndex p)).map (·.2)).toList
         [{ peerIk, myIk, extra := [keys.rk, keys.ck, keys.pqr, c.chainKey, c'.chainKey] ++ skippedSeeds c sig.counter,
            ownSalts := own, seed? := some seed }]) := by
  unfold bobTrials ikAPubTerm ikBPubTerm ikBSecTerm spkSecTerm pqskSecTerm
  rw [hp_id]; dsimp only; split <;> [exact .inl rfl; exact .inr rfl]

private theorem of_parse_map {α β : Type} {o : Option α} {a : α} {f : α → β} {b : β}
    (h : o = some a) (hm : o.map f = some b) : f a = b := by rw [h] at hm; exact Option.some.inj hm

private theorem noBobStart_table_call {k : Nat} {ms : List DY.Libsignal.Composed.Refinement.Step}
    {p : PreKeyFields} {xRep : PreKeyRep} {sig : TRSignalMsg}
    (hms : ms = msExposed.take k) (hparse : DY.Libsignal.TripleRatchet.parseTrSignalMsg xRep.msg = some sig)
    (hmemo : noMemoCollisionTableBool cliTable cliGamma r0Comp (trAt k) (visAt k)
      ([xRep.ek, xRep.ct, xRep.msg] ++ (bobTrials r0Comp (trAt k) p xRep sig).flatMap (trialTerms (saltsAt k) sig)) [] = true)
    (hmac : noMacForgeryTableBool cliGamma (saltsAt k) sig (bobTrials r0Comp (trAt k) p xRep sig) = true) :
    noBobStartCollisionBool myInterp r0 S0 myGhost (runTrace r0 ms) (visAt k) (honestSaltsOf r0 ms) p xRep = true := by
  rw [hms, runTrace_take_eq k, honestSalts_take_eq k, r0_eq_comp, S0_eq_comp, myGhost_eq_comp]
  exact noBobStartCollisionBool_of_table cliTable_sound gamma_comp_eq_cliGamma rfl rfl rfl hparse hmemo hmac

local macro "close_bobStart" k:num "," idx:num "," xRep:ident "," sig:ident "," p:ident "," hp:ident ","
    hSt:term "," hSec:term "," hSnd:term "," hPt:term "," hSlt:term : tactic =>
  `(tactic| (
    have hp_id : ($p).preKeyId = none := of_parse_map $hp (by decide +kernel)
    have hp_idx : preKeySpqrIndex $p = $idx := of_parse_map $hp (by decide +kernel)
    have hSt_ := $hSt; have hSec_ := $hSec; have hSnd_ := $hSnd; have hPt_ := $hPt; have hSlt_ := $hSlt
    refine noBobStart_table_call (k := $k) rfl (by first | exact parse_msg0Term | exact parse_msg1Term) ?_ ?_
    · rcases bobTrials_r0Comp_or_nil (trAt $k) $xRep $sig hp_id with h | h <;> rw [h] <;>
        (simp (config := { zeta := false }) only [noMemoCollisionTableBool, hp_idx, setupPublic_r0Comp_0,
          setupPublic_r0Comp_2, setupSecret_r0Comp_1, setupSecret_r0Comp_2, setupSecret_r0Comp_4]
         rw [hSt_, hSec_, hSnd_, hPt_, hSlt_]; close_eval_table)
    · rcases bobTrials_r0Comp_or_nil (trAt $k) $xRep $sig hp_id with h | h <;> rw [h]
      · decide +kernel
      · simp (config := { zeta := false }) only [hp_idx, setupPublic_r0Comp_0, setupPublic_r0Comp_2,
          setupSecret_r0Comp_1, setupSecret_r0Comp_2, setupSecret_r0Comp_4]
        rw [hSlt_]; close_eval_table))

theorem not_bobStartCollides_call3 {p : PreKeyFields}
    (hp : parsePreKeyWire (wirePrekeyTag :: pkMsg0.bytes) = some p) :
    ¬ BobSessionStartCollidesOrImplicitRejectsOn myInterp r0 S0 myGhost
        (runTrace r0 msPre3) (visAt 3) (honestSaltsOf r0 msPre3) p x3Rep :=
  not_bobSessionStartCollidesOrImplicitRejectsOn_check (withOpk := false) (by
    close_bobStart 3, 1, x3Rep, msg0Sig, p, hp, storedStates_trAt_3, storedSecrets_trAt_3, sendTerms_visAt_3, plaintextTerms_visAt_3, saltsAt_3_eq)

theorem noBobStartCollision_call4 {p : PreKeyFields}
    (hp : parsePreKeyWire (wirePrekeyTag :: pkMsg1.bytes) = some p) :
    noBobStartCollisionBool myInterp r0 S0 myGhost (runTrace r0 msPre4) (visAt 4) (honestSaltsOf r0 msPre4) p x4Rep = true := by
  close_bobStart 4, 2, x4Rep, msg1Sig, p, hp, storedStates_trAt_4, storedSecrets_trAt_4, sendTerms_visAt_4, plaintextTerms_visAt_4, saltsAt_4_eq

theorem bobDoneBaseKey_call4 : ((bobDoneBaseKeys (runTrace r0 msPre4)).any fun ek =>
      gamma myInterp S0 myGhost ek == gamma myInterp S0 myGhost x4Rep.ek) = true := by
  rw [show msPre4 = msExposed.take 4 from rfl, runTrace_take_eq 4, bobDoneBaseKeys_trAt_4]; simp

private theorem noReselect_table_call {k : Nat} {ms : List DY.Libsignal.Composed.Refinement.Step}
    {t : DY.Bytes} {sig : TRSignalMsg} (hms : ms = msExposed.take k)
    (hparse : DY.Libsignal.TripleRatchet.parseTrSignalMsg t = some sig)
    (ht : noReselectCollisionTableBool cliGamma r0Comp (trAt k) sig = true) :
    noReselectCollisionBool myInterp r0 S0 myGhost (runTrace r0 ms) t = true := by
  rw [hms, runTrace_take_eq k, r0_eq_comp, S0_eq_comp, myGhost_eq_comp]
  exact noReselectCollisionBool_of_table gamma_comp_eq_cliGamma rfl hparse ht

local macro "close_reselect" hRk:term "," hSt:term : tactic =>
  `(tactic| (
    have hRk_ := $hRk; have hSt_ := $hSt
    dsimp (config := { zeta := false }) only [noReselectCollisionTableBool]
    rw [hRk_]
    dsimp (config := { zeta := false }) only [storedRatchetKeysNoSkipped, availableStates]
    rw [hSt_]; close_eval_table))

theorem noReselectCollision_call4 : noReselectCollisionBool myInterp r0 S0 myGhost (runTrace r0 msPre4) msg1Term = true :=
  noReselect_table_call (k := 4) rfl parse_msg1Term (by close_reselect storedRatchetKeys_trAt_4, storedStates_trAt_4)

theorem noReselectCollision_call6 : noReselectCollisionBool myInterp r0 S0 myGhost (runTrace r0 msPre6) msgReply0Term = true :=
  noReselect_table_call (k := 6) rfl parse_msgReply0Term (by close_reselect storedRatchetKeys_trAt_6, storedStates_trAt_6)

theorem noReselectCollision_call8 : noReselectCollisionBool myInterp r0 S0 myGhost (runTrace r0 msPre8) msg2Term = true :=
  noReselect_table_call (k := 10) rfl parse_msg2Term (by close_reselect storedRatchetKeys_trAt_10, storedStates_trAt_10)

private theorem noRecv_table_call {k : Nat} {ms : List DY.Libsignal.Composed.Refinement.Step}
    {t : DY.Bytes} {sig : TRSignalMsg} (hms : ms = msExposed.take k)
    (hparse : DY.Libsignal.TripleRatchet.parseTrSignalMsg t = some sig)
    (hmemo : noMemoCollisionTableBool cliTable cliGamma r0Comp (trAt k) (visAt k)
      (t :: (whisperTrials myInterp r0Comp S0Comp myGhostComp (trAt k) sig).flatMap (trialTerms (saltsAt k) sig)) [] = true)
    (hmac : noMacForgeryTableBool cliGamma (saltsAt k) sig (whisperTrials myInterp r0Comp S0Comp myGhostComp (trAt k) sig) = true) :
    noRecvCollisionBool myInterp r0 S0 myGhost (runTrace r0 ms) (visAt k) (honestSaltsOf r0 ms) t = true := by
  rw [hms, runTrace_take_eq k, honestSalts_take_eq k, r0_eq_comp, S0_eq_comp, myGhost_eq_comp]
  exact noRecvCollisionBool_of_table cliTable_sound gamma_comp_eq_cliGamma rfl rfl rfl hparse hmemo hmac

local macro "close_recv" k:num "," hp:ident "," hWh:term "," hSt:term "," hSec:term "," hSnd:term "," hPt:term "," hSlt:term : tactic =>
  `(tactic| (
    have hWh_ := $hWh; have hSt_ := $hSt; have hSec_ := $hSec; have hSnd_ := $hSnd; have hPt_ := $hPt; have hSlt_ := $hSlt
    refine noRecv_table_call (k := $k) rfl $hp ?_ ?_
    · dsimp (config := { zeta := false }) only [noMemoCollisionTableBool]
      rw [hWh_]
      dsimp (config := { zeta := false }) only [whisperTrialsNoSkipped, ownKeys, availableStates]
      rw [hSt_, hSec_, hSnd_, hPt_, hSlt_]; close_eval_table
    · rw [hWh_]
      dsimp (config := { zeta := false }) only [whisperTrialsNoSkipped, ownKeys, availableStates]
      rw [hSt_, hSlt_]; close_eval_table))

theorem noRecvCollision_call4 : noRecvCollisionBool myInterp r0 S0 myGhost
    (runTrace r0 msPre4) (visAt 4) (honestSaltsOf r0 msPre4) msg1Term = true := by
  close_recv 4, parse_msg1Term, whisperTrials_trAt_4, storedStates_trAt_4, storedSecrets_trAt_4, sendTerms_visAt_4, plaintextTerms_visAt_4, saltsAt_4_eq

theorem noRecvCollision_call6 : noRecvCollisionBool myInterp r0 S0 myGhost
    (runTrace r0 msPre6) (visAt 6) (honestSaltsOf r0 msPre6) msgReply0Term = true := by
  close_recv 6, parse_msgReply0Term, whisperTrials_trAt_6, storedStates_trAt_6, storedSecrets_trAt_6, sendTerms_visAt_6, plaintextTerms_visAt_6, saltsAt_6_eq

theorem noRecvCollision_call8 : noRecvCollisionBool myInterp r0 S0 myGhost
    (runTrace r0 msPre8) (visAt 10) (honestSaltsOf r0 msPre8) msg2Term = true := by
  close_recv 10, parse_msg2Term, whisperTrials_trAt_10, storedStates_trAt_10, storedSecrets_trAt_10, sendTerms_visAt_10, plaintextTerms_visAt_10, saltsAt_10_eq

end Symbolic.Proofs.Tests.CliNonvacuity.SessionCollisionsRecv4
