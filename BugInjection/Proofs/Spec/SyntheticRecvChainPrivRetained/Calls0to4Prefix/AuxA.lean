/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.Calls0to4Prefix.Gamma
public import BugInjection.Proofs.Spec.SyntheticRecvCommon.EncMsgRepKit
public import BugInjection.Proofs.Spec.SyntheticRecvCommon.PeelAgreeKit
public import Symbolic.Proofs.Swarm.COMPOSED.CompTrace
public import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.BobStartRun
public import Symbolic.Proofs.Swarm.CREF.TR.RecvDec
public import BugInjection.Proofs.Spec.Common443.CompPrefixInvAlice

/-! # Step Projections, Coin-Pinning, & `PkiUnchanged` (`AuxA.lean`) -/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained

open scoped DY.Libsignal.Composed
open DY (Participant Trace ExecTrace)
open DY.DiffieHellman (dhPk)
open DY.Libsignal (HwBytes)
open DY.Libsignal.PQXDH (PQXDHState)
open DY.Libsignal.Composed.Refinement
  (ProtocolSetup OpaqueSymbolSemantics Ghost Step VisEntry gamma randTerm rngEntry runSteps
   GhostWF DrawsMatch)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession
  (ikA ikB spkB pqskB t1 t2 t3 t4 t4_length)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.DefsI0 (rcprI0)

abbrev step_le_next := @PeelAgreeKit.step_le_next
abbrev runSteps_append := @PeelAgreeKit.runSteps_append
abbrev runSteps_le := @PeelAgreeKit.runSteps_le
abbrev preCond_of_stepIn := @PeelAgreeKit.preCond_of_stepIn
abbrev preCond_messageEncrypt := @PeelAgreeKit.preCond_messageEncrypt
abbrev preCond_messageDecrypt := @PeelAgreeKit.preCond_messageDecrypt
abbrev preCond_messageDecryptSkipped := @PeelAgreeKit.preCond_messageDecryptSkipped
abbrev step_next_bobStart := @PeelAgreeKit.step_next_bobStart
abbrev step_ok_encrypt := @PeelAgreeKit.step_ok_encrypt
abbrev step_next_encrypt := @PeelAgreeKit.step_next_encrypt
abbrev step_ok_encryptAbort_false := @PeelAgreeKit.step_ok_encryptAbort_false
abbrev step_ok_decrypt := @PeelAgreeKit.step_ok_decrypt
abbrev step_next_decrypt := @PeelAgreeKit.step_next_decrypt
abbrev step_ok_decryptSkipped := @PeelAgreeKit.step_ok_decryptSkipped
abbrev preserves_prodCasesOn := @PeelAgreeKit.preserves_prodCasesOn
abbrev preserves_optionCasesOn := @PeelAgreeKit.preserves_optionCasesOn
abbrev PQStEntry := PeelAgreeKit.PQStEntry
abbrev PQEvEntry := PeelAgreeKit.PQEvEntry
abbrev at?_of_le_lt := @PeelAgreeKit.at?_of_le_lt

theorem drawsMatch_single_pin {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {visAll rest : List VisEntry} {ts : Nat} {coins : HwBytes}
    (hgwf : GhostWF g visAll) (hmem : rngEntry (randTerm ts 32) ∈ visAll)
    (hdr : DrawsMatch rcprI0 r S g (rngEntry (randTerm ts 32) :: rest) coins) :
    gamma rcprI0 S g (randTerm ts 32) = coins.take 32 :=
  PeelAgreeKit.drawsMatch_single_pin hgwf hmem hdr

/-- After `setupTrace r = t4`, no step adds any `PQXDHState` or `IdentityRegistered` entry. -/
abbrev PkiUnchanged : ExecTrace → Prop := PeelAgreeKit.PkiUnchangedAt t4 22

theorem pkiUnchanged_t4 : PkiUnchanged t4 :=
  PeelAgreeKit.pkiUnchangedAt_base t4_length

theorem pkiUnchanged_runSteps_network :
    ∀ (pre : List Step) {tr : ExecTrace},
      (∀ x ∈ pre, ∃ msg, x = .network msg) → PkiUnchanged tr → PkiUnchanged (runSteps pre tr) :=
  PeelAgreeKit.pkiUnchangedAt_runSteps_network

theorem pkiUnchanged_step_party {s : Step} {tr : ExecTrace}
    (hcls : s.cls = .party) (hpki : PkiUnchanged tr) : PkiUnchanged (s.next tr) :=
  PeelAgreeKit.pkiUnchangedAt_step_party hcls hpki

theorem t1_t2_t3_t4_eq :
    t1 = Symbolic.Proofs.Tests.Shared.Composed.Runs.registerIdentityTr Trace.nil "alice" ∧
    t2 = Symbolic.Proofs.Tests.Shared.Composed.Runs.registerIdentityTr t1 "bob" ∧
    t3 = Symbolic.Proofs.Tests.Shared.Composed.Runs.genSignedPrekeyTr t2 "bob" ikB ∧
    t4 = Symbolic.Proofs.Tests.Shared.Composed.Runs.genPQPrekeyTr t3 "bob" ikB :=
  let ⟨h1, h2, h3, h4, _⟩ := CleanTraceKit.t4_entry_facts
  ⟨h1, h2, h3, h4⟩

theorem pki_pin_st {tr : ExecTrace} (hpki : PkiUnchanged tr)
    {i : Nat} {p : Participant} {kst : PQXDHState}
    (hat : (tr.at? i : Option PQStEntry) = some ⟨⟨p, kst⟩⟩) :
    (p = "alice" ∧ kst = { kind := .identity, sk := ikA }) ∨
    (p = "bob" ∧ kst = { kind := .identity, sk := ikB }) ∨
    (p = "bob" ∧ kst = { kind := .signedPrekey, sk := spkB }) ∨
    (p = "bob" ∧ kst = { kind := .pqPrekey, sk := pqskB }) := by
  by_cases hlt : i < 22
  · rw [at?_of_le_lt hpki.1 (by rwa [t4_length])] at hat
    exact PeelAgreeKit.t4_pqSt_cases hat
  · exact False.elim (hpki.2.1 i p kst (by omega) hat)

theorem pki_pin_reg {tr : ExecTrace} (hpki : PkiUnchanged tr)
    {i : Nat} {p : Participant} {pk vk : DY.Bytes} {c : Bool}
    (hat : (tr.at? i : Option PQEvEntry) = some ⟨.IdentityRegistered p pk vk c⟩) :
    (p = "alice" ∧ pk = dhPk ikA ∧ vk = DY.Signature.vk ikA) ∨
    (p = "bob" ∧ pk = dhPk ikB ∧ vk = DY.Signature.vk ikB) := by
  by_cases hlt : i < 22
  · rw [at?_of_le_lt hpki.1 (by rwa [t4_length])] at hat
    exact PeelAgreeKit.t4_pqReg_cases hat
  · exact False.elim (hpki.2.2 i p pk vk c (by omega) hat)

end Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained
