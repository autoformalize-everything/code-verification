/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module
public import Lean
public import BugInjection.Proofs.Spec.SyntheticPrekeyStartV3Accept.Memo
public import BugInjection.Proofs.Spec.Common.RealPrimsImplHalf
import BugInjection.Proofs.Spec.Common.CoinsFresh
import BugInjection.Proofs.Spec.Common.RealPrimsMemoInjGt
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.CliBridge
import BugInjection.Proofs.Spec.Common443.CliCoinSplitClose
import BugInjection.Proofs.Spec.Common443.CompRX0SS38

/-!
# Machine-Checked Spec-Half Disproof for `synthetic-prekey-start-v3-accept`

Proves `spec_half_real`, `spec_half_spqr_real`, `not_signalSessionSecureReal_of_implHalf`,
`spec_half_pinned`, and `not_signalSessionSecurePlaced_of_implHalf` for
`Symbolic.BugInjection.Synthetic.Witnesses.PrekeyStartV3AcceptCli`, where the mutant omits the
`process_prekey_impl` outer wire-version check (`message.message_version() == 3`) and accepts an
outer `0x33` (v3) `PreKeySignalMessage` carrying Kyber fields. Also includes standalone audit
theorems `protocolSetupWF_kyberSec_rejectionSeed_unconstrained` and
`implicitRejectMacCli_kyberCiphertext_unchanged`.
-/

set_option autoImplicit false
set_option maxRecDepth 200000

open scoped _root_.DY.Libsignal.Composed _root_.DY.Libsignal.Composed.Refinement
cref_hide_foreign_instances

namespace Symbolic.BugInjection.Proofs.SyntheticPrekeyStartV3Accept.Top

open Arm64.Process (ElfImage)
open CryptoProofLib.Refinement (ExternInterpretation)
open DY
open DY.Libsignal (HwBytes)
open DY.Libsignal.Refinement (sha256CompressFunction)
open scoped DY.Libsignal.Composed
open DY.Libsignal.HwEvents (MachineEvent CliEvent RunEvent)
open DY.Libsignal.Composed DY.Libsignal.Composed.Refinement DY.Libsignal.Composed.Refinement.Cli
open DY.Libsignal.PQXDH.Refinement (PreKeyFields)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open Symbolic.BugInjection
open Symbolic.BugInjection.Disproofs.Hyp.FrozenSSC.Interp0
  (compI0 compLookupPub compLookupDh compKyberEncaps)
open Symbolic.BugInjection.Proofs.Common.CompFitsSatisfiable (CliSetupMatchesPinned)
open Symbolic.BugInjection.Proofs.Common443.CompI0Laws
open Symbolic.Swarm.COMPOSED.CompTrace
open Symbolic.BugInjection.Proofs.SyntheticPrekeyStartV3Accept
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf
  (CliSetupMatchesRealPinned)

@[expose] public section

/-- `CoinsFresh` holds on `trace` under `CliSetupMatchesRealPinned setup`. -/
theorem coinsFresh_real :
    ∀ iw r, CliSetupMatchesRealPinned setup iw r → CoinsFresh r trace :=
  fun _ _ hf =>
    Symbolic.BugInjection.Proofs.Common.CoinsFresh.coinsFresh_of_compFits hf.1.1 (by decide +kernel)

/-- **Non-vacuity** of `CliSetupMatchesRealPinned setup`. -/
theorem cliSetupMatchesRealPinned_satisfiable :
    ∃ iw r, CliSetupMatchesRealPinned setup iw r :=
  Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf.cliSetupMatchesRealPinned_satisfiable
    setup (by decide +kernel)

/-- **Non-vacuity** of `CliSetupMatchesReal setup`. -/
theorem cliSetupMatchesReal_satisfiable :
    ∃ iw r, CliSetupMatchesReal setup iw r :=
  Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf.cliSetupMatchesReal_satisfiable
    setup (by decide +kernel)

attribute [local irreducible] Symbolic.BugInjection.hexBytes

export Symbolic.BugInjection.Proofs.Common.SendStepShared
  (stepsWF_split reachable_of_stepsWF step_eq_network_of_invisible
   at?_append_other_eq at?_runSteps_invisible
   NoTRState noTRState_nil noTRState_append_other noTRState_setupTrace
   at?_trSt_localAliceStartTr_of_noTRState
   NoCompOrBreak noCompOrBreak_nil noCompOrBreak_append_other
   noCompOrBreak_append_pqEv noCompOrBreak_setupTrace
   getMessageSentAt_of_netMsgAt at?_pqSt_localAliceStartTr
   pqEv_before_localAliceStartTr randAt_before_localAliceStartTr)

/-- **No collision excuse applies to Call 2 (`ev2`, `wireMut`)**:
- The whisper branch contradicts `wireMut.head? = some 0x03#8`.
- The promoted-session branch (`KnownBaseKeyOn`) requires `p.version = 4`.
- The fresh-session branch (`PreKeyStartCollidesOrRejects`) requires
  `∃ x ∈ preKeyRepresentationsOn ... wireMut`, whose `PreKeyRecvMatches` conjunct requires `p.version = 4`. -/
theorem not_nextEventCollides_ev2
    {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ss : List Step} {vis : List VisEntry} {evs₁ : List CliEvent} :
    ¬ NextEventCollides interp r S g ss vis evs₁ ev2 := by
  intro hcol
  have hcmd : ev2.cmd = .recv ⟨"8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b", 1⟩ := rfl
  have hinp : ev2.input = wireMut := rfl
  unfold NextEventCollides at hcol
  rw [hcmd, hinp] at hcol
  dsimp only at hcol
  rcases hmsg : wireMut with _ | ⟨tag, body⟩
  · have hh := wireMut_head?; rw [hmsg] at hh; cases hh
  · rw [hmsg] at hcol
    rcases hcol.2 with ⟨htag, _⟩ | ⟨p, hp, ⟨_, hver, _⟩ | ⟨_, ⟨x, hx⟩, _⟩⟩
    · apply wireMut_head_ne_whisper
      rw [hmsg, htag]; rfl
    · rw [← hmsg] at hp
      exact wireMut_version_ne_four hp hver
    · rw [← hmsg] at hx
      exact not_preKeyRecvMatches_wireMut hx.2.2.2.1

private theorem ev0_eq_evInit :
    ev0 = Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge.evInit := by
  unfold ev0 Symbolic.BugInjection.Synthetic.Witnesses.PrekeyStartV3AcceptCli.trace
    Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge.evInit
    Symbolic.BugInjection.Proofs.Common443.CliCoinSplitClose.cliCoins0
  dsimp only
  rw [Symbolic.BugInjection.Proofs.Common443.CompRX0SS38.bunBytes_eq_hex,
    Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge.nil_eq_hexBytes]

/-- **Real-primitive SpecHalf disproof** for `synthetic-prekey-start-v3-accept`: every setup and
interpretation fitting `CliSetupMatchesRealPinned setup` satisfies `cliCompShape.SpecHalf`. -/
theorem spec_half_real :
    cliCompShape.SpecHalf (CliSetupMatchesRealPinned setup) trace := by
  intro (iw : cliCompShape.Interp) (r : ProtocolSetup) hfits
  have hwf : ProtocolSetupWF r := hfits.1.1.1
  have hc : ExternContractsHoldCli iw.1 := hfits.1.2.1
  have hReal : RealPrimsMatch iw.1 := hfits.1.2.2
  refine ⟨hwf, fun (S : OpaqueSymbolSemantics) _ hdisj => ?_⟩
  change (∃ g ss vis, Explains iw.1 r S g ss vis trace) ∨
    CollisionAfterExplainedPrefix iw.1 r S trace at hdisj
  rcases hdisj with ⟨g, ss, vis, hex⟩ | ⟨evs₁, ev, evs₂, g, ss, vis, hevs, hex, hcol⟩
  · exact not_explains_trace hex
  · rw [trace_eq_evs] at hevs
    rcases list_eq_three_splits hevs with ⟨rfl, hev, _⟩ | ⟨rfl, hev, _⟩ | ⟨rfl, hev, _⟩
    · injection hev with hev'; subst hev'
      exact hcol
    · injection hev with hev'; subst hev'
      exact Symbolic.BugInjection.Proofs.Common.RealPrimsMemoInjGt.not_collisionAfterExplainedPrefix_init_send_lt32_real
        hc hReal hwf ev0_eq_evInit rfl (by rw [ev1_input_len]; decide)
        ⟨[.run ev0], ev1, [], g, ss, vis, rfl, hex, hcol⟩
    · injection hev with hev'; subst hev'
      exact not_nextEventCollides_ev2 hcol

/-- **Real-primitive SPQR SpecHalf disproof** for `synthetic-prekey-start-v3-accept`
(`cliCompShapeSpqr.SpecHalf`). -/
theorem spec_half_spqr_real :
    cliCompShapeSpqr.SpecHalf (CliSetupMatchesRealPinned setup) trace :=
  fun iw r hfits =>
    ⟨(spec_half_real iw r hfits).1, fun S _ => (spec_half_real iw r hfits).2 S trivial⟩

/-- `SignalSessionSecureLegacy` disproof for `synthetic-prekey-start-v3-accept`:
any ELF binary `bytes` whose execution produces `trace` (`hi`) violates
`SignalSessionSecureLegacy bytes`. -/
theorem not_signalSessionSecureReal_of_implHalf {bytes : List (BitVec 8)}
    (hi : ∀ (elf : ElfImage) (addrs : CryptoVerification.SignalSession.CliElfAddrs),
      ElfImage.parse bytes = .ok elf →
      CryptoVerification.SignalSession.resolveCliElfAddrs bytes elf = .ok addrs →
      (cliCompShapeReal addrs).ImplHalf (CliSetupMatchesRealPinned setup) elf trace) :
    ¬ DY.Libsignal.Composed.Security.SignalSessionSecureLegacy bytes :=
  not_signalSessionSecureReal_of_spqr_witness spec_half_spqr_real hi coinsFresh_real

/-! ## 5. Implicit-Rejection Setup & Witness Invariance Theorems -/

/-- **`ProtocolSetupWF` ML-KEM implicit-rejection seed invariance:**
`ProtocolSetupWF` (`TraceExplanation.lean:111-119`) checks `r.kyberSecB.length = 3169` and the
embedded public key `slice r.kyberSecB 1537 1568 = r.opaqueBytes r.pqpkPubTerm`, leaving the
trailing 32-byte FO implicit-rejection seed `z = slice r.kyberSecB 3137 32` completely
unconstrained. Replacing `z` with any 32-byte `z'` preserves `ProtocolSetupWF` while setting
`slice _ 3137 32 = z'`. Because `ProtocolSetupWF r` is a premise of `SignalSessionSecureLegacy`,
this makes the top-level security theorem strictly stronger (quantifying over all 32-byte `z'`). -/
theorem protocolSetupWF_kyberSec_rejectionSeed_unconstrained
    (r : ProtocolSetup) (hwf : ProtocolSetupWF r)
    (z' : HwBytes) (hz' : z'.length = 32) :
    let r' : ProtocolSetup := { r with kyberSecB := r.kyberSecB.take 3137 ++ z' }
    ProtocolSetupWF r' ∧ slice r'.kyberSecB 3137 32 = z' := by
  intro r'
  have hlen : r.kyberSecB.length = 3169 := hwf.2.2.2.2.2.2.1
  have hpk : slice r.kyberSecB 1537 1568 = r.opaqueBytes r.pqpkPubTerm := hwf.2.2.2.2.2.2.2
  have htake_len : (r.kyberSecB.take 3137).length = 3137 := by simp [hlen]
  have hr'_len : r'.kyberSecB.length = 3169 := by
    show (r.kyberSecB.take 3137 ++ z').length = 3169
    rw [List.length_append, htake_len, hz']
  have hslice_pk : slice r'.kyberSecB 1537 1568 = r.opaqueBytes r.pqpkPubTerm := by
    show ((r.kyberSecB.take 3137 ++ z').drop 1537).take 1568 = _
    rw [List.drop_append_of_le_length (by omega), List.drop_take]
    have h1600 : (3137 - 1537 : Nat) = 1600 := rfl
    rw [h1600, List.take_append_of_le_length (by simp [hlen]), List.take_take]
    exact hpk
  have hslice_z : slice r'.kyberSecB 3137 32 = z' := by
    show ((r.kyberSecB.take 3137 ++ z').drop 3137).take 32 = z'
    rw [List.drop_left' htake_len, List.take_of_length_le (by omega)]
  exact ⟨⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2.1, hwf.2.2.2.2.2.1,
    hr'_len, hslice_pk⟩, hslice_z⟩

section IrmAudit
set_option maxHeartbeats 2000000

elab "chars_of_hex_irm" id:ident : term => do
  let e := Lean.mkConst (← Lean.resolveGlobalConstNoOverload id)
  let eWhnf ← Lean.Meta.whnf e
  let args := eWhnf.getAppArgs
  let sLit ← Lean.Meta.whnf args[0]!
  match sLit with
  | .lit (.strVal s) => return Lean.toExpr s.toList
  | _ => Lean.throwError "not strVal: {sLit}"

elab "str_of_hex_irm" id:ident : term => do
  let e := Lean.mkConst (← Lean.resolveGlobalConstNoOverload id)
  let eWhnf ← Lean.Meta.whnf e
  let args := eWhnf.getAppArgs
  let sLit ← Lean.Meta.whnf args[0]!
  return sLit

def irmSendWire : HwBytes :=
  match Symbolic.BugInjection.Synthetic.Witnesses.ImplicitRejectMacCli.trace with
  | _ :: .run ev :: _ => match ev.exit with | some (_, out) => out | none => []
  | _ => []

def irmRecvWire : HwBytes :=
  match Symbolic.BugInjection.Synthetic.Witnesses.ImplicitRejectMacCli.trace with
  | _ :: _ :: .run ev :: _ => ev.input
  | _ => []

def irmSendChars : List Char := chars_of_hex_irm irmSendWire
theorem irmSendWire_eq_hex : irmSendWire = hexBytes (str_of_hex_irm irmSendWire) := rfl
theorem irmSendStr_eq : (str_of_hex_irm irmSendWire) = String.ofList irmSendChars := rfl
def irmSendFast : HwBytes := hexBytes.go hexDigit irmSendChars
theorem irmSend_eq_fast : irmSendWire = irmSendFast := by
  change irmSendWire = hexBytes.go hexDigit irmSendChars
  rw [irmSendWire_eq_hex, irmSendStr_eq, hexBytes_ofList]

def irmRecvChars : List Char := chars_of_hex_irm irmRecvWire
theorem irmRecvWire_eq_hex : irmRecvWire = hexBytes (str_of_hex_irm irmRecvWire) := rfl
theorem irmRecvStr_eq : (str_of_hex_irm irmRecvWire) = String.ofList irmRecvChars := rfl
def irmRecvFast : HwBytes := hexBytes.go hexDigit irmRecvChars
theorem irmRecv_eq_fast : irmRecvWire = irmRecvFast := by
  change irmRecvWire = hexBytes.go hexDigit irmRecvChars
  rw [irmRecvWire_eq_hex, irmRecvStr_eq, hexBytes_ofList]

theorem irmFast_kyberCt_eq :
    (parsePreKeyWire irmRecvFast).bind PreKeyFields.kyberCiphertext =
      (parsePreKeyWire irmSendFast).bind PreKeyFields.kyberCiphertext ∧
    ((parsePreKeyWire irmRecvFast).bind PreKeyFields.kyberCiphertext).isSome = true := by
  decide +kernel

end IrmAudit

/-- **`ImplicitRejectMacCli` Kyber ciphertext invariance:**
In `third_party/libsignal/bug-injection/synthetic/witnesses/implicit-reject-mac-cli.json`, the
intended Kyber ciphertext corruption `"or_at"` with `"mask": "80"` at `offset: 4` after
`"42a10c08"` targeted byte `0xb8`, which *already* had bit 7 (`0x80`) set (`0xb8 | 0x80 = 0xb8`).
Consequently, `ImplicitRejectMacCli`'s Call-2 `recv` wire carries the **exact, unmodified**
`kyberCiphertext` sent by Alice in Call 1 — the `synthetic-implicit-reject-mac` witness
never triggered ML-KEM / Kyber implicit rejection or exercised `RejKey`! -/
theorem implicitRejectMacCli_kyberCiphertext_unchanged :
    (parsePreKeyWire irmRecvWire).bind PreKeyFields.kyberCiphertext =
      (parsePreKeyWire irmSendWire).bind PreKeyFields.kyberCiphertext ∧
    ((parsePreKeyWire irmRecvWire).bind PreKeyFields.kyberCiphertext).isSome = true := by
  rw [irmRecv_eq_fast, irmSend_eq_fast]
  exact irmFast_kyberCt_eq


end
end Symbolic.BugInjection.Proofs.SyntheticPrekeyStartV3Accept.Top
