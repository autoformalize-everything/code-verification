/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Mutants.Natural.Bug22.Witness
public import BugInjection.Proofs.Spec.NaturalRealCommon.SpqrCert23209Real -- proof-setup: allow-public-import
import DY.Trace.Basic
import DY.Trace.Manipulation
import DY.Trace.Monad
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.CliBridge
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberLits
import BugInjection.Proofs.Spec.Common443.CliCoinSplitClose
import BugInjection.Proofs.Spec.Common443.CompRPlantWire
import BugInjection.Proofs.Spec.Common443.CompRX0SS38
import BugInjection.Proofs.Spec.NaturalRealCommon.RealPeelKit
import BugInjection.Proofs.Spec.NaturalRealCommon.RecvNoCollision23209Real
import BugInjection.Proofs.Spec.RealPrims.CryptoEval
import BugInjection.Proofs.Spec.RealPrims.KyberEval
import BugInjection.Proofs.Spec.RealPrims.NoCollision
import BugInjection.Proofs.Spec.RealPrims.SpqrEval
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.Calls0to4Prefix.AuxA
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.Calls0to4Prefix.Inv0to2
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.Calls0to4PrefixAux
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.LeakStepAnalysisAux
import Symbolic.Proofs.Swarm.COMPOSED.CompTrace
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptExplainPureA
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptTie
import Symbolic.Proofs.Swarm.CREF.TR.PQGamma
import Symbolic.Proofs.Swarm.UA.XlateSteps
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
import Symbolic.Proofs.Tests.CliNonvacuity.RecvNoCollision
import Symbolic.Proofs.Tests.Shared.Composed.HonestSession

/-!
# Real-Primitive `(S)` Disproof for `natural-22-consume-message-key-off-by-one-chain-update`

Proves `not_explains_n22_real`, `not_collisionAfterExplainedPrefix_n22_real`, and
`spec_half_real_spec` under `CliSetupMatchesRealPinnedSpec` and `RealSpqrSemantics` with zero `(I)`
binary-refinement imports, delegating shared trace-peeling and Bob double-leak inversion to
`NaturalRealCommon.RealPeelKit`.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.Natural22ConsumeMessageKeyOffByOneChainUpdate.RealDisproof

open scoped DY.Libsignal.Composed
open scoped LibsignalBinary.Proofs.Common.RflKernel
open CryptoProofLib.Refinement (ExternInterpretation)
open DY (ExecTrace Participant Traceful)
open DY.DiffieHellman (dhPk)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent RunEvent)
open DY.Libsignal.PQXDH (agree pqxdhIkm pqxdhKdf)
open DY.Libsignal.TripleRatchet
  (RecvChain TREvent TRState createChain kdfCk setRecvChain)
open DY.Libsignal.Composed.Refinement
  (Explains Ghost KyberMismatchOn OpaqueSymbolSemantics PreKeyFields ProtocolSetup Step VisEntry
   clamp gamma kyberKey parsePreKeyWire randTerm runSteps runTrace setupTrace)
open DY.Libsignal.Composed.Refinement.Cli (CollisionAfterExplainedPrefix)
open Symbolic.BugInjection (PQXDHSpqrSetup cliCompShapeSpqr hexBytes)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge
  (acceptMsg40 acceptMsg40_eq_hex evInit evRecv evSend nil_eq_hexBytes rngMsg39 rngMsg39_eq_hex)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits
  (compKyberCt0 compKyberCt0_length compKyberE0 compKyberPk compKyberSk compKyberSs0)
open Symbolic.BugInjection.Proofs.Common443.CliCoinSplitClose
  (cliCoins0 cliCoins0Fast cliCoins0_eq_fast)
open Symbolic.BugInjection.Proofs.Common443.CompRPlantWire
  (hexBytes_ofList hexDigit sentWireBytes sentWireBytes_eq sentWireBytes_innerWireCanonical
   sentWireFast)
open Symbolic.BugInjection.Proofs.Common443.CompRX0SS38
  (bunBytes_eq_hex cB_eq_hex ptB_eq_hex sentWireBytes_eq_hex sentWireBytes_kyberCiphertext)
open Symbolic.BugInjection.Proofs.NaturalRealCommon.RealPeelKit
  (NoThreatOrAliceDoneExcept bobLeakInv_of_pki_noSkipped bobStart_witness_pin
   bob_double_leak_contradiction gamma_createChain_fst_real gamma_createChain_snd_real
   hkdfBlock1Bytes_eq_fast kyberDecaps_compKyberCt_real matchesEventsAt_run_peel
   noThreat_messageEncrypt noThreat_runSteps_network noThreat_t4
   not_decryptSkipped_of_noPartyState_bob not_decrypt_of_noPartyState_bob peel_init_aliceStart
   setupTrace_eq_t4_of_names step_invisible_eq_network tr_pqxdhLabelBytes_eq)
open Symbolic.BugInjection.Proofs.NaturalRealCommon.RecvNoCollision23209Real
  (not_nextEventCollides_ev1_23209_real not_nextEventCollides_ev2_23209_real)
open Symbolic.BugInjection.Proofs.NaturalRealCommon.SpqrCert23209Real
  (CliSetupMatchesRealPinnedSpec discontinuityBytes hbSetup pqxdhLabelBytes whisperRatchetBytes
   zeroSaltBytes)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval
  (gamma_dhPk_real hkdfBlock1Fast hkdfBlock2Fast hmacSha256Fast hmacSha256Fast_eq_real
   interp_x25519Dh_real x25519DhBytesFast x25519PubBytesFast x25519PubBytesFast_length)
open Symbolic.BugInjection.Proofs.RealPrims.KyberEval (compKyberRow0_encaps_decaps)
open Symbolic.BugInjection.Proofs.RealPrims.NoCollision (not_kyberMismatchOn_compKyberRow0)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval (RealSpqrSemantics)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained
  (NoPartyState NoSkippedKeyStored PkiUnchanged at?_of_le_lt consumeMessageKey_zero_inv
   noNewPartyState_runSteps_network noNewPartyState_step_other noPartyState_of_noNew
   noPartyState_setupTrace noSkippedKeyStored_append_non_tr noSkippedKeyStored_append_trEv
   noSkippedKeyStored_bobStartTr noSkippedKeyStored_iniAliceStartTr
   noSkippedKeyStored_runSteps_network noSkippedKeyStored_t4 pkiUnchanged_runSteps_network
   pkiUnchanged_step_party pkiUnchanged_t4 runSteps_append step_ok_encryptAbort_false)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.LeakStepAnalysisAux
  (explains_append_split)
open Symbolic.Proofs.Swarm.UA.XlateSteps (stepIn_next)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
  (logEvent_snd_eq storeLocalState_tr_snd_eq)
open Symbolic.Proofs.Tests.CliNonvacuity.RecvNoCollision
  (nextEventCollides_AutoFalse not_collisionAfterExplainedPrefix_of_from not_collision_nil
   not_collision_step_env not_collision_step_run)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession (ikA ikB pqskB spkB)
open Symbolic.Swarm.COMPOSED.CompTrace (NetE Preserves RndE TRStE TRStEntry)
open Symbolic.Swarm.CREF
  (bobRatchetedChain rpkBH_trStateStoredAt_bobStartTr rpkR_finalSt)
open Symbolic.Swarm.CREF.TR
  (ekBytes gamma_agree gamma_kdfCk_fst gamma_kemSS_of_not_implicitReject gamma_pqxdhIkm
   gamma_pqxdhKdf gamma_setupSecret getLocalState_fst pqxdhIkmBytes setupSecret_eq)

/-! ## 1. Witness Constants, Fast Hex Decomposition, and Certified Real-Primitive Keys -/

/-- Recorded witness setup (`setup_seed = 23209`, `rng_seed = 41`). -/
@[expose] def n22Setup : PQXDHSpqrSetup :=
  Symbolic.BugInjection.NaturalMutants.Witnesses.N22ConsumeMessageKeyOffByOneChainUpdateCli.setup

/-- Recorded witness trace (`4` CLI runs + `2` Bob `KeyInRecord` leaks). -/
@[expose] def n22Trace : List CliEvent :=
  Symbolic.BugInjection.NaturalMutants.Witnesses.N22ConsumeMessageKeyOffByOneChainUpdateCli.trace

attribute [local irreducible] Symbolic.BugInjection.natBytes in
theorem fits_spec_eq_hb :
    CliSetupMatchesRealPinnedSpec n22Setup = CliSetupMatchesRealPinnedSpec hbSetup := rfl

@[expose] def n22LeakKey1Hex : String :=
  "9520ca1ed0f4bb300d42c4c4a0bf81322191cb060985aa1e598d52a73b06b7dc"

@[expose] def n22LeakSpqrHex : String :=
  "127208011a4a0a221220b78527c1180b9ca6ae75fcc4a4bb099b2c4799e09e0b9b94b17d3379357fe107122408011220e3db7307d29cadf1c517254c3d9cb129472f10dcff243349ee2a1f8b37dee3812220f27226f044d167035527d62e2d5b9bcc8aea54fef7a9a7773673f4746db08b3c32001ab30132b0010a48080112440a20ce261044f91f70242787edc740de8ce5c1ae5bdbb0525b177ed5a6616db7dba51220cdb14852e841dc65bc8e4ff79ad2c6102f9814a7b9233bfe3458ff052e15cb5e1264083010101a040000a5181a040000128c1a040000bc631a040000e0381a040000164b1a04000014441a040000fc001a040000f0201a04000030c11a040000ecf91a0400008b521a04000080e71a0400004c171a04000097e91a0400000fdd1a0400008c0b"

@[expose] def n22StopCoinsHex : String :=
  "b2011fea63641694285c685ead44e0b5ed8682664b9aab84dc1b1c8e933bbe93"

@[expose] def n22LeakKey1 : HwBytes := hexBytes n22LeakKey1Hex
@[expose] def n22LeakSpqr : HwBytes := hexBytes n22LeakSpqrHex
@[expose] def n22StopCoins : HwBytes := hexBytes n22StopCoinsHex

@[expose] def n22LeakKey1Fast : HwBytes := hexBytes.go hexDigit n22LeakKey1Hex.toList
@[expose] def n22LeakSpqrFast : HwBytes := hexBytes.go hexDigit n22LeakSpqrHex.toList
@[expose] def n22StopCoinsFast : HwBytes := hexBytes.go hexDigit n22StopCoinsHex.toList

theorem n22LeakKey1_eq_fast : n22LeakKey1 = n22LeakKey1Fast := by
  unfold n22LeakKey1 n22LeakKey1Fast
  conv_lhs => rw [← String.ofList_toList (s := n22LeakKey1Hex)]
  exact hexBytes_ofList _

theorem n22LeakSpqr_eq_fast : n22LeakSpqr = n22LeakSpqrFast := by
  unfold n22LeakSpqr n22LeakSpqrFast
  conv_lhs => rw [← String.ofList_toList (s := n22LeakSpqrHex)]
  exact hexBytes_ofList _

theorem n22StopCoins_eq_fast : n22StopCoins = n22StopCoinsFast := by
  unfold n22StopCoins n22StopCoinsFast
  conv_lhs => rw [← String.ofList_toList (s := n22StopCoinsHex)]
  exact hexBytes_ofList _

/-- Call 3 (`bob recv ""`, `exit = some (1, [])`). -/
@[expose] def n22StopEv : RunEvent :=
  { party := "bob"
    cmd := .recv ⟨"8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b", 1⟩
    input := []
    coins := n22StopCoins
    exit := some (1, []) }

/-- Structured decomposition of `n22Trace` into its 3 honest prefix calls + 2 leaks + stop call. -/
@[expose] def n22PrefixEvents : List CliEvent :=
  [.run evInit, .run evSend, .run (evRecv sentWireBytes)]

@[expose] def n22SuffixEvents : List CliEvent :=
  [.env (.leak "bob" n22LeakKey1), .env (.leak "bob" n22LeakSpqr), .run n22StopEv]

attribute [local irreducible] Symbolic.BugInjection.hexBytes in
theorem n22Trace_eq : n22Trace = n22PrefixEvents ++ n22SuffixEvents := by
  unfold n22Trace n22PrefixEvents n22SuffixEvents n22StopEv
    evInit evSend evRecv cliCoins0 n22LeakKey1 n22LeakSpqr n22StopCoins
    n22LeakKey1Hex n22LeakSpqrHex n22StopCoinsHex
    Symbolic.BugInjection.NaturalMutants.Witnesses.N22ConsumeMessageKeyOffByOneChainUpdateCli.trace
  rw [bunBytes_eq_hex, ptB_eq_hex, cB_eq_hex, sentWireBytes_eq_hex,
    rngMsg39_eq_hex, acceptMsg40_eq_hex, nil_eq_hexBytes]
  rfl

@[expose] def n22EkBytes : HwBytes :=
  hexBytes.go hexDigit "abbb904f2c8f86f71332b8059313b1a1cbad7b332d85927b485e5b0e1049c34d".toList

@[expose] def n22SenderRkBytes : HwBytes :=
  hexBytes.go hexDigit "5bfc85a3b08f59137240d42fa1308096a37310c86b3ae2bc820d6f0a37bfd33f".toList

@[expose] def n22BobDhs : HwBytes :=
  hexBytes.go hexDigit "277e2a7f356d98732990e6c96848114813f782d86b9349fbf714af9e97857fdc".toList

@[expose] def n22BobRk0 : HwBytes :=
  hexBytes.go hexDigit "c9867e503508b4317faa250aa37c459e313e499c98c85d1d2318627c4c11ee61".toList

@[expose] def n22BobRkMid : HwBytes :=
  hexBytes.go hexDigit "caae2ddc4d9aaf42a3cdf07bab027081abd97ad6d5eafc0e9583d65b489b1e18".toList

@[expose] def n22BobCk0 : HwBytes :=
  hexBytes.go hexDigit "9520ca1ed0f4bb300d42c4c4a0bf81322191cb060985aa1e598d52a73b06b7dc".toList

@[expose] def n22BobCk1 : HwBytes :=
  hexBytes.go hexDigit "83c22513f90874f63c938adb838fb9c1b94d83bdf5090dda0c683d2c241f6e2a".toList

@[expose] def n22BobRk : HwBytes :=
  hexBytes.go hexDigit "5e9590021ee499ad8dad40d18fc249677828dc7ea38c4ced48356fdabb2f5ea8".toList

@[expose] def n22BobCks : HwBytes :=
  hexBytes.go hexDigit "7a945503945368ee0d194e280148045e1e8f456d476f13fe33e21c90da885423".toList

theorem rngMsg39_eq_n22BobDhs : rngMsg39 = n22BobDhs := by
  rw [rngMsg39_eq_hex]
  change hexBytes (String.ofList "277e2a7f356d98732990e6c96848114813f782d86b9349fbf714af9e97857fdc".toList) = _
  exact hexBytes_ofList _

private theorem cert_n22BobRk0 :
    hkdfBlock1Fast
      (hmacSha256Fast zeroSaltBytes
        (discontinuityBytes ++
          (x25519DhBytesFast hbSetup.spk (x25519PubBytesFast hbSetup.aliceId) ++
            (x25519DhBytesFast hbSetup.bobId n22EkBytes ++
              (x25519DhBytesFast hbSetup.spk n22EkBytes ++ compKyberSs0)))))
      pqxdhLabelBytes = n22BobRk0 :=
  eq_of_beq (by rfl_kernel)

private theorem cert_n22BobRkMid :
    hkdfBlock1Fast
      (hmacSha256Fast n22BobRk0 (x25519DhBytesFast hbSetup.spk n22SenderRkBytes))
      whisperRatchetBytes = n22BobRkMid :=
  eq_of_beq (by rfl_kernel)

private theorem cert_n22BobCk0 :
    hkdfBlock2Fast
      (hmacSha256Fast n22BobRk0 (x25519DhBytesFast hbSetup.spk n22SenderRkBytes))
      whisperRatchetBytes = n22BobCk0 :=
  eq_of_beq (by rfl_kernel)

private theorem cert_n22BobCk1 :
    hmacSha256Fast n22BobCk0 [0x02#8] = n22BobCk1 :=
  eq_of_beq (by rfl_kernel)

private theorem cert_n22BobRk :
    hkdfBlock1Fast
      (hmacSha256Fast n22BobRkMid (x25519DhBytesFast n22BobDhs n22SenderRkBytes))
      whisperRatchetBytes = n22BobRk :=
  eq_of_beq (by rfl_kernel)

private theorem cert_n22BobCks :
    hkdfBlock2Fast
      (hmacSha256Fast n22BobRkMid (x25519DhBytesFast n22BobDhs n22SenderRkBytes))
      whisperRatchetBytes = n22BobCks :=
  eq_of_beq (by rfl_kernel)

private def neRawAndClamp (k x : HwBytes) : Bool :=
  (k != x) && (k != clamp x)

private theorem n22_key_checks :
    ((n22BobCk0 == n22LeakKey1Fast) &&
     decide (n22LeakKey1Fast.length = 32) &&
     decide (n22LeakSpqrFast.length ≠ 32) &&
     decide (hbSetup.kyberSec.length ≠ 32) &&
     decide (hbSetup.kyberSec.length ≠ n22LeakSpqrFast.length) &&
     decide (hbSetup.aliceId.length = 32) &&
     decide (hbSetup.bobId.length = 32) &&
     decide (hbSetup.spk.length = 32) &&
     decide (n22EkBytes.length = 32) &&
     decide (n22SenderRkBytes.length = 32) &&
     decide (n22BobRk.length = 32) &&
     decide (n22BobDhs.length = 32) &&
     decide (n22BobCks.length = 32) &&
     decide (n22BobCk1.length = 32) &&
     neRawAndClamp n22LeakKey1Fast hbSetup.bobId &&
     neRawAndClamp n22LeakKey1Fast hbSetup.spk &&
     neRawAndClamp n22LeakKey1Fast n22BobRk &&
     neRawAndClamp n22LeakKey1Fast n22BobDhs &&
     neRawAndClamp n22LeakKey1Fast n22BobCks &&
     neRawAndClamp n22LeakKey1Fast n22BobCk1) = true := by
  decide +kernel

private theorem unpack_neRawAndClamp {k x : HwBytes} (h : neRawAndClamp k x = true) :
    k ≠ x ∧ k ≠ clamp x := by
  unfold neRawAndClamp at h
  obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
  exact ⟨bne_iff_ne.mp h1, bne_iff_ne.mp h2⟩

private theorem n22LeakKey1_len : n22LeakKey1.length = 32 := by
  rw [n22LeakKey1_eq_fast]; have h := n22_key_checks
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2

private theorem n22LeakSpqr_len_ne32 : n22LeakSpqr.length ≠ 32 := by
  rw [n22LeakSpqr_eq_fast]; have h := n22_key_checks
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2

private theorem hbKyberSec_len_ne32 : hbSetup.kyberSec.length ≠ 32 := by
  have h := n22_key_checks; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2

private theorem hbKyberSec_len_ne_spqr : hbSetup.kyberSec.length ≠ n22LeakSpqr.length := by
  rw [n22LeakSpqr_eq_fast]; have h := n22_key_checks
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2

private theorem n22_key_lengths :
    hbSetup.aliceId.length = 32 ∧ hbSetup.bobId.length = 32 ∧ hbSetup.spk.length = 32 ∧
    n22EkBytes.length = 32 ∧ n22SenderRkBytes.length = 32 ∧ n22BobRk.length = 32 ∧
    n22BobDhs.length = 32 ∧ n22BobCks.length = 32 ∧ n22BobCk1.length = 32 := by
  have h := n22_key_checks; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    h.1.1.1.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.1.1.2,
    h.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.2⟩

private theorem n22LeakKey1_ne_bobKeys :
    (n22LeakKey1 ≠ hbSetup.bobId ∧ n22LeakKey1 ≠ clamp hbSetup.bobId) ∧
    (n22LeakKey1 ≠ hbSetup.spk ∧ n22LeakKey1 ≠ clamp hbSetup.spk) ∧
    (n22LeakKey1 ≠ n22BobRk ∧ n22LeakKey1 ≠ clamp n22BobRk) ∧
    (n22LeakKey1 ≠ n22BobDhs ∧ n22LeakKey1 ≠ clamp n22BobDhs) ∧
    (n22LeakKey1 ≠ n22BobCks ∧ n22LeakKey1 ≠ clamp n22BobCks) ∧
    (n22LeakKey1 ≠ n22BobCk1 ∧ n22LeakKey1 ≠ clamp n22BobCk1) := by
  rw [n22LeakKey1_eq_fast]; have h := n22_key_checks
  simp only [Bool.and_eq_true] at h
  exact ⟨unpack_neRawAndClamp h.1.1.1.1.1.2, unpack_neRawAndClamp h.1.1.1.1.2,
    unpack_neRawAndClamp h.1.1.1.2, unpack_neRawAndClamp h.1.1.2,
    unpack_neRawAndClamp h.1.2, unpack_neRawAndClamp h.2⟩

private theorem cliCoins0Fast_kyber_checks :
    (decide (cliCoins0Fast.length = 192) &&
     decide (compKyberE0.length = 32) &&
     ((List.range 32).all fun j =>
       (cliCoins0Fast.drop (32 + 4 * j)).head? == compKyberE0[j]?)) = true := by
  decide +kernel

private theorem sentWireBytes_counter_zero {p : PreKeyFields}
    (hp : parsePreKeyWire sentWireBytes = some p) :
    p.inner.counter.toNat = 0 ∧ ekBytes p = n22EkBytes ∧
    p.inner.senderRatchetKey.bytes.toList = n22SenderRkBytes := by
  have hp_fast : parsePreKeyWire sentWireFast = some p := by
    unfold sentWireFast; rwa [← sentWireBytes_eq]
  have hchk : (match parsePreKeyWire sentWireFast with
      | some q =>
        decide (q.inner.counter.toNat = 0) &&
        (ekBytes q == n22EkBytes) &&
        (q.inner.senderRatchetKey.bytes.toList == n22SenderRkBytes)
      | none => false) = true := by decide +kernel
  rw [hp_fast] at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  exact ⟨hchk.1.1, hchk.1.2, hchk.2⟩

private theorem hbSetup_kyberPk_eq : hbSetup.kyberPk = compKyberPk := by decide +kernel
private theorem hbSetup_kyberSec_drop1_eq : hbSetup.kyberSec.drop 1 = compKyberSk := by decide +kernel
private theorem interp0_compKyberCt0_eq :
    Symbolic.BugInjection.Disproofs.Hyp.FrozenSSC.Interp0.compKyberCt0 = compKyberCt0 :=
  eq_of_beq (by rfl_kernel)

/-! ## 2. `NoSkippedKeyStored` Preservation on `messageEncrypt` & Prefix Invariant -/

private theorem noSkippedKeyStored_messageEncrypt (me : Participant) (stateIdx cl pq : Nat)
    {tr : ExecTrace} (h : NoSkippedKeyStored tr) :
    NoSkippedKeyStored ((Step.messageEncrypt me stateIdx cl pq).next tr) := by
  have hact : Preserves NoSkippedKeyStored
      (DY.Libsignal.TripleRatchet.messageEncrypt me stateIdx cl pq) := by
    have hgen : ∀ n, Preserves NoSkippedKeyStored (DY.Random.genRand n : Traceful DY.Bytes) :=
      fun n t ht => (Symbolic.Swarm.CREF.TR.Runs.genRand t n).2.symm ▸
        noSkippedKeyStored_append_non_tr ht (RndE n) rfl
    have hsend : ∀ m, Preserves NoSkippedKeyStored (DY.Network.sendMessage m) :=
      fun m t ht => (Symbolic.Swarm.CREF.TR.Runs.sendMessage t m).2.symm ▸
        noSkippedKeyStored_append_non_tr ht (NetE m) rfl
    have hstoreTR : ∀ p (st : TRState),
        Preserves NoSkippedKeyStored (DY.PersistentLocalState.storeLocalState p st) :=
      fun p st t ht => by rw [storeLocalState_tr_snd_eq]; exact noSkippedKeyStored_append_non_tr ht (TRStE p st) rfl
    have hlogTR : ∀ (ev : TREvent),
        (∀ s pk n seed rIdx src, ev ≠ .SkippedKeyStored s pk n seed rIdx src) →
        Preserves NoSkippedKeyStored (DY.ProtocolEvent.logEvent ev) :=
      fun ev hn t ht => by rw [logEvent_snd_eq]; exact noSkippedKeyStored_append_trEv ht ev hn
    have hlmk : ∀ s dir seed pqSalt n r par st,
        Preserves NoSkippedKeyStored
          (DY.Libsignal.TripleRatchet.logMessageKeyAndStore me s dir seed pqSalt n r par st) :=
      fun _ _ _ _ _ _ _ st =>
        Preserves.bind (hlogTR _ (by intros; rintro ⟨⟩)) fun _ => hstoreTR me st
    unfold DY.Libsignal.TripleRatchet.messageEncrypt
    repeat (first
      | with_reducible apply Preserves.bind | with_reducible apply hgen
      | with_reducible apply hsend | with_reducible apply Preserves.getLocalState_tr
      | with_reducible apply Preserves.receiveMessage | with_reducible apply Preserves.guardP
      | with_reducible apply hlmk | (apply hlogTR; intros; rintro ⟨⟩)
      | split | with_reducible intro)
  dsimp only [Step.next, Step.toInput]; erw [stepIn_next]; exact hact tr h

attribute [local irreducible]
  sentWireBytes compKyberCt0 compKyberE0 compKyberPk compKyberSk compKyberSs0
  n22EkBytes n22SenderRkBytes n22BobDhs n22BobRk0 n22BobRkMid n22BobCk0 n22BobCk1
  n22BobRk n22BobCks in
private theorem prefix_bob_state_inv {interp : ExternInterpretation}
    {W : CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {ss₁ : List Step} {vis₁ : List VisEntry}
    (hf : CliSetupMatchesRealPinnedSpec hbSetup (interp, W) r)
    (hex₁ : Explains interp r S g ss₁ vis₁ n22PrefixEvents) :
    let tr₃ := runTrace r ss₁
    ∃ stB : TRState,
      PkiUnchanged tr₃ ∧
      NoSkippedKeyStored tr₃ ∧
      (∀ stateIdx st,
        ((DY.PersistentLocalState.getLocalState "bob" stateIdx : Traceful TRState).run tr₃).1 =
          some st → st = stB) ∧
      gamma interp S g stB.rk = n22BobRk ∧
      gamma interp S g stB.dhs = n22BobDhs ∧
      gamma interp S g stB.cks = n22BobCks ∧
      (∃ c1 : RecvChain, stB.recv = [c1] ∧ gamma interp S g c1.chainKey = n22BobCk1) := by
  obtain ⟨hCompat, hgwf, hmrwf, hm0⟩ := hex₁
  have ⟨⟨⟨hwf, hopk, _, _, _, _, haliceId_r, hbobId_r, hspk_r, _, hpqpk_r, _, hkyb_r,
          hEq, _, _⟩, _, hReal⟩, _, halice, hbob⟩ := hf
  have hNe : r.alice ≠ r.bob := hwf.1
  have hpk : r.opaqueBytes r.pqpkPubTerm = compKyberPk := hpqpk_r.trans hbSetup_kyberPk_eq
  have hsk : r.kyberSecB.drop 1 = compKyberSk := by rw [hkyb_r]; exact hbSetup_kyberSec_drop1_eq
  have hk_lens := n22_key_lengths
  have htr_setup := setupTrace_eq_t4_of_names halice hbob hopk
  -- Peel Call 0 (`evInit`)
  obtain ⟨pre0, s0, ss_after0, v0, vs0, hss0, hnet0, hreach1, hwf1, hrm0, hsub_v0, hsub0, hm1⟩ :=
    matchesEventsAt_run_peel (fun h => h [] rfl) hmrwf.2.1 hmrwf.2.2.1 hm0 (fun _ hw => hw)
  set tr0_pre := runSteps pre0 (setupTrace r)
  have hpki0 : PkiUnchanged (s0.next tr0_pre) :=
    pkiUnchanged_step_party hrm0.1
      (pkiUnchanged_runSteps_network pre0 hnet0 (htr_setup ▸ pkiUnchanged_t4))
  have hnoBob0 : NoPartyState "bob" (s0.next tr0_pre) :=
    noPartyState_of_noNew (noNewPartyState_step_other tr0_pre hrm0.1 (by rw [hrm0.2.1]; decide))
      (noPartyState_of_noNew (noNewPartyState_runSteps_network pre0 _ hnet0)
        (noPartyState_setupTrace "bob" r))
  obtain ⟨_, htr0_eq, hnt0, he0_gam⟩ := peel_init_aliceStart hbob rfl rfl rfl cliCoins0_eq_fast
    cliCoins0Fast_kyber_checks hgwf hrm0 hsub_v0
    (noThreat_runSteps_network pre0 hnet0 (htr_setup ▸ noThreat_t4))
  have hnskip0 : NoSkippedKeyStored (s0.next tr0_pre) :=
    htr0_eq ▸ noSkippedKeyStored_iniAliceStartTr
      (noSkippedKeyStored_runSteps_network pre0 hnet0 (htr_setup ▸ noSkippedKeyStored_t4))
  -- Peel Call 1 (`evSend`)
  obtain ⟨pre1, s1, ss_after1, v1, vs1, hss1, hnet1, hreach2, hwf2, hrm1, _, hsub1, hm2⟩ :=
    matchesEventsAt_run_peel (fun h => h sentWireBytes rfl) hreach1 hwf1 hm1 hsub0
  set tr1_pre := runSteps pre1 (s0.next tr0_pre)
  have hpki1 : PkiUnchanged (s1.next tr1_pre) :=
    pkiUnchanged_step_party hrm1.1 (pkiUnchanged_runSteps_network pre1 hnet1 hpki0)
  have hnoBob1 : NoPartyState "bob" (s1.next tr1_pre) :=
    noPartyState_of_noNew (noNewPartyState_step_other tr1_pre hrm1.1 (by rw [hrm1.2.1]; decide))
      (noPartyState_of_noNew (noNewPartyState_runSteps_network pre1 _ hnet1) hnoBob0)
  have ⟨hnskip1, hnt1⟩ :
      NoSkippedKeyStored (s1.next tr1_pre) ∧
      NoThreatOrAliceDoneExcept (some (tr0_pre.length + 5)) (s1.next tr1_pre) := by
    have hnskip1_pre := noSkippedKeyStored_runSteps_network pre1 hnet1 hnskip0
    have hnt1_pre := noThreat_runSteps_network pre1 hnet1 hnt0
    have hfits1 := hrm1.2.2.1; have hok1 := hrm1.2.2.2.2.1
    cases s1 with
    | messageEncrypt me stateIdx cl pq =>
      exact ⟨noSkippedKeyStored_messageEncrypt me stateIdx cl pq hnskip1_pre,
        noThreat_messageEncrypt hnt1_pre⟩
    | messageEncryptAbort _ _ => rw [step_ok_encryptAbort_false] at hok1; cases hok1
    | _ => cases hfits1
  -- Peel Call 2 (`evRecv sentWireBytes`)
  obtain ⟨pre2, s2, tail, v2, vs2, hss2, hnet2, hreach3, _, hrm2, hsub_v2, _, hm_nil⟩ :=
    matchesEventsAt_run_peel (fun h => h acceptMsg40 rfl) hreach2 hwf2 hm2 hsub1
  cases hm_nil with
  | nil htail_inv =>
    have hnet_tail : ∀ x ∈ tail, ∃ msg, x = .network msg :=
      fun x hx => step_invisible_eq_network (htail_inv x hx)
    set tr2_pre := runSteps pre2 (s1.next tr1_pre)
    have hpki2_pre : PkiUnchanged tr2_pre := pkiUnchanged_runSteps_network pre2 hnet2 hpki1
    have hnskip2_pre : NoSkippedKeyStored tr2_pre :=
      noSkippedKeyStored_runSteps_network pre2 hnet2 hnskip1
    have hnt2_pre : NoThreatOrAliceDoneExcept (some (tr0_pre.length + 5)) tr2_pre :=
      noThreat_runSteps_network pre2 hnet2 hnt1
    have hnoBob2_pre : NoPartyState "bob" tr2_pre :=
      noPartyState_of_noNew (noNewPartyState_runSteps_network pre2 _ hnet2) hnoBob1
    have hparty2 := hrm2.2.1; have hfits2 := hrm2.2.2.1
    have hpeer2 := hrm2.2.2.2.1; have hok2 := hrm2.2.2.2.2.1
    cases hs2 : s2 with
    | messageDecrypt me stateIdx msgIdx pq spqr =>
      rw [hs2] at hparty2 hok2
      have hme : me = "bob" := Option.some.inj hparty2; subst hme
      exact False.elim (not_decrypt_of_noPartyState_bob hnoBob2_pre hok2)
    | messageDecryptSkipped me stateIdx msgIdx sk pq spqr =>
      rw [hs2] at hparty2 hok2
      have hme : me = "bob" := Option.some.inj hparty2; subst hme
      exact False.elim (not_decryptSkipped_of_noPartyState_bob hnoBob2_pre hok2)
    | bobStart b a kh regA mh pqIdx spqr =>
      rw [hs2] at hparty2 hpeer2 hrm2 hreach3
      have hb_eq : b = "bob" := Option.some.inj hparty2; subst hb_eq
      have ha_eq : a = "alice" := by simpa [Step.MatchesSetupPeer, halice] using hpeer2
      subst ha_eq
      obtain ⟨p₂, hp₂, -⟩ := sentWireBytes_innerWireCanonical.1
      obtain ⟨hcnt_p₂, hek_p₂, hrk_p₂⟩ := sentWireBytes_counter_zero hp₂
      have hct_p₂ : p₂.kyberCiphertext = some (kyberKey compKyberCt0) :=
        interp0_compKyberCt0_eq ▸ sentWireBytes_kyberCiphertext hp₂
      obtain ⟨w, htr2_next, hdhs_raw, hw_ikB, hw_spk, hw_pq, hw_opk, hw_ikA,
        hek_raw, hct_gam, hcnt_raw, hrk_raw, hw_ct_eq⟩ :=
        bobStart_witness_pin hNe hgwf hrm2 hsub_v2 ⟨_, rfl⟩ ⟨_, rfl⟩ hp₂ hct_p₂
          hpki2_pre hnt2_pre hreach3
      have hdhs_gam : gamma interp S g (randTerm tr2_pre.length 32) = n22BobDhs := by
        dsimp only [evRecv] at hdhs_raw
        rw [rngMsg39_eq_n22BobDhs, List.take_of_length_le (by rw [hk_lens.2.2.2.2.2.2.1])] at hdhs_raw
        exact hdhs_raw
      have hek_gam : gamma interp S g w.ek = n22EkBytes := hek_raw.trans hek_p₂
      have hcnt0 : w.msg.counter.toNat = 0 := hcnt_raw.trans hcnt_p₂
      have hrk_msg_gam : gamma interp S g w.msg.ratchetKey = n22SenderRkBytes := hrk_raw.trans hrk_p₂
      have hnot_km : ¬ KyberMismatchOn interp r S g p₂ ⟨w.ek, w.ct, w.raw⟩ :=
        not_kyberMismatchOn_compKyberRow0 hReal hw_ct_eq hpk hsk he0_gam
      have hsec_eq := setupSecret_eq r hNe
      have hgam_sec := gamma_setupSecret interp r S g hCompat hNe
      have hikA_sk_gam : gamma interp S g ikA = hbSetup.aliceId := by
        rw [show ikA = randTerm 0 32 from rfl, ← hsec_eq.1, hgam_sec.1, haliceId_r]
      have hikA_gam : gamma interp S g (dhPk ikA) = x25519PubBytesFast hbSetup.aliceId := by
        rw [gamma_dhPk_real S g hReal (by rw [hikA_sk_gam]; exact hk_lens.1), hikA_sk_gam]
      have hikB_gam : gamma interp S g ikB = hbSetup.bobId := by
        rw [show ikB = randTerm 5 32 from rfl, ← hsec_eq.2.1, hgam_sec.2.1, hbobId_r]
      have hspk_gam : gamma interp S g spkB = hbSetup.spk := by
        rw [show spkB = randTerm 10 32 from rfl, ← hsec_eq.2.2.1, hgam_sec.2.2.1, hspk_r]
      obtain ⟨ss_w, hdec_w, hss_w_gam⟩ :=
        gamma_kemSS_of_not_implicitReject interp r S g p₂ ⟨w.ek, w.ct, w.raw⟩ compKyberCt0
          hCompat hNe hnot_km hct_p₂ compKyberCt0_length hct_gam
      rw [kyberDecaps_compKyberCt_real hReal hsk compKyberCt0_length compKyberRow0_encaps_decaps.2] at hss_w_gam
      rw [hsec_eq.2.2.2.1] at hdec_w
      have hdec_w' : (DY.Libsignal.PQXDH.errToOption (DY.PQKem.kemDecap pqskB w.ct)).getD
          (DY.PQKem.kemRejKey pqskB w.ct) = ss_w := hdec_w
      have hkeys_w : w.keys = pqxdhKdf (pqxdhIkm (agree (dhPk ikA) spkB)
          (agree w.ek ikB) (agree w.ek spkB) none ss_w) := by
        have hagree_w := w.hagree
        rw [hw_ikB, hw_spk, hw_pq, hw_opk, hw_ikA] at hagree_w
        unfold DY.Libsignal.PQXDH.bobAgreement at hagree_w
        dsimp only [Pure.pure] at hagree_w; rw [hdec_w'] at hagree_w
        exact (Option.some.inj hagree_w).symm
      have hrk0_gam : gamma interp S g w.keys.rk = n22BobRk0 := by
        rw [hkeys_w, (gamma_pqxdhKdf interp S g _).1, gamma_pqxdhIkm]
        simp only [Option.map_none, gamma_agree interp hEq, hikA_gam, hikB_gam, hspk_gam,
          hek_gam, hss_w_gam]
        rw [interp_x25519Dh_real hReal hk_lens.2.2.1 (x25519PubBytesFast_length _),
          interp_x25519Dh_real hReal hk_lens.2.1 hk_lens.2.2.2.1,
          interp_x25519Dh_real hReal hk_lens.2.2.1 hk_lens.2.2.2.1]
        unfold pqxdhIkmBytes Symbolic.Swarm.CREF.TR.discontinuityBytes; dsimp only
        rw [hkdfBlock1Bytes_eq_fast hReal, hmacSha256Fast_eq_real hReal, tr_pqxdhLabelBytes_eq]
        exact cert_n22BobRk0
      obtain ⟨_, hc'_eq⟩ := consumeMessageKey_zero_inv rfl hcnt0 w.hcons
      have hc'Ck_gam : gamma interp S g w.c'.chainKey = n22BobCk1 := by
        have hck : w.c'.chainKey =
            (kdfCk (createChain w.keys.rk w.msg.ratchetKey spkB).2).1 := by
          rw [hc'_eq]; dsimp only [bobRatchetedChain]; rw [hw_spk]
        rw [hck, gamma_kdfCk_fst, hmacSha256Fast_eq_real hReal,
          gamma_createChain_snd_real hEq hReal S g w.keys.rk w.msg.ratchetKey spkB
            (by rw [hspk_gam]; exact hk_lens.2.2.1)
            (by rw [hrk_msg_gam]; exact hk_lens.2.2.2.2.1),
          hrk0_gam, hrk_msg_gam, hspk_gam, cert_n22BobCk0]
        exact cert_n22BobCk1
      let stB := rpkR_finalSt w
      have hstB_rk : gamma interp S g stB.rk = n22BobRk := by
        show gamma interp S g
          (createChain (createChain w.out.keys.rk w.msg.ratchetKey w.out.spkSk).1
            w.msg.ratchetKey (randTerm tr2_pre.length 32)).1 = n22BobRk
        change gamma interp S g
          (createChain (createChain w.keys.rk w.msg.ratchetKey w.spk).1
            w.msg.ratchetKey (randTerm tr2_pre.length 32)).1 = n22BobRk
        rw [hw_spk,
          gamma_createChain_fst_real hEq hReal S g _ w.msg.ratchetKey (randTerm tr2_pre.length 32)
            (by rw [hdhs_gam]; exact hk_lens.2.2.2.2.2.2.1)
            (by rw [hrk_msg_gam]; exact hk_lens.2.2.2.2.1),
          gamma_createChain_fst_real hEq hReal S g w.keys.rk w.msg.ratchetKey spkB
            (by rw [hspk_gam]; exact hk_lens.2.2.1)
            (by rw [hrk_msg_gam]; exact hk_lens.2.2.2.2.1),
          hrk0_gam, hrk_msg_gam, hspk_gam, hdhs_gam, cert_n22BobRkMid]
        exact cert_n22BobRk
      have hstB_cks : gamma interp S g stB.cks = n22BobCks := by
        show gamma interp S g
          (createChain (createChain w.out.keys.rk w.msg.ratchetKey w.out.spkSk).1
            w.msg.ratchetKey (randTerm tr2_pre.length 32)).2 = n22BobCks
        change gamma interp S g
          (createChain (createChain w.keys.rk w.msg.ratchetKey w.spk).1
            w.msg.ratchetKey (randTerm tr2_pre.length 32)).2 = n22BobCks
        rw [hw_spk,
          gamma_createChain_snd_real hEq hReal S g _ w.msg.ratchetKey (randTerm tr2_pre.length 32)
            (by rw [hdhs_gam]; exact hk_lens.2.2.2.2.2.2.1)
            (by rw [hrk_msg_gam]; exact hk_lens.2.2.2.2.1),
          gamma_createChain_fst_real hEq hReal S g w.keys.rk w.msg.ratchetKey spkB
            (by rw [hspk_gam]; exact hk_lens.2.2.1)
            (by rw [hrk_msg_gam]; exact hk_lens.2.2.2.2.1),
          hrk0_gam, hrk_msg_gam, hspk_gam, hdhs_gam, cert_n22BobRkMid]
        exact cert_n22BobCks
      have hstB_recv : stB.recv = [w.c'] := by
        show setRecvChain [bobRatchetedChain w.out.keys w.msg.ratchetKey w.out.spkSk] w.c' = [w.c']
        unfold setRecvChain bobRatchetedChain; dsimp only [List.map]
        rw [show w.c'.ratchetKey = w.msg.ratchetKey by rw [hc'_eq]; rfl, beq_self_eq_true]; rfl
      have hrt : runTrace r ss₁ =
          runSteps tail ((Step.bobStart "bob" "alice" kh regA mh pqIdx spqr).next tr2_pre) := by
        unfold runTrace; rw [hss0, hss1, hss2, hs2]
        simp only [runSteps_append, runSteps, tr0_pre, tr1_pre, tr2_pre]
      have huniq_bob2 : ∀ idx st,
          (((Step.bobStart "bob" "alice" kh regA mh pqIdx spqr).next tr2_pre).at? idx :
            Option TRStEntry) = some ⟨⟨"bob", st⟩⟩ → st = stB := by
        intro idx st hat; rw [htr2_next] at hat
        rcases rpkBH_trStateStoredAt_bobStartTr w hat with ⟨_, h0⟩ | ⟨_, _, hst_eq⟩
        · exact False.elim (hnoBob2_pre idx st h0)
        · exact hst_eq
      have hnoNew_tail := noNewPartyState_runSteps_network (party := "bob") tail
        ((Step.bobStart "bob" "alice" kh regA mh pqIdx spqr).next tr2_pre) hnet_tail
      refine ⟨stB,
        hrt ▸ pkiUnchanged_runSteps_network tail hnet_tail (pkiUnchanged_step_party rfl hpki2_pre),
        hrt ▸ noSkippedKeyStored_runSteps_network tail hnet_tail
          (htr2_next ▸ noSkippedKeyStored_bobStartTr hnskip2_pre hcnt0),
        ?_, hstB_rk, hdhs_gam, hstB_cks, ⟨w.c', hstB_recv, hc'Ck_gam⟩⟩
      intro stateIdx st hget
      rw [hrt, getLocalState_fst] at hget
      rcases hat : ((runSteps tail
          ((Step.bobStart "bob" "alice" kh regA mh pqIdx spqr).next tr2_pre)).at? stateIdx :
          Option TRStEntry) with _ | ⟨⟨p, st0⟩⟩
      · rw [hat] at hget; cases hget
      · rw [hat] at hget
        by_cases hp : p = "bob"
        · subst hp; simp only [↓reduceIte, Option.some.injEq] at hget; subst st0
          by_cases hlt : stateIdx <
              ((Step.bobStart "bob" "alice" kh regA mh pqIdx spqr).next tr2_pre).length
          · rw [at?_of_le_lt hnoNew_tail.1 hlt] at hat; exact huniq_bob2 stateIdx st hat
          · exact False.elim (hnoNew_tail.2 stateIdx st (Nat.le_of_not_lt hlt) hat)
        · simp [hp] at hget
    | _ => rw [hs2] at hfits2; cases hfits2

/-! ## 3. Top-Level `¬ Explains`, `¬ CollisionAfterExplainedPrefix`, and `SpecHalf` -/

/-- No symbolic execution `(g, ss, vis)` explains `n22Trace` under `CliSetupMatchesRealPinnedSpec`. -/
theorem not_explains_n22_real {interp : ExternInterpretation}
    {W : CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {ss : List Step} {vis : List VisEntry}
    (hf : CliSetupMatchesRealPinnedSpec n22Setup (interp, W) r) :
    ¬ Explains interp r S g ss vis n22Trace := by
  have hf_hb : CliSetupMatchesRealPinnedSpec hbSetup (interp, W) r := fits_spec_eq_hb ▸ hf
  rw [n22Trace_eq]; intro hex
  have hCompat := hex.1
  have ⟨⟨⟨hwf, _, _, _, _, _, _, hbobId_r, hspk_r, _, _, _, hkyb_r, _, _, _⟩, _, _⟩, _, _, _⟩ :=
    hf_hb
  obtain ⟨ss₁, ss₂, vis₁, vis₂, _, _, _, hex₁, hwf₂, hm₂⟩ := explains_append_split hex
  obtain ⟨stB, hpki₃, hnskip₃, huniq₃, hrk₃, hdhs₃, hcks₃, c1, hrecv₃, hck1₃⟩ :=
    prefix_bob_state_inv hf_hb hex₁
  have hk_ne := n22LeakKey1_ne_bobKeys
  have hk_lens := n22_key_lengths
  exact bob_double_leak_contradiction
    (bobLeakInv_of_pki_noSkipped hwf.1 hpki₃ hnskip₃ huniq₃) hwf₂ hm₂ hCompat hwf.1
    n22LeakKey1_len n22LeakSpqr_len_ne32
    (by rw [hbobId_r]; exact hk_ne.1.1)
    (by rw [hspk_r]; exact hk_ne.2.1.1)
    (fun h => hbKyberSec_len_ne32 (by rw [← hkyb_r, ← h]; exact n22LeakKey1_len))
    (fun h => hbKyberSec_len_ne_spqr (by rw [← hkyb_r, h]))
    (by rw [hrk₃]; exact hk_ne.2.2.1)
    (by rw [hdhs₃]; exact hk_ne.2.2.2.1)
    (by rw [hcks₃]; exact hk_ne.2.2.2.2.1)
    (fun c hc => by rw [hrecv₃, List.mem_singleton] at hc; subst hc; rw [hck1₃]; exact hk_ne.2.2.2.2.2)
    (by rw [hbobId_r]; exact hk_lens.2.1)
    (by rw [hspk_r]; exact hk_lens.2.2.1)
    (by rw [hrk₃]; exact hk_lens.2.2.2.2.2.1)
    (by rw [hdhs₃]; exact hk_lens.2.2.2.2.2.2.1)
    (by rw [hcks₃]; exact hk_lens.2.2.2.2.2.2.2.1)
    (fun c hc => by rw [hrecv₃, List.mem_singleton] at hc; subst hc; rw [hck1₃]; exact hk_lens.2.2.2.2.2.2.2.2)

/-- No prefix of `n22Trace` triggers `CollisionAfterExplainedPrefix` under
`CliSetupMatchesRealPinnedSpec` and `RealSpqrSemantics`. -/
theorem not_collisionAfterExplainedPrefix_n22_real {interp : ExternInterpretation}
    {W : CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    (hf : CliSetupMatchesRealPinnedSpec n22Setup (interp, W) r)
    (hSpqr : RealSpqrSemantics S) :
    ¬ CollisionAfterExplainedPrefix interp r S n22Trace := by
  have hf_hb : CliSetupMatchesRealPinnedSpec hbSetup (interp, W) r := fits_spec_eq_hb ▸ hf
  rw [n22Trace_eq]; unfold n22PrefixEvents n22SuffixEvents
  dsimp only [List.cons_append, List.nil_append]
  apply not_collisionAfterExplainedPrefix_of_from
  refine not_collision_step_run (fun _ _ _ _ => nextEventCollides_AutoFalse) ?_
  refine not_collision_step_run
    (fun _ _ _ hex => not_nextEventCollides_ev1_23209_real hf_hb.1.2.1 hf_hb.1.2.2 hf_hb.1.1.1 hex) ?_
  refine not_collision_step_run
    (fun _ _ _ hex => not_nextEventCollides_ev2_23209_real hf_hb hSpqr hex) ?_
  refine not_collision_step_env (not_collision_step_env ?_)
  exact not_collision_step_run (fun _ _ _ _ => nextEventCollides_AutoFalse) not_collision_nil

/-- Pure `(S)` specification half for `natural-22-consume-message-key-off-by-one-chain-update` at
`CliSetupMatchesRealPinnedSpec n22Setup`. -/
theorem spec_half_real_spec :
    cliCompShapeSpqr.SpecHalf (CliSetupMatchesRealPinnedSpec n22Setup) n22Trace := by
  intro ⟨interp, W⟩ r hf
  refine ⟨hf.1.1.1, fun S hSpqr hdisj => ?_⟩
  rcases hdisj with ⟨g, ss, vis, hex⟩ | hcol
  · exact not_explains_n22_real hf hex
  · exact not_collisionAfterExplainedPrefix_n22_real hf hSpqr hcol

end Symbolic.BugInjection.Proofs.Natural22ConsumeMessageKeyOffByOneChainUpdate.RealDisproof
