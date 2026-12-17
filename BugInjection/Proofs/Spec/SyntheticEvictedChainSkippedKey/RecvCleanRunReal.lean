/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Lean
meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.DefsReal -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDefs -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvSpqrReal -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvCleanRunGhost -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvCleanRunVis -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.NfeParse -- proof-setup: allow-public-import
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Bytes.Basic
import Symbolic.Proofs.Refinement.Composed.Cli.ParD3ProtoCodec
import Symbolic.Proofs.Tests.CliNonvacuity.RecvNoCollisionAux
import BugInjection.Proofs.Spec.Common443.CompRPreKeyWire
import BugInjection.Proofs.Spec.RealPrims.CryptoEval
import BugInjection.Proofs.Spec.RealPrims.NoCollision
import BugInjection.Proofs.Spec.SyntheticRecvCommon.CleanVisKit
import BugInjection.Proofs.Spec.SyntheticRecvCommon.EncMsgRepKit
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagData
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealDh
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvCleanRunParse
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvCleanRunTraceBase
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvCleanRunTrace
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvCleanRunPrefix
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvCleanRunGamma
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvCleanRunVisB
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvCleanRunVisC
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoPinsEv0
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoTrace
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoTraceTop
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoRealSetup
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoRealWalk0
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoRealWalk1
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoRealCheck

/-!
# Clean-Schedule `Explains`, Acceptance, and Read/Reselection Non-Collision Under Real Primitives

Establishes `Explains interp r S (gClean r clsReal) (ssClean clsReal cleanSpqrIdxs m) (visClean r clsReal m) (trace0.take m)`
for all `m ≤ 24`, `ModelAcceptsTermAfterAttackerSends` on all 10 whisper receives,
`¬ ReadCollisionCli`, and `¬ ReselectCollisionOn` directly under `evictedCompFitsReal (interp, W) r`
and `RealSpqrMatch S` without outer trace peeling.
-/

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunReal

open scoped LibsignalBinary.Proofs.Common.RflKernel
open scoped DY.Libsignal.Composed
open CryptoProofLib.Refinement (ExternInterpretation)
open DY (Bytes ExecTrace Participant)
open DY.DiffieHellman (dhPk)
open DY.PQKem (kemEncap kemPk)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent RunEvent)
open DY.Libsignal.TripleRatchet (RecvChain TRSignalMsg TRState findRecvChain)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open DY.Libsignal.Composed.Refinement
  (BundlePreKeyIds DrawsMatch Explains FaithfulInner Ghost GhostAndSemMatchSetup
   GhostWF MatchesEventsAt ModelRunWF OpaqueSymbolSemantics OpkNamed OutputsMatch PathFaithfulAt
   PreKeyFields ProtocolSetup ReadsFaithfully RecvCollisionOn ReselectCollisionOn RunMatches Step
   VisEntry clamp ecKey gamma getMessageSentAt_attackerKnows honestSaltsOf
   inputKind kyberCoinEntries nextBundleIds parsePreKeyWire preKeyRepresentationsOn preKeyWire
   pubBytes randTerm recvRepresentationsOn rngEntry runSteps runTrace runWrapped secretBytes
   setupPublic setupRandoms setupRandomsAt setupTrace stepView storedRatchetKeys)
open DY.Libsignal.Composed.Refinement.Cli
  (ExternContractsHoldCli ModelAcceptsTermAfterAttackerSends ReadCollisionCli RealPrimsMatch
   RealSpqrMatch)
open Symbolic.Proofs.Tests.Shared.Composed.Runs (NetE encMsg encSig parse_encMsg rnd)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession
  (bh1 ikB kh1 o1 pqNonce pqskB spkB spkNonce stA0 t4 t4_length t5 t5_length)
open Symbolic.BugInjection.Proofs.Common443.CompRPreKeyWire (parsePreKeyWire_preKeyWire_inv)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval
  (gamma_concat gamma_dhPk_real gamma_randTerm_nz interp_x25519Pub_real)
open Symbolic.BugInjection.Proofs.RealPrims.NoCollision
  (gamma_litByte_eq not_kyberMismatchOn_compKyberRow0)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.CleanVisKit (t5_def_eq)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.EncMsgRepKit
  (CleanStepsMatch at_of_mem_availableStates drawsMatch_alice_init drawsMatch_take
   encMsg_faithfulInner encMsg_mem_recvRepresentationsOn)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.DefsI0
  (evictedCompFitsPinned evictedHooks0 evictedI0 evictedPubOfIdx)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.DefsReal (evictedCompFitsReal)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.NfeParse
  (ev ev3_preKey_fields ev_not_rejected evictedPubOfIdx_inj hexBytes_ofList hexDigit trace_eq_evs
   tryFrom_of_parsePreKeyWire)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.NfeTrace
  (runSteps_append runSteps_le)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvSetup (r0 trace0 w0)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDefs
  (cleanCallSteps cleanCallSteps_length cleanMsgIdx cleanPreKeyRep cleanRecvTerm recvCallIndices
   ssClean whisperOrReplayIndices)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagData (dagBytes)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealDh
  (lookupRealDagDhPk lookupRealDagDhPk_sound)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunParse
  (active_recv_coins_ge_32 ev0_bundle_slices ev0_cmd_and_exit ev0_coins_facts
   ev1_to_ev24 ev2_to_ev3 ev3_full_fields ev3_pt_eq_ev2 nextBundleIds_non_init send_coins_ge_64
   send_runWrapped_prekey send_runWrapped_whisper trace0_eq_cliTrace trace0_getElem?_eq_ev
   trace0_take_succ whisper_wire_eq)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunTraceBase
  (AllRecvChainsHonest append_len at?_append_at at?_mono cleanSpqrIdxs coins1Clean coins2Clean
   encTrGen encTrGen_le le_append_of_le m1Clean m2Clean mhClean3 pt1Clean pt2Clean
   ratchetKeyTimestamps s0_next_ok s1_next_ok s2_next_ok s3_next_ok setupTrace_eq_t4 trClean2
   trClean2_length trClean3)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunGhost
  (gClean gClean_sigma_22 gClean_sigma_23 gClean_sigma_24 gClean_sigma_31 gClean_sigma_32
   gClean_sigma_38 gClean_sigma_39 gClean_sigma_45 gClean_sigma_lt22 gClean_sigma_whisper_coins
   gClean_sigma_whisper_dhs gClean_sigma_whisper_pt gamma_KemPk gamma_Sign ratchetTsSecretIdx)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunTrace
  (allRecvChainsHonest_ssClean cleanPreKeyRep_eq cleanRecvTerm_24_eq cleanRecvTerm_whisper_sent
   modelRunWF_ssClean ssClean_succ)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunPrefix
  (ccs_get_recv ccs_get_send evictedPubOfIdx_len hrReceiver hrSender hrStHRecv hrStHSend
   hr_mem_whisper hr_recv_party_cmd hr_send_party_cmd hr_whisper_spec sendCallOf_whisper)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunVis
  (stepView_s0 stepView_s1 stepView_s2 visClean visClean_succ visOfSteps)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunVisB
  (cleanHalfRound_at stepView_s3)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunVisC
  (ghostWF_visClean)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoPinsEv0 (sendWmacId)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoTrace (cleanSendMsg)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoTraceTop
  (summary_at_whisperOrReplay)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvSpqrReal
  (clsReal realSpqrSemantics_of_match validCoinLens_clsReal)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoRealSetup
  (cleanPreKeyRep_eq_r0_real cleanRecvTerm_eq_r0_real r_alice_eq_real r_bob_eq_real
   r_withOpk_eq_real runTrace_eq_r0_real setupTrace_eq_r0_real)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoRealWalk0
  (gClean_pinned_real)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoRealWalk1
  (cleanSendMsg_gamma_eq_real r0_fits_pinned visClean_eq_r0_real)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoRealCheck
  (kyberRow0_setup_eq_real not_recvCollisionOn_clean_real)

public section

set_option autoImplicit false
set_option maxRecDepth 200000

/-! ## 1. `rPin` Adapter, `gClean` Compatibility, and Ratchet-Key Injectivity -/

private def rPin (r : ProtocolSetup) : ProtocolSetup := { r0 with fresh := r.fresh }

private theorem setupRandomsAt_eq_std {r : ProtocolSetup}
    (ha : r.alice = "alice") (hb : r.bob = "bob") (ho : r.withOpk = false) :
    setupRandomsAt r = [(0, 32), (5, 32), (10, 32), (11, 64), (16, 64), (17, 64)] := by
  have h := Symbolic.Swarm.CREF.b1_setupRandomsAt_eq r (by rw [ha, hb]; decide)
  rw [ho] at h; simpa using h

private theorem rPin_fits {iw : Symbolic.BugInjection.cliCompShape.Interp} {r : ProtocolSetup}
    (hfit : evictedCompFitsReal iw r) :
    evictedCompFitsPinned (evictedI0, evictedHooks0) (rPin r) := by
  have hr0 := r0_fits_pinned
  have hra_eq : setupRandomsAt (rPin r) = setupRandomsAt r :=
    (setupRandomsAt_eq_std rfl rfl rfl).trans
      (setupRandomsAt_eq_std (r_alice_eq_real hfit) (r_bob_eq_real hfit)
        (r_withOpk_eq_real hfit)).symm
  have hsec_eq : ∀ i, secretBytes (rPin r) i = secretBytes r i := fun i => by
    unfold secretBytes; rw [hra_eq]; rfl
  refine ⟨⟨⟨⟨hr0.1.1.1.1, hra_eq ▸ hfit.1.1.1.2.1, hra_eq ▸ hfit.1.1.1.2.2.1, hr0.1.1.1.2.2.2⟩,
      rfl, hr0.1.1.2.2.1, hr0.1.1.2.2.2.1, hr0.1.1.2.2.2.2.1, hr0.1.1.2.2.2.2.2.1,
      hsec_eq 0 ▸ hfit.1.1.2.2.2.2.2.2.1, hsec_eq 1 ▸ hfit.1.1.2.2.2.2.2.2.2.1,
      hsec_eq 2 ▸ hfit.1.1.2.2.2.2.2.2.2.2.1, hr0.1.1.2.2.2.2.2.2.2.2.2.1,
      hr0.1.1.2.2.2.2.2.2.2.2.2.2.1, hr0.1.1.2.2.2.2.2.2.2.2.2.2.2.1,
      hr0.1.1.2.2.2.2.2.2.2.2.2.2.2.2.1, hr0.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hr0.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.I0Laws.evictedI0_kyberCorrectOn
        (rPin r) w0.kyberCts⟩,
      rfl, by rw [hsec_eq 3, hsec_eq 4, hsec_eq 5]; exact hfit.2.2.2,
      ⟨rfl, rfl⟩, hr0.1.2.2.2.2⟩, hr0.2⟩

private theorem ghostWF_visClean_real {iw : Symbolic.BugInjection.cliCompShape.Interp}
    {r : ProtocolSetup} (m : Nat) (hm : m ≤ 24) (hfit : evictedCompFitsReal iw r) :
    GhostWF (gClean r clsReal) (visClean r clsReal m) := by
  have hwf := ghostWF_visClean m hm (rPin_fits hfit) validCoinLens_clsReal
  have hv : visClean (rPin r) clsReal m = visClean r clsReal m := by
    unfold visClean; rw [show setupTrace (rPin r) = setupTrace r0 from rfl,
      ← setupTrace_eq_r0_real hfit]
  rwa [hv] at hwf

private theorem modelRunWF_ssClean_real {iw : Symbolic.BugInjection.cliCompShape.Interp}
    {r : ProtocolSetup} (k : Nat) (hfit : evictedCompFitsReal iw r) :
    ModelRunWF r (ssClean clsReal cleanSpqrIdxs k) := by
  have hwf0 := modelRunWF_ssClean k r0_fits_pinned validCoinLens_clsReal
  unfold ModelRunWF DY.Libsignal.Composed.Refinement.StepsStateFaithful at hwf0 ⊢
  rw [show setupRandoms r = setupRandoms r0 by unfold setupRandoms; rw [setupTrace_eq_r0_real hfit],
      show r.withOpk = r0.withOpk from r_withOpk_eq_real hfit, setupTrace_eq_r0_real hfit]
  simpa only [runTrace_eq_r0_real hfit] using hwf0

theorem ghostAndSemMatchSetup_gClean_real {interp : ExternInterpretation}
    {W : CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    (hfit : evictedCompFitsReal (interp, W) r)
    (hCompat : GhostAndSemMatchSetup interp r S g) :
    GhostAndSemMatchSetup interp r S (gClean r clsReal) := by
  have hReal : RealPrimsMatch interp := hfit.1.2.2
  have hNe : r.alice ≠ r.bob := by rw [r_alice_eq_real hfit, r_bob_eq_real hfit]; decide
  have hrandAt := setupRandomsAt_eq_std (r_alice_eq_real hfit) (r_bob_eq_real hfit)
    (r_withOpk_eq_real hfit)
  have hc1 : ∀ p ∈ setupRandomsAt r, (gClean r clsReal).σ p.1 p.2 = r.fresh p.1 p.2 := by
    rw [hrandAt]; intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> exact gClean_sigma_lt22 r clsReal (by decide)
  have hsig_eq : ∀ ts n, (ts, n) ∈ [(0, 32), (5, 32), (10, 32), (11, 64), (16, 64), (17, 64)] →
      n ≠ 0 → gamma interp S (gClean r clsReal) (randTerm ts n) = gamma interp S g (randTerm ts n) :=
    fun ts n hm hn => by
      have hm' : (ts, n) ∈ setupRandomsAt r := hrandAt ▸ hm
      rw [gamma_randTerm_nz interp S (gClean r clsReal) hn, gamma_randTerm_nz interp S g hn]
      exact (hc1 (ts, n) hm').trans (hCompat.1 (ts, n) hm').symm
  have hlen10_c : (gamma interp S (gClean r clsReal) (randTerm 10 32)).length = 32 := by
    have hm10 : (10, 32) ∈ setupRandomsAt r := by rw [hrandAt]; simp
    rw [gamma_randTerm_nz interp S (gClean r clsReal) (by decide), hc1 (10, 32) hm10]
    exact hfit.1.1.1.2.1 (10, 32) hm10
  have hlen10_g : (gamma interp S g (randTerm 10 32)).length = 32 :=
    hsig_eq 10 32 (by decide) (by decide) ▸ hlen10_c
  refine ⟨hc1, fun t ht => ?_, hCompat.2.2⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · rw [← hCompat.2.1 r.spkSigTerm (by simp), show r.spkSigTerm = setupPublic r 5 from rfl,
        Symbolic.Swarm.CREF.b1_setupPublic_5 r hNe]
    unfold DY.Libsignal.PQXDH.encodeEC
    rw [gamma_Sign, gamma_Sign, gamma_concat, gamma_concat, gamma_litByte_eq, gamma_litByte_eq,
        gamma_dhPk_real S (gClean r clsReal) hReal hlen10_c, gamma_dhPk_real S g hReal hlen10_g,
        hsig_eq 5 32 (by decide) (by decide), hsig_eq 11 64 (by decide) (by decide),
        hsig_eq 10 32 (by decide) (by decide)]
  · rw [← hCompat.2.1 r.pqpkPubTerm (by simp), show r.pqpkPubTerm = setupPublic r 6 from rfl,
        Symbolic.Swarm.CREF.b1_setupPublic_6 r hNe, gamma_KemPk, gamma_KemPk,
        hsig_eq 16 64 (by decide) (by decide)]
  · rw [← hCompat.2.1 r.pqpkSigTerm (by simp), show r.pqpkSigTerm = setupPublic r 7 from rfl,
        Symbolic.Swarm.CREF.b1_setupPublic_7 r hNe]
    unfold DY.Libsignal.PQXDH.encodeKEM
    rw [gamma_Sign, gamma_Sign, gamma_concat, gamma_concat, gamma_litByte_eq, gamma_litByte_eq,
        gamma_KemPk, gamma_KemPk, hsig_eq 5 32 (by decide) (by decide),
        hsig_eq 17 64 (by decide) (by decide), hsig_eq 16 64 (by decide) (by decide)]

attribute [local irreducible] Symbolic.BugInjection.hexBytes

private def evCoinsFast : Nat → HwBytes
  | 0 => hexBytes.go hexDigit (nfe_chars_of_hex (ev 0).coins)
  | 3 => hexBytes.go hexDigit (nfe_chars_of_hex (ev 3).coins)
  | 5 => hexBytes.go hexDigit (nfe_chars_of_hex (ev 5).coins)
  | 7 => hexBytes.go hexDigit (nfe_chars_of_hex (ev 7).coins)
  | 9 => hexBytes.go hexDigit (nfe_chars_of_hex (ev 9).coins)
  | 11 => hexBytes.go hexDigit (nfe_chars_of_hex (ev 11).coins)
  | 13 => hexBytes.go hexDigit (nfe_chars_of_hex (ev 13).coins)
  | 15 => hexBytes.go hexDigit (nfe_chars_of_hex (ev 15).coins)
  | 17 => hexBytes.go hexDigit (nfe_chars_of_hex (ev 17).coins)
  | 19 => hexBytes.go hexDigit (nfe_chars_of_hex (ev 19).coins)
  | 21 => hexBytes.go hexDigit (nfe_chars_of_hex (ev 21).coins)
  | _ => hexBytes.go hexDigit (nfe_chars_of_hex (ev 23).coins)

private def recvInFast : Nat → HwBytes
  | 3 => hexBytes.go hexDigit (nfe_chars_of_hex (ev 3).input)
  | 5 => hexBytes.go hexDigit (nfe_chars_of_hex (ev 5).input)
  | 7 => hexBytes.go hexDigit (nfe_chars_of_hex (ev 7).input)
  | 9 => hexBytes.go hexDigit (nfe_chars_of_hex (ev 9).input)
  | 11 => hexBytes.go hexDigit (nfe_chars_of_hex (ev 11).input)
  | 13 => hexBytes.go hexDigit (nfe_chars_of_hex (ev 13).input)
  | 15 => hexBytes.go hexDigit (nfe_chars_of_hex (ev 15).input)
  | 17 => hexBytes.go hexDigit (nfe_chars_of_hex (ev 17).input)
  | 19 => hexBytes.go hexDigit (nfe_chars_of_hex (ev 19).input)
  | 21 => hexBytes.go hexDigit (nfe_chars_of_hex (ev 21).input)
  | 23 => hexBytes.go hexDigit (nfe_chars_of_hex (ev 23).input)
  | _ => hexBytes.go hexDigit (nfe_chars_of_hex (ev 24).input)

local macro "prove_hex_fast" e:term : tactic =>
  `(tactic| (
    have h1 : $e = hexBytes (nfe_str_of_hex $e) := rfl
    have h2 : (nfe_str_of_hex $e) = String.ofList (nfe_chars_of_hex $e) := rfl
    rw [h1, h2, hexBytes_ofList]; rfl))

private theorem evCoins_eq_fast {k : Nat}
    (hk : k ∈ ([0, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23] : List Nat)) :
    (ev k).coins = evCoinsFast k := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · prove_hex_fast (ev 0).coins
  · prove_hex_fast (ev 3).coins
  · prove_hex_fast (ev 5).coins
  · prove_hex_fast (ev 7).coins
  · prove_hex_fast (ev 9).coins
  · prove_hex_fast (ev 11).coins
  · prove_hex_fast (ev 13).coins
  · prove_hex_fast (ev 15).coins
  · prove_hex_fast (ev 17).coins
  · prove_hex_fast (ev 19).coins
  · prove_hex_fast (ev 21).coins
  · prove_hex_fast (ev 23).coins

private theorem recvIn_eq_fast {k : Nat}
    (hk : k ∈ ([3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 24] : List Nat)) :
    (ev k).input = recvInFast k := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · prove_hex_fast (ev 3).input
  · prove_hex_fast (ev 5).input
  · prove_hex_fast (ev 7).input
  · prove_hex_fast (ev 9).input
  · prove_hex_fast (ev 11).input
  · prove_hex_fast (ev 13).input
  · prove_hex_fast (ev 15).input
  · prove_hex_fast (ev 17).input
  · prove_hex_fast (ev 19).input
  · prove_hex_fast (ev 21).input
  · prove_hex_fast (ev 23).input
  · prove_hex_fast (ev 24).input

attribute [local irreducible] Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.NfeParse.ev

private theorem ratchet_dhPk_lookup_ok :
    ((lookupRealDagDhPk w0.aliceId == some (evictedPubOfIdx ⟨0, by decide⟩)) &&
     (lookupRealDagDhPk w0.spk == some (evictedPubOfIdx ⟨2, by decide⟩)) &&
     (lookupRealDagDhPk ((evCoinsFast 0).drop 160 |>.take 32) ==
       some (evictedPubOfIdx (ratchetTsSecretIdx 24))) &&
     (lookupRealDagDhPk ((evCoinsFast 3).take 32) ==
       some (evictedPubOfIdx (ratchetTsSecretIdx 45))) &&
     ((List.range 10).all fun h =>
       lookupRealDagDhPk ((evCoinsFast (5 + 2 * h)).take 32) ==
         some (evictedPubOfIdx (ratchetTsSecretIdx (55 + 14 * h + 7))))) = true := by
  rfl_kernel

private theorem ikA_pub_eq_real {interp : ExternInterpretation}
    {W : CryptoVerification.SignalSession.CliHooks} {r : ProtocolSetup}
    (hfit : evictedCompFitsReal (interp, W) r) :
    pubBytes interp (secretBytes r 0) = evictedPubOfIdx ⟨0, by decide⟩ := by
  have hc := ratchet_dhPk_lookup_ok; simp only [Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨hlen, hpub⟩ := lookupRealDagDhPk_sound hc.1.1.1.1
  rw [hfit.1.1.2.2.2.2.2.2.1]; unfold pubBytes
  exact (interp_x25519Pub_real hfit.1.2.2 hlen).trans hpub

private theorem gamma_dhPk_ratchetTs_real {interp : ExternInterpretation}
    {W : CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {ts : Nat}
    (hfit : evictedCompFitsReal (interp, W) r) (hts : ts ∈ ratchetKeyTimestamps) :
    gamma interp S (gClean r clsReal) (dhPk (rnd ts 32)) =
      evictedPubOfIdx (ratchetTsSecretIdx ts) := by
  have hc := ratchet_dhPk_lookup_ok; simp only [Bool.and_eq_true, beq_iff_eq] at hc
  have hwh : ∀ h < 10, lookupRealDagDhPk ((gClean r clsReal).σ (55 + 14 * h + 7) 32) =
      some (evictedPubOfIdx (ratchetTsSecretIdx (55 + 14 * h + 7))) := fun h hh => by
    rw [gClean_sigma_whisper_dhs r clsReal hh, evCoins_eq_fast (by
      rcases (show h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 6 ∨ h = 7 ∨
        h = 8 ∨ h = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        decide)]
    exact beq_iff_eq.mp (List.all_eq_true.mp hc.2 h (List.mem_range.mpr hh))
  have hlk : lookupRealDagDhPk ((gClean r clsReal).σ ts 32) =
      some (evictedPubOfIdx (ratchetTsSecretIdx ts)) := by
    simp only [ratchetKeyTimestamps, List.mem_cons, List.not_mem_nil, or_false] at hts
    rcases hts with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [gClean_sigma_lt22 r clsReal (by decide)]
      have hsec2 : secretBytes r 2 = r.fresh 10 32 := by
        unfold secretBytes
        rw [setupRandomsAt_eq_std (r_alice_eq_real hfit) (r_bob_eq_real hfit)
          (r_withOpk_eq_real hfit)]; rfl
      rw [← hsec2, hfit.1.1.2.2.2.2.2.2.2.2.1]; exact hc.1.1.1.2
    · rw [gClean_sigma_24]; unfold DY.Libsignal.Composed.Refinement.slice
      rw [evCoins_eq_fast (by decide)]; exact hc.1.1.2
    · rw [gClean_sigma_45, evCoins_eq_fast (by decide)]; exact hc.1.2
    · exact hwh 0 (by decide)
    · exact hwh 1 (by decide)
    · exact hwh 2 (by decide)
    · exact hwh 3 (by decide)
    · exact hwh 4 (by decide)
    · exact hwh 5 (by decide)
    · exact hwh 6 (by decide)
    · exact hwh 7 (by decide)
    · exact hwh 8 (by decide)
    · exact hwh 9 (by decide)
  obtain ⟨hlen, hpub⟩ := lookupRealDagDhPk_sound hlk
  have hgam : gamma interp S (gClean r clsReal) (randTerm ts 32) = (gClean r clsReal).σ ts 32 :=
    gamma_randTerm_nz interp S (gClean r clsReal) (by decide : 32 ≠ 0)
  rw [show rnd ts 32 = randTerm ts 32 from rfl,
      gamma_dhPk_real S (gClean r clsReal) hfit.1.2.2 (hgam.symm ▸ hlen), hgam]
  exact hpub

theorem gamma_ratchetKeyTimestamps_inj_real {interp : ExternInterpretation}
    {W : CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {ts₁ ts₂ : Nat}
    (hfit : evictedCompFitsReal (interp, W) r)
    (h1 : ts₁ ∈ ratchetKeyTimestamps) (h2 : ts₂ ∈ ratchetKeyTimestamps)
    (heq : gamma interp S (gClean r clsReal) (dhPk (rnd ts₁ 32)) =
           gamma interp S (gClean r clsReal) (dhPk (rnd ts₂ 32))) :
    ts₁ = ts₂ := by
  rw [gamma_dhPk_ratchetTs_real hfit h1, gamma_dhPk_ratchetTs_real hfit h2] at heq
  have hidx := evictedPubOfIdx_inj heq
  simp only [ratchetKeyTimestamps, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
  rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | (simp [ratchetTsSecretIdx] at hidx)

/-! ## 2. Direct Wire Output Equations and Representation Membership Under `RealSpqrMatch` -/

private theorem send_wires_dagBytes_check :
    ((recvInFast 24 == preKeyWire none 7#32 9#32 w0.regIdA
       (ecKey (evictedPubOfIdx ⟨0, by decide⟩)) (dagBytes 68) (dagBytes 73)
       (dagBytes (sendWmacId 0))) &&
     (recvInFast 3 == preKeyWire none 7#32 9#32 w0.regIdA
       (ecKey (evictedPubOfIdx ⟨0, by decide⟩)) (dagBytes 68) (dagBytes 73)
       (dagBytes (sendWmacId 1))) &&
     ((List.range 10).all fun h =>
       recvInFast (5 + 2 * h) == wireWhisperTag :: dagBytes (sendWmacId (2 + h)))) = true := by
  rfl_kernel

private theorem prekey_out_real {interp : ExternInterpretation}
    {W : CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {sIdx kIn : Nat}
    (hfit : evictedCompFitsReal (interp, W) r) (hSpqrMatch : RealSpqrMatch S)
    (hCompat : GhostAndSemMatchSetup interp r S (gClean r clsReal))
    (hs : sIdx < 12) (hkin : kIn ∈ ([3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 24] : List Nat))
    (hchk : recvInFast kIn = preKeyWire none 7#32 9#32 w0.regIdA
      (ecKey (evictedPubOfIdx ⟨0, by decide⟩)) (dagBytes 68) (dagBytes 73)
      (dagBytes (sendWmacId sIdx))) :
    (ev kIn).input = preKeyWire none 7#32 9#32 r.regIdA
      (ecKey (pubBytes interp (secretBytes r 0)))
      (gamma interp S (gClean r clsReal) o1.ek)
      (gamma interp S (gClean r clsReal) o1.ct)
      (gamma interp S (gClean r clsReal) (cleanSendMsg clsReal sIdx)) := by
  obtain ⟨hek, hct, hsends⟩ := cleanSendMsg_gamma_eq_real hfit.1.2.1 hfit.1.2.2
    (realSpqrSemantics_of_match hSpqrMatch) (gClean_pinned_real hfit hCompat)
  rw [recvIn_eq_fast hkin, hchk, hfit.1.1.2.2.1, ikA_pub_eq_real hfit, hek, hct, hsends sIdx hs]

private theorem ev1_out_real {interp : ExternInterpretation}
    {W : CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    (hfit : evictedCompFitsReal (interp, W) r) (hSpqrMatch : RealSpqrMatch S)
    (hCompat : GhostAndSemMatchSetup interp r S (gClean r clsReal)) :
    (ev 1).exit = some (0, preKeyWire none 7#32 9#32 r.regIdA
      (ecKey (pubBytes interp (secretBytes r 0)))
      (gamma interp S (gClean r clsReal) o1.ek)
      (gamma interp S (gClean r clsReal) o1.ct)
      (gamma interp S (gClean r clsReal) (m1Clean clsReal))) := by
  have hc := send_wires_dagBytes_check; simp only [Bool.and_eq_true] at hc
  rw [ev1_to_ev24, prekey_out_real hfit hSpqrMatch hCompat (by decide) (by decide)
    (beq_iff_eq.mp hc.1.1)]; rfl

private theorem ev2_out_real {interp : ExternInterpretation}
    {W : CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    (hfit : evictedCompFitsReal (interp, W) r) (hSpqrMatch : RealSpqrMatch S)
    (hCompat : GhostAndSemMatchSetup interp r S (gClean r clsReal)) :
    (ev 2).exit = some (0, preKeyWire none 7#32 9#32 r.regIdA
      (ecKey (pubBytes interp (secretBytes r 0)))
      (gamma interp S (gClean r clsReal) o1.ek)
      (gamma interp S (gClean r clsReal) o1.ct)
      (gamma interp S (gClean r clsReal) (m2Clean clsReal))) := by
  have hc := send_wires_dagBytes_check; simp only [Bool.and_eq_true] at hc
  rw [ev2_to_ev3, prekey_out_real hfit hSpqrMatch hCompat (by decide) (by decide)
    (beq_iff_eq.mp hc.1.2)]; rfl

private theorem whisper_out_real {interp : ExternInterpretation}
    {W : CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {h : Nat}
    (hfit : evictedCompFitsReal (interp, W) r) (hSpqrMatch : RealSpqrMatch S)
    (hCompat : GhostAndSemMatchSetup interp r S (gClean r clsReal)) (hh : h < 10) :
    (ev (4 + 2 * h)).exit =
      some (0, wireWhisperTag ::
        gamma interp S (gClean r clsReal)
          (cleanRecvTerm r clsReal cleanSpqrIdxs (5 + 2 * h))) := by
  obtain ⟨_, _, hsends⟩ := cleanSendMsg_gamma_eq_real hfit.1.2.1 hfit.1.2.2
    (realSpqrSemantics_of_match hSpqrMatch) (gClean_pinned_real hfit hCompat)
  have hc := send_wires_dagBytes_check; simp only [Bool.and_eq_true] at hc
  have hw := (whisper_wire_eq (hr_mem_whisper hh) (by omega)).1
  rw [show 5 + 2 * h - 1 = 4 + 2 * h by omega] at hw
  have hmem_in : 5 + 2 * h ∈ ([3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 24] : List Nat) := by
    rcases (show h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 6 ∨ h = 7 ∨
        h = 8 ∨ h = 9 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hterm_eq : cleanRecvTerm r clsReal cleanSpqrIdxs (5 + 2 * h) =
      cleanSendMsg clsReal (2 + h) := by
    rw [cleanRecvTerm_eq_r0_real hfit]
    have hsum := (summary_at_whisperOrReplay clsReal cleanSpqrIdxs (hr_mem_whisper hh)).2.2.2.2
    simpa only [show ¬ (5 + 2 * h = 24) by omega, ↓reduceIte,
      show (5 + 2 * h - 5) / 2 + 2 = 2 + h by omega] using hsum
  rw [hw, recvIn_eq_fast hmem_in, beq_iff_eq.mp (List.all_eq_true.mp hc.2 h (List.mem_range.mpr hh)),
      hterm_eq, hsends (2 + h) (by omega)]

theorem trClean3_sent_eqs_real {iw : Symbolic.BugInjection.cliCompShape.Interp}
    {r : ProtocolSetup} (hfit : evictedCompFitsReal iw r) :
    (runTrace r (ssClean clsReal cleanSpqrIdxs 3)).getMessageSentAt 25 = some o1.ek ∧
    (runTrace r (ssClean clsReal cleanSpqrIdxs 3)).getMessageSentAt 26 = some o1.ct ∧
    (runTrace r (ssClean clsReal cleanSpqrIdxs 3)).getMessageSentAt 44 =
      some (m2Clean clsReal) := by
  rw [runTrace_eq_r0_real hfit]
  have hrun3 : runTrace r0 (ssClean clsReal cleanSpqrIdxs 3) = trClean3 clsReal := by
    unfold runTrace; rw [setupTrace_eq_t4 r0_fits_pinned]
    dsimp only [ssClean, cleanCallSteps, List.cons_append, List.take, runSteps]
    rw [(s0_next_ok).1, (s1_next_ok clsReal).1, (s2_next_ok clsReal).1]
  rw [hrun3]
  have h53 : t5 ≤ trClean3 clsReal := DY.Trace.le_trans _ _ _ (encTrGen_le ..) (encTrGen_le ..)
  have hat25 : (trClean3 clsReal).at? 25 = some (NetE o1.ek) :=
    at?_mono h53 (by
      rw [t5_def_eq]
      exact at?_mono (le_append_of_le (le_append_of_le (le_append_of_le
        (le_append_of_le (DY.Trace.append_le _ _) _) _) _) _)
        (at?_append_at _ _ (by simp only [append_len, t4_length])))
  have hat26 : (trClean3 clsReal).at? 26 = some (NetE o1.ct) :=
    at?_mono h53 (by
      rw [t5_def_eq]
      exact at?_mono (le_append_of_le (le_append_of_le (le_append_of_le
        (DY.Trace.append_le _ _) _) _) _)
        (at?_append_at _ _ (by simp only [append_len, t4_length])))
  have hat44 : (trClean3 clsReal).at? 44 = some (NetE (m2Clean clsReal)) := by
    dsimp only [trClean3, encTrGen, m2Clean]
    rw [show rnd (trClean2 clsReal).length 32 = pt2Clean by rw [trClean2_length]; rfl,
        show rnd ((trClean2 clsReal).length + 1) (clsReal 1) = coins2Clean clsReal by
          rw [trClean2_length]; rfl]
    exact at?_append_at _ _ (by simp only [append_len, trClean2_length])
  simp only [DY.Trace.getMessageSentAt_eq_1, hat25, hat26, hat44, and_self]

private theorem dhsA_rk_len_real {interp : ExternInterpretation}
    {W : CryptoVerification.SignalSession.CliHooks}
    (r : ProtocolSetup) (S : OpaqueSymbolSemantics) (hfit : evictedCompFitsReal (interp, W) r) :
    (gamma interp S (gClean r clsReal) (dhPk (rnd 24 32))).length = 32 := by
  rw [gamma_dhPk_ratchetTs_real (S := S) hfit (by decide)]; exact evictedPubOfIdx_len _

theorem cleanPreKeyRep_mem_real {interp : ExternInterpretation}
    {W : CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    (hfit : evictedCompFitsReal (interp, W) r) (hSpqrMatch : RealSpqrMatch S)
    (hCompat : GhostAndSemMatchSetup interp r S (gClean r clsReal)) :
    cleanPreKeyRep r clsReal cleanSpqrIdxs ∈
      preKeyRepresentationsOn interp r S (gClean r clsReal)
        (runTrace r (ssClean clsReal cleanSpqrIdxs 3)) (ev 3).input ∧
    OpkNamed r (ev 3).input false := by
  rw [(cleanPreKeyRep_eq_r0_real hfit clsReal cleanSpqrIdxs).trans (cleanPreKeyRep_eq r0_fits_pinned)]
  obtain ⟨hs25, hs26, hs44⟩ := trClean3_sent_eqs_real hfit
  obtain ⟨_, p₃, hp₃, _, _, _⟩ := ev3_preKey_fields
  have hfull := ev3_full_fields hp₃
  have hev3_in : (ev 3).input = preKeyWire none 7#32 9#32 r.regIdA
      (ecKey (pubBytes interp (secretBytes r 0)))
      (gamma interp S (gClean r clsReal) o1.ek)
      (gamma interp S (gClean r clsReal) o1.ct)
      (gamma interp S (gClean r clsReal) (m2Clean clsReal)) := by
    have hcomb := ev2_to_ev3.symm.trans (ev2_out_real hfit hSpqrMatch hCompat)
    injection hcomb with hpair; exact (Prod.mk.inj hpair).2
  obtain ⟨_, hp₃_ct, hp₃_bk, hp₃_msg⟩ :=
    parsePreKeyWire_preKeyWire_inv hev3_in (by rw [recvIn_eq_fast (by decide)]; decide) hp₃
  have hopk : OpkNamed r (ev 3).input false := ⟨p₃, hp₃, hfull.2.2.1⟩
  have hbk_take : p₃.baseKey.take 33 = ecKey (gamma interp S (gClean r clsReal) o1.ek) := by
    rw [List.take_of_length_le (Nat.le_of_eq (by rw [hfull.2.2.2.2.2.1]; decide)), hp₃_bk]
  have hik_take : p₃.identityKey.take 33 = ecKey (pubBytes interp (secretBytes r 0)) := by
    rw [hfull.2.2.2.2.2.2.1, ikA_pub_eq_real hfit]
    exact List.take_of_length_le (Nat.le_of_eq (by decide))
  have hver : p₃.version = 4 := by
    have hp' := hp₃; rw [hev3_in] at hp'
    simp only [parsePreKeyWire, preKeyWire, ↓reduceIte,
      DY.Libsignal.Composed.Refinement.parsePreKey] at hp'
    split at hp'
    · cases hp'
    · split at hp'
      · cases hp'
      · split at hp'
        · split at hp'
          · split at hp'
            · injection hp' with hp'; subst hp'; dsimp only; decide
            · cases hp'
          · cases hp'
        · cases hp'
  exact ⟨⟨getMessageSentAt_attackerKnows hs25, getMessageSentAt_attackerKnows hs26,
    getMessageSentAt_attackerKnows hs44,
    ⟨p₃, hp₃, hbk_take, hp₃_ct, hp₃_msg, hver, by rw [hfull.2.1, hfit.1.1.2.2.2.2.1]; rfl,
      by rw [hfull.2.2.2.1, hfit.1.1.2.2.2.2.2.1]; rfl, hik_take, false, hopk⟩,
    p₃, hp₃, encMsg_faithfulInner hp₃_msg.symm (dhsA_rk_len_real r S hfit)
      (tryFrom_of_parsePreKeyWire hp₃)⟩, hopk⟩

theorem cleanRecvTerm_mem_whisper_real {interp : ExternInterpretation}
    {W : CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {h : Nat}
    (hfit : evictedCompFitsReal (interp, W) r) (hSpqrMatch : RealSpqrMatch S)
    (hCompat : GhostAndSemMatchSetup interp r S (gClean r clsReal)) (hh : h < 10) :
    cleanRecvTerm r clsReal cleanSpqrIdxs (5 + 2 * h) ∈
      recvRepresentationsOn interp S (gClean r clsReal)
        (runTrace r (ssClean clsReal cleanSpqrIdxs (5 + 2 * h)))
        ((ev (5 + 2 * h)).input.drop 1) := by
  have w := Classical.choice (cleanHalfRound_at r0_fits_pinned validCoinLens_clsReal hh)
  have hw_eq := whisper_wire_eq (hr_mem_whisper hh) (by omega)
  rw [show 5 + 2 * h - 1 = 4 + 2 * h by omega] at hw_eq
  have hcomb := hw_eq.1.symm.trans (whisper_out_real hfit hSpqrMatch hCompat hh)
  injection hcomb with hpair
  have hdrop : (ev (5 + 2 * h)).input.drop 1 =
      gamma interp S (gClean r clsReal) (cleanRecvTerm r clsReal cleanSpqrIdxs (5 + 2 * h)) := by
    rw [(Prod.mk.inj hpair).2]; rfl
  have hak := getMessageSentAt_attackerKnows (show
      (runTrace r (ssClean clsReal cleanSpqrIdxs (5 + 2 * h))).getMessageSentAt (55 + 14 * h + 6) =
        some (cleanRecvTerm r clsReal cleanSpqrIdxs (5 + 2 * h)) by
    rw [runTrace_eq_r0_real hfit, cleanRecvTerm_eq_r0_real hfit]; exact w.msg_sent)
  rw [cleanRecvTerm_eq_r0_real hfit _ _ _, w.term_eq] at hak hdrop ⊢
  exact encMsg_mem_recvRepresentationsOn hak hdrop.symm
    (by rw [w.inv.dhs_eq.1, gamma_dhPk_ratchetTs_real (S := S) hfit w.inv.ts_mem]
        exact evictedPubOfIdx_len _)

theorem cleanRecvTerm_mem_24_real {interp : ExternInterpretation}
    {W : CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {p : PreKeyFields}
    (hfit : evictedCompFitsReal (interp, W) r) (hSpqrMatch : RealSpqrMatch S)
    (hCompat : GhostAndSemMatchSetup interp r S (gClean r clsReal))
    (hp : parsePreKeyWire (ev 24).input = some p) :
    cleanRecvTerm r clsReal cleanSpqrIdxs 24 ∈
      recvRepresentationsOn interp S (gClean r clsReal)
        (runTrace r (ssClean clsReal cleanSpqrIdxs 24)) p.message := by
  have hsent : (runTrace r (ssClean clsReal cleanSpqrIdxs 24)).getMessageSentAt 37 =
      some (m1Clean clsReal) := by
    rw [runTrace_eq_r0_real hfit, DY.Trace.getMessageSentAt_eq_1]
    have h2_le_24 : trClean2 clsReal ≤ runTrace r0 (ssClean clsReal cleanSpqrIdxs 24) := by
      unfold runTrace ssClean
      rw [setupTrace_eq_t4 r0_fits_pinned, List.take_of_length_le (by rw [cleanCallSteps_length]),
          ← List.take_append_drop 2 (cleanCallSteps clsReal cleanSpqrIdxs), runSteps_append]
      dsimp only [cleanCallSteps, List.cons_append, List.take, runSteps]
      rw [(s0_next_ok).1, (s1_next_ok clsReal).1]; exact runSteps_le _ _
    have hm1 : (trClean2 clsReal).at? 37 = some (NetE (m1Clean clsReal)) := by
      dsimp only [trClean2, encTrGen, m1Clean]
      rw [show rnd t5.length 32 = pt1Clean by rw [t5_length]; rfl,
          show rnd (t5.length + 1) (clsReal 0) = coins1Clean clsReal by rw [t5_length]; rfl]
      exact at?_append_at _ _ (by simp only [append_len, t5_length])
    rw [at?_mono h2_le_24 hm1]
  have hev24_in : (ev 24).input = preKeyWire none 7#32 9#32 r.regIdA
      (ecKey (pubBytes interp (secretBytes r 0)))
      (gamma interp S (gClean r clsReal) o1.ek)
      (gamma interp S (gClean r clsReal) o1.ct)
      (gamma interp S (gClean r clsReal) (m1Clean clsReal)) := by
    have hcomb := ev1_to_ev24.symm.trans (ev1_out_real hfit hSpqrMatch hCompat)
    injection hcomb with hpair; exact (Prod.mk.inj hpair).2
  obtain ⟨_, _, _, hp_msg⟩ :=
    parsePreKeyWire_preKeyWire_inv hev24_in (by rw [recvIn_eq_fast (by decide)]; decide) hp
  rw [cleanRecvTerm_eq_r0_real hfit, cleanRecvTerm_24_eq r0_fits_pinned]
  exact encMsg_mem_recvRepresentationsOn (getMessageSentAt_attackerKnows hsent)
    hp_msg.symm (dhsA_rk_len_real r S hfit)

/-! ## 3. Polymorphic `RunMatches`, `Explains`, and Acceptance -/

private def cleanInitIds (m : Nat) : Option BundlePreKeyIds :=
  if m = 0 then none else some (none, 7#32, 9#32)

private theorem runMatches_clean_0_real {interp : ExternInterpretation}
    {W : CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    (hfit : evictedCompFitsReal (interp, W) r)
    (hCompat : GhostAndSemMatchSetup interp r S (gClean r clsReal)) :
    RunMatches interp r S (gClean r clsReal) (setupTrace r)
      (.aliceStart "alice" "bob" 4 6 bh1) (ev 0)
      (stepView (.aliceStart "alice" "bob" 4 6 bh1) (setupTrace r) (runWrapped (ev 0))) none := by
  obtain ⟨hp0, hcmd0, hex0, _⟩ := ev0_cmd_and_exit
  obtain ⟨hlen_in, hbyte4, _, hsl46, hsl79, hsl147, hsl1716, _⟩ := ev0_bundle_slices
  have hNe : r.alice ≠ r.bob := by rw [r_alice_eq_real hfit, r_bob_eq_real hfit]; decide
  rw [setupTrace_eq_r0_real hfit, setupTrace_eq_t4 r0_fits_pinned]
  refine ⟨rfl, by rw [hp0]; rfl, by rw [hcmd0]; trivial, (r_bob_eq_real hfit).symm,
    (s0_next_ok).2, ⟨[], hex0⟩, rfl,
    ⟨.recv, [dhPk spkB, DY.Signature.sign ikB spkNonce (DY.Libsignal.PQXDH.encodeEC (dhPk spkB)),
        kemPk pqskB, DY.Signature.sign ikB pqNonce (DY.Libsignal.PQXDH.encodeKEM (kemPk pqskB))],
      .bundle, none⟩,
    rngEntry (randTerm 22 32) :: (kyberCoinEntries (randTerm 23 32) ++
      [{ rngEntry (randTerm 24 32) with anchor := some 27 }]),
    [], by rw [stepView_s0, List.append_nil], ?_,
    drawsMatch_alice_init interp r S (gClean r clsReal) ev0_coins_facts.1 ev0_coins_facts.2.2.2.1
      ev0_coins_facts.2.2.2.2.2 (gClean_sigma_22 r clsReal 32) (gClean_sigma_23 r clsReal 32)
      (gClean_sigma_24 r clsReal 32),
    by unfold OutputsMatch; rw [hex0, hcmd0]; rfl, trivial, fun _ _ => trivial⟩
  refine ⟨by unfold inputKind; rw [hcmd0], ⟨hlen_in, ?_, ?_, ?_, ?_⟩, hbyte4⟩
  · rw [DY.Libsignal.PQXDH.Refinement.BundleBlob.spkPub, hsl46,
        gamma_dhPk_ratchetTs_real (S := S) hfit (by decide)]; rfl
  · rw [DY.Libsignal.PQXDH.Refinement.BundleBlob.spkSig, hsl79, ← hfit.1.1.2.2.2.2.2.2.2.2.2.1,
        ← (show gamma interp S (gClean r clsReal) (setupPublic r 5) = r.opaqueBytes (setupPublic r 5)
          from hCompat.2.1 r.spkSigTerm (by simp)), Symbolic.Swarm.CREF.b1_setupPublic_5 r hNe]; rfl
  · rw [DY.Libsignal.PQXDH.Refinement.BundleBlob.kpkPub, hsl147, ← hfit.1.1.2.2.2.2.2.2.2.2.2.2.1,
        ← (show gamma interp S (gClean r clsReal) (setupPublic r 6) = r.opaqueBytes (setupPublic r 6)
          from hCompat.2.1 r.pqpkPubTerm (by simp)), Symbolic.Swarm.CREF.b1_setupPublic_6 r hNe]; rfl
  · rw [DY.Libsignal.PQXDH.Refinement.BundleBlob.kpkSig, hsl1716, ← hfit.1.1.2.2.2.2.2.2.2.2.2.2.2.1,
        ← (show gamma interp S (gClean r clsReal) (setupPublic r 7) = r.opaqueBytes (setupPublic r 7)
          from hCompat.2.1 r.pqpkSigTerm (by simp)), Symbolic.Swarm.CREF.b1_setupPublic_7 r hNe]; rfl

private theorem runMatches_clean_prekeySend {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {tr : ExecTrace}
    {stH pqH tsPt tsCoins sIdx k : Nat} {m : Bytes}
    (hp : (ev k).party = "alice")
    (hcmd : (ev k).cmd = .send ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩)
    (hok : (Step.messageEncrypt "alice" stH (clsReal sIdx) pqH).ok tr = true)
    (hview : stepView (.messageEncrypt "alice" stH (clsReal sIdx) pqH) tr (runWrapped (ev k)) =
      ⟨.pt, [randTerm tsPt 32], .single, none⟩ ::
        ([rngEntry (randTerm tsCoins 64)] ++ [⟨.send, [o1.ek, o1.ct, m], .preKeySend, none⟩]))
    (hpt : (gClean r clsReal).σ tsPt 32 = (ev k).input)
    (hcoins_len : 64 ≤ (ev k).coins.length)
    (hcoins : (gClean r clsReal).σ tsCoins 64 = (ev k).coins.take 64)
    (hex : (ev k).exit = some (0, preKeyWire none 7#32 9#32 r.regIdA
      (ecKey (pubBytes interp (secretBytes r 0)))
      (gamma interp S (gClean r clsReal) o1.ek)
      (gamma interp S (gClean r clsReal) o1.ct)
      (gamma interp S (gClean r clsReal) m))) :
    RunMatches interp r S (gClean r clsReal) tr
      (.messageEncrypt "alice" stH (clsReal sIdx) pqH) (ev k)
      (stepView (.messageEncrypt "alice" stH (clsReal sIdx) pqH) tr (runWrapped (ev k)))
      (some (none, 7#32, 9#32)) :=
  ⟨rfl, by rw [hp]; rfl, by rw [hcmd]; trivial, trivial, hok, ⟨_, hex⟩, rfl,
   ⟨.pt, [randTerm tsPt 32], .single, none⟩, [rngEntry (randTerm tsCoins 64)],
   [⟨.send, [o1.ek, o1.ct, m], .preKeySend, none⟩], hview,
   ⟨by unfold inputKind; rw [hcmd], by
     simp only [List.map_cons, List.map_nil,
       gamma_randTerm_nz interp S (gClean r clsReal) (by decide : 32 ≠ 0), hpt]⟩,
   drawsMatch_take interp r S (gClean r clsReal) (by decide) hcoins_len hcoins,
   by unfold OutputsMatch; rw [hex, hcmd]; exact ⟨_, rfl, rfl, none, 7#32, 9#32, rfl, rfl⟩,
   trivial, fun _ _ => trivial⟩

private theorem runMatches_clean_3_real {interp : ExternInterpretation}
    {W : CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    (hfit : evictedCompFitsReal (interp, W) r) (hSpqrMatch : RealSpqrMatch S)
    (hCompat : GhostAndSemMatchSetup interp r S (gClean r clsReal))
    (hex3 : Explains interp r S (gClean r clsReal) (ssClean clsReal cleanSpqrIdxs 3)
      (visClean r clsReal 3) (trace0.take 3)) :
    RunMatches interp r S (gClean r clsReal) (runTrace r (ssClean clsReal cleanSpqrIdxs 3))
      (.bobStart "bob" "alice" kh1 1 mhClean3 40 (cleanSpqrIdxs 3)) (ev 3)
      (stepView (.bobStart "bob" "alice" kh1 1 mhClean3 40 (cleanSpqrIdxs 3))
        (runTrace r (ssClean clsReal cleanSpqrIdxs 3)) (runWrapped (ev 3)))
      (some (none, 7#32, 9#32)) := by
  have hrun3 : runTrace r (ssClean clsReal cleanSpqrIdxs 3) = trClean3 clsReal := by
    rw [runTrace_eq_r0_real hfit]; unfold runTrace
    rw [setupTrace_eq_t4 r0_fits_pinned]
    dsimp only [ssClean, cleanCallSteps, List.cons_append, List.take, runSteps]
    rw [(s0_next_ok).1, (s1_next_ok clsReal).1, (s2_next_ok clsReal).1]
  have hp3 : (ev 3).party = "bob" := by unfold ev; rfl
  obtain ⟨peer3, hcmd3⟩ : ∃ peer, (ev 3).cmd = .recv peer := by unfold ev; exact ⟨_, rfl⟩
  obtain ⟨hrep3, hopk3⟩ := cleanPreKeyRep_mem_real hfit hSpqrMatch hCompat
  rw [(cleanPreKeyRep_eq_r0_real hfit clsReal cleanSpqrIdxs).trans (cleanPreKeyRep_eq r0_fits_pinned)]
    at hrep3
  have hbks_nil := Symbolic.Proofs.Tests.CliNonvacuity.RecvNoCollisionAux.bobDoneBaseKeys_eq_nil_of_no_recv
    hfit.1.1.1 hex3 (by decide +kernel)
  refine ⟨rfl, by rw [hp3]; rfl, by rw [hcmd3]; trivial, (r_alice_eq_real hfit).symm,
    by rw [hrun3]; exact (s3_next_ok clsReal).2, ⟨_, ev3_pt_eq_ev2⟩, rfl,
    ⟨.recv, [o1.ek, o1.ct, m2Clean clsReal], .preKeyRecv, none⟩, [rngEntry (randTerm 45 32)],
    [⟨.accept, [pt2Clean], .single, some 47⟩],
    by rw [hrun3]; exact stepView_s3 clsReal (runWrapped (ev 3)),
    ⟨by unfold inputKind; rw [hcmd3], hrep3.2.2.2.1, hopk3⟩,
    drawsMatch_take interp r S (gClean r clsReal) (by decide)
      (active_recv_coins_ge_32 (by decide) (by decide)) (gClean_sigma_45 r clsReal 32),
    ?_, hrep3, fun p _ => by dsimp only; rw [hbks_nil]; rintro ⟨_, ⟨⟩, _⟩⟩
  unfold OutputsMatch; rw [ev3_pt_eq_ev2, hcmd3]
  refine ⟨_, rfl, rfl, ?_⟩
  simp only [List.map_cons, List.map_nil, show pt2Clean = randTerm 38 32 from rfl,
    gamma_randTerm_nz interp S (gClean r clsReal) (by decide : 32 ≠ 0), gClean_sigma_38]

private theorem runMatches_clean_whisper_send_real {interp : ExternInterpretation}
    {W : CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {h : Nat}
    (hfit : evictedCompFitsReal (interp, W) r) (hSpqrMatch : RealSpqrMatch S)
    (hCompat : GhostAndSemMatchSetup interp r S (gClean r clsReal)) (hh : h < 10) :
    RunMatches interp r S (gClean r clsReal)
      (runTrace r (ssClean clsReal cleanSpqrIdxs (4 + 2 * h)))
      (.messageEncrypt (hrSender h) (hrStHSend h) (clsReal (2 + h)) (55 + 14 * h + 2))
      (ev (4 + 2 * h))
      (stepView (.messageEncrypt (hrSender h) (hrStHSend h) (clsReal (2 + h)) (55 + 14 * h + 2))
        (runTrace r (ssClean clsReal cleanSpqrIdxs (4 + 2 * h))) (runWrapped (ev (4 + 2 * h))))
      (some (none, 7#32, 9#32)) := by
  have w := Classical.choice (cleanHalfRound_at r0_fits_pinned validCoinLens_clsReal hh)
  obtain ⟨hp, _, hcmd⟩ := hr_send_party_cmd hh
  have hwrap : runWrapped (ev (4 + 2 * h)) = false := by
    rw [← sendCallOf_whisper hh]; exact send_runWrapped_whisper (by omega) (by omega)
  have hex := whisper_out_real hfit hSpqrMatch hCompat hh
  have hcoins : 64 ≤ (ev (4 + 2 * h)).coins.length := by
    rw [← sendCallOf_whisper hh]; exact send_coins_ge_64 (s := 2 + h) (by omega)
  refine ⟨rfl, by rw [hp]; rfl, by rw [hcmd]; trivial, trivial,
    by rw [runTrace_eq_r0_real hfit]; exact w.ok_send, ⟨_, hex⟩, rfl,
    ⟨.pt, [randTerm (55 + 14 * h) 32], .single, none⟩, [rngEntry (randTerm (55 + 14 * h + 1) 64)],
    [⟨.send, [cleanRecvTerm r clsReal cleanSpqrIdxs (5 + 2 * h)], .whisper, none⟩],
    by rw [hwrap, runTrace_eq_r0_real hfit, cleanRecvTerm_eq_r0_real hfit]; exact w.view_send,
    ⟨by unfold inputKind; rw [hcmd], by
      simp only [List.map_cons, List.map_nil,
        gamma_randTerm_nz interp S (gClean r clsReal) (by decide : 32 ≠ 0),
        gClean_sigma_whisper_pt r clsReal hh]⟩,
    drawsMatch_take interp r S (gClean r clsReal) (by decide) hcoins
      (gClean_sigma_whisper_coins r clsReal hh),
    by unfold OutputsMatch; rw [hex, hcmd]; exact ⟨_, rfl, rfl, _, rfl, rfl⟩,
    trivial, fun _ _ => trivial⟩

private theorem runMatches_clean_whisper_recv_real {interp : ExternInterpretation}
    {W : CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {h : Nat}
    (hfit : evictedCompFitsReal (interp, W) r) (hSpqrMatch : RealSpqrMatch S)
    (hCompat : GhostAndSemMatchSetup interp r S (gClean r clsReal)) (hh : h < 10) :
    RunMatches interp r S (gClean r clsReal)
      (runTrace r (ssClean clsReal cleanSpqrIdxs (5 + 2 * h)))
      (.messageDecrypt (hrReceiver h) (hrStHRecv h) (55 + 14 * h + 6) (55 + 14 * h + 2) 1)
      (ev (5 + 2 * h))
      (stepView (.messageDecrypt (hrReceiver h) (hrStHRecv h)
          (55 + 14 * h + 6) (55 + 14 * h + 2) 1)
        (runTrace r (ssClean clsReal cleanSpqrIdxs (5 + 2 * h))) (runWrapped (ev (5 + 2 * h))))
      (some (none, 7#32, 9#32)) := by
  have w := Classical.choice (cleanHalfRound_at r0_fits_pinned validCoinLens_clsReal hh)
  obtain ⟨hp, _, hcmd⟩ := hr_recv_party_cmd hh
  have hmem_rep := cleanRecvTerm_mem_whisper_real hfit hSpqrMatch hCompat hh
  obtain ⟨hw_out, hw_exit⟩ := whisper_wire_eq (hr_mem_whisper hh) (by omega)
  rw [show 5 + 2 * h - 1 = 4 + 2 * h by omega] at hw_out hw_exit
  have hcomb := hw_out.symm.trans (whisper_out_real hfit hSpqrMatch hCompat hh)
  injection hcomb with hpair
  have hin : (ev (5 + 2 * h)).input =
      wireWhisperTag :: gamma interp S (gClean r clsReal)
        (cleanRecvTerm r clsReal cleanSpqrIdxs (5 + 2 * h)) := (Prod.mk.inj hpair).2
  have hmem_rc : 5 + 2 * h ∈ recvCallIndices := by
    rcases (show h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 6 ∨ h = 7 ∨
      h = 8 ∨ h = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  refine ⟨rfl, by rw [hp]; rfl, by rw [hcmd]; trivial, trivial,
    by rw [runTrace_eq_r0_real hfit]; exact w.ok_recv, ⟨_, hw_exit⟩, rfl,
    ⟨.recv, [cleanRecvTerm r clsReal cleanSpqrIdxs (5 + 2 * h)], .whisper, none⟩,
    [rngEntry (randTerm (55 + 14 * h + 7) 32)],
    [⟨.accept, [rnd (55 + 14 * h) 32], .single, none⟩],
    by rw [(hr_whisper_spec hh).1, runTrace_eq_r0_real hfit, cleanRecvTerm_eq_r0_real hfit]
       exact w.view_recv,
    ⟨by unfold inputKind; rw [hcmd], _, rfl, hin⟩,
    drawsMatch_take interp r S (gClean r clsReal) (by decide)
      (active_recv_coins_ge_32 hmem_rc (by omega)) (gClean_sigma_whisper_dhs r clsReal hh),
    ?_, by unfold ReadsFaithfully; rw [hin]; simpa [hin] using hmem_rep,
    fun p hp_pk => by
      rw [hin] at hp_pk
      have hne : wireWhisperTag ≠ DY.Libsignal.PQXDH.Refinement.wirePrekeyTag := by decide
      simp [parsePreKeyWire, hne] at hp_pk⟩
  unfold OutputsMatch; rw [hw_exit, hcmd]; refine ⟨_, rfl, rfl, ?_⟩
  simp only [List.map_cons, List.map_nil,
    show rnd (55 + 14 * h) 32 = randTerm (55 + 14 * h) 32 from rfl,
    gamma_randTerm_nz interp S (gClean r clsReal) (by decide : 32 ≠ 0),
    gClean_sigma_whisper_pt r clsReal hh]

private theorem cleanStepsMatch_upto_real {interp : ExternInterpretation}
    {W : CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    (hfit : evictedCompFitsReal (interp, W) r) (hSpqrMatch : RealSpqrMatch S)
    (hCompat : GhostAndSemMatchSetup interp r S (gClean r clsReal)) :
    ∀ m ≤ 24,
      CleanStepsMatch interp r S (gClean r clsReal) none (cleanInitIds m) (setupTrace r)
        (ssClean clsReal cleanSpqrIdxs m) (trace0.take m) (visClean r clsReal m)
  | 0, _ => .nil none (setupTrace r)
  | j + 1, hle => by
    have hj24 : j < 24 := by omega
    have hm_prev := cleanStepsMatch_upto_real hfit hSpqrMatch hCompat j (by omega)
    obtain ⟨s, hs⟩ : ∃ s, (cleanCallSteps clsReal cleanSpqrIdxs)[j]? = some s :=
      ⟨_, List.getElem?_eq_getElem (by rw [cleanCallSteps_length]; exact hj24)⟩
    rw [ssClean_succ hs, trace0_take_succ (by omega : j < 25), visClean_succ hj24 hs]
    by_cases hj0 : j = 0
    · subst hj0; injection hs with hs0; subst hs0
      exact hm_prev.snoc ev0_bundle_slices.2.2.1.symm (runMatches_clean_0_real hfit hCompat)
    · have hids_j : cleanInitIds j = some (none, 7#32, 9#32) := by unfold cleanInitIds; simp [hj0]
      refine hm_prev.snoc (by rw [hids_j, nextBundleIds_non_init (by omega) (by omega)]; rfl) ?_
      rw [hids_j]
      change RunMatches interp r S (gClean r clsReal) (runTrace r (ssClean clsReal cleanSpqrIdxs j)) s (ev j) _ _
      by_cases hj1 : j = 1
      · subst hj1; injection hs with hs1; subst hs1
        have hrun1 : runTrace r (ssClean clsReal cleanSpqrIdxs 1) = t5 := by
          rw [runTrace_eq_r0_real hfit]; unfold runTrace
          rw [setupTrace_eq_t4 r0_fits_pinned]; exact (s0_next_ok).1
        rw [hrun1]
        exact runMatches_clean_prekeySend (by unfold ev; rfl) (by unfold ev; rfl)
          (s1_next_ok clsReal).2 (by rw [send_runWrapped_prekey.1]; exact stepView_s1 clsReal)
          (gClean_sigma_31 r clsReal 32) (send_coins_ge_64 (s := 0) (by decide))
          (gClean_sigma_32 r clsReal 64) (ev1_out_real hfit hSpqrMatch hCompat)
      · by_cases hj2 : j = 2
        · subst hj2; injection hs with hs2; subst hs2
          have hrun2 : runTrace r (ssClean clsReal cleanSpqrIdxs 2) = trClean2 clsReal := by
            rw [runTrace_eq_r0_real hfit]; unfold runTrace
            rw [setupTrace_eq_t4 r0_fits_pinned]
            dsimp only [ssClean, cleanCallSteps, List.cons_append, List.take, runSteps]
            rw [(s0_next_ok).1, (s1_next_ok clsReal).1]
          rw [hrun2]
          exact runMatches_clean_prekeySend (by unfold ev; rfl) (by unfold ev; rfl)
            (s2_next_ok clsReal).2 (by rw [send_runWrapped_prekey.2]; exact stepView_s2 clsReal)
            (gClean_sigma_38 r clsReal 32) (send_coins_ge_64 (s := 1) (by decide))
            (gClean_sigma_39 r clsReal 64) (ev2_out_real hfit hSpqrMatch hCompat)
        · by_cases hj3 : j = 3
          · subst hj3; injection hs with hs3; subst hs3
            exact runMatches_clean_3_real hfit hSpqrMatch hCompat
              ⟨hCompat, ghostWF_visClean_real 3 (by decide) hfit, modelRunWF_ssClean_real 3 hfit,
                hm_prev.toMatchesEventsAt⟩
          · by_cases hpar : (j - 4) % 2 = 0
            · obtain ⟨h, hh, rfl⟩ : ∃ h < 10, j = 4 + 2 * h := ⟨(j - 4) / 2, by omega, by omega⟩
              injection hs.symm.trans (ccs_get_send clsReal hh) with hs_eq; subst hs_eq
              exact runMatches_clean_whisper_send_real hfit hSpqrMatch hCompat hh
            · obtain ⟨h, hh, rfl⟩ : ∃ h < 10, j = 5 + 2 * h := ⟨(j - 4) / 2, by omega, by omega⟩
              injection hs.symm.trans (ccs_get_recv clsReal hh) with hs_eq; subst hs_eq
              exact runMatches_clean_whisper_recv_real hfit hSpqrMatch hCompat hh

theorem explains_ssClean_real {interp : ExternInterpretation}
    {W : CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {m : Nat}
    (hfit : evictedCompFitsReal (interp, W) r) (hSpqrMatch : RealSpqrMatch S)
    (hCompat : GhostAndSemMatchSetup interp r S (gClean r clsReal)) (hm24 : m ≤ 24) :
    Explains interp r S (gClean r clsReal) (ssClean clsReal cleanSpqrIdxs m)
      (visClean r clsReal m) (trace0.take m) :=
  ⟨hCompat, ghostWF_visClean_real m hm24 hfit, modelRunWF_ssClean_real m hfit,
   (cleanStepsMatch_upto_real hfit hSpqrMatch hCompat m hm24).toMatchesEventsAt⟩

theorem accepts_ssClean_whisper_real {interp : ExternInterpretation}
    {W : CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {k h : Nat}
    (hfit : evictedCompFitsReal (interp, W) r) (hSpqrMatch : RealSpqrMatch S)
    (hCompat : GhostAndSemMatchSetup interp r S (gClean r clsReal))
    (hh : h < 10) (hk_eq : k = 5 + 2 * h) :
    ModelAcceptsTermAfterAttackerSends interp r S (gClean r clsReal)
      (ssClean clsReal cleanSpqrIdxs k) (trace0.take k) (ev k)
      (cleanRecvTerm r clsReal cleanSpqrIdxs k) := by
  subst hk_eq
  have w := Classical.choice (cleanHalfRound_at r0_fits_pinned validCoinLens_clsReal hh)
  refine ⟨[], .messageDecrypt (hrReceiver h) (hrStHRecv h) (55 + 14 * h + 6) (55 + 14 * h + 2) 1,
    55 + 14 * h + 6, gClean r clsReal, visClean r clsReal ((5 + 2 * h) + 1),
    by simp, rfl, rfl, fun _ _ => rfl, ?_, ?_⟩
  · simp only [List.map_nil, List.append_nil, runTrace_eq_r0_real hfit, cleanRecvTerm_eq_r0_real hfit]
    exact w.msg_sent
  · rw [List.map_nil, List.append_nil, ← ssClean_succ (ccs_get_recv clsReal hh),
        ← trace0_take_succ (by omega : 5 + 2 * h < 25)]
    exact explains_ssClean_real hfit hSpqrMatch hCompat (by omega)

/-! ## 4. `ReadCollisionCli` and `ReselectCollisionOn` Absence on `ssClean` -/

private theorem cleanCallSteps_step_props_local {cls : Nat → Nat} {j : Nat} {s : Step}
    (hj : j < 24) (hs : (cleanCallSteps cls cleanSpqrIdxs)[j]? = some s) :
    s.cls = .party ∧
    (∀ b a kh n mh pq idx, s = .bobStart b a kh n mh pq idx → j = 3 ∧ mh = mhClean3) ∧
    ∀ msgIdx, s.decryptMsgIdx? = some msgIdx →
      ∃ h < 10, j = 5 + 2 * h ∧ msgIdx = cleanMsgIdx j := by
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨
      (∃ h < 10, j = 4 + 2 * h) ∨ (∃ h < 10, j = 5 + 2 * h) by
    by_cases h4 : j < 4
    · omega
    · by_cases hp : (j - 4) % 2 = 0
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(j - 4) / 2, by omega, by omega⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(j - 4) / 2, by omega, by omega⟩))))) with
    rfl | rfl | rfl | rfl | ⟨h, hh, rfl⟩ | ⟨h, hh, rfl⟩
  · injection hs with hs; subst hs
    exact ⟨rfl, fun _ _ _ _ _ _ _ h => (by cases h), fun _ h => (by cases h)⟩
  · injection hs with hs; subst hs
    exact ⟨rfl, fun _ _ _ _ _ _ _ h => (by cases h), fun _ h => (by cases h)⟩
  · injection hs with hs; subst hs
    exact ⟨rfl, fun _ _ _ _ _ _ _ h => (by cases h), fun _ h => (by cases h)⟩
  · injection hs with hs; subst hs
    exact ⟨rfl, fun _ _ _ _ _ _ _ h => (by injection h with _ _ _ _ hmh; subst hmh; exact ⟨rfl, rfl⟩),
      fun _ h => (by cases h)⟩
  · rw [ccs_get_send cls hh] at hs; injection hs with hs; subst hs
    exact ⟨rfl, fun _ _ _ _ _ _ _ h => (by cases h), fun _ h => (by cases h)⟩
  · rw [ccs_get_recv cls hh] at hs; injection hs with hs; subst hs
    refine ⟨rfl, fun _ _ _ _ _ _ _ h => (by cases h), fun msgIdx hdec => ?_⟩
    injection hdec with hdec; subst hdec
    exact ⟨h, hh, rfl, by
      rcases (show h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 6 ∨ h = 7 ∨
        h = 8 ∨ h = 9 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        decide⟩

private theorem matchesEventsAt_clean_pin_poly {i : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} :
    ∀ (evsA : List CliEvent) (j₀ : Nat) (ids : Option BundlePreKeyIds)
      (tr : ExecTrace) (ss₁ : List Step) (vis₁ : List VisEntry),
      MatchesEventsAt i r S g ids tr ss₁ evsA vis₁ →
      (∀ x ∈ ss₁, x.cls ≠ .invisible) → j₀ + evsA.length ≤ 25 →
      (∀ idx < evsA.length, evsA[idx]? = some (.run (ev (j₀ + idx)))) →
      ss₁.length = evsA.length ∧ vis₁ = visOfSteps tr j₀ ss₁
  | [], _, _, _, ss₁, _, .nil hinv, hni, _, _ => by
    cases ss₁ with
    | nil => exact ⟨rfl, rfl⟩
    | cons x _ => exact absurd (hinv x List.mem_cons_self) (hni x List.mem_cons_self)
  | c :: evsRest, j₀, _, tr, ss₁, vis₁, hm, hni, hle, hevs => by
    have hc0 := hevs 0 (by simp)
    rw [List.getElem?_cons_zero, Nat.add_zero, Option.some.injEq] at hc0; subst hc0
    cases hm with
    | run1 hinv hrm hrest =>
      rename_i pre s ss' v vs
      cases pre with
      | cons x _ => exact absurd (hinv x List.mem_cons_self) (hni x (by simp))
      | nil =>
        simp only [List.nil_append] at hni ⊢
        obtain ⟨hl, hv⟩ := matchesEventsAt_clean_pin_poly evsRest (j₀ + 1) _ (s.next tr) ss' vs
          hrest (fun x hx => hni x (List.mem_cons_of_mem s hx)) (by simp at hle; omega)
          (fun idx hidx => by
            have h := hevs (idx + 1) (by simp; omega)
            rwa [List.getElem?_cons_succ, show j₀ + (idx + 1) = j₀ + 1 + idx by omega] at h)
        simp only [List.length_cons, hl, visOfSteps, hrm.2.2.2.2.2.2.1, hv]; exact ⟨trivial, rfl⟩
    | run0 _ hrej _ => exact absurd hrej (ev_not_rejected j₀ (by simp at hle; omega))

theorem not_readCollisionCli_ssClean_real {interp : ExternInterpretation}
    {W : CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {k : Nat}
    (hfit : evictedCompFitsReal (interp, W) r) (hSpqrMatch : RealSpqrMatch S)
    (hCompat : GhostAndSemMatchSetup interp r S (gClean r clsReal)) (hk24 : k ≤ 24) :
    ¬ ReadCollisionCli interp r S (gClean r clsReal)
        (ssClean clsReal cleanSpqrIdxs k) (trace0.take k) := by
  rintro ⟨evsA, evJ, evsB, ss₁, ss₂, m, vis₁, _, hevs_eq, hss_eq, _, _, hme, hscol⟩
  have htr0_len : trace0.length = 25 := by rw [trace0_eq_cliTrace, trace_eq_evs]; rfl
  have htake_len : (trace0.take k).length = k := by rw [List.length_take, htr0_len]; omega
  set j := evsA.length
  have hj_lt_k : j < k := by
    have := congrArg List.length hevs_eq
    rw [htake_len, List.length_append, List.length_cons] at this; omega
  have hevs_at : ∀ idx < evsA.length, evsA[idx]? = some (.run (ev (0 + idx))) := fun idx hidx => by
    have h1 : (evsA ++ .run evJ :: evsB)[idx]? = evsA[idx]? := List.getElem?_append_left hidx
    rw [← hevs_eq, List.getElem?_take_of_lt (by omega)] at h1; rw [Nat.zero_add]
    exact h1.symm.trans (trace0_getElem?_eq_ev (by omega))
  have hni : ∀ x ∈ ss₁, x.cls ≠ .invisible := fun x hx => by
    have hx_all : x ∈ cleanCallSteps clsReal cleanSpqrIdxs :=
      List.mem_of_mem_take (hss_eq ▸ List.mem_append_left _ hx)
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hx_all
    rw [(cleanCallSteps_step_props_local (by rwa [cleanCallSteps_length] at hidx)
      (List.getElem?_eq_getElem hidx)).1]; decide
  obtain ⟨hss1_len, hvis1_eq⟩ :=
    matchesEventsAt_clean_pin_poly evsA 0 none (setupTrace r) ss₁ vis₁ hme hni (by omega) hevs_at
  have hss1_eq : ss₁ = ssClean clsReal cleanSpqrIdxs j := by
    have htake_j := congrArg (List.take j) hss_eq
    rw [ssClean, List.take_take, Nat.min_eq_left (by omega), List.take_left' hss1_len] at htake_j
    exact htake_j.symm
  subst hss1_eq; subst hvis1_eq
  have hm_at : (cleanCallSteps clsReal cleanSpqrIdxs)[j]? = some m := by
    have hat_j := congrArg (fun l => l[j]?) hss_eq
    rwa [ssClean, List.getElem?_take_of_lt hj_lt_k,
         List.getElem?_append_right (Nat.le_of_eq hss1_len),
         hss1_len, Nat.sub_self, List.getElem?_cons_zero] at hat_j
  cases hm_eq : m with
  | bobStart b a kh n mh pq idx =>
    obtain ⟨hj3, rfl⟩ :=
      (cleanCallSteps_step_props_local (by omega) hm_at).2.1 b a kh n mh pq idx hm_eq
    rw [hm_eq, hj3] at hscol
    rcases hscol with ⟨p, ek, ct, msg, _, _, hget_ct, _, hkm⟩
    dsimp only [mhClean3] at hget_ct; rw [(trClean3_sent_eqs_real hfit).2.1] at hget_ct
    injection hget_ct with hct_eq; subst hct_eq
    obtain ⟨hpq_term, hpq_bytes, hsk_bytes, he_bytes⟩ := kyberRow0_setup_eq_real hfit hCompat
    exact not_kyberMismatchOn_compKyberRow0 hfit.1.2.2
      (show (⟨ek, o1.ct, msg⟩ : DY.Libsignal.Composed.Refinement.PreKeyRep).ct =
          (kemEncap r.pqpkPubTerm (rnd 23 32)).1 by
        dsimp only
        rw [Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunGamma.o1_ct_eq,
            hpq_term]) hpq_bytes hsk_bytes he_bytes hkm
  | messageDecrypt _ _ msgIdx _ _ | messageDecryptSkipped _ _ msgIdx _ _ _ =>
    rw [hm_eq] at hscol
    obtain ⟨_, t, _, hsent, hcoll⟩ := hscol
    obtain ⟨h, hh, hjh, hmsg_eq⟩ :=
      (cleanCallSteps_step_props_local (by omega) hm_at).2.2 msgIdx (by rw [hm_eq]; rfl)
    subst hmsg_eq; rw [hjh] at hsent hcoll
    have ht_eq : cleanRecvTerm r clsReal cleanSpqrIdxs (5 + 2 * h) = t := by
      unfold cleanRecvTerm; rw [hsent]; rfl
    exact not_recvCollisionOn_clean_real hfit hSpqrMatch (hr_mem_whisper hh) hCompat (ht_eq.symm ▸ hcoll)
  | _ => rw [hm_eq] at hscol; exact hscol

theorem ratchetKey_mem_of_stored {r : ProtocolSetup} {tr : ExecTrace}
    {msg : TRSignalMsg} {rk : Bytes}
    (hhon : AllRecvChainsHonest tr) (hmem : rk ∈ storedRatchetKeys r tr msg) :
    ∃ ts ∈ ratchetKeyTimestamps, rk = dhPk (rnd ts 32) := by
  unfold storedRatchetKeys at hmem
  rcases List.mem_append.mp hmem with hleft | hright
  · obtain ⟨st, hst, hc_map⟩ := List.mem_flatMap.mp hleft
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc_map
    obtain ⟨idx, me, hat⟩ := at_of_mem_availableStates hst
    exact hhon idx me st hat c hc
  · obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp hright
    split at hi <;> try cases hi
    split at hi <;> try cases hi
    rename_i hcond
    obtain ⟨st, hst, hfind⟩ := List.any_eq_true.mp hcond.1
    obtain ⟨c, hc, hbeq⟩ := List.find?_isSome.mp hfind
    obtain ⟨idx, me, hat⟩ := at_of_mem_availableStates hst
    obtain ⟨ts, hts, hc_eq⟩ := hhon idx me st hat c hc
    exact ⟨ts, hts, (beq_iff_eq.mp hbeq).symm.trans hc_eq⟩

theorem not_reselectCollisionOn_ssClean_real {interp : ExternInterpretation}
    {W : CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {k : Nat}
    (hfit : evictedCompFitsReal (interp, W) r) (hk : k ∈ whisperOrReplayIndices) :
    ¬ ReselectCollisionOn interp r S (gClean r clsReal)
        (runTrace r (ssClean clsReal cleanSpqrIdxs k)) (visClean r clsReal k)
        (honestSaltsOf r (ssClean clsReal cleanSpqrIdxs k))
        (cleanRecvTerm r clsReal cleanSpqrIdxs k) := by
  rintro ⟨msg, hparse, rk, hrk_mem, hgam, hne, _⟩
  obtain ⟨ts₁, hts₁, hrk₁⟩ := ratchetKey_mem_of_stored
    (by rw [runTrace_eq_r0_real hfit]
        exact allRecvChainsHonest_ssClean k r0_fits_pinned validCoinLens_clsReal) hrk_mem
  obtain ⟨ts₂, hts₂, hrk₂⟩ : ∃ ts₂ ∈ ratchetKeyTimestamps, msg.ratchetKey = dhPk (rnd ts₂ 32) := by
    by_cases hk24 : k = 24
    · subst hk24
      rw [cleanRecvTerm_eq_r0_real hfit, cleanRecvTerm_24_eq r0_fits_pinned,
          m1Clean, parse_encMsg] at hparse
      injection hparse with hmsg; subst hmsg; exact ⟨24, by decide, rfl⟩
    · have hk_wh : k ∈ [5, 7, 9, 11, 13, 15, 17, 19, 21, 23] := by
        simp only [whisperOrReplayIndices, List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first | decide | exact absurd rfl hk24
      obtain ⟨tsM, htsM, _, _, hrkM⟩ :=
        cleanRecvTerm_whisper_sent r0_fits_pinned validCoinLens_clsReal hk_wh
      rw [cleanRecvTerm_eq_r0_real hfit] at hparse
      exact ⟨tsM, htsM, hrkM msg hparse⟩
  rw [hrk₁, hrk₂] at hgam
  obtain rfl := gamma_ratchetKeyTimestamps_inj_real hfit hts₁ hts₂ hgam
  exact hne (hrk₁.trans hrk₂.symm)

end

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunReal
