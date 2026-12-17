/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Natural20SkippedMessageKeyFindWithoutRemove.Defs -- proof-setup: allow-public-import
import DY.Trace.Basic
import DY.Trace.Manipulation
import DY.Trace.Monad
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.Monad
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKeccak
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberLits
import BugInjection.Proofs.Spec.Natural20SkippedMessageKeyFindWithoutRemove.ImplTraceReal
import BugInjection.Proofs.Spec.NaturalRealCommon.RealPeelKit
import BugInjection.Proofs.Spec.NaturalRealCommon.SpqrCert23209Real
import BugInjection.Proofs.Spec.RealPrims.CryptoEval
import BugInjection.Proofs.Spec.RealPrims.KyberEval
import BugInjection.Proofs.Spec.RealPrims.NoCollision
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.Calls0to4Prefix.AuxA
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.Calls0to4Prefix.Inv0to2
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.Calls0to4PrefixAux
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.LeakStepAnalysisAux
import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.RealCertA
import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.RealCertA1
import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.RealCertA2
import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.RealCertData
import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.RealNoFullExplains
import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.RealStep2
import Symbolic.Proofs.Swarm.COMPOSED.CompTrace
import Symbolic.Proofs.Swarm.CREF.BobRecBaseKeyMono
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptExplainPureA
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptTie
import Symbolic.Proofs.Swarm.CREF.TR.FreshSigmaReach
import Symbolic.Proofs.Swarm.CREF.TR.PQGamma
import Symbolic.Proofs.Swarm.CREF.TRView
import Symbolic.Proofs.Swarm.UA.BI.Step
import Symbolic.Proofs.Swarm.UA.Base
import Symbolic.Proofs.Swarm.UA.XlateSteps
import Symbolic.Proofs.Tests.Shared.Composed.HonestSession

/-!
# Real-Primitive Double-Leak Refutation (`¬ Explains`) for `natural-20-skipped-message-key-find-without-remove`

Proves `not_explains_trace_real` on `N20SkippedMessageKeyFindWithoutRemoveCli.trace` under
`CliSetupMatchesRealPinned setup iw r` by delegating shared trace-peeling and Bob double-leak
inversion to `NaturalRealCommon.RealPeelKit`.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.Natural20SkippedMessageKeyFindWithoutRemove.RealDisproof

open scoped DY.Libsignal.Composed
open DY (ExecTrace Traceful)
open DY.DiffieHellman (dhPk)
open DY.Libsignal (HwBytes)
open DY.Libsignal.PQXDH (agree pqxdhIkm pqxdhKdf)
open DY.Libsignal.TripleRatchet
  (RecvChain TREvent TRState chainKeyAt createChain isCurrentSnapshot kdfCk messageDecrypt
   messageDecryptSkipped setRecvChain)
open DY.Libsignal.Composed.Refinement
  (Explains Ghost GhostAndSemMatchSetup KyberMismatchOn OpaqueSymbolSemantics ProtocolSetup Step
   StepsWF VisEntry clamp clampByte gamma kyberKey randTerm runSteps runTrace setupTrace stepView)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8_eq)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits
  (compKyberCt1 compKyberCt1_length compKyberSk compKyberSs1)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf (CliSetupMatchesRealPinned)
open Symbolic.BugInjection.Proofs.Natural20SkippedMessageKeyFindWithoutRemove.Defs
  (evStop leakSeed0 leakSpqr setup skrSetup trace trace_eq)
open Symbolic.BugInjection.Proofs.Natural20SkippedMessageKeyFindWithoutRemove.ImplTraceReal
  (leakSeed0_eq leakSpqr_eq)
open Symbolic.BugInjection.Proofs.NaturalRealCommon.RealPeelKit
  (BobLeakInv NoThreatOrAliceDoneExcept bobLeakInv_runSteps_invisible bobStart_witness_pin
   bob_double_leak_contradiction eventLoggedAt_of_getEventAt_tr gamma_createChain_fst_real
   gamma_createChain_snd_real hkdfBlock1Bytes_eq_fast kyberDecaps_compKyberCt_real
   matchesEventsAt_run_peel noThreat_messageEncrypt noThreat_runSteps_network noThreat_t4
   not_decryptSkipped_of_noPartyState_bob not_decrypt_of_noPartyState_bob onlyBobPq_of_pkiUnchanged
   peel_init_aliceStart reachable_runSteps_of_stepsWF setupTrace_eq_t4_of_names
   tr_pqxdhLabelBytes_eq)
open Symbolic.BugInjection.Proofs.NaturalRealCommon.SpqrCert23209Real
  (pqxdhLabelBytes whisperRatchetBytes)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval
  (gamma_dhPk_real hkdfBlock1Fast hkdfBlock2Fast hmacSha256Fast_eq_real interp_x25519Dh_real
   x25519DhBytesFast x25519PubBytesFast_length)
open Symbolic.BugInjection.Proofs.RealPrims.NoCollision (not_kyberMismatchOn_of_kemEncap_bounded)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained
  (NoPartyState PkiUnchanged noNewPartyState_runSteps_network noNewPartyState_step_other
   noPartyState_of_noNew noPartyState_setupTrace pkiUnchanged_runSteps_network
   pkiUnchanged_step_party pkiUnchanged_t4 step_ok_encryptAbort_false)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.LeakStepAnalysisAux
  (explains_append_split)
open Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay
  (BobPostReal NoBobBefore3 bobPostReal_runSteps_invisible bobStart_ev3_establishes_bobPostReal
   cert_cksB3 cert_dh1 cert_dh2 cert_dh3 cert_dhBob cert_dhInit cert_dhsAPk cert_dhsBPk cert_ikAPk
   cert_ikBPk cert_keysRk cert_kyber_dec cert_kyber_enc cert_pqPrk cert_rkB3 cert_spkBPk
   cert_stA0Cks cert_stA0Prk cert_stA0Rk cert_stA1Cks cert_stA2Cks cert_stBPrk
   compKyberRow1_encaps_decaps dagBytes dagBytes71_eq_compKyberSs1 ev0 ev0CoinsLit ev0_coins_eq_lit
   ev1 ev2 ev3 ev4 getEntry_trEv_some getLocalState_tr_some guardTrace_tr_some guard_some lit_cksB3
   lit_dhsAPk lit_ekPk lit_ikAPk lit_ikBPk lit_keysRk lit_rkB3 lit_seed1 lit_spkBPk lit_stA0Cks
   lit_stA0Rk lit_stA1Cks lit_stA2Cks logEvent_tr_run mem_bobDoneBaseKeys_of_loggedAt
   msg_c1_counter_of_decVis_runMatches noBobBefore3_alice_step noBobBefore3_runSteps_invisible
   noBobBefore3_setupTrace no_runRejected_ev0 no_runRejected_ev1 no_runRejected_ev2
   no_runRejected_ev3 no_runRejected_ev4 not_decryptInMemory_c1_real p_c1 p_c2 parsePreKeyWire_ev3
   parsePreKeyWire_ev4 pqxdhLblFast receiveSignalMsg_some runWrapped_ev3 runWrapped_ev4
   run_bind_isSome sendMessage_run setup_kyberSk_eq_compKyberSk step_of_init_alice step_of_recv_bob
   step_of_send_alice storeLocalState_tr_run wrLblFast)
open Symbolic.Proofs.Swarm.UA.BI.Step (next_network)
open Symbolic.Proofs.Swarm.UA.Base (runSteps_append)
open Symbolic.Proofs.Swarm.UA.XlateSteps (stepIn_next stepIn_ok)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession (ikA ikB pqskB spkB)
open Symbolic.Swarm.COMPOSED.CompTrace
  (NetE TREvE TRStE TRStEntry at?_append_cases eventLoggedAt_here eventLoggedAt_mono proj_inj_eq
   run_bind_snd)
open Symbolic.Swarm.CREF
  (bks_stored_of_getLocalState bobRatchetedChain isCurrentSnapshot_false_of_later
   rpkBH_trStateStoredAt_bobStartTr rpkR_finalSt)
open Symbolic.Swarm.CREF.TR
  (ekBytes gamma_agree gamma_kdfCk_fst gamma_kemSS_of_not_implicitReject gamma_pqxdhIkm
   gamma_pqxdhKdf gamma_setupSecret pqxdhIkmBytes setupSecret_eq)

/-! ## 1. Fast Literal Reductions & Key Non-Collision Checks -/

private theorem ev3_coins_take32 : ev3.coins.take 32 = dagBytes 127 := by decide +kernel

private theorem ev0CoinsLit_kyber_checks :
    (decide (ev0CoinsLit.length = 192) &&
     decide ((dagBytes 69).length = 32) &&
     ((List.range 32).all fun j =>
       (ev0CoinsLit.drop (32 + 4 * j)).head? == (dagBytes 69)[j]?)) = true := by
  decide +kernel

private theorem pqxdhLabelBytes_eq_fast : pqxdhLabelBytes = pqxdhLblFast := by decide +kernel
private theorem whisperRatchetBytes_eq_fast : whisperRatchetBytes = wrLblFast := by decide +kernel

attribute [local irreducible] Symbolic.BugInjection.hexBytes

private theorem leakSeed0_eq_lit : leakSeed0 = lit_seed1 :=
  leakSeed0_eq.trans (by decide +kernel)

private theorem leakSpqr_length : leakSpqr.length = 363 := by
  rw [leakSpqr_eq]; decide +kernel

private theorem lit_seed1_ne_clamp (y : HwBytes) : lit_seed1 ≠ clamp y := by
  unfold clamp; split
  · next hlen =>
    intro heq
    have h31 := congrArg (fun l => l[31]?) heq
    have hb : 31 < y.length := by omega
    rw [List.getElem?_mapIdx, List.getElem?_eq_getElem hb] at h31
    dsimp only [Option.map, clampByte] at h31
    simp only [show (31 : Nat) ≠ 0 by decide, ↓reduceIte,
      show lit_seed1[31]? = some 0x1b#8 by decide +kernel, Option.some.injEq] at h31
    have hbit : ((((y[31]'hb) &&& 0x7f#8) ||| 0x40#8) &&& 0x40#8) = (0x1b#8 &&& 0x40#8) :=
      congrArg (· &&& 0x40#8) h31.symm
    generalize y[31]'hb = b at hbit
    revert b hbit; decide
  · next hlen =>
    intro heq; exact hlen (heq ▸ by decide +kernel)

private theorem lit_seed1_ne_bob_keys :
    lit_seed1 ≠ setup.bobId ∧ lit_seed1 ≠ setup.spk ∧ lit_seed1 ≠ setup.kyberSec ∧
    lit_seed1 ≠ lit_rkB3 ∧ lit_seed1 ≠ dagBytes 127 ∧ lit_seed1 ≠ lit_cksB3 ∧
    lit_seed1 ≠ lit_stA2Cks := by
  decide +kernel

private theorem n20_key_lengths :
    setup.aliceId.length = 32 ∧ setup.bobId.length = 32 ∧ setup.spk.length = 32 ∧
    setup.kyberPk.length = 1568 ∧ (setup.kyberSec.drop 1).length = 3168 ∧
    setup.kyberSec.length = 3169 ∧ lit_ekPk.length = 32 ∧ lit_dhsAPk.length = 32 ∧
    (dagBytes 127).length = 32 ∧ lit_rkB3.length = 32 ∧ lit_cksB3.length = 32 ∧
    lit_stA2Cks.length = 32 ∧ lit_keysRk.length = 32 ∧ lit_stA0Rk.length = 32 ∧
    (dagBytes 69).length = 32 ∧ lit_seed1.length = 32 := by
  decide +kernel

private theorem p_c2_wire_pins :
    p_c2.inner.counter.toNat = 1 ∧
    ekBytes p_c2 = lit_ekPk ∧
    p_c2.inner.senderRatchetKey.bytes.toList = lit_dhsAPk ∧
    p_c2.kyberCiphertext = some (kyberKey compKyberCt1) := by
  decide +kernel

/-! ## 2. Calls `0..4` Prefix Invariant & Whole-Trace `not_explains_trace_real` -/

private theorem bob_pin_current_snapshot_here {tr : ExecTrace} {idxP stateIdx : Nat}
    {stP st : TRState}
    (hatP : (tr.at? idxP : Option TRStEntry) = some ⟨⟨"bob", stP⟩⟩)
    (hmaxP : ∀ j s, idxP < j → (tr.at? j : Option TRStEntry) ≠ some ⟨⟨"bob", s⟩⟩)
    (hrole : ∀ i s, (tr.at? i : Option TRStEntry) = some ⟨⟨"bob", s⟩⟩ → s.initiator = false)
    (hst : ((DY.PersistentLocalState.getLocalState "bob" stateIdx : Traceful TRState).run tr).1 =
      some st)
    (hcur : isCurrentSnapshot tr stateIdx = true) :
    st = stP := by
  have hat := bks_stored_of_getLocalState hst
  have hle : stateIdx ≤ idxP := by by_contra hgt; exact hmaxP stateIdx st (by omega) hat
  by_cases hlt : stateIdx < idxP
  · exfalso
    have hfalse := isCurrentSnapshot_false_of_later hat hatP hlt
      (by rw [hrole _ _ hatP, hrole _ _ hat])
    rw [hfalse] at hcur; cases hcur
  · have hidx : stateIdx = idxP := by omega
    subst hidx; rw [hatP] at hat; cases hat; rfl

private theorem stepsWF_append_left :
    ∀ (p q : List Step) (t : ExecTrace), StepsWF (p ++ q) t → StepsWF p t
  | [], _, _, _ => trivial
  | x :: p, q, t, ⟨hx, hlx, hw⟩ => ⟨hx, hlx, stepsWF_append_left p q (x.next t) hw⟩

private theorem bobState_runSteps_network {stB3 : TRState} :
    ∀ (ps : List Step) (t : ExecTrace),
      (∀ x ∈ ps, ∃ msg, x = .network msg) →
      (∀ idx st, (t.at? idx : Option TRStEntry) = some ⟨⟨"bob", st⟩⟩ → st = stB3) →
      ∀ idx st, ((runSteps ps t).at? idx : Option TRStEntry) = some ⟨⟨"bob", st⟩⟩ → st = stB3
  | [], _, _, h, idx, st, hat => h idx st hat
  | x :: ps, t, hn, h, idx, st, hat => by
    obtain ⟨m, rfl⟩ := hn x List.mem_cons_self
    refine bobState_runSteps_network ps ((Step.network m).next t)
      (fun y hy => hn y (List.mem_cons_of_mem _ hy)) ?_ idx st hat
    intro j s hj; rw [next_network] at hj
    rcases at?_append_cases hj with ⟨_, hj0⟩ | ⟨_, hp⟩
    · exact h j s hj0
    · cases hp

private theorem prefix_bob_leak_inv {iw : Symbolic.BugInjection.cliCompShape.Interp}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {ss₁ : List Step} {vis₁ : List VisEntry}
    (hf : CliSetupMatchesRealPinned setup iw r)
    (hex₁ : Explains iw.1 r S g ss₁ vis₁ [.run ev0, .run ev1, .run ev2, .run ev3, .run ev4]) :
    let interp := iw.1
    ∃ (stB4 : TRState) (c1 : RecvChain),
      BobLeakInv r stB4 (runTrace r ss₁) ∧
      gamma interp S g stB4.rk = lit_rkB3 ∧
      gamma interp S g stB4.dhs = dagBytes 127 ∧
      gamma interp S g stB4.cks = lit_cksB3 ∧
      stB4.recv = [c1] ∧
      gamma interp S g c1.chainKey = lit_stA2Cks := by
  set interp := iw.1
  obtain ⟨hCompat, hgwf, hmrwf, hm0⟩ := hex₁
  have ⟨⟨⟨hwf, hopk, _, _, _, _, haliceId_r, hbobId_r, hspk_r, _, hpqpk_r, _, hkyb_r,
          hEq, _, _⟩, _, hReal⟩, _, halice, hbob⟩ := hf
  have hNe : r.alice ≠ r.bob := hwf.1
  have hsk_comp : r.kyberSecB.drop 1 = compKyberSk := by
    rw [hkyb_r]; exact setup_kyberSk_eq_compKyberSk
  have hk_lens := n20_key_lengths
  have htr_setup := setupTrace_eq_t4_of_names halice hbob hopk
  -- Peel Call 0 (`ev0`)
  obtain ⟨pre0, s0, ss_after0, v0, vs0, hss0, hnet0, hreach1, hwf1, hrm0, hsub_v0, hsub0, hm1⟩ :=
    matchesEventsAt_run_peel no_runRejected_ev0 hmrwf.2.1 hmrwf.2.2.1 hm0 (fun _ hw => hw)
  have hInv0 : ∀ x ∈ pre0, x.cls = .invisible := fun x hx => by obtain ⟨_, rfl⟩ := hnet0 x hx; rfl
  set tr0_pre := runSteps pre0 (setupTrace r)
  have hpki0 : PkiUnchanged (s0.next tr0_pre) :=
    pkiUnchanged_step_party hrm0.1
      (pkiUnchanged_runSteps_network pre0 hnet0 (htr_setup ▸ pkiUnchanged_t4))
  have hnoBob0 : NoPartyState "bob" (s0.next tr0_pre) :=
    noPartyState_of_noNew (noNewPartyState_step_other tr0_pre hrm0.1 (by rw [hrm0.2.1]; decide))
      (noPartyState_of_noNew (noNewPartyState_runSteps_network pre0 _ hnet0)
        (noPartyState_setupTrace "bob" r))
  have hNoBob0_nb : NoBobBefore3 (s0.next tr0_pre) :=
    noBobBefore3_alice_step
      (.inl (step_of_init_alice hbob hrm0.2.1 (fun _ _ h => h ▸ hrm0.2.2.1) hrm0.2.2.2.1))
      (noBobBefore3_runSteps_invisible hInv0 (noBobBefore3_setupTrace r))
  obtain ⟨_, _, hnt0, he1_gam⟩ := peel_init_aliceStart hbob rfl rfl (by decide +kernel) ev0_coins_eq_lit
    ev0CoinsLit_kyber_checks hgwf hrm0 hsub_v0
    (noThreat_runSteps_network pre0 hnet0 (htr_setup ▸ noThreat_t4))
  -- Peel Call 1 (`ev1`)
  obtain ⟨pre1, s1, ss_after1, v1, vs1, hss1, hnet1, hreach2, hwf2, hrm1, _, hsub1, hm2⟩ :=
    matchesEventsAt_run_peel no_runRejected_ev1 hreach1 hwf1 hm1 hsub0
  have hInv1 : ∀ x ∈ pre1, x.cls = .invisible := fun x hx => by obtain ⟨_, rfl⟩ := hnet1 x hx; rfl
  set tr1_pre := runSteps pre1 (s0.next tr0_pre)
  have hpki1 : PkiUnchanged (s1.next tr1_pre) :=
    pkiUnchanged_step_party hrm1.1 (pkiUnchanged_runSteps_network pre1 hnet1 hpki0)
  have hnoBob1 : NoPartyState "bob" (s1.next tr1_pre) :=
    noPartyState_of_noNew (noNewPartyState_step_other tr1_pre hrm1.1 (by rw [hrm1.2.1]; decide))
      (noPartyState_of_noNew (noNewPartyState_runSteps_network pre1 _ hnet1) hnoBob0)
  have hNoBob1_nb : NoBobBefore3 (s1.next tr1_pre) :=
    noBobBefore3_alice_step (.inr (step_of_send_alice hrm1.2.1 hrm1.2.2.1))
      (noBobBefore3_runSteps_invisible hInv1 hNoBob0_nb)
  have hnt1 : NoThreatOrAliceDoneExcept (some (tr0_pre.length + 5)) (s1.next tr1_pre) := by
    have hnt1_pre := noThreat_runSteps_network pre1 hnet1 hnt0
    have hfits1 := hrm1.2.2.1; have hok1 := hrm1.2.2.2.2.1
    cases s1 with
    | messageEncrypt _ _ _ _ => exact noThreat_messageEncrypt hnt1_pre
    | messageEncryptAbort _ _ => rw [step_ok_encryptAbort_false] at hok1; cases hok1
    | _ => cases hfits1
  -- Peel Call 2 (`ev2`)
  obtain ⟨pre2, s2, ss_after2, v2, vs2, hss2, hnet2, hreach3, hwf3, hrm2, _, hsub2, hm3⟩ :=
    matchesEventsAt_run_peel no_runRejected_ev2 hreach2 hwf2 hm2 hsub1
  have hInv2 : ∀ x ∈ pre2, x.cls = .invisible := fun x hx => by obtain ⟨_, rfl⟩ := hnet2 x hx; rfl
  set tr2_pre := runSteps pre2 (s1.next tr1_pre)
  have hpki2 : PkiUnchanged (s2.next tr2_pre) :=
    pkiUnchanged_step_party hrm2.1 (pkiUnchanged_runSteps_network pre2 hnet2 hpki1)
  have hnoBob2 : NoPartyState "bob" (s2.next tr2_pre) :=
    noPartyState_of_noNew (noNewPartyState_step_other tr2_pre hrm2.1 (by rw [hrm2.2.1]; decide))
      (noPartyState_of_noNew (noNewPartyState_runSteps_network pre2 _ hnet2) hnoBob1)
  have hNoBob2_nb : NoBobBefore3 (s2.next tr2_pre) :=
    noBobBefore3_alice_step (.inr (step_of_send_alice hrm2.2.1 hrm2.2.2.1))
      (noBobBefore3_runSteps_invisible hInv2 hNoBob1_nb)
  have hnt2 : NoThreatOrAliceDoneExcept (some (tr0_pre.length + 5)) (s2.next tr2_pre) := by
    have hnt2_pre := noThreat_runSteps_network pre2 hnet2 hnt1
    have hfits2 := hrm2.2.2.1; have hok2 := hrm2.2.2.2.2.1
    cases s2 with
    | messageEncrypt _ _ _ _ => exact noThreat_messageEncrypt hnt2_pre
    | messageEncryptAbort _ _ => rw [step_ok_encryptAbort_false] at hok2; cases hok2
    | _ => cases hfits2
  -- Peel Call 3 (`ev3`, `s3 = bobStart`)
  obtain ⟨pre3, s3, ss_after3, v3, vs3, hss3, hnet3, hreach4, hwf4, hrm3, hsub_v3, hsub3, hm4⟩ :=
    matchesEventsAt_run_peel no_runRejected_ev3 hreach3 hwf3 hm3 hsub2
  have hInv3 : ∀ x ∈ pre3, x.cls = .invisible := fun x hx => by obtain ⟨_, rfl⟩ := hnet3 x hx; rfl
  have ⟨hreach3_pre, _⟩ := reachable_runSteps_of_stepsWF pre3 hreach3 (hss3 ▸ hwf3)
  set tr3_pre := runSteps pre3 (s2.next tr2_pre)
  have hpki3_pre : PkiUnchanged tr3_pre := pkiUnchanged_runSteps_network pre3 hnet3 hpki2
  have hnt3_pre : NoThreatOrAliceDoneExcept (some (tr0_pre.length + 5)) tr3_pre :=
    noThreat_runSteps_network pre3 hnet3 hnt2
  have hnoBob3_pre : NoPartyState "bob" tr3_pre :=
    noPartyState_of_noNew (noNewPartyState_runSteps_network pre3 _ hnet3) hnoBob2
  have hNoBob3_nb : NoBobBefore3 tr3_pre := noBobBefore3_runSteps_invisible hInv3 hNoBob2_nb
  rcases step_of_recv_bob halice hrm3.2.1 hrm3.2.2.1 hrm3.2.2.2.1 with
    ⟨kh, regA, mh, pqIdx, spqr, rfl⟩ |
    ⟨stateIdx, msgIdx, pq, spqr, rfl⟩ |
    ⟨stateIdx, msgIdx, sk, pq, spqr, rfl⟩
  rotate_left
  · exact False.elim (not_decrypt_of_noPartyState_bob hnoBob3_pre hrm3.2.2.2.2.1)
  · exact False.elim (not_decryptSkipped_of_noPartyState_bob hnoBob3_pre hrm3.2.2.2.2.1)
  · obtain ⟨pre4, s4, ss5, v4, vs4, hss4, hnet4, _, hwf5, hrm4, _, _, hm_nil⟩ :=
      matchesEventsAt_run_peel no_runRejected_ev4 hreach4 hwf4 hm4 hsub3
    have hInv4 : ∀ x ∈ pre4, x.cls = .invisible := fun x hx => by obtain ⟨_, rfl⟩ := hnet4 x hx; rfl
    have hInv5 : ∀ x ∈ ss5, x.cls = .invisible := by cases hm_nil with | nil hp => exact hp
    obtain ⟨skIdx0, hPost3⟩ := bobStart_ev3_establishes_bobPostReal hreach3_pre hNoBob3_nb hrm3
    obtain ⟨hcnt_pc2, hek_pc2, hrk_pc2, hct_pc2⟩ := p_c2_wire_pins
    obtain ⟨w, htr3_next, hdhs_raw, hw_ikB, hw_spk, hw_pq, hw_opk, hw_ikA,
      hek_raw, hct_gam, hcnt_raw, hrk_raw, hw_ct_eq⟩ :=
      bobStart_witness_pin hNe hgwf hrm3 hsub_v3
        ⟨_, Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.ev3_exit_eq_ev2_input⟩
        ⟨_, rfl⟩ parsePreKeyWire_ev3 hct_pc2 hpki3_pre hnt3_pre hreach4
    have hdhs_gam : gamma interp S g (randTerm tr3_pre.length 32) = dagBytes 127 :=
      hdhs_raw.trans ev3_coins_take32
    have hek_gam : gamma interp S g w.ek = lit_ekPk := hek_raw.trans hek_pc2
    have hcnt1_nat : w.msg.counter.toNat = 1 := hcnt_raw.trans hcnt_pc2
    have hcnt1 : w.msg.counter = 1 := UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hcnt1_nat)
    have hrk_msg_gam : gamma interp S g w.msg.ratchetKey = lit_dhsAPk := hrk_raw.trans hrk_pc2
    have hnot_km : ¬ KyberMismatchOn interp r S g p_c2 ⟨w.ek, w.ct, w.raw⟩ :=
      not_kyberMismatchOn_of_kemEncap_bounded hReal hw_ct_eq
        (by unfold ProtocolSetup.pqpkPubTerm; rw [hpqpk_r]; exact hk_lens.2.2.2.1)
        (by rw [hkyb_r]; exact hk_lens.2.2.2.2.1)
        (by rw [he1_gam]; exact hk_lens.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        (by unfold ProtocolSetup.pqpkPubTerm
            rw [hpqpk_r, show setup.kyberPk = skrSetup.kyberPk from rfl, he1_gam]
            exact cert_kyber_enc)
        (by rw [hkyb_r, show setup.kyberSec = skrSetup.kyberSec from rfl]; exact cert_kyber_dec)
    have hsec_eq := setupSecret_eq r hNe
    have hgam_sec := gamma_setupSecret interp r S g hCompat hNe
    have hikA_sk_gam : gamma interp S g ikA = setup.aliceId := by
      rw [show ikA = randTerm 0 32 from rfl, ← hsec_eq.1, hgam_sec.1, haliceId_r]
    have hikA_gam : gamma interp S g (dhPk ikA) = lit_ikAPk := by
      rw [gamma_dhPk_real S g hReal (by rw [hikA_sk_gam]; exact hk_lens.1), hikA_sk_gam,
        show setup.aliceId = skrSetup.aliceId from rfl]
      exact cert_ikAPk
    have hikB_gam : gamma interp S g ikB = setup.bobId := by
      rw [show ikB = randTerm 5 32 from rfl, ← hsec_eq.2.1, hgam_sec.2.1, hbobId_r]
    have hspk_gam : gamma interp S g spkB = setup.spk := by
      rw [show spkB = randTerm 10 32 from rfl, ← hsec_eq.2.2.1, hgam_sec.2.2.1, hspk_r]
    obtain ⟨ss_w, hdec_w, hss_w_gam⟩ :=
      gamma_kemSS_of_not_implicitReject interp r S g p_c2 ⟨w.ek, w.ct, w.raw⟩ compKyberCt1
        hCompat hNe hnot_km hct_pc2 compKyberCt1_length hct_gam
    rw [kyberDecaps_compKyberCt_real hReal hsk_comp compKyberCt1_length compKyberRow1_encaps_decaps.2,
      ← dagBytes71_eq_compKyberSs1] at hss_w_gam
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
    have hrk0_gam : gamma interp S g w.keys.rk = lit_keysRk := by
      rw [hkeys_w, (gamma_pqxdhKdf interp S g _).1, gamma_pqxdhIkm]
      simp only [Option.map_none, gamma_agree interp hEq, hikA_gam, hikB_gam, hspk_gam,
        hek_gam, hss_w_gam]
      rw [interp_x25519Dh_real hReal hk_lens.2.2.1 (by rw [← cert_ikAPk]; exact x25519PubBytesFast_length _),
        interp_x25519Dh_real hReal hk_lens.2.1 hk_lens.2.2.2.2.2.2.1,
        interp_x25519Dh_real hReal hk_lens.2.2.1 hk_lens.2.2.2.2.2.2.1]
      have hdh1_b : x25519DhBytesFast setup.spk lit_ikAPk =
          x25519DhBytesFast skrSetup.aliceId lit_spkBPk := by decide +kernel
      have hdh2_b : x25519DhBytesFast setup.bobId lit_ekPk =
          x25519DhBytesFast (dagBytes 67) lit_ikBPk := by decide +kernel
      have hdh3_b : x25519DhBytesFast setup.spk lit_ekPk =
          x25519DhBytesFast (dagBytes 67) lit_spkBPk := by decide +kernel
      rw [hdh1_b, cert_dh1, hdh2_b, cert_dh2, hdh3_b, cert_dh3]
      unfold pqxdhIkmBytes Symbolic.Swarm.CREF.TR.discontinuityBytes; dsimp only
      rw [hkdfBlock1Bytes_eq_fast hReal, hmacSha256Fast_eq_real hReal, tr_pqxdhLabelBytes_eq,
        pqxdhLabelBytes_eq_fast, cert_pqPrk]
      dsimp only [hkdfBlock1Fast]; exact cert_keysRk
    have hdhInit_b : x25519DhBytesFast setup.spk lit_dhsAPk =
        x25519DhBytesFast (dagBytes 72) lit_spkBPk := by decide +kernel
    have hc'_eq : w.c' =
        { bobRatchetedChain w.keys w.msg.ratchetKey w.spk with
            chainKey := (kdfCk (chainKeyAt
              (bobRatchetedChain w.keys w.msg.ratchetKey w.spk).chainKey 1)).1
            index := 2 } := by
      have hcons := w.hcons; rw [hcnt1] at hcons
      exact (Prod.mk.inj (Option.some.inj hcons)).2.symm
    have hc'Ck_gam : gamma interp S g w.c'.chainKey = lit_stA2Cks := by
      have hck : w.c'.chainKey =
          (kdfCk (kdfCk (createChain w.keys.rk w.msg.ratchetKey spkB).2).1).1 := by
        rw [hc'_eq]; dsimp only [bobRatchetedChain, chainKeyAt]; rw [hw_spk]
      rw [hck, gamma_kdfCk_fst, hmacSha256Fast_eq_real hReal,
        gamma_kdfCk_fst, hmacSha256Fast_eq_real hReal,
        gamma_createChain_snd_real hEq hReal S g w.keys.rk w.msg.ratchetKey spkB
          (by rw [hspk_gam]; exact hk_lens.2.2.1)
          (by rw [hrk_msg_gam]; exact hk_lens.2.2.2.2.2.2.2.1),
        hrk0_gam, hrk_msg_gam, hspk_gam, hdhInit_b, cert_dhInit, cert_stA0Prk,
        whisperRatchetBytes_eq_fast]
      unfold hkdfBlock2Fast; rw [forceListBV8_eq]; dsimp only [hkdfBlock1Fast]
      rw [cert_stA0Rk, cert_stA0Cks, cert_stA1Cks, cert_stA2Cks]
    let stB3 := rpkR_finalSt w
    have hstB3_rk : gamma interp S g stB3.rk = lit_rkB3 := by
      show gamma interp S g
        (createChain (createChain w.out.keys.rk w.msg.ratchetKey w.out.spkSk).1
          w.msg.ratchetKey (randTerm tr3_pre.length 32)).1 = lit_rkB3
      change gamma interp S g
        (createChain (createChain w.keys.rk w.msg.ratchetKey w.spk).1
          w.msg.ratchetKey (randTerm tr3_pre.length 32)).1 = lit_rkB3
      rw [hw_spk,
        gamma_createChain_fst_real hEq hReal S g _ w.msg.ratchetKey (randTerm tr3_pre.length 32)
          (by rw [hdhs_gam]; exact hk_lens.2.2.2.2.2.2.2.2.1)
          (by rw [hrk_msg_gam]; exact hk_lens.2.2.2.2.2.2.2.1),
        gamma_createChain_fst_real hEq hReal S g w.keys.rk w.msg.ratchetKey spkB
          (by rw [hspk_gam]; exact hk_lens.2.2.1)
          (by rw [hrk_msg_gam]; exact hk_lens.2.2.2.2.2.2.2.1),
        hrk0_gam, hrk_msg_gam, hspk_gam, hdhs_gam, hdhInit_b, cert_dhInit, cert_stA0Prk,
        whisperRatchetBytes_eq_fast]
      dsimp only [hkdfBlock1Fast]; rw [cert_stA0Rk, cert_dhBob, cert_stBPrk, cert_rkB3]
    have hstB3_cks : gamma interp S g stB3.cks = lit_cksB3 := by
      show gamma interp S g
        (createChain (createChain w.out.keys.rk w.msg.ratchetKey w.out.spkSk).1
          w.msg.ratchetKey (randTerm tr3_pre.length 32)).2 = lit_cksB3
      change gamma interp S g
        (createChain (createChain w.keys.rk w.msg.ratchetKey w.spk).1
          w.msg.ratchetKey (randTerm tr3_pre.length 32)).2 = lit_cksB3
      rw [hw_spk,
        gamma_createChain_snd_real hEq hReal S g _ w.msg.ratchetKey (randTerm tr3_pre.length 32)
          (by rw [hdhs_gam]; exact hk_lens.2.2.2.2.2.2.2.2.1)
          (by rw [hrk_msg_gam]; exact hk_lens.2.2.2.2.2.2.2.1),
        gamma_createChain_fst_real hEq hReal S g w.keys.rk w.msg.ratchetKey spkB
          (by rw [hspk_gam]; exact hk_lens.2.2.1)
          (by rw [hrk_msg_gam]; exact hk_lens.2.2.2.2.2.2.2.1),
        hrk0_gam, hrk_msg_gam, hspk_gam, hdhs_gam, hdhInit_b, cert_dhInit, cert_stA0Prk,
        whisperRatchetBytes_eq_fast]
      unfold hkdfBlock2Fast; rw [forceListBV8_eq]; dsimp only [hkdfBlock1Fast]
      rw [cert_stA0Rk, cert_dhBob, cert_stBPrk, cert_rkB3, cert_cksB3]
    have hstB3_recv : stB3.recv = [w.c'] := by
      show setRecvChain [bobRatchetedChain w.out.keys w.msg.ratchetKey w.out.spkSk] w.c' = [w.c']
      unfold setRecvChain bobRatchetedChain; dsimp only [List.map]
      rw [show w.c'.ratchetKey = w.msg.ratchetKey by rw [hc'_eq]; rfl, beq_self_eq_true]; rfl
    have huniq_bob3 : ∀ idx st,
        (((Step.bobStart "bob" "alice" kh regA mh pqIdx spqr).next tr3_pre).at? idx :
          Option TRStEntry) = some ⟨⟨"bob", st⟩⟩ → st = stB3 := by
      intro idx st hat; rw [htr3_next] at hat
      rcases rpkBH_trStateStoredAt_bobStartTr w hat with ⟨_, h0⟩ | ⟨_, _, hst_eq⟩
      · exact False.elim (hnoBob3_pre idx st h0)
      · exact hst_eq
    -- Advance across `pre4` and analyze Call 4 (`s4 = messageDecryptSkipped`)
    set tr4_pre := runSteps pre4 ((Step.bobStart "bob" "alice" kh regA mh pqIdx spqr).next tr3_pre)
    have hPost4 : BobPostReal interp S g tr3_pre.length skIdx0 false tr4_pre :=
      bobPostReal_runSteps_invisible hInv4
        (stepsWF_append_left pre4 (s4 :: ss5) _ (hss4 ▸ hwf4)) hPost3
    have huniq_bob4_pre : ∀ idx st,
        (tr4_pre.at? idx : Option TRStEntry) = some ⟨⟨"bob", st⟩⟩ → st = stB3 :=
      bobState_runSteps_network pre4 _ hnet4 huniq_bob3
    have hrm4_orig := hrm4
    have ⟨_, hParty4, hCmd4, hPeer4, hokStep4, _, _, _, _, _, _, _, _, _, _, hPath4⟩ := hrm4
    rcases step_of_recv_bob halice hParty4 hCmd4 hPeer4 with
      ⟨kh4, regA4, mh4, pqIdx4, spqrIdx4, rfl⟩ |
      ⟨stIdx4, msgIdx4, pqIdx4, spqrIdx4, rfl⟩ |
      ⟨stIdx4, msgIdx4, skIdx4, pqIdx4, spqrIdx4, rfl⟩
    · exfalso
      obtain ⟨_, _, _, _, _, _, _, ek, _, _, _, hi, hek⟩ := hPost4.hasBobDone
      exact hPath4 p_c1 parsePreKeyWire_ev4 ⟨ek, mem_bobDoneBaseKeys_of_loggedAt hi, hek⟩
    · exfalso
      have hok4 : ((messageDecrypt "bob" stIdx4 msgIdx4 pqIdx4 spqrIdx4).run tr4_pre).1.isSome = true := by
        rwa [show (Step.messageDecrypt "bob" stIdx4 msgIdx4 pqIdx4 spqrIdx4).ok tr4_pre =
          ((messageDecrypt "bob" stIdx4 msgIdx4 pqIdx4 spqrIdx4).run tr4_pre).1.isSome from
          stepIn_ok messageDecrypt.reachability ("bob", stIdx4, msgIdx4, pqIdx4, spqrIdx4) tr4_pre] at hokStep4
      have hView4 : stepView (.messageDecrypt "bob" stIdx4 msgIdx4 pqIdx4 spqrIdx4) tr4_pre true =
          DY.Libsignal.Composed.Refinement.decVis tr4_pre
            ((Step.messageDecrypt "bob" stIdx4 msgIdx4 pqIdx4 spqrIdx4).next tr4_pre) stIdx4 msgIdx4 true ++
            DY.Libsignal.Composed.Refinement.exposures tr4_pre ((Step.messageDecrypt "bob" stIdx4 msgIdx4 pqIdx4 spqrIdx4).next tr4_pre) := by
        unfold stepView; simp only [hokStep4, ↓reduceIte]
      unfold messageDecrypt at hok4
      obtain ⟨st, hst, h1, _⟩ := run_bind_isSome hok4
      rw [Symbolic.Swarm.COMPOSED.CompTrace.getLocalState_tr_snd] at h1
      have hShape4 := hPost4.bobStates stIdx4 st (getLocalState_tr_some hst)
      obtain ⟨msg, hmsg, h2, _⟩ := run_bind_isSome h1
      obtain ⟨raw, hat, hp, hmsgTr⟩ := receiveSignalMsg_some hmsg
      rw [hmsgTr] at h2
      obtain ⟨pend, hdec, _, _⟩ := run_bind_isSome h2
      have hcnt4 := msg_c1_counter_of_decVis_runMatches hrm4_orig rfl runWrapped_ev4 hView4 hat hp
      have hmacLt4 := (_root_.Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_parseTrSignalMsg
        (hPost4.netStamps raw (Symbolic.Swarm.COMPOSED.CompTrace.NetMsgAt.baseAttackerKnows hat)) hp).2.1
      exact not_decryptInMemory_c1_real hShape4 hcnt4 hmacLt4 (Option.isSome_iff_exists.mpr ⟨pend, hdec⟩)
    · have hok4 : ((messageDecryptSkipped "bob" stIdx4 msgIdx4 skIdx4 pqIdx4 spqrIdx4).run tr4_pre).1.isSome = true := by
        rwa [show (Step.messageDecryptSkipped "bob" stIdx4 msgIdx4 skIdx4 pqIdx4 spqrIdx4).ok tr4_pre =
          ((messageDecryptSkipped "bob" stIdx4 msgIdx4 skIdx4 pqIdx4 spqrIdx4).run tr4_pre).1.isSome from
          stepIn_ok messageDecryptSkipped.reachability
            ("bob", stIdx4, msgIdx4, skIdx4, pqIdx4, spqrIdx4) tr4_pre] at hokStep4
      have hnext4 : (Step.messageDecryptSkipped "bob" stIdx4 msgIdx4 skIdx4 pqIdx4 spqrIdx4).next tr4_pre =
          ((messageDecryptSkipped "bob" stIdx4 msgIdx4 skIdx4 pqIdx4 spqrIdx4).run tr4_pre).2.val :=
        stepIn_next messageDecryptSkipped.reachability
          ("bob", stIdx4, msgIdx4, skIdx4, pqIdx4, spqrIdx4) tr4_pre
      unfold messageDecryptSkipped at hok4 hnext4
      obtain ⟨st, hst, h1, htr1⟩ := run_bind_isSome hok4
      rw [Symbolic.Swarm.COMPOSED.CompTrace.getLocalState_tr_snd] at h1 htr1
      have hst_eq_stB3 : st = stB3 := huniq_bob4_pre stIdx4 st (bks_stored_of_getLocalState hst)
      subst hst_eq_stB3
      obtain ⟨msg, hmsg, h2, htr2⟩ := run_bind_isSome h1
      obtain ⟨_, _, _, hmsgTr⟩ := receiveSignalMsg_some hmsg
      rw [hmsgTr] at h2 htr2
      obtain ⟨e, he, h3, htr3⟩ := run_bind_isSome h2
      obtain ⟨heLog, heTr⟩ := getEntry_trEv_some he
      rw [heTr] at h3 htr3
      rcases hev : e.ev with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨sInfo, pk, n, seed, rIdx, src⟩ | _
      all_goals try (rw [hev, DY.Traceful.run_failure] at h3; cases h3)
      rw [hev] at heLog h3 htr3; dsimp only at h3 htr3
      have hskEq : skIdx4 = skIdx0 := hPost4.onlySk0 skIdx4 sInfo pk n seed rIdx src heLog
      subst skIdx4
      obtain ⟨_, hg1, h4, htr4⟩ := run_bind_isSome h3
      rw [(guard_some (Option.isSome_iff_exists.mpr ⟨_, hg1⟩)).2] at h4 htr4
      obtain ⟨_, hg2, h5, htr5⟩ := run_bind_isSome h4
      obtain ⟨_, hg2Tr⟩ := guardTrace_tr_some (Option.isSome_iff_exists.mpr ⟨_, hg2⟩)
      rw [hg2Tr] at h5 htr5
      rcases hspqr : DY.Spqr.spqrRecv stB3.spqr msg.pqRatchet spqrIdx4 with _ | ⟨spqr', key⟩
      · simp [hspqr, DY.Traceful.run_failure] at h5
      rw [hspqr] at h5; dsimp only at h5
      obtain ⟨_, _, h6, htr6⟩ := run_bind_isSome h5
      rw [(sendMessage_run key tr4_pre).2] at h6 htr6
      set trN : ExecTrace := tr4_pre.append (NetE key)
      obtain ⟨pqSalt, _, h7, htr7⟩ := run_bind_isSome h6
      rw [Symbolic.Swarm.COMPOSED.CompTrace.receiveMessage_snd] at h7 htr7
      obtain ⟨m, _, _, htr8⟩ := run_bind_isSome h7
      rw [Symbolic.Swarm.COMPOSED.CompTrace.verifyMacAndDecrypt_trace] at htr8
      set trU : ExecTrace := trN.append (TREvE (.SkippedKeyUsed sInfo skIdx0))
      set trR : ExecTrace := trU.append (TREvE (.Received "bob" stB3.peer pk n m))
      set trM : ExecTrace := trR.append (TREvE (.MessageKey sInfo .receiver seed pqSalt n rIdx stIdx4))
      have hMLogged : trM.EventLoggedAt (TREvent.MessageKey sInfo .receiver seed pqSalt n rIdx stIdx4) trR.length :=
        eventLoggedAt_here trR _
      conv_rhs at htr8 =>
        dsimp only [DY.Libsignal.TripleRatchet.logMessageKeyAndStore]
        rw [run_bind_snd, (logEvent_tr_run _ trN).1, (logEvent_tr_run _ trN).2]; dsimp only
        rw [run_bind_snd, (logEvent_tr_run _ trU).1, (logEvent_tr_run _ trU).2]; dsimp only
        rw [run_bind_snd, (logEvent_tr_run _ trR).1, (logEvent_tr_run _ trR).2]; dsimp only
        rw [(storeLocalState_tr_run "bob" _ trM).2]
      set stB4 : TRState := { stB3 with spqr := spqr' }
      have hEnd4 : (Step.messageDecryptSkipped "bob" stIdx4 msgIdx4 skIdx0 pqIdx4 spqrIdx4).next tr4_pre =
          trM.append (TRStE "bob" stB4) := by
        rw [hnext4, htr1, htr2, htr3, htr4, htr5, hspqr]; dsimp only; rw [htr6, htr7, htr8]
      have hrt : runTrace r ss₁ =
          runSteps ss5 ((Step.messageDecryptSkipped "bob" stIdx4 msgIdx4 skIdx0 pqIdx4 spqrIdx4).next tr4_pre) := by
        unfold runTrace; rw [hss0, hss1, hss2, hss3, hss4]
        simp only [runSteps_append, runSteps, tr0_pre, tr1_pre, tr2_pre, tr3_pre, tr4_pre]
      have hpki4 : PkiUnchanged
          ((Step.messageDecryptSkipped "bob" stIdx4 msgIdx4 skIdx0 pqIdx4 spqrIdx4).next tr4_pre) :=
        pkiUnchanged_step_party rfl (pkiUnchanged_runSteps_network pre4 hnet4 (pkiUnchanged_step_party rfl hpki3_pre))
      have hInvAfter4 : BobLeakInv r stB4
          ((Step.messageDecryptSkipped "bob" stIdx4 msgIdx4 skIdx0 pqIdx4 spqrIdx4).next tr4_pre) := by
        refine ⟨onlyBobPq_of_pkiUnchanged hNe hpki4, ?_, ?_⟩
        · intro idx s' pk' n' seed' rIdx' src' hev'
          have he' := eventLoggedAt_of_getEventAt_tr hev'
          rw [hEnd4] at he'
          have he1 := Symbolic.Swarm.COMPOSED.CompTrace.eventLoggedAt_append_other rfl he'
          rcases Symbolic.Swarm.COMPOSED.CompTrace.eventLoggedAt_append_same he1 with ⟨_, he2⟩ | ⟨_, hEq⟩
          · rcases Symbolic.Swarm.COMPOSED.CompTrace.eventLoggedAt_append_same he2 with ⟨_, he3⟩ | ⟨_, hEq⟩
            · rcases Symbolic.Swarm.COMPOSED.CompTrace.eventLoggedAt_append_same he3 with ⟨_, he4⟩ | ⟨_, hEq⟩
              · have he0 : tr4_pre.EventLoggedAt (TREvent.SkippedKeyStored s' pk' n' seed' rIdx' src') idx :=
                  Symbolic.Swarm.COMPOSED.CompTrace.eventLoggedAt_append_other rfl he4
                have hidxEq : idx = skIdx0 := hPost4.onlySk0 idx s' pk' n' seed' rIdx' src' he0
                subst hidxEq
                rw [DY.Trace.EventLoggedAt_eq_1] at he0 heLog
                have hSame := he0.symm.trans heLog
                injection hSame with hEntry; injection hEntry with hEv; cases hEv
                rw [hEnd4]
                exact ⟨pqSalt, stIdx4, trR.length,
                  eventLoggedAt_mono (DY.Trace.append_le trM _) hMLogged⟩
              · cases hEq
            · cases hEq
          · cases hEq
        · intro idx st hget hcur
          rw [hEnd4] at hget hcur
          refine bob_pin_current_snapshot_here
            (Symbolic.Swarm.CREF.at?_append_length trM _)
            (fun j s hj hat => by
              have hlen : (trM.append (TRStE "bob" stB4)).length = trM.length + 1 := by
                simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
              rw [Symbolic.Swarm.CREF.at?_ge_length _ (by omega)] at hat; cases hat)
            (fun i s hat => by
              rcases at?_append_cases hat with ⟨_, hat0⟩ | ⟨_, hp⟩
              · rcases at?_append_cases hat0 with ⟨_, hat1⟩ | ⟨_, hp⟩
                · rcases at?_append_cases hat1 with ⟨_, hat2⟩ | ⟨_, hp⟩
                  · rcases at?_append_cases hat2 with ⟨_, hat3⟩ | ⟨_, hp⟩
                    · rcases at?_append_cases hat3 with ⟨_, hat4⟩ | ⟨_, hp⟩
                      · rw [huniq_bob4_pre i s hat4]; rfl
                      · cases hp
                    · cases hp
                  · cases hp
                · cases hp
              · simp only [TRStE, proj_inj_eq, Option.some.injEq] at hp
                injection hp with h1; injection h1 with _ hs_eq; subst hs_eq; rfl)
            hget hcur
      refine ⟨stB4, w.c', ?_, hstB3_rk, hdhs_gam, hstB3_cks, hstB3_recv, hc'Ck_gam⟩
      rw [hrt]; exact bobLeakInv_runSteps_invisible ss5 hInv5 hInvAfter4

/-- `N20SkippedMessageKeyFindWithoutRemoveCli.trace` admits no valid symbolic explanation under
`CliSetupMatchesRealPinned setup iw r`. -/
theorem not_explains_trace_real {iw : Symbolic.BugInjection.cliCompShape.Interp}
    {r : ProtocolSetup} (hf : CliSetupMatchesRealPinned setup iw r) :
    ∀ S g ss vis, ¬ Explains iw.1 r S g ss vis trace := by
  intro S g ss vis hex
  have ⟨⟨⟨hwf, _, _, _, _, _, _, hsec1, hsec2, _, _, _, hkyb, _, _, _⟩, _, _⟩, _, _, _⟩ := hf
  have hgs : GhostAndSemMatchSetup iw.1 r S g := hex.1
  rw [trace_eq] at hex
  have hex_split : Explains iw.1 r S g ss vis
      ([.run ev0, .run ev1, .run ev2, .run ev3, .run ev4] ++
       [.env (.leak "bob" leakSeed0), .env (.leak "bob" leakSpqr), .run evStop]) := hex
  obtain ⟨ss₁, ss₂, vis₁, vis₂, _, _, _, hex₁, hwf₂, hm₂⟩ := explains_append_split hex_split
  obtain ⟨stB4, c1, hInv4, hrk, hdhs, hcks, hrecv, hck1⟩ := prefix_bob_leak_inv hf hex₁
  have hne := lit_seed1_ne_bob_keys
  have hk_lens := n20_key_lengths
  have hspqr_ne32 : leakSpqr.length ≠ 32 := by rw [leakSpqr_length]; decide
  have hspqr_ne3169 : leakSpqr.length ≠ 3169 := by rw [leakSpqr_length]; decide
  exact bob_double_leak_contradiction hInv4 hwf₂ hm₂ hgs hwf.1
    (by rw [leakSeed0_eq_lit]; exact hk_lens.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2) hspqr_ne32
    (by rw [leakSeed0_eq_lit, hsec1]; exact hne.1)
    (by rw [leakSeed0_eq_lit, hsec2]; exact hne.2.1)
    (by rw [leakSeed0_eq_lit, hkyb]; exact hne.2.2.1)
    (fun h => hspqr_ne3169 ((congrArg List.length h).trans (by rw [hkyb]; exact hk_lens.2.2.2.2.2.1)))
    ⟨by rw [leakSeed0_eq_lit, hrk]; exact hne.2.2.2.1,
     by rw [leakSeed0_eq_lit]; exact lit_seed1_ne_clamp _⟩
    ⟨by rw [leakSeed0_eq_lit, hdhs]; exact hne.2.2.2.2.1,
     by rw [leakSeed0_eq_lit]; exact lit_seed1_ne_clamp _⟩
    ⟨by rw [leakSeed0_eq_lit, hcks]; exact hne.2.2.2.2.2.1,
     by rw [leakSeed0_eq_lit]; exact lit_seed1_ne_clamp _⟩
    (fun c hc => by
      rw [hrecv] at hc; rcases List.mem_singleton.mp hc with rfl
      exact ⟨by rw [leakSeed0_eq_lit, hck1]; exact hne.2.2.2.2.2.2,
             by rw [leakSeed0_eq_lit]; exact lit_seed1_ne_clamp _⟩)
    (by rw [hsec1]; exact hk_lens.2.1)
    (by rw [hsec2]; exact hk_lens.2.2.1)
    (by rw [hrk]; exact hk_lens.2.2.2.2.2.2.2.2.2.1)
    (by rw [hdhs]; exact hk_lens.2.2.2.2.2.2.2.2.1)
    (by rw [hcks]; exact hk_lens.2.2.2.2.2.2.2.2.2.2.1)
    (fun c hc => by
      rw [hrecv] at hc; rcases List.mem_singleton.mp hc with rfl
      rw [hck1]; exact hk_lens.2.2.2.2.2.2.2.2.2.2.2.1)

end Symbolic.BugInjection.Proofs.Natural20SkippedMessageKeyFindWithoutRemove.RealDisproof
