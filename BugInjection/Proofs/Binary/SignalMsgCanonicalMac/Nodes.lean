/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Framework.KeygenShape
public import BugInjection.Mutants.Synthetic.Bug13.Witness
public import BugInjection.Proofs.Binary.SignalMsgCanonicalMac.Files
import BugInjection.Proofs.Binary.Nodes7003Common
import BugInjection.Proofs.Binary.NodesCommon
import BugInjection.Proofs.Binary.SignalMsgCanonicalMac.NodesHelper
import BugInjection.Proofs.Spec.Common.KeygenImplHalf
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLift
import BugInjection.Proofs.Spec.RealPrims.CryptoEval
import BugInjection.Proofs.Spec.SyntheticRecvCommon.Dag7003States
import BugInjection.Proofs.Spec.SyntheticSignalMsgCanonicalMac.RealClean4
import Symbolic.Proofs.Swarm.CREF.Sem
import Symbolic.Proofs.Tests.Shared.Composed.Runs

/-!
# Directory-Opaque `keygen` Spec-Half Disproof for `synthetic-signal-msg-canonical-mac`

Machine-free `keygen` specification premise (`spec_half_keygen`, `(S)`) and dual-list coin
freshness (`coinsFresh_keygen`) for `SignalMsgCanonicalMacCli.traceKg` under
`cliCompShapeKeygen` (`SignalSessionSecure`), lifted from the legacy real-primitive
clean-prefix disproof (`SyntheticSignalMsgCanonicalMac.{RealNoExplains,RealClean2,RealClean4}`)
via `KeygenSpecBridge.ShiftLift` (`withOpk = false`, `L₀ = 22, Δ = 12`).

The companion direct-ELF implementation half is `NodesPlaced.impl_half_elf`.
-/

public section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 400000

namespace Symbolic.BugInjection.Disproofs.Impl.SignalMsgCanonicalMac.Nodes

open scoped LibsignalBinary.Proofs.Common.RflKernel
open scoped DY.Libsignal.Composed
open Arm64.Process (ElfImage)
open CryptoVerification.SignalSession (filesOf)
open DY.DiffieHellman (dhPk)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent RunEvent)
open DY.Libsignal.PQXDH.Refinement (PreKeyFields parsePreKeyWire wirePrekeyTag)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open DY.Libsignal.TripleRatchet (TRState kdfCk)
open DY.Libsignal.Composed.Refinement
  (KyberMismatchOn OpaqueSymbolSemantics ProtocolSetup availableStates gamma honestSaltsOf ownKeys
   plaintextTerms randTerm runTrace storedStates trialTerms)
open DY.Libsignal.Composed.Refinement.Keygen
  (CliEventKg CoinsFreshKeygen activeBobBaseKeyKg honestSaltsOfKeygen keygenLrKyberSeed
   realOpaqueSem)
open Symbolic.BugInjection (KeygenFitsPinned cliCompShapeKeygen)
open Symbolic.BugInjection.Synthetic.Witnesses.SignalMsgCanonicalMacCli
  (keygenSetup setup traceKg)
open Symbolic.BugInjection.Disproofs.Impl.SignalMsgCanonicalMac.Files
  (smKgFilesA smKgFilesB)
open BugInjection.Proofs.Binary.NodesCommon
  (not_memoCollisionOn_send_pt storedRatchetKeys_of_noSkippedKeys)
open BugInjection.Proofs.Binary.NodesShiftReadyCommon
  (ShiftTermReady not_recvCollisionOnKeygen_of_shift_ready shiftTermReady_lit
   shiftTermReady_rand_32 shiftTermReady_spqrRecvKey shiftTermReady_trStateProxyRoots_oneRecv)
open BugInjection.Proofs.Binary.Nodes7003Common
  (IsDhSk7003 PKg1Aligned base7003TermsReady call2_not_nextEventCollides_7003
   checkEventsCompat_prefix_noClear evKgAt noPostPqSt_7003 not_infix_of_mem_not_contains
   not_readCollisionKeygen_ev2_split_7003 pKg1AlignBool pKg1Aligned_of_bool
   shiftTermReady_trialTerms stA0_proxyRoots_ready stA1_proxyRoots_ready stB1_proxyRoots_ready)
open Symbolic.BugInjection.Disproofs.Impl.SignalMsgCanonicalMac.NodesHelper
  (bobTrials_clean2_m2_own_sub clean2_extraLeavesAndM3 clean4_extraLeavesAndM3 smExtraTermsReady)
open Symbolic.BugInjection.Proofs.Common.KeygenImplHalf
  (evalFileListKg filesOf_eq_evalFileListKg)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf
  (CliSetupMatchesRealPinned compRecordsReal)
open Symbolic.Swarm.CREF (b1_setupPublic_6)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeSteps (m0Of)
open Symbolic.Proofs.Tests.CliNonvacuity.Table.MkTerm (tRnd)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval (gamma_randTerm_nz)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003Nodes
  (cB'Pure dhsBPure encMsg3Pure key0Pure key3Pure o1Pure pqMsg3Pure stA0Pure stA1Pure stB1Pure
   stB2Pure tMut4M2Pure)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003States (symDec_symEnc_mem_eq)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Clean2BobStart7003
  (eq_cons_tail_of_head? honestSaltsOf_ssClean2 m1Clean p1Of runTrace_ssClean2 ssClean2 xClean)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Clean3BobStart7003 (m2Clean)
open Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac
  (honestSaltsOf_ssClean4 m3Clean noSkippedKeys_t8Clean plaintextTerms_visClean4 runTrace_ssClean4
   sendTerms_visClean4 ssClean4 storedSecrets_t8Clean storedStates_t8Clean t8Clean visClean4)
open Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.Defs
  (body4M2Bytes bun0Raw_eq coins0Raw_eq coins1Raw_eq coins2Raw_eq coins3M2Raw_eq coins4M2Raw_eq
   ent0Bytes ev0 ev1_m2 ev2_m2 ev3_m2 ev4_m2 in4M2Bytes in4M2Raw_eq in4M2_split_eq m2Events
   out0Raw_eq out1M2Raw_eq out3M2Raw_eq pt1M2Bytes pt1M2Raw_eq pt3M2Bytes pt3M2Raw_eq
   pt_noncollision_m2)
open Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealHelpers
  (not_kyberMismatchOn_of_kemEncap_bounded)
open Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealEval
  (kyber_decaps_7003 kyber_encaps_7003 kyber_lengths_7003)
open Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealNoExplains
  (not_explains_real)
open Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealClean2
  (explains_clean2_real gClean gClean_σ_facts ghostAndSemMatchSetup_gClean_real
   not_bobStartCollides_clean2_real xClean_mem_real)
open Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealClean4Steps
  (ckBB0Pure explains_clean4_real mkCall4Bundle msgMut4Pure parseTrSignalMsg_tMut4M2Pure
   tMut4M2Pure_mem_recvReps_real whisperTrials_clean4_real)
open Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealClean4
  (not_recvCollisionOn_clean4_real)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
  (KeygenCompatLegacy baseLen checkEventsCompat checkKeygenCompatLegacy
   cliSetupMatchesRealPinned_of_keygen extraDelta keygenCompatLegacy_of_check patchInterpForKeygen
   realSpqrMatch_bridgeSem)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ForwardProj
  (explainsKeygen_to_legacy not_explainsKeygen_of_legacy)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftTrace (shiftStep shiftVisEntry)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftSafe
  (StepsNetSafe macLenOk_computeMac)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftExplain
  (checkBobBaseKeyConsistent checkBobBaseKeyConsistent_prefix explainsKeygen_of_shift
   recvRep_mem_of_shift)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoCol
  (not_reselectCollisionOnKeygen_of_shift_rk_inj shift_context_of_explains stepsClean_of_bool)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLift
  (noCollisionFromKg_init noCollisionFromKg_nil noCollisionFromKg_run
   noCollisionFromKg_send_of_legacy not_nextEventCollidesKeygen_whisper_of_noFullExplains
   specHalfKeygen_of_noFull_and_noCol)

/-! ## 1. Witness Event Projections & Kernel Certificates -/

private abbrev evAt (i : Nat) : RunEvent := evKgAt traceKg i

private theorem traceKg_eq :
    traceKg = [.run (evAt 0), .run (evAt 1), .run (evAt 2), .run (evAt 3), .run (evAt 4)] := rfl

/-- Dual-list coin freshness for `SignalMsgCanonicalMacCli.keygenSetup` and `traceKg`. -/
theorem coinsFresh_keygen : CoinsFreshKeygen keygenSetup traceKg := by
  decide +kernel

private theorem sm_compat :
    checkKeygenCompatLegacy keygenSetup setup (evalFileListKg smKgFilesA)
      (evalFileListKg smKgFilesB) = true := by
  rfl_kernel

private theorem sm_events_compat_full :
    checkEventsCompat keygenSetup setup traceKg m2Events = true := by
  unfold m2Events ev0 ev1_m2 ev2_m2 ev3_m2 ev4_m2
  rw [bun0Raw_eq, coins0Raw_eq, out0Raw_eq, pt1M2Raw_eq, coins1Raw_eq,
      out1M2Raw_eq, coins2Raw_eq, pt3M2Raw_eq, coins3M2Raw_eq, out3M2Raw_eq,
      in4M2Raw_eq, coins4M2Raw_eq]
  rfl_kernel

private theorem sm_bobBk_consistent :
    checkBobBaseKeyConsistent keygenSetup traceKg = true := by
  rfl_kernel

private theorem ev1Kg_input_eq : (evAt 1).input = pt1M2Bytes := by rfl_kernel
private theorem ev3Kg_input_eq : (evAt 3).input = pt3M2Bytes := by rfl_kernel
private theorem ev4Kg_input_eq : (evAt 4).input = wireWhisperTag :: body4M2Bytes :=
  (show (evAt 4).input = in4M2Bytes by rfl_kernel).trans in4M2_split_eq.1
private theorem ev2Kg_head_eq : (evAt 2).input.head? = some wirePrekeyTag := by rfl_kernel
private def ev2KgBody : HwBytes := (evAt 2).input.tail
private theorem ev2Kg_input_eq : (evAt 2).input = wirePrekeyTag :: ev2KgBody :=
  eq_cons_tail_of_head? ev2Kg_head_eq
private theorem ev2Kg_parses : (parsePreKeyWire (wirePrekeyTag :: ev2KgBody)).isSome = true := by
  rfl_kernel
private def pKg1 : PreKeyFields := (parsePreKeyWire (wirePrekeyTag :: ev2KgBody)).get ev2Kg_parses
private theorem parse_ev2Kg : parsePreKeyWire (wirePrekeyTag :: ev2KgBody) = some pKg1 :=
  (Option.some_get ev2Kg_parses).symm

private theorem sm_pKg1_check :
    pKg1AlignBool pKg1 true &&
    (activeBobBaseKeyKg keygenSetup [.run (evAt 0), .run (evAt 1)] == none) = true := by
  rfl_kernel

private theorem sm_pKg1_props :
    PKg1Aligned pKg1 true ∧ activeBobBaseKeyKg keygenSetup [.run (evAt 0), .run (evAt 1)] = none := by
  have h := sm_pKg1_check
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨pKg1Aligned_of_bool h.1, of_decide_eq_true h.2⟩

/-! ## 2. Kyber Non-Mismatch Helper -/

private theorem not_kyberMismatchOn_xClean_real {iw : Symbolic.BugInjection.cliCompShape.Interp}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} (p : PreKeyFields)
    (hFits : CliSetupMatchesRealPinned setup iw r) :
    ¬ KyberMismatchOn iw.1 r S gClean p (xClean 64) := by
  have ho6 : r.opaqueBytes r.pqpkPubTerm = setup.kyberPk := hFits.1.1.2.2.2.2.2.2.2.2.2.2.1
  have hksec : r.kyberSecB = setup.kyberSec := hFits.1.1.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hxct : (xClean 64).ct = (DY.PQKem.kemEncap r.pqpkPubTerm (randTerm 23 32)).1 := by
    unfold ProtocolSetup.pqpkPubTerm; rw [b1_setupPublic_6 r hFits.1.1.1.1]; rfl
  have he_gam : gamma iw.1 S gClean (randTerm 23 32) = ent0Bytes := by
    rw [gamma_randTerm_nz iw.1 S gClean (by decide), gClean_σ_facts.2.2.2.2.2.2.2.1]
  exact not_kyberMismatchOn_of_kemEncap_bounded hFits.1.2.2 hxct
    (ho6 ▸ kyber_lengths_7003.1) (hksec ▸ kyber_lengths_7003.2.1)
    (he_gam ▸ kyber_lengths_7003.2.2.1) (ho6 ▸ he_gam ▸ kyber_encaps_7003)
    (hksec ▸ kyber_decaps_7003)

/-! ## 3. Main Theorem `spec_half_keygen` -/

/-- `SignalMsgCanonicalMacCli.traceKg` admits no valid symbolic explanation or collision excuse
under `cliCompShapeKeygen` for any ELF image `elf`, interpretation, and record state permitted by
`KeygenFitsPinned keygenSetup (filesOf smKgFilesA) (filesOf smKgFilesB) elf`. -/
theorem spec_half_keygen (elf : ElfImage) :
    (cliCompShapeKeygen elf).SpecHalf
      (KeygenFitsPinned keygenSetup (filesOf smKgFilesA) (filesOf smKgFilesB) elf)
      traceKg := by
  have hcompat0 : KeygenCompatLegacy keygenSetup setup
      (filesOf smKgFilesA) (filesOf smKgFilesB) := by
    rw [funext (filesOf_eq_evalFileListKg (by decide)),
        funext (filesOf_eq_evalFileListKg (by decide))]
    exact keygenCompatLegacy_of_check sm_compat
  have hNoFull : ∀ interp (r : Symbolic.BugInjection.KeygenWitnessRec elf),
      KeygenFitsPinned keygenSetup (filesOf smKgFilesA) (filesOf smKgFilesB) elf interp r →
      ∀ g ss vis, ¬ DY.Libsignal.Composed.Refinement.Keygen.ExplainsKeygen
        interp CryptoGames.MLKEM.kyber1024KeyPair r.ks r.kb (realOpaqueSem interp) g ss vis traceKg := by
    intro interp r ⟨_, hks, hdA, hdB, hc, hreal⟩
    rcases r with ⟨ks, kb⟩; dsimp only at hks hdA hdB; subst hks
    exact not_explainsKeygen_of_legacy hc hreal (hdA ▸ hdB ▸ hcompat0) sm_events_compat_full
      (fun _ _ _ _ _ _ hfits _ hex => not_explains_real hfits hex)
  refine specHalfKeygen_of_noFull_and_noCol (fun _ _ hf => hf.1) hNoFull ?_
  intro interp r ⟨hKwf, hks, hdA, hdB, hc, hreal⟩
  have hFull := hNoFull interp r ⟨hKwf, hks, hdA, hdB, hc, hreal⟩
  rcases r with ⟨ks, kb⟩; dsimp only at hKwf hks hdA hdB hFull; subst hks
  have hcompat : KeygenCompatLegacy keygenSetup setup kb.rawDirA kb.rawDirB := hdA ▸ hdB ▸ hcompat0
  let interp' := patchInterpForKeygen interp setup (keygenLrKyberSeed keygenSetup.coinsB)
  let r0 := compRecordsReal interp' setup
  have hfits0 := cliSetupMatchesRealPinned_of_keygen hc hreal hcompat
  have hSpqr0 := realSpqrMatch_bridgeSem interp keygenSetup
  have hc0 := hfits0.1.2.1; have hReal0 := hfits0.1.2.2
  have ha0 : r0.alice = "alice" := rfl; have hb0 : r0.bob = "bob" := rfl
  have hopk0 : r0.withOpk = false := rfl
  have tr := base7003TermsReady; have sm := smExtraTermsReady
  have hzeroR := shiftTermReady_lit (P := IsDhSk7003) (ByteArray.mk (Array.replicate 32 0))
  have hpt47R := shiftTermReady_rand_32 (P := IsDhSk7003) 47
  obtain ⟨hAlign, hact2⟩ := sm_pKg1_props
  obtain ⟨hpt1_gt8, hpt1_mod16, hpt1_mem, hpt3_gt8, hpt3_mod16, hpt3_mem,
      hc0_nc, hc1_nc, hc2_nc⟩ := pt_noncollision_m2
  have hEc1 : checkEventsCompat keygenSetup setup [.run (evAt 0)] [.run ev0] = true :=
    checkEventsCompat_prefix_noClear (by simp) rfl sm_events_compat_full
  have hEc2 : checkEventsCompat keygenSetup setup
      [.run (evAt 0), .run (evAt 1)] [.run ev0, .run ev1_m2] = true :=
    checkEventsCompat_prefix_noClear (by simp) rfl sm_events_compat_full
  have hEc3 : checkEventsCompat keygenSetup setup
      [.run (evAt 0), .run (evAt 1), .run (evAt 2)] [.run ev0, .run ev1_m2, .run ev2_m2] = true :=
    checkEventsCompat_prefix_noClear (by simp) rfl sm_events_compat_full
  have hEc4 : checkEventsCompat keygenSetup setup
      [.run (evAt 0), .run (evAt 1), .run (evAt 2), .run (evAt 3)]
      [.run ev0, .run ev1_m2, .run ev2_m2, .run ev3_m2] = true :=
    checkEventsCompat_prefix_noClear (by simp) rfl sm_events_compat_full
  rw [traceKg_eq]
  -- Event 0: `.init`
  refine noCollisionFromKg_init rfl ?_
  dsimp only [List.nil_append]
  -- Event 1: `.send` (`pt1M2Bytes`)
  refine noCollisionFromKg_send_of_legacy hc hreal hcompat hEc1 rfl
    (by rw [ev1Kg_input_eq]; decide) (by rw [ev1Kg_input_eq]; decide) ?_ ?_
  · intro _ _ _ _ _ _ hf1 _ hex1 hg_pt
    rw [ev1Kg_input_eq] at hg_pt
    refine not_memoCollisionOn_send_pt hf1.1.2.1 hf1.1.2.2 hf1.1.1.1 hex1
      hpt1_gt8 (by decide) hpt1_mod16 (fun rEv hrEv => ?_) hg_pt
    simp only [List.mem_singleton, CliEvent.run.injEq] at hrEv; subst hrEv
    dsimp only [ev0]; rw [coins0Raw_eq]; exact not_infix_of_mem_not_contains hpt1_mem hc0_nc
  -- Event 2: fresh PreKey `.recv` (`bobStart`)
  dsimp only [List.cons_append, List.nil_append]
  refine noCollisionFromKg_run ?_ ?_
  · intro gAdv ssAdv visAdv hexAdv
    obtain ⟨_, hproj⟩ := explainsKeygen_to_legacy hc hreal hcompat hEc2 hexAdv
    have hexClean2 := explains_clean2_real hfits0 hSpqr0 hproj.hExp0
    obtain ⟨_, hkpk⟩ := ghostAndSemMatchSetup_gClean_real hfits0 hexClean2.1
    obtain ⟨hEx2, hM3_eq2, hM3_ex2, hM3_nb2, hM3_inj2⟩ := clean2_extraLeavesAndM3 hfits0 hSpqr0 hkpk
    exact call2_not_nextEventCollides_7003 hc hreal hKwf rfl hcompat hEc2
      (checkBobBaseKeyConsistent_prefix (evs₂ := [.run (evAt 2), .run (evAt 3), .run (evAt 4)])
        sm_bobBk_consistent)
      ⟨_, rfl⟩ ev2Kg_input_eq parse_ev2Kg hact2 hAlign hexAdv hexClean2
      (runTrace_ssClean2 ha0 hb0 hopk0 64 ▸ xClean_mem_real hfits0 hSpqr0 hkpk)
      (fun _ h => bobTrials_clean2_m2_own_sub ha0 hb0 hopk0 h)
      hM3_eq2 hM3_ex2 hM3_nb2 hM3_inj2
      (runTrace_ssClean2 ha0 hb0 hopk0 64 ▸ honestSaltsOf_ssClean2 ha0 hb0 hopk0 64 ▸
        not_bobStartCollides_clean2_real hfits0 hSpqr0 hkpk) hEx2
  -- Event 3: `.send` (`pt3M2Bytes`)
  dsimp only [List.cons_append, List.nil_append]
  refine noCollisionFromKg_send_of_legacy hc hreal hcompat hEc3 rfl
    (by rw [ev3Kg_input_eq]; decide) (by rw [ev3Kg_input_eq]; decide) ?_ ?_
  · intro _ _ _ _ _ _ hf1 _ hex1 hg_pt
    rw [ev3Kg_input_eq] at hg_pt
    refine not_memoCollisionOn_send_pt hf1.1.2.1 hf1.1.2.2 hf1.1.1.1 hex1
      hpt3_gt8 (by decide) hpt3_mod16 (fun rEv hrEv => ?_) hg_pt
    simp only [List.mem_cons, List.not_mem_nil, or_false, CliEvent.run.injEq] at hrEv
    rcases hrEv with rfl | rfl | rfl
    · dsimp only [ev0]; rw [coins0Raw_eq]; exact not_infix_of_mem_not_contains hpt3_mem hc0_nc
    · dsimp only [ev1_m2]; rw [coins1Raw_eq]; exact not_infix_of_mem_not_contains hpt3_mem hc1_nc
    · dsimp only [ev2_m2]; rw [coins2Raw_eq]; exact not_infix_of_mem_not_contains hpt3_mem hc2_nc
  -- Event 4: final failing non-canonical Whisper `.recv`
  dsimp only [List.cons_append, List.nil_append]
  refine noCollisionFromKg_run ?_ noCollisionFromKg_nil
  intro gAdv ssAdv visAdv hexAdv
  obtain ⟨_, hproj⟩ := explainsKeygen_to_legacy hc hreal hcompat hEc4 hexAdv
  have hexClean4 := explains_clean4_real hfits0 hSpqr0 hproj.hExp0
  obtain ⟨_, hkpk⟩ := ghostAndSemMatchSetup_gClean_real hfits0 hexClean4.1
  have hNet4 : StepsNetSafe (ssClean4 64 0) := fun s hs _ hm => by
    simp only [ssClean4, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> cases hm
  have hexKg4 := explainsKeygen_of_shift hc hreal hKwf hexAdv.1 hcompat hEc4
    (checkBobBaseKeyConsistent_prefix (evs₂ := [.run (evAt 4)]) sm_bobBk_consistent) hNet4 hexClean4
  obtain ⟨hr4, hts4, hsalts4, hsalts4_ok, hpref0_4, hprefN_4⟩ :=
    shift_context_of_explains hcompat (stepsClean_of_bool (by decide)) hNet4 hexClean4
  have hNoRead4 := not_readCollisionKeygen_ev2_split_7003 (ssTail := [m3Clean 0]) (isM2 := true)
    (evsKg := [.run (evAt 0), .run (evAt 1), .run (evAt 2), .run (evAt 3)])
    hc hreal hexAdv.1 hcompat rfl hexClean4 rfl ⟨[m2Clean, m3Clean 0], rfl⟩
    (by decide) rfl (ev2Kg_input_eq ▸ parse_ev2Kg) hAlign.kpk hAlign.ct
    (not_kyberMismatchOn_xClean_real (p1Of true) hfits0)
  have hrun4 := runTrace_ssClean4 ha0 hb0 hopk0 (cl₁ := 64) (cl₃ := 0)
  have hsalts4_eq := honestSaltsOf_ssClean4 ha0 hb0 hopk0 (cl₁ := 64) (cl₃ := 0)
  have hRep4 := recvRep_mem_of_shift hc hexClean4.1 hr4 sm.tMut4.1.2.2.1
    (fun _ hm => by rw [parseTrSignalMsg_tMut4M2Pure] at hm; injection hm with hm; subst hm; exact macLenOk_computeMac ..)
    (hrun4 ▸ tMut4M2Pure_mem_recvReps_real hfits0 hSpqr0 hkpk)
  have hNoPost4 := noPostPqSt_7003 ha0 hb0 hopk0 hpref0_4 (hrun4 ▸ storedSecrets_t8Clean 64 0)
  obtain ⟨hEx4, hM3_eq4, hM3_ex4, hM3_nb4, hM3_inj4⟩ := clean4_extraLeavesAndM3 hfits0 hSpqr0 hkpk
  have hsaltsR4 : ∀ s ∈ [DY.Spqr.zeroKey, key0Pure, key3Pure 64 0], ShiftTermReady IsDhSk7003 s := by
    intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl; exacts [hzeroR, tr.key0, sm.key3]
  have hNoRecv4 := not_recvCollisionOnKeygen_of_shift_ready
    (t0 := tMut4M2Pure 64 0) (msg0 := msgMut4Pure) (P := IsDhSk7003)
    hc hcompat hexClean4.1 hpref0_4 hprefN_4 hr4 hts4 hNoPost4 hsalts4_ok
    sm.tMut4.1.1 sm.tMut4.1.2.2.1 parseTrSignalMsg_tMut4M2Pure (macLenOk_computeMac ..)
    (by
      rw [hrun4, whisperTrials_clean4_real hfits0 hSpqr0 hkpk]
      have hav : availableStates r0 (t8Clean 64 0) =
          [stA0Pure, stA1Pure 64, stB1Pure 64, stB2Pure 64 0] := by
        unfold availableStates; rw [storedStates_t8Clean ha0 hb0 hopk0]; rfl
      have hown : ∀ (b : Bool) (sp1 sp2 : DY.Bytes),
          ShiftTermReady IsDhSk7003 sp1 → ShiftTermReady IsDhSk7003 sp2 →
          ∀ st : TRState, st.initiator = b →
          ownKeys r0 (t8Clean 64 0) st msgMut4Pure =
            [({ st := sp1, msg := pqMsg3Pure 64 0 } : DY.Spqr.RecvKey.SubF DY.Bytes).pack,
             ({ st := sp2, msg := pqMsg3Pure 64 0 } : DY.Spqr.RecvKey.SubF DY.Bytes).pack] →
          ∀ s ∈ ownKeys r0 (t8Clean 64 0) st msgMut4Pure,
            BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore.DhNormalized s ∧
            BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftSafe.StrictShiftSafe s := by
        intro _ _ _ h1 h2 _ _ heq s hs; rw [heq] at hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl
        · have h := shiftTermReady_spqrRecvKey h1 sm.pqMsg3; exact ⟨h.1.1, h.1.2.2.1⟩
        · have h := shiftTermReady_spqrRecvKey h2 sm.pqMsg3; exact ⟨h.1.1, h.1.2.2.1⟩
      intro ctx hctx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hctx
      rcases hctx with rfl | rfl | rfl | rfl
      · exact ⟨tr.stA0PeerIk.1.1, tr.stA0PeerIk.1.2.2.1, tr.stA0MyIk.1.1, tr.stA0MyIk.1.2.2.1,
          hown true _ _ tr.stA0Spqr tr.stA1Spqr stA0Pure rfl (by unfold ownKeys; rw [hav]; rfl),
          fun _ hsd => by injection hsd with h; subst h; exact ⟨sm.seedB0.1.1, sm.seedB0.1.2.2.1⟩⟩
      · exact ⟨tr.stA0PeerIk.1.1, tr.stA0PeerIk.1.2.2.1, tr.stA0MyIk.1.1, tr.stA0MyIk.1.2.2.1,
          hown true _ _ tr.stA0Spqr tr.stA1Spqr (stA1Pure 64) rfl (by unfold ownKeys; rw [hav]; rfl),
          fun _ hsd => by injection hsd with h; subst h; exact ⟨sm.seedB0.1.1, sm.seedB0.1.2.2.1⟩⟩
      · exact ⟨tr.stA0MyIk.1.1, tr.stA0MyIk.1.2.2.1, tr.stA0PeerIk.1.1, tr.stA0PeerIk.1.2.2.1,
          hown false _ _ tr.stB1Spqr sm.stB2Spqr (stB1Pure 64) rfl (by unfold ownKeys; rw [hav]; rfl),
          fun _ hsd => by injection hsd with h; subst h; exact ⟨sm.seedBB0.1.1, sm.seedBB0.1.2.2.1⟩⟩
      · exact ⟨tr.stA0MyIk.1.1, tr.stA0MyIk.1.2.2.1, tr.stA0PeerIk.1.1, tr.stA0PeerIk.1.2.2.1,
          hown false _ _ tr.stB1Spqr sm.stB2Spqr (stB2Pure 64 0) rfl (by unfold ownKeys; rw [hav]; rfl),
          fun _ hsd => by injection hsd with h; subst h; exact ⟨sm.seedBB0.1.1, sm.seedBB0.1.2.2.1⟩⟩)
    (by
      rw [hrun4, whisperTrials_clean4_real hfits0 hSpqr0 hkpk, hsalts4_eq]
      intro u hu
      have hdec : ∀ k iv v, v ∈ (DY.SymEnc.symDec k iv msgMut4Pure.ciphertext).toList →
          ShiftTermReady IsDhSk7003 v := fun _ _ _ h => (symDec_symEnc_mem_eq h).symm ▸ hpt47R
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons, List.mem_append] at hu
      rcases hu with rfl | ht0 | ht1 | ht2 | ht3
      · exact sm.tMut4
      · exact shiftTermReady_trialTerms (fun _ h => by simp at h; rcases h with rfl | rfl; exacts [tr.stB1Cks, sm.stB2Cks])
          (fun _ h => by cases h; exact sm.seedB0) hsaltsR4 tr.stA0PeerIk tr.stA0MyIk sm.wire4Mut hdec u ht0
      · exact shiftTermReady_trialTerms (fun _ h => by simp at h; rcases h with rfl | rfl; exacts [tr.stB1Cks, sm.stB2Cks])
          (fun _ h => by cases h; exact sm.seedB0) hsaltsR4 tr.stA0PeerIk tr.stA0MyIk sm.wire4Mut hdec u ht1
      · exact shiftTermReady_trialTerms (fun _ h => by simp at h; rcases h with rfl | rfl; exacts [sm.ckBB0, sm.ckBB1])
          (fun _ h => by cases h; exact sm.seedBB0) hsaltsR4 tr.stA0MyIk tr.stA0PeerIk sm.wire4Mut hdec u ht2
      · exact shiftTermReady_trialTerms (fun _ h => by simp at h; rcases h with rfl | rfl; exacts [sm.ckBB0, sm.ckBB1])
          (fun _ h => by cases h; exact sm.seedBB0) hsaltsR4 tr.stA0MyIk tr.stA0PeerIk sm.wire4Mut hdec u ht3)
    (by
      rw [sendTerms_visClean4 64 0]; intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl; exacts [tr.ek, tr.ct, tr.encMsg1, sm.encMsg3])
    (by
      rw [hrun4, storedStates_t8Clean ha0 hb0 hopk0]
      intro ls hls; simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
      rcases hls with rfl | rfl | rfl | rfl
      · exact stA0_proxyRoots_ready
      · exact stA1_proxyRoots_ready
      · exact stB1_proxyRoots_ready
      · exact shiftTermReady_trStateProxyRoots_oneRecv "bob" (stB2Pure 64 0) (cB'Pure 64) rfl
          fun u hu => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
            rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            exacts [tr.stB1MyIk, tr.stB1PeerIk, tr.stB1Rk, tr.stB1Dhs, sm.stB2Cks, tr.stB1Sid,
              sm.stB2Spqr, tr.pk4, tr.cB'Ck])
    (by
      rw [plaintextTerms_visClean4 64 0]; intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl; exacts [shiftTermReady_rand_32 31, hpt47R])
    (by rw [hrun4, hsalts4_eq]; exact hM3_eq4) hM3_ex4 (by rw [hrun4]; exact hM3_nb4) hM3_inj4
    (by rw [hrun4, hsalts4_eq]; exact not_recvCollisionOn_clean4_real hfits0 hSpqr0 hkpk)
    (by rw [hrun4, hsalts4_eq]; exact hEx4)
  have hNoResel4 := not_reselectCollisionOnKeygen_of_shift_rk_inj
    (visN := (visClean4 64 0).map (shiftVisEntry (baseLen setup.withOpk) (extraDelta setup.withOpk)))
    (saltsN := honestSaltsOfKeygen keygenSetup
      ((ssClean4 64 0).map (shiftStep (baseLen setup.withOpk) (extraDelta setup.withOpk))))
    (t0 := tMut4M2Pure 64 0) (msg0 := msgMut4Pure)
    hc hcompat hexClean4.1 hr4 hts4 sm.tMut4.1.1 sm.tMut4.1.2.2.1 parseTrSignalMsg_tMut4M2Pure
    (macLenOk_computeMac ..)
    (by
      have b4 := mkCall4Bundle hc0 hReal0 hSpqr0 hkpk
      intro rk hrk hgamEq
      rw [hrun4, storedRatchetKeys_of_noSkippedKeys (tr := t8Clean 64 0) (noSkippedKeys_t8Clean 64 0)] at hrk
      have hav : availableStates r0 (t8Clean 64 0) =
          [stA0Pure, stA1Pure 64, stB1Pure 64, stB2Pure 64 0] := by
        unfold availableStates; rw [storedStates_t8Clean ha0 hb0 hopk0]; rfl
      rw [hav] at hrk
      simp only [List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
        List.append_nil, List.map, stA0Pure, stA1Pure, stB1Pure, stB2Pure, cB'Pure,
        Symbolic.Proofs.Tests.Shared.Composed.Runs.encSt,
        Symbolic.Proofs.Tests.Shared.Composed.Runs.ratchetState,
        Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003Nodes.cBPure,
        Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceSt, o1Pure,
        List.mem_cons, List.not_mem_nil, or_false] at hrk
      change gamma interp' _ gClean rk = gamma interp' _ gClean (dhPk dhsBPure) at hgamEq
      rcases hrk with rfl | rfl | rfl | rfl
      · rw [b4.hb.cPk2.1, b4.cPk5.1] at hgamEq; exact absurd hgamEq (by decide +kernel)
      · rw [b4.hb.cPk2.1, b4.cPk5.1] at hgamEq; exact absurd hgamEq (by decide +kernel)
      · rw [b4.hb.cPk4.1, b4.cPk5.1] at hgamEq; exact absurd hgamEq (by decide +kernel)
      · rw [b4.hb.cPk4.1, b4.cPk5.1] at hgamEq; exact absurd hgamEq (by decide +kernel))
  rw [← hsalts4] at hNoRecv4
  exact not_nextEventCollidesKeygen_whisper_of_noFullExplains rfl ev4Kg_input_eq
    (by rw [← in4M2_split_eq.1]; exact in4M2_split_eq.2.2.2.2.2)
    hexKg4 hNoRead4 hRep4 hFull hNoRecv4 hNoResel4

end Symbolic.BugInjection.Disproofs.Impl.SignalMsgCanonicalMac.Nodes
