/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Framework.KeygenShape
public import BugInjection.Mutants.Synthetic.Bug11.Witness
public import BugInjection.Proofs.Binary.DhRatchetNoSendStep.Files
import BugInjection.Proofs.Binary.DhRatchetNoSendStep.NodesHelper
import BugInjection.Proofs.Binary.Nodes7003Common
import BugInjection.Proofs.Binary.NodesMemoCommon
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ForwardProj
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendLift
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLift
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoOrd
import BugInjection.Proofs.Spec.SyntheticDhRatchetNoSendStep.NoPrefixExplains
import BugInjection.Proofs.Spec.SyntheticDhRatchetNoSendStep.RecvCleanExplain
import BugInjection.Proofs.Spec.SyntheticDhRatchetNoSendStep.RecvMemoBobStart
import BugInjection.Proofs.Spec.SyntheticDhRatchetNoSendStep.RecvPeelPins
import BugInjection.Proofs.Spec.SyntheticRecvCommon.PrefixPins7003
import Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
import Symbolic.Proofs.Tests.Shared.Composed.HonestSession

/-!
Machine-free directory-opaque `keygen` specification premise (`spec_half_keygen`, `(S)`) and coin
freshness (`coinsFresh_keygen`) of the direct-ELF `SignalSessionSecure` disproof for the
`DhRatchetNoSendStepCli` witness `traceKg` under `synthetic-dh-ratchet-no-send-step`. The companion
direct-ELF implementation half lives in `NodesPlaced`.
-/

public section

set_option autoImplicit false
set_option Elab.async false

namespace Symbolic.BugInjection.Disproofs.Impl.DhRatchetNoSendStep.Nodes

open scoped LibsignalBinary.Proofs.Common.RflKernel
open scoped DY.Libsignal.Composed
open Arm64.Process (ElfImage)
open CryptoVerification.SignalSession (filesOf)
open DY.Libsignal.HwEvents (RunEvent)
open DY.Libsignal.PQXDH.Refinement (PreKeyFields parsePreKeyWire wirePrekeyTag)
open DY.Libsignal.Composed.Refinement.Keygen
  (ActiveBobBaseKeyMatchesKg CoinsFreshKeygen activeBobBaseKeyKg)
open Symbolic.BugInjection (KeygenFitsPinned cliCompShapeKeygen)
open Symbolic.BugInjection.Synthetic.Witnesses.DhRatchetNoSendStepCli
  (keygenSetup setup trace traceKg)
open Symbolic.BugInjection.Disproofs.Impl.DhRatchetNoSendStep.Files (dhKgFilesA dhKgFilesB)
open Symbolic.BugInjection.Disproofs.Impl.DhRatchetNoSendStep.NodesHelper
  (dhKeysDh dhKeysDisjoint_dhEv2 extraLeavesDisjoint_dhEv2 not_memoCollisionOn_dhEv3_real)
open Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.NoPrefixExplains
  (dhEv0 dhEv1 dhEv2 dhEv3 dhEv4 not_explains_prefix4_real)
open Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvPeelPins
  (dhEv0_coins_eq dhEv0_inp_eq dhEv1_coins_eq dhEv1_exit_eq dhEv1_inp_eq dhEv2_inp_eq dhP0
   dhP0_preKeyId parse_dhEv2_cons)
open Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvCleanExplain
  (bobTrialTermsClean bobTrialTerms_clean2 bobTrials_clean2 gClean honestSaltsOf_ssClean2
   plaintextTerms_visClean2 runTrace_ssClean2 sendTerms_visClean2 ssClean2 storedStatesClean
   storedStates_t6Clean t6Clean visClean2 xClean)
open Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvMemoBobStart
  (encOut_clean_eq encWire_clean_eq explains_clean2_real key0_eq keys1_eq
   not_bobStartCollides_clean2_real o1_eq pins_of_real_spqr stA0_eq xClean_mem_real)
open Symbolic.Proofs.Tests.Shared.Composed
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag (trStateProxyRoots)
open BugInjection.Proofs.Binary.Nodes7003Common (evKgAt)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
  (checkEventsCompat checkKeygenCompatLegacy cliSetupMatchesRealPinned_of_keygen
   keygenCompatLegacy_of_check realSpqrMatch_bridgeSem)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ForwardProj
  (explainsKeygen_to_legacy not_explainsKeygen_of_legacy)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendLift
  (not_nextEventCollidesKeygen_send_lt32_of_noPriorSendRecv)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLift
  (noCollisionFromKg_init noCollisionFromKg_of_noPrefixExplains noCollisionFromKg_run
   noCollisionFromKg_send_of_legacy not_nextEventCollidesKeygen_prekey_start
   specHalfKeygen_of_noFull_and_noCol)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftExplain
  (explainsKeygen_of_shift preKeyRep_mem_of_shift)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoCol
  (not_readCollisionKeygen_of_no_recv_steps shift_context_of_explains stepsClean_of_bool)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoOrd
  (dhFlipKeysOk_randTerm not_bobStartCollidesOrImplicitRejectsOnKeygen_of_shift_noOrd
   shiftTermOk_randTerm_of_ok)
open BugInjection.Proofs.Binary.NodesMemoCommon
  (ShiftBothOk shiftBothOk_agree_rand shiftBothOk_computeMac shiftBothOk_concat
   shiftBothOk_createChain_rand shiftBothOk_dhPk shiftBothOk_kdfCk shiftBothOk_kemEncap
   shiftBothOk_kemPk_16 shiftBothOk_lit shiftBothOk_pqxdhIkm shiftBothOk_pqxdhKdf
   shiftBothOk_rand shiftBothOk_serializedIk shiftBothOk_spqrChainKey shiftBothOk_spqrInit
   shiftBothOk_spqrSend shiftBothOk_sym shiftBothOk_trHonestWireMsg shiftBothOk_trMsgKeys
   shiftBothOk_trStateProxyRoots)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftSafe
  (StepsNetSafe macLenOk_computeMac)

private abbrev dhEv0Kg : RunEvent := evKgAt traceKg 0
private abbrev dhEv1Kg : RunEvent := evKgAt traceKg 1
private abbrev dhEv2Kg : RunEvent := evKgAt traceKg 2
private abbrev dhEv3Kg : RunEvent := evKgAt traceKg 3
private abbrev dhEv4Kg : RunEvent := evKgAt traceKg 4

private theorem traceKg_eq :
    traceKg = [.run dhEv0Kg, .run dhEv1Kg, .run dhEv2Kg, .run dhEv3Kg, .run dhEv4Kg] := rfl

set_option maxRecDepth 200000 in
/-- Dual-list coin freshness for `DhRatchetNoSendStepCli.keygenSetup` and `traceKg`. -/
theorem coinsFresh_keygen : CoinsFreshKeygen keygenSetup traceKg := by
  decide +kernel

set_option maxRecDepth 400000 in
private theorem dh_compat :
    checkKeygenCompatLegacy keygenSetup setup (filesOf dhKgFilesA) (filesOf dhKgFilesB) = true := by
  rfl_kernel

set_option maxRecDepth 400000 in
private theorem dh_events_compat_full :
    checkEventsCompat keygenSetup setup
      [.run dhEv0Kg, .run dhEv1Kg, .run dhEv2Kg, .run dhEv3Kg, .run dhEv4Kg]
      [.run dhEv0, .run dhEv1, .run dhEv2, .run dhEv3, .run dhEv4] = true := by
  rw [show dhEv0 = RunEvent.mk dhEv0.party dhEv0.cmd
        Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvPeelPins.dhEv0InpFast
        Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvPeelPins.dhEv0CoinsFast
        dhEv0.exit by rw [← dhEv0_inp_eq, ← dhEv0_coins_eq],
      show dhEv1 = RunEvent.mk dhEv1.party dhEv1.cmd
        Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvPeelPins.dhEv1InpFast
        Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvPeelPins.dhEv1CoinsFast
        (some (0, Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvPeelPins.dhEv1OutFast)) by
        rw [← dhEv1_inp_eq, ← dhEv1_coins_eq, ← dhEv1_exit_eq],
      show dhEv2 = RunEvent.mk dhEv2.party dhEv2.cmd
        Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvPeelPins.dhEv1OutFast
        dhEv2.coins dhEv2.exit by rw [← dhEv2_inp_eq]]
  rfl_kernel

/-! ## Call 2 (`dhEv2Kg`) PreKey Parsing & Structural `ShiftBothOk` Checks -/

private theorem dhEv2Kg_inp_cons : dhEv2Kg.input = wirePrekeyTag :: dhEv2Kg.input.tail := by
  rfl_kernel

private theorem dhEv2Kg_parses :
    (parsePreKeyWire (wirePrekeyTag :: dhEv2Kg.input.tail)).isSome = true := by
  rfl_kernel

private def dhP0Kg : PreKeyFields :=
  (parsePreKeyWire (wirePrekeyTag :: dhEv2Kg.input.tail)).get dhEv2Kg_parses

private theorem parse_dhEv2Kg_cons :
    parsePreKeyWire (wirePrekeyTag :: dhEv2Kg.input.tail) = some dhP0Kg :=
  (Option.some_get dhEv2Kg_parses).symm

private theorem dh_call2_cert :
    ((dhP0Kg.baseKey == dhP0.baseKey) && (dhP0Kg.kyberCiphertext == dhP0.kyberCiphertext) &&
     (dhP0Kg.message == dhP0.message) && (dhP0Kg.version == dhP0.version) &&
     (dhP0Kg.identityKey == dhP0.identityKey) && (dhP0Kg.inner == dhP0.inner) &&
     (dhP0Kg.signedPreKeyId == 1#32) && (dhP0Kg.kyberPreKeyId == some 1#32) &&
     (dhP0Kg.preKeyId == none) &&
     BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftExplain.checkBobBaseKeyConsistent
       keygenSetup [.run dhEv0Kg, .run dhEv1Kg] &&
     (activeBobBaseKeyKg keygenSetup [.run dhEv0Kg, .run dhEv1Kg] ==
       some (dhP0Kg.baseKey.take 33)).not) = true := by
  rfl_kernel

private theorem dhEv3Kg_facts :
    dhEv3Kg.input = dhEv3.input ∧ dhEv3Kg.input.length ≠ 32 ∧ dhEv3Kg.input.length ≠ 64 := by
  decide +kernel

private theorem dh2_bothOk_all :
    let P : DY.Bytes → Prop := (· ∈ dhKeysDh)
    (∀ u ∈ ([(xClean 64).ek, (xClean 64).ct, (xClean 64).msg] ++ bobTrialTermsClean 64), ShiftBothOk P u) ∧
    (∀ u ∈ (((visClean2 64).filter (·.kind == .send)).flatMap (·.terms)), ShiftBothOk P u) ∧
    (∀ ls ∈ storedStatesClean 64, ∀ r ∈ trStateProxyRoots ls, ShiftBothOk P r) := by
  let P : DY.Bytes → Prop := (· ∈ dhKeysDh)
  have hikA : ShiftBothOk P HonestSession.ikA := shiftBothOk_rand (by decide)
  have hikB : ShiftBothOk P HonestSession.ikB := shiftBothOk_rand (by decide)
  have hspkB : ShiftBothOk P HonestSession.spkB := shiftBothOk_rand (by decide)
  have hr22 : ShiftBothOk P (DY.Libsignal.Composed.Refinement.randTerm 22 32) := shiftBothOk_rand (by decide)
  have hr23 : ShiftBothOk P (DY.Libsignal.Composed.Refinement.randTerm 23 32) := shiftBothOk_rand (by decide)
  have hdhsA : ShiftBothOk P HonestSession.dhsA := shiftBothOk_rand (by decide)
  have hm0 : ShiftBothOk P HonestSession.m0 := shiftBothOk_rand (by decide)
  have hc32 : ShiftBothOk P (DY.Libsignal.Composed.Refinement.randTerm 32 64) := shiftBothOk_rand (by decide)
  have hpk_spkB := shiftBothOk_dhPk hspkB
  have hpk_dhsA := shiftBothOk_dhPk hdhsA
  have hkem := shiftBothOk_kemEncap (P := P) shiftBothOk_kemPk_16 hr23
  have hkdf := shiftBothOk_pqxdhKdf (shiftBothOk_pqxdhIkm (d4 := none)
    (shiftBothOk_agree_rand hspkB hikA
      (by show HonestSession.spkB ∈ dhKeysDh; simp [dhKeysDh])
      (by show HonestSession.ikA ∈ dhKeysDh; simp [dhKeysDh]))
    (shiftBothOk_agree_rand hikB hr22
      (by show HonestSession.ikB ∈ dhKeysDh; simp [dhKeysDh]) (by simp [P, dhKeysDh]))
    (shiftBothOk_agree_rand hspkB hr22
      (by show HonestSession.spkB ∈ dhKeysDh; simp [dhKeysDh]) (by simp [P, dhKeysDh]))
    (fun _ h => nomatch h) hkem.2)
  have hcc := shiftBothOk_createChain_rand hkdf.1 hspkB hdhsA
    (by show HonestSession.spkB ∈ dhKeysDh; simp [dhKeysDh])
    (by show HonestSession.dhsA ∈ dhKeysDh; simp [dhKeysDh])
  have hmyIk := shiftBothOk_serializedIk (shiftBothOk_dhPk hikA)
  have hpeerIk := shiftBothOk_serializedIk (shiftBothOk_dhPk hikB)
  have hspqr : ShiftBothOk P
      Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvMemoBobStart.stA0Pure.spqr :=
    shiftBothOk_spqrInit hkdf.2.2 (shiftBothOk_lit _)
  have hspqrS := shiftBothOk_spqrSend hspqr hc32
  have hkck := shiftBothOk_kdfCk hcc.2
  have hkey0 : ShiftBothOk P
      Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvMemoBobStart.key0Pure :=
    shiftBothOk_spqrChainKey hkdf.2.2 (shiftBothOk_lit _) (shiftBothOk_lit _)
  have hmkZ := shiftBothOk_trMsgKeys (pqSalt := DY.Spqr.zeroKey) (shiftBothOk_lit _) hkck.2
  have hmk0 := shiftBothOk_trMsgKeys hkey0 hkck.2
  have hwire := shiftBothOk_trHonestWireMsg 0 0 hpk_dhsA (shiftBothOk_sym hmk0.1 hmk0.2.2 hm0) hspqrS.2.2
  have hout := shiftBothOk_concat hwire (shiftBothOk_computeMac hmk0.2.1 hmyIk hpeerIk hwire)
  have hek := shiftBothOk_dhPk hr22
  have hsid := shiftBothOk_concat hpk_dhsA hkdf.1
  refine ⟨fun u hu => ?_, fun u hu => ?_, fun ls hls => ?_⟩
  · dsimp only [bobTrialTermsClean, xClean,
      Symbolic.BugInjection.Proofs.Common443.CompRFaithfulInner.encParsedMsg] at hu
    rw [encWire_clean_eq, encOut_clean_eq, o1_eq, keys1_eq, stA0_eq, key0_eq] at hu
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact hek | exact hkem.1 | exact hout | exact hkdf.1 | exact hkdf.2.1 | exact hkdf.2.2
      | exact hcc.2 | exact hkck.1 | exact hmkZ.1 | exact hmkZ.2.1 | exact hmkZ.2.2
      | exact shiftBothOk_computeMac hmkZ.2.1 hmyIk hpeerIk hwire
      | exact hmk0.1 | exact hmk0.2.1 | exact hmk0.2.2
      | exact shiftBothOk_computeMac hmk0.2.1 hmyIk hpeerIk hwire | exact hm0
  · rw [sendTerms_visClean2, o1_eq] at hu
    simp only [xClean, encOut_clean_eq, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl; exacts [hek, hkem.1, hout]
  · dsimp only [storedStatesClean] at hls
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
    rcases hls with rfl | rfl
    · rw [stA0_eq]
      exact shiftBothOk_trStateProxyRoots _ hmyIk hpeerIk hcc.1 hdhsA hcc.2 hsid hspqr
        fun _ hc => by rcases List.mem_singleton.mp hc with rfl; exact ⟨hpk_spkB, hkdf.2.1⟩
    · unfold Symbolic.BugInjection.Proofs.Common443.Census443Defs.encSt
      rw [HonestSession.t5_length, stA0_eq]
      exact shiftBothOk_trStateProxyRoots _ hmyIk hpeerIk hcc.1 hdhsA hkck.1 hsid hspqrS.1
        fun _ hc => by rcases List.mem_singleton.mp hc with rfl; exact ⟨hpk_spkB, hkdf.2.1⟩

private theorem noPostPqSt_t6Clean :
    ∀ i, 22 ≤ i → (t6Clean 64).getLocalStateAt DY.Libsignal.PQXDH.PQXDHState i = none := by
  intro i hi; unfold DY.ExecTrace.getLocalStateAt
  suffices h : ((t6Clean 64).at? i :
      Option (DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState DY.Libsignal.PQXDH.PQXDHState))) = none by rw [h]; rfl
  unfold t6Clean Symbolic.BugInjection.Proofs.Common443.Census443Defs.encNextTr
    Symbolic.BugInjection.Proofs.Common443.Census443Defs.encPreSaltTr
    HonestSession.t5 Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceTr
    Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceTrOpt
  dsimp only
  repeat rw [Symbolic.BugInjection.Proofs.SyntheticRecvCommon.PrefixPins7003.at?_append_other_eq
    (E₂ := DY.PersistentGlobalState.State.ExecEntryT
      (DY.PersistentLocalState.LocalState DY.Libsignal.PQXDH.PQXDHState)) rfl]
  exact Symbolic.Swarm.CREF.at?_ge_length HonestSession.t4 (by rw [HonestSession.t4_length]; exact hi)

/-- `DhRatchetNoSendStepCli.traceKg` admits no valid symbolic explanation or collision excuse under
`cliCompShapeKeygen` for any ELF image `elf`, interpretation, and record state permitted by
`KeygenFitsPinned keygenSetup (filesOf dhKgFilesA) (filesOf dhKgFilesB) elf`. -/
theorem spec_half_keygen (elf : ElfImage) :
    (cliCompShapeKeygen elf).SpecHalf
      (KeygenFitsPinned keygenSetup (filesOf dhKgFilesA) (filesOf dhKgFilesB) elf)
      traceKg := by
  have hEcAll := dh_events_compat_full
  simp only [checkEventsCompat,
    BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge.checkEventsCompatAt,
    Bool.and_eq_true] at hEcAll
  have hEc2 : checkEventsCompat keygenSetup setup [.run dhEv0Kg, .run dhEv1Kg]
      [.run dhEv0, .run dhEv1] = true := by
    simp only [checkEventsCompat,
      BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge.checkEventsCompatAt,
      Bool.and_eq_true]; exact ⟨hEcAll.1, hEcAll.2.1, trivial⟩
  have hEc3 : checkEventsCompat keygenSetup setup [.run dhEv0Kg, .run dhEv1Kg, .run dhEv2Kg]
      [.run dhEv0, .run dhEv1, .run dhEv2] = true := by
    simp only [checkEventsCompat,
      BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge.checkEventsCompatAt,
      Bool.and_eq_true]; exact ⟨hEcAll.1, hEcAll.2.1, hEcAll.2.2.1, trivial⟩
  have hEc4 : checkEventsCompat keygenSetup setup
      [.run dhEv0Kg, .run dhEv1Kg, .run dhEv2Kg, .run dhEv3Kg]
      [.run dhEv0, .run dhEv1, .run dhEv2, .run dhEv3] = true := by
    simp only [checkEventsCompat,
      BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge.checkEventsCompatAt,
      Bool.and_eq_true]; exact ⟨hEcAll.1, hEcAll.2.1, hEcAll.2.2.1, hEcAll.2.2.2.1, trivial⟩
  have hc2 := dh_call2_cert; simp only [Bool.and_eq_true, beq_iff_eq] at hc2
  rcases hc2 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hbk, hct⟩, hmsg⟩, hver⟩, hik⟩, hinn⟩, hspk⟩, hkpk⟩, hopk⟩, hbobBk⟩, hnotActB⟩
  have hnotAct : ¬ ActiveBobBaseKeyMatchesKg
      (activeBobBaseKeyKg keygenSetup [.run dhEv0Kg, .run dhEv1Kg]) dhP0Kg := by
    rintro ⟨heq, _⟩; rw [heq, beq_self_eq_true] at hnotActB; cases hnotActB
  rw [traceKg_eq]
  refine specHalfKeygen_of_noFull_and_noCol (fun _ _ hf => hf.1) ?_ ?_
  · intro interp ⟨ks, kb⟩ ⟨_, hks, hdirA, hdirB, hc, hreal⟩
    dsimp only at hks hdirA hdirB; subst hks
    exact not_explainsKeygen_of_legacy hc hreal (hdirA ▸ hdirB ▸ keygenCompatLegacy_of_check dh_compat)
      dh_events_compat_full fun _ r0 S g ss vis hfit0 _ hex =>
        not_explains_prefix4_real r0 S g ss vis [.run dhEv4] hfit0.1.2.2 hfit0.2.2.1 hex
  · intro interp ⟨ks, kb⟩ ⟨hKwf, hks, hdirA, hdirB, hc, hreal⟩
    dsimp only at hKwf hks hdirA hdirB; subst hks
    have hcompat := hdirA ▸ hdirB ▸ keygenCompatLegacy_of_check dh_compat
    -- Call 0 (`alice init`) & Call 1 (`alice send`, 19 bytes < 32)
    refine noCollisionFromKg_init rfl (noCollisionFromKg_run (fun g ss vis hex =>
      not_nextEventCollidesKeygen_send_lt32_of_noPriorSendRecv hc hreal hKwf rfl (Or.inl rfl)
        rfl rfl (by decide) hex) ?_)
    -- Call 2 (`bob recv`: fresh PreKey `bobStart`)
    refine noCollisionFromKg_run (fun g ss vis hex => ?_) ?_
    · have hfit0 := cliSetupMatchesRealPinned_of_keygen hc hreal hcompat
      have ha0 := hfit0.2.2.1; have hb0 := hfit0.2.2.2; have ho0 := hfit0.1.1.2.1
      obtain ⟨_, hp⟩ := explainsKeygen_to_legacy hc hreal hcompat hEc2 hex
      obtain ⟨hpqpk, hck, hpqm⟩ := pins_of_real_spqr hfit0 (realSpqrMatch_bridgeSem interp keygenSetup) hp.hExp0.1
      have hex0 := explains_clean2_real hfit0 hp.hExp0 hpqpk hck hpqm
      have hNet : StepsNetSafe (ssClean2 64) := fun s hs _ hm => by
        simp only [ssClean2, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl <;> cases hm
      have hexKg := explainsKeygen_of_shift hc hreal hKwf hex.1 hcompat hEc2 hbobBk hNet hex0
      obtain ⟨hr, _, hsalts, hsalts_ok, hpref0, hprefN⟩ :=
        shift_context_of_explains hcompat (stepsClean_of_bool (by decide)) hNet hex0
      have hparse0 := Symbolic.BugInjection.Proofs.Common443.CompRFaithfulInner.parseTrSignalMsg_encOut
        HonestSession.t5 HonestSession.stA0 64 33
      obtain ⟨hBNew, hBSend, hBSt⟩ := dh2_bothOk_all
      have hrun2 := runTrace_ssClean2 ha0 hb0 ho0
      have hRepKg := preKeyRep_mem_of_shift (w := setup) hc hcompat hex0.1 hr
        (hBNew _ (by simp)).1.2.2.1 (hBNew _ (by simp)).1.2.2.1 (hBNew _ (by simp)).1.2.2.1
        (fun m hm => by dsimp only [xClean] at hm; rw [hparse0] at hm; injection hm with hm; subst hm; exact macLenOk_computeMac ..)
        (fun p0 hp0 _ => by
          rw [parse_dhEv2_cons] at hp0; injection hp0 with hp0; subst hp0
          exact ⟨dhP0Kg, parse_dhEv2Kg_cons, hbk, hct, hmsg, hver, hik, hinn, hspk, hkpk,
            Or.inl ⟨hopk, dhP0_preKeyId⟩⟩)
        (xClean_mem_real hfit0 hpqpk hck hpqm)
      have hNoBobKg := not_bobStartCollidesOrImplicitRejectsOnKeygen_of_shift_noOrd
        (w := setup) (dhKeys := dhKeysDh) (pKg := dhP0Kg) (p0 := dhP0) (x0 := xClean 64)
        hc hreal hex.1 hcompat hex0.1 hpref0 hprefN hr
        (fun i hi => by rw [hrun2]; exact noPostPqSt_t6Clean i hi)
        hkpk (Or.inl ⟨hopk, dhP0_preKeyId⟩) (congrArg (List.take 33) hbk) hct hinn hsalts_ok
        hparse0 (macLenOk_computeMac ..)
        (fun u hu => by
          rw [hrun2, bobTrials_clean2 ha0 hb0 ho0 (t6Clean 64), honestSaltsOf_ssClean2 ha0 hb0 ho0,
            bobTrialTerms_clean2] at hu
          exact (hBNew u hu).1)
        (fun u hu => by
          rw [hrun2, bobTrials_clean2 ha0 hb0 ho0 (t6Clean 64), honestSaltsOf_ssClean2 ha0 hb0 ho0,
            bobTrialTerms_clean2] at hu
          exact (hBNew u hu).2)
        (fun u hu => (hBSend u hu).1) (fun u hu => (hBSend u hu).2)
        (fun ls hls r hr => (hBSt ls (by rwa [hrun2, storedStates_t6Clean ha0 hb0 ho0] at hls) r hr).1)
        (fun ls hls r hr => (hBSt ls (by rwa [hrun2, storedStates_t6Clean ha0 hb0 ho0] at hls) r hr).2)
        (fun _ hu => by rcases List.mem_singleton.mp (plaintextTerms_visClean2 64 ▸ hu) with rfl; exact shiftTermOk_randTerm_of_ok (by decide))
        (fun _ hu => by rcases List.mem_singleton.mp (plaintextTerms_visClean2 64 ▸ hu) with rfl; exact dhFlipKeysOk_randTerm _ 31 32)
        (not_bobStartCollides_clean2_real hfit0 hpqpk hck hpqm)
        (extraLeavesDisjoint_dhEv2 hfit0.1.2.2 ha0 hb0 ho0 hpqpk hck hpqm)
        (dhKeysDisjoint_dhEv2 hfit0.1.2.2 ha0 hb0 ho0 hpqpk hck hpqm)
      rw [← hsalts] at hNoBobKg
      exact not_nextEventCollidesKeygen_prekey_start rfl dhEv2Kg_inp_cons (by decide)
        parse_dhEv2Kg_cons hnotAct hexKg
        (not_readCollisionKeygen_of_no_recv_steps fun s hs => by
          simp only [ssClean2, List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl <;> rfl)
        hRepKg hNoBobKg
    -- Call 3 (`bob send`) & Call 4 (`alice recv`: no `ExplainsKeygen` on prefix of Calls 0..3)
    refine noCollisionFromKg_send_of_legacy hc hreal hcompat hEc3 rfl
      dhEv3Kg_facts.2.1 dhEv3Kg_facts.2.2
      (fun interp' r0 S g0 ss0 vis0 hfit0 hSpqr hex0 hpt =>
        not_memoCollisionOn_dhEv3_real interp' r0 S g0 ss0 vis0 hfit0 hSpqr hex0
          (hpt.trans dhEv3Kg_facts.1))
      (noCollisionFromKg_of_noPrefixExplains fun δ _ _ hsplit g ss vis hex => by
        cases δ with
        | nil =>
          rw [List.append_nil] at hex
          exact not_explainsKeygen_of_legacy hc hreal hcompat hEc4
            (fun _ r0 S g0 ss0 vis0 hfit0 _ hex0 =>
              not_explains_prefix4_real r0 S g0 ss0 vis0 [] hfit0.1.2.2 hfit0.2.2.1 hex0)
            g ss vis hex
        | cons _ δ' => cases δ' <;> cases hsplit)

end Symbolic.BugInjection.Disproofs.Impl.DhRatchetNoSendStep.Nodes
