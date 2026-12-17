/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Framework.KeygenShape
public import BugInjection.Mutants.Natural.Bug05.Witness
public import BugInjection.Proofs.Binary.N05KemCiphertextPrefixSlice.Files
import BugInjection.Proofs.Binary.NodesCommon
import BugInjection.Proofs.Binary.NodesClean38Common
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ForwardProj
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendRecvNoCol
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendLift
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.CleanLift
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.PreKey3CallCerts
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.PreKey3CallTrace
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.PreKey3Call
import BugInjection.Proofs.Spec.Natural05KemCiphertextPrefixSlice.Defs
import BugInjection.Proofs.Spec.Natural05KemCiphertextPrefixSlice.Memo
import BugInjection.Proofs.Spec.SyntheticRecvCommon.Dag7003States
import BugInjection.Proofs.Spec.SyntheticZeroBaseKeyPqxdh.Dag38X25519Lits
import BugInjection.Proofs.Spec.SyntheticZeroBaseKeyPqxdh.Dag38KdfLitsA
import BugInjection.Proofs.Spec.SyntheticZeroBaseKeyPqxdh.Dag38KdfLits
import BugInjection.Proofs.Spec.RealPrims.CryptoEval
import BugInjection.Proofs.Spec.RealPrims.NoCollision
import BugInjection.Proofs.Spec.RealPrims.PreKey3CallSpec
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.CliBridge
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.RealDisproofCerts
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberLits
import BugInjection.Proofs.Spec.Common443.CliCoinSplitClose
import BugInjection.Proofs.Spec.Common443.CompPrefixInvEnc
import BugInjection.Proofs.Spec.Common443.CompRFaithfulInner
import BugInjection.Proofs.Spec.Common443.CompRNoBSC
import BugInjection.Proofs.Spec.Common443.CompRPlantWire
import BugInjection.Proofs.Spec.Common443.CompRX0SS38
import BugInjection.Proofs.Spec.Common443.CompSmallSubgroupTrace
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
import Symbolic.Proofs.Tests.Shared.Composed.Runs
import DyLeanLemmas.DY.EquationalTheory.Concat
import DyLeanLemmas.DY.EquationalTheory.Literal

/-!
Machine-free directory-opaque `keygen` specification premise (`spec_half_keygen`, `(S)`) and coin
freshness (`coinsFresh_keygen`) of the direct-ELF `SignalSessionSecure` disproof for the
`N05KemCiphertextPrefixSliceCli` witness `traceKg` under
`natural-05-kem-ciphertext-prefix-slice`. The companion direct-ELF implementation half lives in
`NodesPlaced`.
-/

public section

set_option autoImplicit false
set_option Elab.async false

namespace Symbolic.BugInjection.Disproofs.Impl.N05KemCiphertextPrefixSlice.Nodes

open scoped DY.Libsignal.Composed
open scoped LibsignalBinary.Proofs.Common.RflKernel
open Arm64.Process (ElfImage)
open CryptoVerification.SignalSession (filesOf)
open DY.Libsignal.HwEvents (RunEvent)
open DY.Libsignal.PQXDH (agree pqxdhIkm pqxdhKdf)
open DY.Libsignal.PQXDH.Refinement (parsePreKeyWire preKeySpqrIndex)
open DY.Libsignal.TripleRatchet
  (TRSignalMsg computeMac consumeMessageKey createChain skippedSeeds spqrA2B spqrB2A trMsgKeys)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open DY.Libsignal.Composed.Refinement
  (Ghost OpaqueSymbolSemantics ecKey gamma gamma' kyberKey litOf randTerm)
open DY.Libsignal.Composed.Refinement.Cli (aliceUuid)
open DY.Libsignal.Composed.Refinement.Keygen
  (CliEventKg CoinsFreshKeygen KeygenPublicMatches KeygenSetup MacTagForgeryOrCollisionKg
   NextEventCollidesKeygen PreKeyRepKg TrialCtxKg activeBobBaseKeyKg bobPqskTerm?
   bobTrialsKeygen honestSaltsOfKeygen keygenLrKyberSeed preKeyRepresentationsOnKeygen
   realKemDecap realOpaqueSem runTraceN setupTraceN trialTermsKg)
open Symbolic.BugInjection (KeygenFitsPinned cliCompShapeKeygen)
open Symbolic.BugInjection.NaturalMutants.Witnesses.N05KemCiphertextPrefixSliceCli
  (keygenSetup setup trace traceKg)
open Symbolic.BugInjection.Disproofs.Impl.N05KemCiphertextPrefixSlice.Files
  (n05KgFilesA n05KgFilesB)
open BugInjection.Proofs.Binary.NodesCommon (pqxdhSerNameBytes_eq)
open BugInjection.Proofs.Binary.NodesClean38Common
  (extraLeavesDisjointBool_dup_left gamma_clean38_encMsg_fields noBareRand16_clean38_core
   not_memoCollisionOnKeygen_clean38_swap16)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits
  (compKyberCt0 compKyberCt0_length)
open Symbolic.BugInjection.Proofs.RealPrims.NoCollision (ListCovers)
open Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec
  (SameSetupAsHB allDagCands38 anchorSfxs38 anchorSfxs38Of canonicalOut canonicalStA zeroSaltBytes)
open Symbolic.BugInjection.Proofs.Natural05KemCiphertextPrefixSlice.Defs
  (cliEventsN05_eq msg38N05Fast msg38_n05_eq_fast not_explains_n05)
open Symbolic.BugInjection.Proofs.Natural05KemCiphertextPrefixSlice.Memo
  (chN05Term cks1N05Term ctN05Term ctN05_view_encap_none errToOption_kemDecap_ctN05 ikmN05Term
   keysN05Term n05ExtraCandsLit n05_inDag_bundle n05_mac_ne_of_gammas n05_nocol rejN05Term
   saltN05Term seedN05Term shapeFnN05)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003States (symDec_symEnc_mem_eq)
open Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.Dag38X25519Lits
  (compKyberCt0Lit compKyberCt0_eq)
open Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.Dag38KdfLitsA (ck0Lit)
open Symbolic.BugInjection.Proofs.SyntheticZeroBaseKeyPqxdh.Dag38KdfLits
  (allDagCands38_eq anchorSfxs38_eq coreSingleCands38Lit tailDagCands38Lit)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge
  (acceptMsg40 cliEvents evInit evRecv evSend rngMsg39)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.RealDisproofCerts
  (sameSetupAsHB_hb)
open Symbolic.BugInjection.Proofs.Common443.CliCoinSplitClose (cliCoins0)
open Symbolic.BugInjection.Proofs.Common443.CompPrefixInvEnc (encMac encOut encWire)
open Symbolic.BugInjection.Proofs.Common443.CompRFaithfulInner
  (InnerWireCanonical encParsedMsg faithfulInner_of_gamma_encOut_generic parseTrSignalMsg_encOut)
open Symbolic.BugInjection.Proofs.Common443.CompRNoBSC (agree_dhPk_comm encCiphertext)
open Symbolic.BugInjection.Proofs.Common443.CompRPlantWire
  (checkInnerWireCanonicalAt innerWireCanonical_of_check sentWireBytes_eq sentWireFast)
open Symbolic.BugInjection.Proofs.Common443.CompRX0SS38 (bunBytes_eq cB ptB)
open Symbolic.BugInjection.Proofs.Common443.CompSmallSubgroupTrace (bundleFast)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
  (spqrRecv_spqrInit_spqrB2A_eq_bridge)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
  (KeygenCompatLegacy checkEventsCompat checkKeygenCompatLegacy cmdEq cmdEq_eq_true_iff
   extractBobPub_of_partyPublicMatches keygenCompatLegacy_of_check)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ForwardProj (not_explainsKeygen_of_legacy)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendRecvNoCol
  (not_nextEventCollidesKeygen_init)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendLift
  (checkNoExit0SendRecv not_nextEventCollidesKeygen_send_lt32_of_noPriorSendRecv)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.CleanLift
  (NoBareRand16 extraLeavesDisjointBool extraSetupLeavesKg gamma_swap16_eq
   noBareRand16_agree_dhPk noBareRand16_computeMac noBareRand16_kdfCk noBareRand16_kdfRk
   noBareRand16_litOf noBareRand16_pqxdhIkm noBareRand16_pqxdhKdf noBareRand16_trMsgKeys
   not_kyberMismatchOnKeygen_of_view_none realSpqrSemantics_swap16Sem swap16Ghost swap16Sem)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.PreKey3CallCerts
  (encOutVal38 pk0Val38 pkEkVal38 ptBytes_lt32)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.PreKey3CallTrace
  (attackerKnows_clean38 honestSaltsOfKeygen_clean38 setupTraceN_length_34 ssClean38 step0Clean38
   step1Clean38_ok_and_next visClean38)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.PreKey3Call
  (checkCleanPrefix38EventsKg cleanGhost38Kg cleanPrefix38EventsKg_of_check
   cleanPrefix38Kg_explains realCoins38_swap16_clean38)

/-! ## 1. Witness Event Slices & Kernel Certificates -/

private def dummyRunEvent : RunEvent :=
  { party := "", cmd := .send ⟨"", 0⟩, input := [], coins := [], exit := none }

private def n05Ev0Kg : RunEvent := match traceKg with | [.run e, _, _] => e | _ => dummyRunEvent
private def n05Ev1Kg : RunEvent := match traceKg with | [_, .run e, _] => e | _ => dummyRunEvent
private def n05Ev2Kg : RunEvent := match traceKg with | [_, _, .run e] => e | _ => dummyRunEvent

private theorem n05TraceKg_eq : traceKg = [.run n05Ev0Kg, .run n05Ev1Kg, .run n05Ev2Kg] := rfl

private theorem n05Setup_clear_eq_hb :
    { setup with kyberCts := [] } =
      { Symbolic.BugInjection.Witnesses.Cheval26SmallSubgroupHighBitCli.setup with kyberCts := [] } :=
  rfl

private theorem sameSetupAsHB_n05 : SameSetupAsHB setup where
  hopk := (congrArg (·.withOpk) n05Setup_clear_eq_hb).trans sameSetupAsHB_hb.hopk
  haliceId := (congrArg (·.aliceId) n05Setup_clear_eq_hb).trans sameSetupAsHB_hb.haliceId
  hbobId := (congrArg (·.bobId) n05Setup_clear_eq_hb).trans sameSetupAsHB_hb.hbobId
  hspk := (congrArg (·.spk) n05Setup_clear_eq_hb).trans sameSetupAsHB_hb.hspk
  hkyberPk := (congrArg (·.kyberPk) n05Setup_clear_eq_hb).trans sameSetupAsHB_hb.hkyberPk
  hkyberSk := (congrArg (fun w => w.kyberSec.drop 1) n05Setup_clear_eq_hb).trans
    sameSetupAsHB_hb.hkyberSk
  hregIdA := (congrArg (·.regIdA) n05Setup_clear_eq_hb).trans sameSetupAsHB_hb.hregIdA
  hspkId := (congrArg (·.spkId) n05Setup_clear_eq_hb).trans sameSetupAsHB_hb.hspkId
  hkpkId := (congrArg (·.kpkId) n05Setup_clear_eq_hb).trans sameSetupAsHB_hb.hkpkId

private def n05Ev0Fast : RunEvent :=
  { party := "alice", cmd := .init ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩ "bundle",
    input := bundleFast, coins := cliCoins0, exit := some (0, []) }

private def n05Ev1Fast : RunEvent :=
  { party := "alice", cmd := .send ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩,
    input := ptB, coins := cB, exit := some (0, sentWireFast) }

private def n05Ev2Fast : RunEvent :=
  { party := "bob", cmd := .recv ⟨"8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b", 1⟩,
    input := msg38N05Fast, coins := rngMsg39, exit := some (0, acceptMsg40) }

private theorem n05Trace_eq_fast :
    trace = [.run n05Ev0Fast, .run n05Ev1Fast, .run n05Ev2Fast] := by
  rw [← cliEventsN05_eq]
  unfold cliEvents evInit evSend evRecv n05Ev0Fast n05Ev1Fast n05Ev2Fast
  rw [bunBytes_eq, sentWireBytes_eq, msg38_n05_eq_fast]; rfl

private def checkN05Recv38Kg (ev : RunEvent) : Bool :=
  cmdEq ev.cmd (.recv ⟨aliceUuid, 1⟩) &&
  (ev.input.head? != some wireWhisperTag) &&
  match parsePreKeyWire ev.input with
  | none => false
  | some p =>
    (p.version == 4) && (p.signedPreKeyId == 1#32) && (p.kyberPreKeyId == some 1#32) &&
    (p.preKeyId == none) && (p.identityKey.take 33 == ecKey pk0Val38) &&
    (p.baseKey.take 33 == ecKey pkEkVal38) &&
    (p.kyberCiphertext == some (kyberKey (compKyberCt0 ++ [0x42#8]))) &&
    (p.message == encOutVal38) && (preKeySpqrIndex p == (1 : UInt32))

set_option maxRecDepth 200000 in
/-- Dual-list coin freshness for `N05KemCiphertextPrefixSliceCli.keygenSetup` and `traceKg`. -/
theorem coinsFresh_keygen : CoinsFreshKeygen keygenSetup traceKg := by decide +kernel

set_option maxRecDepth 400000 in
private theorem n05_compat :
    checkKeygenCompatLegacy keygenSetup setup (filesOf n05KgFilesA) (filesOf n05KgFilesB) =
      true := by rfl_kernel

set_option maxRecDepth 400000 in
private theorem n05_events_compat :
    checkEventsCompat keygenSetup setup [.run n05Ev0Kg, .run n05Ev1Kg, .run n05Ev2Kg] trace =
      true := by rw [n05Trace_eq_fast]; rfl_kernel

set_option maxRecDepth 400000 in
private theorem n05_clean_prefix :
    checkCleanPrefix38EventsKg keygenSetup setup n05Ev0Kg n05Ev1Kg = true := by rfl_kernel

set_option maxRecDepth 400000 in
private theorem n05_recv_check : checkN05Recv38Kg n05Ev2Kg = true := by rfl_kernel

set_option maxRecDepth 400000 in
private theorem n05_inner_canon_check :
    checkInnerWireCanonicalAt 0 n05Ev2Kg.input = true := by rfl_kernel

set_option maxRecDepth 400000 in
private theorem n05_extra_lit :
    extraLeavesDisjointBool ((coreSingleCands38Lit ++ tailDagCands38Lit) ++ n05ExtraCandsLit)
      (anchorSfxs38Of ck0Lit) (extraSetupLeavesKg keygenSetup) = true := by
  unfold extraLeavesDisjointBool; rw [pqxdhSerNameBytes_eq]; rfl_kernel

private theorem n05_extra :
    extraLeavesDisjointBool (allDagCands38 ++ (allDagCands38 ++ n05ExtraCandsLit))
      anchorSfxs38 (extraSetupLeavesKg keygenSetup) = true := by
  rw [allDagCands38_eq, anchorSfxs38_eq]
  exact extraLeavesDisjointBool_dup_left n05_extra_lit

private theorem list_eq_three_splits_n05 {α : Type} {a b c x : α} {xs ys : List α}
    (h : [a, b, c] = xs ++ x :: ys) :
    (xs = [] ∧ x = a ∧ ys = [b, c]) ∨
    (xs = [a] ∧ x = b ∧ ys = [c]) ∨
    (xs = [a, b] ∧ x = c ∧ ys = []) := by
  rcases xs with _ | ⟨x₀, _ | ⟨x₁, _ | ⟨x₂, xs⟩⟩⟩ <;> simp at h
  · obtain ⟨rfl, rfl, rfl⟩ := h; exact Or.inl ⟨rfl, rfl, rfl⟩
  · obtain ⟨rfl, rfl, rfl⟩ := h; exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := h; exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)

private theorem spqrRecv_initB2A_mem_salts_1 {pqr pqRatchet : DY.Bytes} :
    ∀ k ∈ ((DY.Spqr.spqrRecv (DY.Spqr.spqrInit pqr spqrB2A) pqRatchet 1).map (·.2)).toList,
      k ∈ [DY.Spqr.zeroKey, DY.Spqr.spqrChainKey pqr spqrA2B (DY.Spqr.spqrIdx 1)] := by
  intro k hk
  rcases hrec : DY.Spqr.spqrRecv (DY.Spqr.spqrInit pqr spqrB2A) pqRatchet 1 with _ | ⟨_, ownK⟩ <;>
    rw [hrec] at hk
  · cases hk
  · simp only [Option.map_some, Option.toList_some, List.mem_singleton] at hk; subst hk
    have hown := spqrRecv_spqrInit_spqrB2A_eq_bridge hrec
    simp only [show (1 : UInt32) ≠ 0 by decide, ↓reduceIte] at hown
    rw [hown]; exact List.mem_cons_of_mem _ List.mem_cons_self

/-! ## 2. Main `SpecHalf` Disproof (`spec_half_keygen`) -/

/-- `N05KemCiphertextPrefixSliceCli.traceKg` admits no valid symbolic explanation or collision
excuse under `cliCompShapeKeygen` for any ELF image `elf`, interpretation, and record state
permitted by `KeygenFitsPinned keygenSetup (filesOf n05KgFilesA) (filesOf n05KgFilesB) elf`. -/
theorem spec_half_keygen (elf : ElfImage) :
    (cliCompShapeKeygen elf).SpecHalf
      (KeygenFitsPinned keygenSetup (filesOf n05KgFilesA) (filesOf n05KgFilesB) elf)
      traceKg := by
  rw [n05TraceKg_eq]
  have hrecv := n05_recv_check
  unfold checkN05Recv38Kg at hrecv
  simp only [Bool.and_eq_true, cmdEq_eq_true_iff, bne_iff_ne] at hrecv
  obtain ⟨⟨hRecvCmd, hRecvHead⟩, hmatch⟩ := hrecv
  rcases hp : parsePreKeyWire n05Ev2Kg.input with _ | p
  · rw [hp] at hmatch; cases hmatch
  rw [hp] at hmatch
  simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hver, hspkId⟩, hkpkId⟩, hopk⟩, hik⟩, hbk⟩, hkc⟩, hpm⟩, hspqrIdx⟩ := hmatch
  have hcan : InnerWireCanonical p := by
    obtain ⟨p', hp', hcan'⟩ := (innerWireCanonical_of_check n05_inner_canon_check).1
    rw [hp] at hp'; injection hp' with hpeq; subst hpeq; exact hcan'
  have hcompat := keygenCompatLegacy_of_check n05_compat
  have hpre := cleanPrefix38EventsKg_of_check n05_clean_prefix
  have hw := sameSetupAsHB_n05
  intro interp r hfit
  dsimp only [cliCompShapeKeygen] at interp r hfit
  obtain ⟨hwf, hks, hdirA, hdirB, hc, hreal⟩ := hfit
  refine ⟨hwf, fun _ _ hexpOrCol => ?_⟩
  rcases r with ⟨ks', kb⟩
  dsimp only at hwf hks hdirA hdirB hexpOrCol; subst hks
  have hcompat' : KeygenCompatLegacy keygenSetup setup kb.rawDirA kb.rawDirB := by
    rw [hdirA, hdirB]; exact hcompat
  have hA : keygenSetup.alice = "alice" := rfl
  have hB : keygenSetup.bob = "bob" := rfl
  have hnA : keygenSetup.nA = 0 := rfl
  have hnB : keygenSetup.nB = 0 := rfl
  rcases hexpOrCol with ⟨gN, ssN, visN, hexp⟩ | hcol
  · refine not_explainsKeygen_of_legacy hc hreal hcompat' n05_events_compat ?_ gN ssN visN hexp
    exact fun _ _ _ _ _ _ hpinned _ => not_explains_n05 hpinned.1.1.1
  · rcases hcol with ⟨evs₁, ev, evs₂, gN, ssN, visN, heq, hexp, hnext⟩
    rcases list_eq_three_splits_n05 heq with ⟨rfl, hev, _⟩ | ⟨rfl, hev, _⟩ | ⟨rfl, hev, _⟩
    · injection hev with hev'; subst ev
      exact not_nextEventCollidesKeygen_init hpre.2.1 hnext
    · injection hev with hev'; subst ev
      have hnoSR : checkNoExit0SendRecv [CliEventKg.run n05Ev0Kg] = true := by
        unfold checkNoExit0SendRecv; rw [hpre.2.1]; rfl
      have hpt : n05Ev1Kg.input.length < 32 := by
        rw [hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact ptBytes_lt32
      exact not_nextEventCollidesKeygen_send_lt32_of_noPriorSendRecv hc hreal hwf hnA (Or.inl hnB)
        hnoSR hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hpt hexp hnext
    · injection hev with hev'; subst ev
      have hPub : KeygenPublicMatches interp keygenSetup (realOpaqueSem interp) kb := hexp.1
      have hBob := extractBobPub_of_partyPublicMatches hc hcompat' hPub.2
      have hPinsSwap := realCoins38_swap16_clean38 hc hreal hcompat' hw hBob
      obtain ⟨hCleanExp, hCleanNoRC⟩ :=
        cleanPrefix38Kg_explains hc hreal hwf hPub hcompat' hw hpre
      have hbobBk : activeBobBaseKeyKg keygenSetup [.run n05Ev0Kg, .run n05Ev1Kg] = none := by
        unfold activeBobBaseKeyKg DY.Libsignal.Composed.Refinement.Keygen.nextBobBaseKeyKg
        simp only [List.foldl_cons, List.foldl_nil]
        rw [hpre.2.2.2.1, hpre.2.1,
          hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
        rfl
      have hnext' : NextEventCollidesKeygen interp CryptoGames.MLKEM.kyber1024KeyPair keygenSetup kb
          (realOpaqueSem interp) gN ssN visN [.run n05Ev0Kg, .run n05Ev1Kg] n05Ev2Kg := hnext
      unfold NextEventCollidesKeygen at hnext'; dsimp only at hnext'
      rw [hRecvCmd, hbobBk] at hnext'
      obtain ⟨_, hcases⟩ := hnext'
      rcases hinp : n05Ev2Kg.input with _ | ⟨tag, body⟩
      · rw [hinp] at hp; cases hp
      rw [hinp] at hcases hRecvHead hp
      rcases hcases with ⟨htag, _⟩ | ⟨p', hp', hbranch⟩
      · exact hRecvHead (by simp [htag])
      rw [hp] at hp'; injection hp' with hp_eq; subst hp_eq
      rcases hbranch with ⟨hact, _⟩ | ⟨_, _, _, hall⟩
      · cases hact.1
      let tr₁ := setupTraceN keygenSetup
      let tr₂ := step0Clean38.next tr₁
      let o := canonicalOut tr₁
      let stA := canonicalStA tr₁
      let g := cleanGhost38Kg keygenSetup
      let S := realOpaqueSem interp
      let Ssw := swap16Sem interp keygenSetup
      let gsw := swap16Ghost g
      have hlen1 : tr₁.length = 34 := setupTraceN_length_34 hA hB hnA hnB
      have hlen2 : tr₂.length = 43 := (step1Clean38_ok_and_next hA hB hnA hnB).1
      have h45 : (45 : Nat) = tr₂.length + 2 := by omega
      have h16 : g.σ 16 64 = keygenLrKyberSeed keygenSetup.coinsB := by
        simp [g, cleanGhost38Kg, KeygenSetup.fresh]
      have hSpqrSwap := realSpqrSemantics_swap16Sem interp keygenSetup
      obtain ⟨hNB_ek, hNB_ct, _, _, hNB_pqr0, hNB_myIk, hNB_peerIk, _, hNB_dhs, _, _, _, _, _,
        hNB_wire, hNB_mac, hNB_out, hNB_pt⟩ :=
        noBareRand16_clean38_core (interp := interp) (ks := keygenSetup) (g := g) hA hB hnA hnB
      let x₀ : PreKeyRepKg := ⟨o.ek, ctN05Term tr₁, encOut tr₂ stA 64 45⟩
      have hNB_ctN05 : NoBareRand16 interp keygenSetup g (ctN05Term tr₁) :=
        .concat hNB_ct (noBareRand16_litOf [0x42#8])
      obtain ⟨hγ_ek, hγ_ct0, _, _, hγ_out, hpubA, _, _, _⟩ :=
        gamma_clean38_encMsg_fields hc hreal hcompat' hw hPinsSwap
      have hγ_ctN05 : gamma interp S g (ctN05Term tr₁) = compKyberCt0 ++ [0x42#8] := by
        dsimp only [ctN05Term]
        rw [Symbolic.BugInjection.Proofs.RealPrims.CryptoEval.gamma_concat, hγ_ct0,
            Symbolic.BugInjection.Proofs.RealPrims.CryptoEval.gamma_litOf_eq]
      have hx₀_mem : x₀ ∈ preKeyRepresentationsOnKeygen interp keygenSetup S g
          (runTraceN keygenSetup ssClean38) (tag :: body) := by
        obtain ⟨hk_ek, hk_ct, hk_encOut⟩ := attackerKnows_clean38 hA hB hnA hnB
        have hk_ctN05 : (ctN05Term tr₁).AttackerKnows (runTraceN keygenSetup ssClean38) :=
          DY.Concat.attacker_knows_concat _ _ _ hk_ct
            (DY.Literal.attacker_knows_literalToBytes _ _)
        refine ⟨hk_ek, hk_ctN05, hk_encOut, ?_, p, hp, ?_⟩
        · refine ⟨p, hp, hbk.trans (congrArg ecKey hγ_ek.symm),
            hkc.trans (congrArg (fun b => some (kyberKey b)) hγ_ctN05.symm),
            hpm.trans hγ_out.symm, hver, hspkId,
            ⟨1#32, hkpkId, by decide, by decide⟩,
            hik.trans (congrArg ecKey hpubA.symm), ⟨false, p, hp, hopk⟩⟩
        · exact faithfulInner_of_gamma_encOut_generic interp S g tr₂ stA 64 45 p rfl rfl
            (hγ_out.trans hpm.symm) hcan
      rcases hall g ssClean38 (visClean38 tr₁) hCleanExp hCleanNoRC x₀ hx₀_mem with hkm | hbody
      · exact not_kyberMismatchOnKeygen_of_view_none (ctN05_view_encap_none tr₁) hkm
      · dsimp only [x₀] at hbody
        have hparse_enc : DY.Libsignal.TripleRatchet.parseTrSignalMsg (encOut tr₂ stA 64 45) =
            some (encParsedMsg tr₂ stA 64 45) := parseTrSignalMsg_encOut tr₂ stA 64 45
        rw [hparse_enc] at hbody; dsimp only at hbody
        have hdecap : Ssw.kemDecap (gamma interp Ssw gsw (randTerm 16 64))
            (compKyberCt0Lit ++ [0x42#8]) = zeroSaltBytes := by
          have hne : (compKyberCt0Lit ++ [0x42#8]).length ≠ 1568 := by
            rw [← compKyberCt0_eq, List.length_append, compKyberCt0_length]; decide
          dsimp only [Ssw, swap16Sem]; unfold realKemDecap; rw [ite_eq_right hne]; rfl
        obtain ⟨hsf_eq, hCov_base, hCov_trial, hγ_seed_sw, _, hγ_myIk_sw, hγ_peerIk_sw,
          hγ_wire_sw, hγ_mac_sw, hγ_zero_sw, hγ_salt_sw⟩ :=
          n05_inDag_bundle hc hreal hSpqrSwap hPinsSwap hdecap
        have hNoMemo : ∀ (newTerms : List DY.Bytes),
            (∀ t ∈ newTerms, NoBareRand16 interp keygenSetup g t) →
            (∀ t ∈ newTerms, ListCovers ([randTerm tr₂.length 32] ++ [])
              (shapeFnN05 interp Ssw gsw tr₁ tr₂ 64) (allDagCands38 ++ n05ExtraCandsLit)
              (gamma' interp Ssw gsw t).memo) →
            ¬ DY.Libsignal.Composed.Refinement.Keygen.MemoCollisionOnKeygen interp keygenSetup S g
                (fun u => u.AttackerKnows (runTraceN keygenSetup ssClean38))
                (runTraceN keygenSetup ssClean38) (visClean38 tr₁) newTerms [] :=
          fun _ hNB_new hCov_new =>
            not_memoCollisionOnKeygen_clean38_swap16 hc hreal hA hB hnA hnB hPinsSwap
              hsf_eq hNB_new hCov_new n05_nocol n05_extra
        unfold bobTrialsKeygen at hbody
        rw [hopk, hkpkId] at hbody
        have hpqsk1 : bobPqskTerm? keygenSetup 1#32 = some (randTerm 16 64) := by
          unfold bobPqskTerm?; simp
        dsimp only [Option.bind] at hbody; rw [hpqsk1] at hbody; dsimp only at hbody
        split_ifs at hbody with hguard
        · rcases hbody with hmemo | hmac
          · simp only [List.flatMap_nil, List.append_nil] at hmemo
            rw [h45] at hmemo
            refine hNoMemo _ (fun t ht => ?_) hCov_base hmemo
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
            rcases ht with rfl | rfl | rfl <;>
              first | exact hNB_ek | exact hNB_ctN05 | exact hNB_out
          · rcases hmac with ⟨_, hc', _⟩ | ⟨_, hc', _⟩ <;> cases hc'
        · rw [errToOption_kemDecap_ctN05, Option.getD_none] at hbody
          have hkeys_eq : pqxdhKdf (pqxdhIkm
                (agree (DY.DiffieHellman.dhPk (randTerm 0 32)) (randTerm 10 32))
                (agree o.ek (randTerm 5 32)) (agree o.ek (randTerm 10 32))
                (Option.map (agree o.ek) none)
                (DY.PQKem.kemRejKey (randTerm 16 64) (ctN05Term tr₁))) = keysN05Term tr₁ := by
            change pqxdhKdf (pqxdhIkm
              (agree (DY.DiffieHellman.dhPk (randTerm 0 32)) (randTerm 10 32))
              (agree (DY.DiffieHellman.dhPk (randTerm tr₁.length 32)) (randTerm 5 32))
              (agree (DY.DiffieHellman.dhPk (randTerm tr₁.length 32)) (randTerm 10 32))
              none (rejN05Term tr₁)) = keysN05Term tr₁
            rw [agree_dhPk_comm (randTerm 0 32) (randTerm 10 32),
              agree_dhPk_comm (randTerm tr₁.length 32) (randTerm 5 32),
              agree_dhPk_comm (randTerm tr₁.length 32) (randTerm 10 32)]; rfl
          have hck_eq : (createChain (keysN05Term tr₁).rk
              (encParsedMsg tr₂ stA 64 45).ratchetKey (randTerm 10 32)).2 = chN05Term tr₁ := by
            change (createChain (keysN05Term tr₁).rk
              (DY.DiffieHellman.dhPk (randTerm (tr₁.length + 2) 32)) (randTerm 10 32)).2 = _
            rw [Symbolic.Proofs.Tests.Shared.Composed.Runs.createChain_comm]; rfl
          have hcons : consumeMessageKey
              { ratchetKey := (encParsedMsg tr₂ stA 64 45).ratchetKey,
                chainKey := chN05Term tr₁, index := 0, rIdx := 2 }
              (encParsedMsg tr₂ stA 64 45).counter =
              some (seedN05Term tr₁,
                { ratchetKey := (encParsedMsg tr₂ stA 64 45).ratchetKey,
                  chainKey := cks1N05Term tr₁, index := 1, rIdx := 2 }) := rfl
          have hskip : skippedSeeds
              { ratchetKey := (encParsedMsg tr₂ stA 64 45).ratchetKey,
                chainKey := chN05Term tr₁, index := 0, rIdx := 2 }
              (encParsedMsg tr₂ stA 64 45).counter = [] := rfl
          rw [hkeys_eq, hck_eq, hcons, hskip] at hbody; dsimp only at hbody
          have nr0 : NoBareRand16 interp keygenSetup g (randTerm 0 32) := .rand 0 32 (by omega)
          have nr5 : NoBareRand16 interp keygenSetup g (randTerm 5 32) := .rand 5 32 (by omega)
          have nr10 : NoBareRand16 interp keygenSetup g (randTerm 10 32) := .rand 10 32 (by omega)
          have nrEk : NoBareRand16 interp keygenSetup g (randTerm tr₁.length 32) :=
            .rand _ 32 (by omega)
          have hNB_ikmN05 : NoBareRand16 interp keygenSetup g (ikmN05Term tr₁) :=
            noBareRand16_pqxdhIkm (d4 := none) (noBareRand16_agree_dhPk nr10 nr0)
              (noBareRand16_agree_dhPk nr5 nrEk) (noBareRand16_agree_dhPk nr10 nrEk)
              (fun _ h => nomatch h) (.kemRej_rand16 hNB_ctN05)
          have hNB_n05 := noBareRand16_pqxdhKdf hNB_ikmN05
          have hNB_n05Ch : NoBareRand16 interp keygenSetup g (chN05Term tr₁) :=
            (noBareRand16_kdfRk hNB_n05.1 (noBareRand16_agree_dhPk nr10 hNB_dhs)).2
          have hNB_n05Cks1 : NoBareRand16 interp keygenSetup g (cks1N05Term tr₁) :=
            (noBareRand16_kdfCk hNB_n05Ch).1
          have hNB_n05Seed : NoBareRand16 interp keygenSetup g (seedN05Term tr₁) :=
            (noBareRand16_kdfCk hNB_n05Ch).2
          have hNB_encSalt : NoBareRand16 interp keygenSetup g
              (DY.Spqr.spqrChainKey o.keys.pqr spqrA2B (DY.Spqr.spqrIdx 1)) :=
            .spqrChainKey hNB_pqr0 (.lit _) (.lit _)
          have hNB_n05Z := noBareRand16_trMsgKeys (salt := DY.Spqr.zeroKey) (.lit _) hNB_n05Seed
          have hNB_n05A := noBareRand16_trMsgKeys hNB_encSalt hNB_n05Seed
          rcases hbody with hmemo | hmac
          · rw [honestSaltsOfKeygen_clean38 hA hB hnA hnB] at hmemo
            have hmyIk_eq : DY.Libsignal.PQXDH.serializedIk (DY.DiffieHellman.dhPk (randTerm 0 32)) =
                stA.myIk := rfl
            have hpeerIk_eq : DY.Libsignal.PQXDH.serializedIk (DY.DiffieHellman.dhPk (randTerm 5 32)) =
                stA.peerIk := rfl
            have hwire_eq : (encParsedMsg tr₂ stA 64 45).wire =
                encWire tr₂ stA 64 (tr₂.length + 2) := by rw [← h45]; rfl
            have hcip_eq : (encParsedMsg tr₂ stA 64 45).ciphertext =
                encCiphertext tr₂ stA 64 (tr₂.length + 2) := by rw [← h45]; rfl
            simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, trialTermsKg,
              List.cons_append, List.nil_append] at hmemo
            rw [hmyIk_eq, hpeerIk_eq, hwire_eq, hcip_eq, h45] at hmemo
            refine hNoMemo _ (fun t ht => ?_) (fun t ht => ?_) hmemo
            · simp only [List.mem_append, List.mem_cons] at ht
              rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                rfl | rfl | rfl | rfl | hdec0 | rfl | rfl | rfl | rfl | hdec1
              all_goals first
                | exact hNB_ek | exact hNB_ctN05 | exact hNB_out
                | exact hNB_n05.1 | exact hNB_n05.2.1 | exact hNB_n05.2.2
                | exact hNB_n05Ch | exact hNB_n05Cks1
                | exact hNB_n05Z.1 | exact hNB_n05Z.2.1 | exact hNB_n05Z.2.2
                | exact noBareRand16_computeMac hNB_n05Z.2.1 hNB_myIk hNB_peerIk hNB_wire
                | exact hNB_n05A.1 | exact hNB_n05A.2.1 | exact hNB_n05A.2.2
                | exact noBareRand16_computeMac hNB_n05A.2.1 hNB_myIk hNB_peerIk hNB_wire
                | (rw [symDec_symEnc_mem_eq hdec0]; exact hNB_pt)
                | (rw [symDec_symEnc_mem_eq hdec1]; exact hNB_pt)
            · exact hCov_trial (encCiphertext tr₂ stA 64 (tr₂.length + 2))
                (fun _ _ _ h => symDec_symEnc_mem_eq h) t
                (by simpa [List.flatMap_cons, List.flatMap_nil, List.append_nil] using ht)
          · rcases hmac with ⟨ctx, hctx, seed, hseed, k, hk, heq, _⟩ |
              ⟨ctx, hctx, seed, hseed, k, hk, heq, _⟩
            all_goals
              rw [List.mem_singleton] at hctx; subst hctx
              injection hseed with hseed'; subst hseed'; dsimp only at hk heq
              rw [hspqrIdx] at hk
              have hk_sub := spqrRecv_initB2A_mem_salts_1 k hk
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hk_sub
              have hNB_salt : NoBareRand16 interp keygenSetup g (saltN05Term tr₁) :=
                .spqrChainKey hNB_n05.2.2 (.lit _) (.lit _)
              refine n05_mac_ne_of_gammas hreal
                ((gamma_swap16_eq h16 hNB_n05Seed).trans hγ_seed_sw)
                ((gamma_swap16_eq h16 hNB_myIk).trans hγ_myIk_sw)
                ((gamma_swap16_eq h16 hNB_peerIk).trans hγ_peerIk_sw)
                (by change gamma interp S g (encWire tr₂ stA 64 45) = _
                    rw [h45, gamma_swap16_eq h16 hNB_wire]; exact hγ_wire_sw)
                (by change gamma interp S g (encMac tr₂ stA 64 45) = _
                    rw [h45, gamma_swap16_eq h16 hNB_mac]; exact hγ_mac_sw) ?_ heq
              rcases hk_sub with rfl | rfl
              · exact Or.inl ((gamma_swap16_eq h16 (.lit _)).trans hγ_zero_sw)
              · exact Or.inr ((gamma_swap16_eq h16 hNB_salt).trans hγ_salt_sw)

end Symbolic.BugInjection.Disproofs.Impl.N05KemCiphertextPrefixSlice.Nodes
