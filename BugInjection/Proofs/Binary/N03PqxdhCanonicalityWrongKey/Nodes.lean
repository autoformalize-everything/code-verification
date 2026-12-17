/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Framework.KeygenShape
public import BugInjection.Mutants.Natural.Bug03.Witness
public import BugInjection.Proofs.Binary.N03PqxdhCanonicalityWrongKey.Files
import BugInjection.Proofs.Binary.NodesClean38Common
import BugInjection.Proofs.Binary.NodesCommon
import BugInjection.Proofs.Binary.NodesSpecKit
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.CliBridge
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.RealDisproof
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.RealDisproofCerts
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKeccak
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.CleanLift
import BugInjection.Proofs.Spec.Common443.CompRPlantWire
import BugInjection.Proofs.Spec.Common443.CompRX0SS38
import BugInjection.Proofs.Spec.Common443.CompSmallSubgroupTrace
import BugInjection.Proofs.Spec.SyntheticVerifyMacSkip.RealDisproof

/-!
Machine-free directory-opaque `keygen` specification premise (`spec_half_keygen`, `(S)`) and coin
freshness (`coinsFresh_keygen`) of the direct-ELF `SignalSessionSecure` disproof for the
`N03PqxdhCanonicalityWrongKeyCli` witness `traceKg` under `natural-03-pqxdh-canonicality-wrong-key`.
The companion direct-ELF implementation half lives in `NodesPlaced`.
-/

public section

set_option autoImplicit false
set_option Elab.async false

namespace Symbolic.BugInjection.Disproofs.Impl.N03PqxdhCanonicalityWrongKey.Nodes

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Arm64.Process (ElfImage)
open CryptoVerification.SignalSession (filesOf)
open DY.Libsignal.HwEvents (RunEvent)
open DY.Libsignal.Composed.Refinement.Keygen (CoinsFreshKeygen)
open Symbolic.BugInjection (KeygenFitsPinned cliCompShapeKeygen)
open Symbolic.BugInjection.NaturalMutants.Witnesses.N03PqxdhCanonicalityWrongKeyCli
  (keygenSetup setup trace traceKg)
open Symbolic.BugInjection.Disproofs.Impl.N03PqxdhCanonicalityWrongKey.Files
  (n03KgFilesA n03KgFilesB)
open BugInjection.Proofs.Binary.NodesCommon (pqxdhSerNameBytes_eq)
open BugInjection.Proofs.Binary.NodesSpecKit (getRunEv)
open BugInjection.Proofs.Binary.NodesClean38Common
  (checkHighBit38RecvKg checkNoCollision38Kg_of_forced specHalfKeygen_of_highBit38)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8)
open Symbolic.BugInjection.Proofs.Common443.CompRPlantWire
  (checkInnerWireCanonicalAt sentWireBytes_eq)
open Symbolic.BugInjection.Proofs.Common443.CompRX0SS38 (bunBytes_eq)
open Symbolic.BugInjection.Proofs.Common443.CompSmallSubgroupTrace (highBitWireBytes_eq)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge
  (cliEvents cliEvents_eq evInit evRecv evSend recvMsg38_eq_ss_highBitWireBytes)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.RealDisproofCerts
  (hbExtraCs noCandHs_hb pkEkVar1Lit sameSetupAsHB_hb variantBytes_pkEkFast_eq)
open Symbolic.BugInjection.Proofs.SyntheticVerifyMacSkip.RealDisproof
  (allDagCands38_eq anchorSfxs38Val anchorSfxs38_eq coreSingleCands38Val tailDagCands38Val)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge
  (checkCleanPrefix38EventsKg checkEventsCompat checkKeygenCompatLegacy
   keygenCompatLegacy_of_check)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.CleanLift
  (extraLeavesDisjointBool extraSetupLeavesKg)

private def n03Ev0Kg : RunEvent := getRunEv traceKg 0
private def n03Ev1Kg : RunEvent := getRunEv traceKg 1
private def n03Ev2Kg : RunEvent := getRunEv traceKg 2

private theorem n03TraceKg_eq :
    traceKg = [.run n03Ev0Kg, .run n03Ev1Kg, .run n03Ev2Kg] := rfl

set_option maxRecDepth 200000 in
/-- Dual-list coin freshness for `N03PqxdhCanonicalityWrongKeyCli.keygenSetup` and
`N03PqxdhCanonicalityWrongKeyCli.traceKg`. -/
theorem coinsFresh_keygen : CoinsFreshKeygen keygenSetup traceKg := by decide +kernel

set_option maxRecDepth 400000 in
private theorem n03_compat :
    checkKeygenCompatLegacy keygenSetup setup (filesOf n03KgFilesA) (filesOf n03KgFilesB) = true := by
  rfl_kernel

set_option maxRecDepth 400000 in
private theorem n03_events_compat :
    checkEventsCompat keygenSetup setup [.run n03Ev0Kg, .run n03Ev1Kg, .run n03Ev2Kg] trace = true := by
  change checkEventsCompat keygenSetup setup _
    Symbolic.BugInjection.Witnesses.Cheval26SmallSubgroupHighBitCli.trace = true
  rw [← cliEvents_eq, recvMsg38_eq_ss_highBitWireBytes]
  unfold cliEvents evInit evSend evRecv
  rw [bunBytes_eq, sentWireBytes_eq, highBitWireBytes_eq]
  rfl_kernel

set_option maxRecDepth 400000 in
private theorem n03_clean_prefix :
    checkCleanPrefix38EventsKg keygenSetup setup n03Ev0Kg n03Ev1Kg = true := by rfl_kernel

set_option maxRecDepth 400000 in
private theorem n03_recv_check : checkHighBit38RecvKg pkEkVar1Lit n03Ev2Kg = true := by rfl_kernel

set_option maxRecDepth 400000 in
private theorem n03_inner_canon_check : checkInnerWireCanonicalAt 0 n03Ev2Kg.input = true := by
  rfl_kernel

set_option maxRecDepth 400000 in
private theorem n03_nocol_extra :
    (forceListBV8 keygenSetup.coinsA fun cA =>
     forceListBV8 keygenSetup.coinsB fun cB =>
      extraLeavesDisjointBool ((coreSingleCands38Val ++ tailDagCands38Val) ++ hbExtraCs)
        anchorSfxs38Val
        (extraSetupLeavesKg
          ⟨keygenSetup.alice, keygenSetup.bob, keygenSetup.aliceAddr, keygenSetup.bobAddr,
            keygenSetup.nA, keygenSetup.nB, cA, cB⟩)) = true := by
  unfold extraLeavesDisjointBool; rw [pqxdhSerNameBytes_eq]; rfl_kernel

/-- `N03PqxdhCanonicalityWrongKeyCli.traceKg` admits no valid symbolic explanation or collision
excuse under `cliCompShapeKeygen` for any ELF image `elf`, interpretation, and record state
permitted by `KeygenFitsPinned keygenSetup (filesOf n03KgFilesA) (filesOf n03KgFilesB) elf`. -/
theorem spec_half_keygen (elf : ElfImage) :
    (cliCompShapeKeygen elf).SpecHalf
      (KeygenFitsPinned keygenSetup (filesOf n03KgFilesA) (filesOf n03KgFilesB) elf)
      traceKg := by
  rw [n03TraceKg_eq]
  exact specHalfKeygen_of_highBit38 variantBytes_pkEkFast_eq
    (keygenCompatLegacy_of_check n03_compat) sameSetupAsHB_hb n03_events_compat
    n03_clean_prefix n03_recv_check n03_inner_canon_check
    (checkNoCollision38Kg_of_forced allDagCands38_eq anchorSfxs38_eq noCandHs_hb n03_nocol_extra)
    Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.RealDisproof.spec_half_real

end Symbolic.BugInjection.Disproofs.Impl.N03PqxdhCanonicalityWrongKey.Nodes
