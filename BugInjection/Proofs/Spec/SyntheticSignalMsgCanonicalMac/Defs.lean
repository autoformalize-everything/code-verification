/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Framework.CliSatisfiable
public import BugInjection.Mutants.Synthetic.Bug13.Witness
public import BugInjection.Proofs.Spec.SyntheticRecvCommon.CompI7003 -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticRecvCommon.TraceEvents7003 -- proof-setup: allow-public-import

/-!
# Setup Predicate, Trace Events, and Fast Byte Constants for `SignalMsgCanonicalMacCli`

Defines `InterpLengthsAligned`, `CliSetupMatchesRealPinned`, and `pt_noncollision_m2`, and
re-exports the seed-7003 CLI events, fast byte constants, and kernel-checked wire facts from
`SyntheticRecvCommon.TraceEvents7003`.
-/

namespace Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.Defs

open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal.PQXDH.Refinement (kyberEncapsSymbol)
open DY.Libsignal.Refinement (aesCbcEncryptSymbol)
open DY.Libsignal.Composed.Refinement (ProtocolSetup secretBytes)
open Symbolic.BugInjection (CliSetupMatchesReal PQXDHSpqrSetup cliCompShape fillFresh)

public section
set_option autoImplicit false
set_option maxRecDepth 200000

/-! ## 1. Real-Primitive Pinned Setup Compatibility Predicate -/

/-- Output-length alignment of `aesCbcEncryptSymbol` (block-aligned `% 16 = 0`) and
`kyberEncapsSymbol` (`1600` bytes) across all inputs, satisfied by the canonical `realCliInterp`
witness. -/
@[expose] def InterpLengthsAligned (interp : ExternInterpretation) : Prop :=
  (∀ p k iv, ((interp aesCbcEncryptSymbol [p, k, iv]).getD []).length % 16 = 0) ∧
  (∀ pk e, ((interp kyberEncapsSymbol [pk, e]).getD []).length = 1600)

/-- Real-primitive witness compatibility predicate for `SignalMsgCanonicalMacCli`: conjoins
`CliSetupMatchesReal` with the unrecorded setup pins (`secretBytes r 3..5` and party names) and
`InterpLengthsAligned`. -/
@[expose] def CliSetupMatchesRealPinned (w : PQXDHSpqrSetup)
    (iw : cliCompShape.Interp) (r : ProtocolSetup) : Prop :=
  CliSetupMatchesReal w iw r ∧
  (secretBytes r 3 = fillFresh 11 64 ∧
   secretBytes r 4 = fillFresh 16 64 ∧
   secretBytes r 5 = fillFresh 17 64) ∧
  (r.alice = "alice" ∧ r.bob = "bob") ∧
  InterpLengthsAligned iw.1

/-! ## 2. Re-exported Seed-7003 Trace Events, Byte Constants, & Wire Facts -/

export Symbolic.BugInjection.Proofs.SyntheticRecvCommon.TraceEvents7003 (
  hexDigit hexBytes_ofList peerAddrBob peerAddrAlice
  bun0Raw coins0Raw out0Raw pt1M2Raw coins1Raw out1M2Raw coins2Raw
  pt3M2Raw coins3M2Raw out3M2Raw in4M2Raw coins4M2Raw
  ev0 ev1_m2 ev2_m2 ev3_m2 ev4_m2 m2Events m2Events_eq
  bun0Bytes bun0Raw_eq coins0Bytes coins0Raw_eq out0Bytes out0Raw_eq
  pt1M2Bytes pt1M2Raw_eq coins1Bytes coins1Raw_eq out1M2Bytes out1M2Raw_eq
  coins2Bytes coins2Raw_eq pt3M2Bytes pt3M2Raw_eq coins3M2Bytes coins3M2Raw_eq
  out3M2Bytes out3M2Raw_eq in4M2Bytes in4M2Raw_eq coins4M2Bytes coins4M2Raw_eq
  ek0Bytes ent0Bytes dhsA0Bytes kyberCt0Bytes kyberSs0Bytes
  rk0Bytes ck0Bytes pqrBytes rk1Bytes cksA0Bytes cksA1Bytes seedA0Bytes
  salt1Bytes encKey1Bytes macKey1Bytes iv1Bytes pqMsg1Bytes addr1Bytes
  ct1M2Bytes wire1M2Bytes mac1M2Bytes msg1M2Bytes
  rk2Bytes cksB0Bytes cksB1Bytes seedB0Bytes salt3Bytes
  encKey3Bytes macKey3Bytes iv3Bytes pqMsg3Bytes
  ct3M2Bytes wire3M2Bytes mac3M2Bytes body3M2Bytes wire4M2Bytes body4M2Bytes
  checkPreKey7003 checkPreKey7003_m2 out1M2_preKeyWire_eq out3M2_split_eq in4M2_split_eq
  checkWhisper4M2 checkWhisper4M2_eq ev4Variation
  trWireBytes_m2_1_eq trWireBytes_m2_3_eq trWireBytes_ev4Variation_eq
)

theorem pt_noncollision_m2 :
    8 < pt1M2Bytes.length ∧
    pt1M2Bytes.length % 16 ≠ 0 ∧
    (0x74#8 : BitVec 8) ∈ pt1M2Bytes ∧
    8 < pt3M2Bytes.length ∧
    pt3M2Bytes.length % 16 ≠ 0 ∧
    (0x74#8 : BitVec 8) ∈ pt3M2Bytes ∧
    !(coins0Bytes.contains 0x74#8) = true ∧
    !(coins1Bytes.contains 0x74#8) = true ∧
    !(coins2Bytes.contains 0x74#8) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

end

end Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.Defs
