/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import Lean
public import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeSteps -- proof-setup: allow-public-import
public import Symbolic.Proofs.Tests.CliNonvacuity.Table.Defs
meta import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeSteps
meta import Symbolic.Proofs.Tests.CliNonvacuity.Table.Builder
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.SendRetBridge

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Tests.CliNonvacuity.Table.Handshake

open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement (gamma)
open DY.Libsignal.Composed.Refinement.Cli (aliceUuid bobUuid serializeAddresses)
open Symbolic.Proofs.Tests.CliNonvacuity.Witness (myInterp myParams mySem)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeSteps
  (mySemComp mySem_eq_comp ghostOf)
open Symbolic.Proofs.Tests.CliNonvacuity.Table.Defs
  (NodeSkel CertTable IdTreeSound checkSubBytes checkSubBytesWith checkSubBytes_of_with
   idTreeSound_of_cert tableGamma gamma_eq_tableGamma)

open Symbolic.Proofs.Tests.CliNonvacuity.Table.Builder
  (b00 b01 b02 b03 b05 b08 bU32_0 bU32_1 bZ32 bFF32 bAlice bBob bPqxdhInfo bRatchetInfo bMsgKeysInfo)

private meta def hsFalseSkels : List NodeSkel := [
  .rnd 10 32, .dhPk 0, .rnd 5 32, .rnd 11 64, .lit b05, .cat 4 1,
  .sig 2 3 5, .rnd 16 64, .kemPk 7, .rnd 17 64, .lit b08, .cat 10 8,
  .sig 2 9 11, .rnd 22 32, .rnd 23 32, .rnd 24 32, .rnd 31 32,
  .rnd 32 32, .dhPk 13, .kemEnc 8 14, .dhPk 15, .lit bZ32,
  .lit bFF32, .rnd 0 32, .dh 1 23, .dh 18 2, .dh 18 0, .kemSS 8 14,
  .cat 26 27, .cat 25 28, .cat 24 29, .cat 22 30, .kdf 21 31,
  .lit bPqxdhInfo, .lit b01, .cat 33 34, .kdf 32 35, .lit b02,
  .cat 33 37, .cat 36 38, .kdf 32 39, .lit b03, .cat 33 41,
  .cat 40 42, .kdf 32 43, .lit b00, .lit bU32_1, .sChain 44 45 46,
  .dh 20 0, .kdf 36 48, .lit bRatchetInfo, .cat 50 34, .kdf 49 51,
  .cat 50 37, .cat 52 53, .kdf 49 54, .kdf 55 34, .kdf 47 56,
  .lit bMsgKeysInfo, .cat 58 34, .kdf 57 59, .cat 58 37, .cat 60 61,
  .kdf 57 62, .cat 58 41, .cat 63 64, .kdf 57 65, .sym 60 66 16,
  .sInit 44 45, .sSendM 68 17,
  .trW 4 20 0 0 67 69 (DY.TrWire.canonicalVariation), .dhPk 23,
  .cat 4 71, .dhPk 2, .cat 4 73, .cat 74 70, .cat 72 75, .kdf 63 76,
  .tr8 77, .cat 70 78, .rnd 38 32, .lit bAlice, .lit bBob,
  .lit bU32_0, .cat 20 36, .lit [], .cat 45 85, .cat 34 86,
  .cat 83 87, .kdf 55 37, .sSendSt 68 17, .cat 45 23, .cat 45 91,
  .cat 81 92, .cat 45 93, .cat 34 94, .cat 34 95, .cat 34 96,
  .cat 34 97, .cat 34 98, .cat 45 2, .cat 45 100, .cat 82 101,
  .cat 45 102, .cat 34 103, .cat 34 104, .cat 34 105, .cat 34 0,
  .cat 45 107, .cat 82 108, .cat 45 109, .cat 34 110, .cat 34 111,
  .cat 34 112, .cat 45 7, .cat 34 114, .cat 82 115, .cat 45 116,
  .cat 34 117, .cat 34 118, .cat 34 119, .kdf 21 56, .kdf 121 59,
  .cat 122 61, .kdf 121 123, .cat 124 64, .kdf 121 125, .kdf 124 76,
  .tr8 127
]

private meta def hsTrueSkels : List NodeSkel := [
  .rnd 10 32, .dhPk 0, .rnd 5 32, .rnd 11 64, .lit b05, .cat 4 1,
  .sig 2 3 5, .rnd 16 64, .kemPk 7, .rnd 17 64, .lit b08, .cat 10 8,
  .sig 2 9 11, .rnd 22 32, .dhPk 13, .rnd 26 32, .rnd 27 32,
  .rnd 28 32, .rnd 35 32, .rnd 36 32, .dhPk 15, .kemEnc 8 16,
  .dhPk 17, .lit bZ32, .lit bFF32, .rnd 0 32, .dh 1 25, .dh 20 2,
  .dh 20 0, .dh 20 13, .kemSS 8 16, .cat 29 30, .cat 28 31,
  .cat 27 32, .cat 26 33, .cat 24 34, .kdf 23 35, .lit bPqxdhInfo,
  .lit b01, .cat 37 38, .kdf 36 39, .lit b02, .cat 37 41,
  .cat 40 42, .kdf 36 43, .lit b03, .cat 37 45, .cat 44 46,
  .kdf 36 47, .lit b00, .lit bU32_1, .sChain 48 49 50, .dh 22 0,
  .kdf 40 52, .lit bRatchetInfo, .cat 54 38, .kdf 53 55, .cat 54 41,
  .cat 56 57, .kdf 53 58, .kdf 59 38, .kdf 51 60, .lit bMsgKeysInfo,
  .cat 62 38, .kdf 61 63, .cat 62 41, .cat 64 65, .kdf 61 66,
  .cat 62 45, .cat 67 68, .kdf 61 69, .sym 64 70 18, .sInit 48 49,
  .sSendM 72 19, .trW 4 22 0 0 71 73 (DY.TrWire.canonicalVariation),
  .dhPk 25, .cat 4 75, .dhPk 2, .cat 4 77, .cat 78 74, .cat 76 79,
  .kdf 67 80, .tr8 81, .cat 74 82, .rnd 42 32, .lit bAlice,
  .lit bBob, .lit bU32_0, .cat 22 40, .lit [], .cat 49 89,
  .cat 38 90, .cat 87 91, .kdf 59 41, .sSendSt 72 19, .cat 49 25,
  .cat 49 95, .cat 85 96, .cat 49 97, .cat 38 98, .cat 38 99,
  .cat 38 100, .cat 38 101, .cat 38 102, .cat 49 2, .cat 49 104,
  .cat 86 105, .cat 49 106, .cat 38 107, .cat 38 108, .cat 38 109,
  .cat 38 0, .cat 49 111, .cat 86 112, .cat 49 113, .cat 38 114,
  .cat 38 115, .cat 38 116, .cat 49 7, .cat 38 118, .cat 86 119,
  .cat 49 120, .cat 38 121, .cat 38 122, .cat 38 123, .cat 38 13,
  .cat 38 125, .cat 86 126, .cat 49 127, .cat 38 128, .cat 38 129,
  .cat 38 130, .kdf 23 60, .kdf 132 63, .cat 133 65, .kdf 132 134,
  .cat 135 68, .kdf 132 136, .kdf 135 80, .tr8 138
]

run_cmd do
  Symbolic.Proofs.Tests.CliNonvacuity.Table.Builder.emitCertTable "hsFalse"
    8 8 0 myInterp (mySemComp false) (ghostOf false) hsFalseSkels
  Symbolic.Proofs.Tests.CliNonvacuity.Table.Builder.emitCertTable "hsTrue"
    8 8 0 myInterp (mySemComp true) (ghostOf true) hsTrueSkels

set_option maxRecDepth 200000

private def hsAddr : HwBytes := serializeAddresses ⟨aliceUuid, 1⟩ ⟨bobUuid, 1⟩

private theorem hsFalse_bytes_with :
    checkSubBytesWith myInterp (mySemComp false) (ghostOf false).σ (fun _ => hsAddr) 8
      hsFalse_idTree hsFalse_idTree = true := by
  decide +kernel

private theorem hsTrue_bytes_with :
    checkSubBytesWith myInterp (mySemComp true) (ghostOf true).σ (fun _ => hsAddr) 8
      hsTrue_idTree hsTrue_idTree = true := by
  decide +kernel

private theorem hsAddr_eq (withOpk : Bool) (t : DY.Bytes) :
    hsAddr = (ghostOf withOpk).addr t :=
  (Symbolic.Swarm.CREF.Cli.Slots.sendAddrs_A_getD_eq_serializeAddresses myParams).symm

theorem hsFalse_bytes :
    checkSubBytes myInterp (mySemComp false) (ghostOf false) 8
      hsFalse_idTree hsFalse_idTree = true :=
  checkSubBytes_of_with hsFalse_bytes_with (fun n _ => hsAddr_eq false n.term)

theorem hsTrue_bytes :
    checkSubBytes myInterp (mySemComp true) (ghostOf true) 8
      hsTrue_idTree hsTrue_idTree = true :=
  checkSubBytes_of_with hsTrue_bytes_with (fun n _ => hsAddr_eq true n.term)

theorem hsFalse_sound :
    IdTreeSound myInterp (mySemComp false) (ghostOf false)
      hsFalseTable.depth hsFalseTable.idTree :=
  idTreeSound_of_cert hsFalse_wire hsFalse_bytes

theorem hsTrue_sound :
    IdTreeSound myInterp (mySemComp true) (ghostOf true)
      hsTrueTable.depth hsTrueTable.idTree :=
  idTreeSound_of_cert hsTrue_wire hsTrue_bytes

@[expose] noncomputable def hsTable (withOpk : Bool) : CertTable :=
  if withOpk then hsTrueTable else hsFalseTable

theorem hsTable_sound (withOpk : Bool) :
    IdTreeSound myInterp (mySemComp withOpk) (ghostOf withOpk)
      (hsTable withOpk).depth (hsTable withOpk).idTree :=
  match withOpk with
  | false => hsFalse_sound
  | true => hsTrue_sound

@[expose] noncomputable def hsFalseGamma : DY.Bytes → HwBytes :=
  tableGamma myInterp (mySemComp false) (ghostOf false) hsFalseTable

@[expose] noncomputable def hsTrueGamma : DY.Bytes → HwBytes :=
  tableGamma myInterp (mySemComp true) (ghostOf true) hsTrueTable

@[expose] noncomputable def hsGamma (withOpk : Bool) : DY.Bytes → HwBytes :=
  if withOpk then hsTrueGamma else hsFalseGamma

theorem gamma_comp_eq_hsFalseGamma :
    gamma myInterp (mySemComp false) (ghostOf false) = hsFalseGamma :=
  gamma_eq_tableGamma hsFalse_sound

theorem gamma_comp_eq_hsTrueGamma :
    gamma myInterp (mySemComp true) (ghostOf true) = hsTrueGamma :=
  gamma_eq_tableGamma hsTrue_sound

theorem gamma_eq_hsFalseGamma :
    gamma myInterp (mySem false) (ghostOf false) = hsFalseGamma := by
  rw [mySem_eq_comp]; exact gamma_comp_eq_hsFalseGamma

theorem gamma_eq_hsTrueGamma :
    gamma myInterp (mySem true) (ghostOf true) = hsTrueGamma := by
  rw [mySem_eq_comp]; exact gamma_comp_eq_hsTrueGamma

theorem gamma_comp_eq_hsGamma (withOpk : Bool) :
    gamma myInterp (mySemComp withOpk) (ghostOf withOpk) = hsGamma withOpk := by
  cases withOpk
  · exact gamma_comp_eq_hsFalseGamma
  · exact gamma_comp_eq_hsTrueGamma

theorem gamma_eq_hsGamma (withOpk : Bool) :
    gamma myInterp (mySem withOpk) (ghostOf withOpk) = hsGamma withOpk := by
  cases withOpk
  · exact gamma_eq_hsFalseGamma
  · exact gamma_eq_hsTrueGamma

end Symbolic.Proofs.Tests.CliNonvacuity.Table.Handshake
