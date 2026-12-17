/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib -- proof-setup: allow-public-import
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import
public import GeneratedLean.BugInjectionMutantAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.AutoCliTransfer -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeBase -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Common.RflKernel

/-!
# Literal Sub-Atom Windows & Twin Proofs for `Synthetic/Bug04` (`SynOpk.Bug04Atoms`)

Exports `bug04OuterAtom` (536 B), `bug04MdpAtom`, twin proofs for `drop_glue<process_prekey_impl>`
and `drop_glue<SignalProtocolError>` (+ jump table), the 3 `.rodata` atoms touched on the fresh Bob
PQXDH path (`cst16+0x20`, `cst16+0x30`, `lanon.89`), and the 25 explicit literal sub-atom windows
(`b04Win*Atom`) with `rfl_kernel` `checkSubCodeAtom` proofs covering `Synthetic/Bug04`'s OPK-keep
path.
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.SynOpk.Bug04Atoms

open scoped LibsignalBinary.Proofs.Common.RflKernel
open AtomSep.ObjLink (AtomId CodeAtom ObjDataAtom)
open LibsignalBinary.Proofs.Cli.AutoCliTransfer (PlRemap checkTwinCodeAtom checkTwinDataAtom)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (carveSubAtom checkSubCodeAtom)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  dropGlueProcessPrekeyImplAtom handshakeDropGlueSpeAtom handshakeDropGlueSpeJtAtom
)

abbrev bug04OuterAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rNvCsluRIhIFoUaA_23libsignal_cli_handshake14decrypt_prekeyAtom

abbrev bug04MdpAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management22message_decrypt_prekeyNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1oAtom

abbrev bug04WakerVtId : AtomId :=
  CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_1AtomId

abbrev bug04TryDecryptId : AtomId :=
  CryptoVerification.BugInjection.MutantAtoms.rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtomId

abbrev bug04ChainCloneId : AtomId :=
  CryptoVerification.BugInjection.MutantAtoms.rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtomId

abbrev bug04DropSsId : AtomId :=
  CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId

abbrev bug04DropSpeAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom

abbrev bug04DropSpeId : AtomId := bug04DropSpeAtom.id

abbrev bug04DropSpeJtAtom : ObjDataAtom :=
  CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_handshake_858b7acd910a81fd_libsignal_cli_handshake_fa6610a61f9b0302_cgu_0_rcgu_rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom

abbrev bug04DropPpiAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNCNvNtCsaH01afIOROt_18libsignal_protocol7session19process_prekey_impl0ECsluRIhIFoUaA_23libsignal_cli_handshakeAtom

abbrev bug04DropPpiId : AtomId := bug04DropPpiAtom.id

abbrev bug04Cst16Off20Atom : ObjDataAtom :=
  CryptoVerification.BugInjection.MutantAtoms.cst16_off20Atom

abbrev bug04Cst16Off20Id : AtomId := bug04Cst16Off20Atom.id

abbrev bug04Cst16Off30Atom : ObjDataAtom :=
  CryptoVerification.BugInjection.MutantAtoms.cst16_off30Atom

abbrev bug04Cst16Off30Id : AtomId := bug04Cst16Off30Atom.id

abbrev bug04Lanon89Atom : ObjDataAtom :=
  CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_89Atom

abbrev bug04Lanon89Id : AtomId := bug04Lanon89Atom.id

@[expose] def bug04DropSpeRemap : PlRemap :=
  { atoms := [
      (handshakeDropGlueSpeAtom.id, .atom bug04DropSpeId 0),
      (handshakeDropGlueSpeJtAtom.id, .atom bug04DropSpeJtAtom.id 0)
    ] }

theorem bug04DropSpeAtom_twin_ok :
    checkTwinCodeAtom bug04DropSpeRemap bug04DropSpeAtom handshakeDropGlueSpeAtom = true := by
  rfl_kernel

theorem bug04DropSpeJtAtom_twin_ok :
    checkTwinDataAtom bug04DropSpeRemap bug04DropSpeJtAtom handshakeDropGlueSpeJtAtom = true := by
  rfl_kernel

@[expose] def b04Win0000Atom : CodeAtom :=
  carveSubAtom bug04MdpAtom "__syn_opk_b04" 0x0000 0x11c
theorem b04Win0000Atom_ok :
    checkSubCodeAtom bug04MdpAtom b04Win0000Atom 0x0000 = true := by rfl_kernel

@[expose] def b04Win0164Atom : CodeAtom :=
  carveSubAtom bug04MdpAtom "__syn_opk_b04" 0x0164 0x60
theorem b04Win0164Atom_ok :
    checkSubCodeAtom bug04MdpAtom b04Win0164Atom 0x0164 = true := by rfl_kernel

@[expose] def b04Win01e0Atom : CodeAtom :=
  carveSubAtom bug04MdpAtom "__syn_opk_b04" 0x01e0 0x1b8
theorem b04Win01e0Atom_ok :
    checkSubCodeAtom bug04MdpAtom b04Win01e0Atom 0x01e0 = true := by rfl_kernel

@[expose] def b04Win0398Atom : CodeAtom :=
  carveSubAtom bug04MdpAtom "__syn_opk_b04" 0x0398 0xc8
theorem b04Win0398Atom_ok :
    checkSubCodeAtom bug04MdpAtom b04Win0398Atom 0x0398 = true := by rfl_kernel

@[expose] def b04Win04b0Atom : CodeAtom :=
  carveSubAtom bug04MdpAtom "__syn_opk_b04" 0x04b0 0x194
theorem b04Win04b0Atom_ok :
    checkSubCodeAtom bug04MdpAtom b04Win04b0Atom 0x04b0 = true := by rfl_kernel

@[expose] def b04Win0680Atom : CodeAtom :=
  carveSubAtom bug04MdpAtom "__syn_opk_b04" 0x0680 0x70
theorem b04Win0680Atom_ok :
    checkSubCodeAtom bug04MdpAtom b04Win0680Atom 0x0680 = true := by rfl_kernel

@[expose] def b04Win0730Atom : CodeAtom :=
  carveSubAtom bug04MdpAtom "__syn_opk_b04" 0x0730 0xa0
theorem b04Win0730Atom_ok :
    checkSubCodeAtom bug04MdpAtom b04Win0730Atom 0x0730 = true := by rfl_kernel

@[expose] def b04Win0840Atom : CodeAtom :=
  carveSubAtom bug04MdpAtom "__syn_opk_b04" 0x0840 0x80
theorem b04Win0840Atom_ok :
    checkSubCodeAtom bug04MdpAtom b04Win0840Atom 0x0840 = true := by rfl_kernel

@[expose] def b04Win08c0Atom : CodeAtom :=
  carveSubAtom bug04MdpAtom "__syn_opk_b04" 0x08c0 0x24
theorem b04Win08c0Atom_ok :
    checkSubCodeAtom bug04MdpAtom b04Win08c0Atom 0x08c0 = true := by rfl_kernel

@[expose] def b04Win0928Atom : CodeAtom :=
  carveSubAtom bug04MdpAtom "__syn_opk_b04" 0x0928 0x178
theorem b04Win0928Atom_ok :
    checkSubCodeAtom bug04MdpAtom b04Win0928Atom 0x0928 = true := by rfl_kernel

@[expose] def b04Win0aa0Atom : CodeAtom :=
  carveSubAtom bug04MdpAtom "__syn_opk_b04" 0x0aa0 0x188
theorem b04Win0aa0Atom_ok :
    checkSubCodeAtom bug04MdpAtom b04Win0aa0Atom 0x0aa0 = true := by rfl_kernel

@[expose] def b04Win0c7cAtom : CodeAtom :=
  carveSubAtom bug04MdpAtom "__syn_opk_b04" 0x0c7c 0x20
theorem b04Win0c7cAtom_ok :
    checkSubCodeAtom bug04MdpAtom b04Win0c7cAtom 0x0c7c = true := by rfl_kernel

@[expose] def b04Win0c9cAtom : CodeAtom :=
  carveSubAtom bug04MdpAtom "__syn_opk_b04" 0x0c9c 0x98
theorem b04Win0c9cAtom_ok :
    checkSubCodeAtom bug04MdpAtom b04Win0c9cAtom 0x0c9c = true := by rfl_kernel

@[expose] def b04Win0d9cAtom : CodeAtom :=
  carveSubAtom bug04MdpAtom "__syn_opk_b04" 0x0d9c 0xd8
theorem b04Win0d9cAtom_ok :
    checkSubCodeAtom bug04MdpAtom b04Win0d9cAtom 0x0d9c = true := by rfl_kernel

@[expose] def b04Win0f6cAtom : CodeAtom :=
  carveSubAtom bug04MdpAtom "__syn_opk_b04" 0x0f6c 0x210
theorem b04Win0f6cAtom_ok :
    checkSubCodeAtom bug04MdpAtom b04Win0f6cAtom 0x0f6c = true := by rfl_kernel

@[expose] def b04Win11f8Atom : CodeAtom :=
  carveSubAtom bug04MdpAtom "__syn_opk_b04" 0x11f8 0xe0
theorem b04Win11f8Atom_ok :
    checkSubCodeAtom bug04MdpAtom b04Win11f8Atom 0x11f8 = true := by rfl_kernel

@[expose] def b04Win1364Atom : CodeAtom :=
  carveSubAtom bug04MdpAtom "__syn_opk_b04" 0x1364 0xa4
theorem b04Win1364Atom_ok :
    checkSubCodeAtom bug04MdpAtom b04Win1364Atom 0x1364 = true := by rfl_kernel

@[expose] def b04Win1488Atom : CodeAtom :=
  carveSubAtom bug04MdpAtom "__syn_opk_b04" 0x1488 0x168
theorem b04Win1488Atom_ok :
    checkSubCodeAtom bug04MdpAtom b04Win1488Atom 0x1488 = true := by rfl_kernel

@[expose] def b04Win1720Atom : CodeAtom :=
  carveSubAtom bug04MdpAtom "__syn_opk_b04" 0x1720 0xe4
theorem b04Win1720Atom_ok :
    checkSubCodeAtom bug04MdpAtom b04Win1720Atom 0x1720 = true := by rfl_kernel

@[expose] def b04Win1898Atom : CodeAtom :=
  carveSubAtom bug04MdpAtom "__syn_opk_b04" 0x1898 0x108
theorem b04Win1898Atom_ok :
    checkSubCodeAtom bug04MdpAtom b04Win1898Atom 0x1898 = true := by rfl_kernel

@[expose] def b04Win19a0Atom : CodeAtom :=
  carveSubAtom bug04MdpAtom "__syn_opk_b04" 0x19a0 0x188
theorem b04Win19a0Atom_ok :
    checkSubCodeAtom bug04MdpAtom b04Win19a0Atom 0x19a0 = true := by rfl_kernel

@[expose] def b04Win1c0cAtom : CodeAtom :=
  carveSubAtom bug04MdpAtom "__syn_opk_b04" 0x1c0c 0x24
theorem b04Win1c0cAtom_ok :
    checkSubCodeAtom bug04MdpAtom b04Win1c0cAtom 0x1c0c = true := by rfl_kernel

@[expose] def b04Win3354Atom : CodeAtom :=
  carveSubAtom bug04MdpAtom "__syn_opk_b04" 0x3354 0x90
theorem b04Win3354Atom_ok :
    checkSubCodeAtom bug04MdpAtom b04Win3354Atom 0x3354 = true := by rfl_kernel

@[expose] def b04Win3460Atom : CodeAtom :=
  carveSubAtom bug04MdpAtom "__syn_opk_b04" 0x3460 0x48
theorem b04Win3460Atom_ok :
    checkSubCodeAtom bug04MdpAtom b04Win3460Atom 0x3460 = true := by rfl_kernel

@[expose] def b04Win350cAtom : CodeAtom :=
  carveSubAtom bug04MdpAtom "__syn_opk_b04" 0x350c 0x1c
theorem b04Win350cAtom_ok :
    checkSubCodeAtom bug04MdpAtom b04Win350cAtom 0x350c = true := by rfl_kernel

@[expose] def b04OuterWin0000Atom : CodeAtom :=
  { carveSubAtom bug04OuterAtom "__syn_opk_b04" 0x0000 0x74 with
    id := { unit := "__syn_opk_b04", idx := 0x9000 } }
theorem b04OuterWin0000Atom_ok :
    checkSubCodeAtom bug04OuterAtom b04OuterWin0000Atom 0x0000 = true := by rfl_kernel

@[expose] def b04OuterWin0144Atom : CodeAtom :=
  { carveSubAtom bug04OuterAtom "__syn_opk_b04" 0x0144 0x44 with
    id := { unit := "__syn_opk_b04", idx := 0x9144 } }
theorem b04OuterWin0144Atom_ok :
    checkSubCodeAtom bug04OuterAtom b04OuterWin0144Atom 0x0144 = true := by rfl_kernel

end BugInjection.Proofs.Computational.SynOpk.Bug04Atoms
