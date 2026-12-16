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
# Literal Sub-Atom Windows & Outer Twin Remap for `Natural/Bug08` (`PrekeyReject.Bug08Atoms`)

Exports `bug08OuterAtom`, `bug08MdpAtom`, the 5-entry `PlRemap` (`bug08OuterRemap`) proving
`bug08OuterAtom` is a byte-identical twin of clean `handshakeDecryptPrekeyAtom`, the mutated
`.rodata` / `drop_glue` handles, and the 27 explicit literal sub-atom windows (`b08Win*Atom`)
with `rfl_kernel` `checkSubCodeAtom` proofs covering `Natural/Bug08`'s v3-accepting PQXDH path.
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.PrekeyReject.Bug08Atoms

open scoped LibsignalBinary.Proofs.Common.RflKernel
open AtomSep.ObjLink (AtomId CodeAtom ObjDataAtom)
open LibsignalBinary.Proofs.Cli.AutoCliTransfer (PlRemap checkTwinCodeAtom)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (carveSubAtom checkSubCodeAtom)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  handshakeDecryptPrekeyAtom messageDecryptPrekeyClosureAtom dropGlueProcessPrekeyImplAtom
)

abbrev bug08OuterAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rNvCsluRIhIFoUaA_23libsignal_cli_handshake14decrypt_prekeyAtom

abbrev bug08MdpAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management22message_decrypt_prekeyNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1oAtom

abbrev bug08WakerVtId : AtomId :=
  CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_1AtomId

abbrev bug08TryDecryptId : AtomId :=
  CryptoVerification.BugInjection.MutantAtoms.rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtomId

abbrev bug08ChainCloneId : AtomId :=
  CryptoVerification.BugInjection.MutantAtoms.rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtomId

abbrev bug08DropSsId : AtomId :=
  CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId

abbrev bug08DropSpeAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom

abbrev bug08DropSpeId : AtomId := bug08DropSpeAtom.id

abbrev bug08DropSpeJtAtom : ObjDataAtom :=
  CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_handshake_858b7acd910a81fd_libsignal_cli_handshake_fa6610a61f9b0302_cgu_0_rcgu_rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom

abbrev bug08DropPpiAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNCNvNtCsaH01afIOROt_18libsignal_protocol7session19process_prekey_impl0ECsluRIhIFoUaA_23libsignal_cli_handshakeAtom

abbrev bug08DropPpiId : AtomId := bug08DropPpiAtom.id

abbrev bug08Cst16Off20Atom : ObjDataAtom :=
  CryptoVerification.BugInjection.MutantAtoms.cst16_off20Atom

abbrev bug08Cst16Off30Atom : ObjDataAtom :=
  CryptoVerification.BugInjection.MutantAtoms.cst16_off30Atom

abbrev bug08Lanon89Atom : ObjDataAtom :=
  CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_89Atom

abbrev cleanHsDropSsId : AtomId :=
  LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId

abbrev cleanHsWakerVtId : AtomId :=
  LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_1AtomId

@[expose] def bug08OuterRemap : PlRemap :=
  { atoms := [
      (handshakeDecryptPrekeyAtom.id, .atom bug08OuterAtom.id 0),
      (cleanHsWakerVtId, .atom bug08WakerVtId 0),
      (messageDecryptPrekeyClosureAtom.id, .atom bug08MdpAtom.id 0),
      (cleanHsDropSsId, .atom bug08DropSsId 0),
      (dropGlueProcessPrekeyImplAtom.id, .atom bug08DropPpiId 0)
    ] }

theorem bug08OuterAtom_twin_ok :
    checkTwinCodeAtom bug08OuterRemap bug08OuterAtom handshakeDecryptPrekeyAtom = true := by
  rfl_kernel

@[expose] def b08Win0000Atom : CodeAtom :=
  carveSubAtom bug08MdpAtom "__prekey_reject_b08" 0x0000 0x158
theorem b08Win0000Atom_ok :
    checkSubCodeAtom bug08MdpAtom b08Win0000Atom 0x0000 = true := by rfl_kernel

@[expose] def b08Win0160Atom : CodeAtom :=
  carveSubAtom bug08MdpAtom "__prekey_reject_b08" 0x0160 0x1c
theorem b08Win0160Atom_ok :
    checkSubCodeAtom bug08MdpAtom b08Win0160Atom 0x0160 = true := by rfl_kernel

@[expose] def b08Win01e8Atom : CodeAtom :=
  carveSubAtom bug08MdpAtom "__prekey_reject_b08" 0x01e8 0x60
theorem b08Win01e8Atom_ok :
    checkSubCodeAtom bug08MdpAtom b08Win01e8Atom 0x01e8 = true := by rfl_kernel

@[expose] def b08Win02b0Atom : CodeAtom :=
  carveSubAtom bug08MdpAtom "__prekey_reject_b08" 0x02b0 0xa0
theorem b08Win02b0Atom_ok :
    checkSubCodeAtom bug08MdpAtom b08Win02b0Atom 0x02b0 = true := by rfl_kernel

@[expose] def b08Win0350Atom : CodeAtom :=
  carveSubAtom bug08MdpAtom "__prekey_reject_b08" 0x0350 0x138
theorem b08Win0350Atom_ok :
    checkSubCodeAtom bug08MdpAtom b08Win0350Atom 0x0350 = true := by rfl_kernel

@[expose] def b08Win04b4Atom : CodeAtom :=
  carveSubAtom bug08MdpAtom "__prekey_reject_b08" 0x04b4 0xc
theorem b08Win04b4Atom_ok :
    checkSubCodeAtom bug08MdpAtom b08Win04b4Atom 0x04b4 = true := by rfl_kernel

@[expose] def b08Win04f8Atom : CodeAtom :=
  carveSubAtom bug08MdpAtom "__prekey_reject_b08" 0x04f8 0x8
theorem b08Win04f8Atom_ok :
    checkSubCodeAtom bug08MdpAtom b08Win04f8Atom 0x04f8 = true := by rfl_kernel

@[expose] def b08Win056cAtom : CodeAtom :=
  carveSubAtom bug08MdpAtom "__prekey_reject_b08" 0x056c 0x1a8
theorem b08Win056cAtom_ok :
    checkSubCodeAtom bug08MdpAtom b08Win056cAtom 0x056c = true := by rfl_kernel

@[expose] def b08Win0748Atom : CodeAtom :=
  carveSubAtom bug08MdpAtom "__prekey_reject_b08" 0x0748 0x2c
theorem b08Win0748Atom_ok :
    checkSubCodeAtom bug08MdpAtom b08Win0748Atom 0x0748 = true := by rfl_kernel

@[expose] def b08Win0800Atom : CodeAtom :=
  carveSubAtom bug08MdpAtom "__prekey_reject_b08" 0x0800 0x64
theorem b08Win0800Atom_ok :
    checkSubCodeAtom bug08MdpAtom b08Win0800Atom 0x0800 = true := by rfl_kernel

@[expose] def b08Win08bcAtom : CodeAtom :=
  carveSubAtom bug08MdpAtom "__prekey_reject_b08" 0x08bc 0x8
theorem b08Win08bcAtom_ok :
    checkSubCodeAtom bug08MdpAtom b08Win08bcAtom 0x08bc = true := by rfl_kernel

@[expose] def b08Win0934Atom : CodeAtom :=
  carveSubAtom bug08MdpAtom "__prekey_reject_b08" 0x0934 0x20
theorem b08Win0934Atom_ok :
    checkSubCodeAtom bug08MdpAtom b08Win0934Atom 0x0934 = true := by rfl_kernel

@[expose] def b08Win0994Atom : CodeAtom :=
  carveSubAtom bug08MdpAtom "__prekey_reject_b08" 0x0994 0x4c
theorem b08Win0994Atom_ok :
    checkSubCodeAtom bug08MdpAtom b08Win0994Atom 0x0994 = true := by rfl_kernel

@[expose] def b08Win0a28Atom : CodeAtom :=
  carveSubAtom bug08MdpAtom "__prekey_reject_b08" 0x0a28 0x7c
theorem b08Win0a28Atom_ok :
    checkSubCodeAtom bug08MdpAtom b08Win0a28Atom 0x0a28 = true := by rfl_kernel

@[expose] def b08Win0ac4Atom : CodeAtom :=
  carveSubAtom bug08MdpAtom "__prekey_reject_b08" 0x0ac4 0xf8
theorem b08Win0ac4Atom_ok :
    checkSubCodeAtom bug08MdpAtom b08Win0ac4Atom 0x0ac4 = true := by rfl_kernel

@[expose] def b08Win0bbcAtom : CodeAtom :=
  carveSubAtom bug08MdpAtom "__prekey_reject_b08" 0x0bbc 0x17c
theorem b08Win0bbcAtom_ok :
    checkSubCodeAtom bug08MdpAtom b08Win0bbcAtom 0x0bbc = true := by rfl_kernel

@[expose] def b08Win0ec0Atom : CodeAtom :=
  carveSubAtom bug08MdpAtom "__prekey_reject_b08" 0x0ec0 0xd4
theorem b08Win0ec0Atom_ok :
    checkSubCodeAtom bug08MdpAtom b08Win0ec0Atom 0x0ec0 = true := by rfl_kernel

@[expose] def b08Win1090Atom : CodeAtom :=
  carveSubAtom bug08MdpAtom "__prekey_reject_b08" 0x1090 0x228
theorem b08Win1090Atom_ok :
    checkSubCodeAtom bug08MdpAtom b08Win1090Atom 0x1090 = true := by rfl_kernel

@[expose] def b08Win133cAtom : CodeAtom :=
  carveSubAtom bug08MdpAtom "__prekey_reject_b08" 0x133c 0xec
theorem b08Win133cAtom_ok :
    checkSubCodeAtom bug08MdpAtom b08Win133cAtom 0x133c = true := by rfl_kernel

@[expose] def b08Win1600Atom : CodeAtom :=
  carveSubAtom bug08MdpAtom "__prekey_reject_b08" 0x1600 0x174
theorem b08Win1600Atom_ok :
    checkSubCodeAtom bug08MdpAtom b08Win1600Atom 0x1600 = true := by rfl_kernel

@[expose] def b08Win18a0Atom : CodeAtom :=
  carveSubAtom bug08MdpAtom "__prekey_reject_b08" 0x18a0 0x2c4
theorem b08Win18a0Atom_ok :
    checkSubCodeAtom bug08MdpAtom b08Win18a0Atom 0x18a0 = true := by rfl_kernel

@[expose] def b08Win1b64Atom : CodeAtom :=
  carveSubAtom bug08MdpAtom "__prekey_reject_b08" 0x1b64 0x148
theorem b08Win1b64Atom_ok :
    checkSubCodeAtom bug08MdpAtom b08Win1b64Atom 0x1b64 = true := by rfl_kernel

@[expose] def b08Win1d90Atom : CodeAtom :=
  carveSubAtom bug08MdpAtom "__prekey_reject_b08" 0x1d90 0x24
theorem b08Win1d90Atom_ok :
    checkSubCodeAtom bug08MdpAtom b08Win1d90Atom 0x1d90 = true := by rfl_kernel

@[expose] def b08Win34acAtom : CodeAtom :=
  carveSubAtom bug08MdpAtom "__prekey_reject_b08" 0x34ac 0x94
theorem b08Win34acAtom_ok :
    checkSubCodeAtom bug08MdpAtom b08Win34acAtom 0x34ac = true := by rfl_kernel

@[expose] def b08Win35bcAtom : CodeAtom :=
  carveSubAtom bug08MdpAtom "__prekey_reject_b08" 0x35bc 0x48
theorem b08Win35bcAtom_ok :
    checkSubCodeAtom bug08MdpAtom b08Win35bcAtom 0x35bc = true := by rfl_kernel

@[expose] def b08Win3604Atom : CodeAtom :=
  carveSubAtom bug08MdpAtom "__prekey_reject_b08" 0x3604 0x8
theorem b08Win3604Atom_ok :
    checkSubCodeAtom bug08MdpAtom b08Win3604Atom 0x3604 = true := by rfl_kernel

@[expose] def b08Win3660Atom : CodeAtom :=
  carveSubAtom bug08MdpAtom "__prekey_reject_b08" 0x3660 0x24
theorem b08Win3660Atom_ok :
    checkSubCodeAtom bug08MdpAtom b08Win3660Atom 0x3660 = true := by rfl_kernel

end BugInjection.Proofs.Computational.PrekeyReject.Bug08Atoms
