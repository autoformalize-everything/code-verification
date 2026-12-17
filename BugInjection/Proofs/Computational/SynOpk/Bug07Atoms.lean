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
# Literal Sub-Atom Windows & Outer Twin Remap for `Synthetic/Bug07` (`SynOpk.Bug07Atoms`)

Exports `bug07OuterAtom`, `bug07MdpAtom`, the 5-entry `PlRemap` (`bug07OuterRemap`) proving
`bug07OuterAtom` is a byte-identical twin of clean `handshakeDecryptPrekeyAtom`, twin proofs for
`drop_glue<process_prekey_impl>`, `try_decrypt_from_record::{closure#0}`, and
`drop_glue<SignalProtocolError>`, and the 15 explicit literal sub-atom windows (`b07Win*Atom`)
with `rfl_kernel` `checkSubCodeAtom` proofs covering `Synthetic/Bug07`'s implicit-reject-MAC path.
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.SynOpk.Bug07Atoms

open scoped LibsignalBinary.Proofs.Common.RflKernel
open AtomSep.ObjLink (AtomId CodeAtom ObjDataAtom)
open LibsignalBinary.Proofs.Cli.AutoCliTransfer (PlRemap checkTwinCodeAtom checkTwinDataAtom)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (carveSubAtom checkSubCodeAtom)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  handshakeDecryptPrekeyAtom messageDecryptPrekeyClosureAtom dropGlueProcessPrekeyImplAtom
  tryDecryptFromRecordClosureAtom handshakeDropGlueSpeAtom handshakeDropGlueSpeJtAtom
)

abbrev bug07OuterAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rNvCsluRIhIFoUaA_23libsignal_cli_handshake14decrypt_prekeyAtom

abbrev bug07MdpAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management22message_decrypt_prekeyNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1oAtom

abbrev bug07WakerVtId : AtomId :=
  CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_1AtomId

abbrev bug07TryDecryptId : AtomId :=
  CryptoVerification.BugInjection.MutantAtoms.rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtomId

abbrev bug07TryDecRecAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1pAtom

abbrev bug07TryDecRecId : AtomId := bug07TryDecRecAtom.id

abbrev bug07ChainCloneId : AtomId :=
  CryptoVerification.BugInjection.MutantAtoms.rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtomId

abbrev bug07DropSsId : AtomId :=
  CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId

abbrev bug07DropSpeAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom

abbrev bug07DropSpeId : AtomId := bug07DropSpeAtom.id

abbrev bug07DropSpeJtAtom : ObjDataAtom :=
  CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_handshake_858b7acd910a81fd_libsignal_cli_handshake_fa6610a61f9b0302_cgu_0_rcgu_rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom

abbrev bug07DropPpiAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNCNvNtCsaH01afIOROt_18libsignal_protocol7session19process_prekey_impl0ECsluRIhIFoUaA_23libsignal_cli_handshakeAtom

abbrev bug07DropPpiId : AtomId := bug07DropPpiAtom.id

abbrev bug07Lanon17Id : AtomId :=
  CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_17AtomId

abbrev bug07Lanon20Atom : ObjDataAtom :=
  CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_20Atom

abbrev bug07Lanon20Id : AtomId := bug07Lanon20Atom.id

abbrev bug07Cst16Off40Atom : ObjDataAtom :=
  CryptoVerification.BugInjection.MutantAtoms.cst16_off40Atom

abbrev bug07Cst16Off40Id : AtomId := bug07Cst16Off40Atom.id

abbrev cleanHsDropSsId : AtomId :=
  LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId

abbrev cleanHsWakerVtId : AtomId :=
  LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_1AtomId

@[expose] def bug07OuterRemap : PlRemap :=
  { atoms := [
      (handshakeDecryptPrekeyAtom.id, .atom bug07OuterAtom.id 0),
      (cleanHsWakerVtId, .atom bug07WakerVtId 0),
      (messageDecryptPrekeyClosureAtom.id, .atom bug07MdpAtom.id 0),
      (cleanHsDropSsId, .atom bug07DropSsId 0),
      (dropGlueProcessPrekeyImplAtom.id, .atom bug07DropPpiId 0)
    ] }

theorem bug07OuterAtom_twin_ok :
    checkTwinCodeAtom bug07OuterRemap bug07OuterAtom handshakeDecryptPrekeyAtom = true := by
  rfl_kernel

@[expose] def bug07DropSpeRemap : PlRemap :=
  { atoms := [
      (handshakeDropGlueSpeAtom.id, .atom bug07DropSpeId 0),
      (handshakeDropGlueSpeJtAtom.id, .atom bug07DropSpeJtAtom.id 0)
    ] }

theorem bug07DropSpeAtom_twin_ok :
    checkTwinCodeAtom bug07DropSpeRemap bug07DropSpeAtom handshakeDropGlueSpeAtom = true := by
  rfl_kernel

theorem bug07DropSpeJtAtom_twin_ok :
    checkTwinDataAtom bug07DropSpeRemap bug07DropSpeJtAtom handshakeDropGlueSpeJtAtom = true := by
  rfl_kernel

@[expose] def b07Win0000Atom : CodeAtom :=
  carveSubAtom bug07MdpAtom "__syn_opk_b07" 0x0000 0x120
theorem b07Win0000Atom_ok :
    checkSubCodeAtom bug07MdpAtom b07Win0000Atom 0x0000 = true := by rfl_kernel

@[expose] def b07Win01c0Atom : CodeAtom :=
  carveSubAtom bug07MdpAtom "__syn_opk_b07" 0x01c0 0x60
theorem b07Win01c0Atom_ok :
    checkSubCodeAtom bug07MdpAtom b07Win01c0Atom 0x01c0 = true := by rfl_kernel

@[expose] def b07Win030cAtom : CodeAtom :=
  carveSubAtom bug07MdpAtom "__syn_opk_b07" 0x030c 0x3c
theorem b07Win030cAtom_ok :
    checkSubCodeAtom bug07MdpAtom b07Win030cAtom 0x030c = true := by rfl_kernel

@[expose] def b07Win0378Atom : CodeAtom :=
  carveSubAtom bug07MdpAtom "__syn_opk_b07" 0x0378 0x194
theorem b07Win0378Atom_ok :
    checkSubCodeAtom bug07MdpAtom b07Win0378Atom 0x0378 = true := by rfl_kernel

@[expose] def b07Win0600Atom : CodeAtom :=
  carveSubAtom bug07MdpAtom "__syn_opk_b07" 0x0600 0xec
theorem b07Win0600Atom_ok :
    checkSubCodeAtom bug07MdpAtom b07Win0600Atom 0x0600 = true := by rfl_kernel

@[expose] def b07Win0de0Atom : CodeAtom :=
  carveSubAtom bug07MdpAtom "__syn_opk_b07" 0x0de0 0x84
theorem b07Win0de0Atom_ok :
    checkSubCodeAtom bug07MdpAtom b07Win0de0Atom 0x0de0 = true := by rfl_kernel

@[expose] def b07Win13c0Atom : CodeAtom :=
  carveSubAtom bug07MdpAtom "__syn_opk_b07" 0x13c0 0x178
theorem b07Win13c0Atom_ok :
    checkSubCodeAtom bug07MdpAtom b07Win13c0Atom 0x13c0 = true := by rfl_kernel

@[expose] def b07Win1660Atom : CodeAtom :=
  carveSubAtom bug07MdpAtom "__syn_opk_b07" 0x1660 0x180
theorem b07Win1660Atom_ok :
    checkSubCodeAtom bug07MdpAtom b07Win1660Atom 0x1660 = true := by rfl_kernel

@[expose] def b07Win17e0Atom : CodeAtom :=
  carveSubAtom bug07MdpAtom "__syn_opk_b07" 0x17e0 0x15c
theorem b07Win17e0Atom_ok :
    checkSubCodeAtom bug07MdpAtom b07Win17e0Atom 0x17e0 = true := by rfl_kernel

@[expose] def b07Win193cAtom : CodeAtom :=
  carveSubAtom bug07MdpAtom "__syn_opk_b07" 0x193c 0x134
theorem b07Win193cAtom_ok :
    checkSubCodeAtom bug07MdpAtom b07Win193cAtom 0x193c = true := by rfl_kernel

@[expose] def b07Win2b10Atom : CodeAtom :=
  carveSubAtom bug07MdpAtom "__syn_opk_b07" 0x2b10 0xa4
theorem b07Win2b10Atom_ok :
    checkSubCodeAtom bug07MdpAtom b07Win2b10Atom 0x2b10 = true := by rfl_kernel

@[expose] def b07Win2c5cAtom : CodeAtom :=
  carveSubAtom bug07MdpAtom "__syn_opk_b07" 0x2c5c 0x5c
theorem b07Win2c5cAtom_ok :
    checkSubCodeAtom bug07MdpAtom b07Win2c5cAtom 0x2c5c = true := by rfl_kernel

@[expose] def b07Win32a0Atom : CodeAtom :=
  carveSubAtom bug07MdpAtom "__syn_opk_b07" 0x32a0 0x124
theorem b07Win32a0Atom_ok :
    checkSubCodeAtom bug07MdpAtom b07Win32a0Atom 0x32a0 = true := by rfl_kernel

@[expose] def b07Win3430Atom : CodeAtom :=
  carveSubAtom bug07MdpAtom "__syn_opk_b07" 0x3430 0xcc
theorem b07Win3430Atom_ok :
    checkSubCodeAtom bug07MdpAtom b07Win3430Atom 0x3430 = true := by rfl_kernel

@[expose] def b07Win35b8Atom : CodeAtom :=
  carveSubAtom bug07MdpAtom "__syn_opk_b07" 0x35b8 0x6c
theorem b07Win35b8Atom_ok :
    checkSubCodeAtom bug07MdpAtom b07Win35b8Atom 0x35b8 = true := by rfl_kernel

end BugInjection.Proofs.Computational.SynOpk.Bug07Atoms
