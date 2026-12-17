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
# Literal Sub-Atom Windows & Outer Twin Remap for `Synthetic/Bug14` (`PrekeyReject.Bug14Atoms`)

Exports `bug14OuterAtom`, `bug14MdpAtom`, the 5-entry `PlRemap` (`bug14OuterRemap`) proving
`bug14OuterAtom` is a byte-identical twin of clean `handshakeDecryptPrekeyAtom`, the mutated
`.rodata` / `drop_glue` handles, and the 27 explicit literal sub-atom windows (`b14Win*Atom`)
with `rfl_kernel` `checkSubCodeAtom` proofs covering `Synthetic/Bug14`'s v3-accepting PQXDH path.
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.PrekeyReject.Bug14Atoms

open scoped LibsignalBinary.Proofs.Common.RflKernel
open AtomSep.ObjLink (AtomId CodeAtom ObjDataAtom)
open LibsignalBinary.Proofs.Cli.AutoCliTransfer (PlRemap checkTwinCodeAtom)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (carveSubAtom checkSubCodeAtom)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  handshakeDecryptPrekeyAtom messageDecryptPrekeyClosureAtom dropGlueProcessPrekeyImplAtom
)

abbrev bug14OuterAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rNvCsluRIhIFoUaA_23libsignal_cli_handshake14decrypt_prekeyAtom

abbrev bug14MdpAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management22message_decrypt_prekeyNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1oAtom

abbrev bug14WakerVtId : AtomId :=
  CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_1AtomId

abbrev bug14TryDecryptId : AtomId :=
  CryptoVerification.BugInjection.MutantAtoms.rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtomId

abbrev bug14ChainCloneId : AtomId :=
  CryptoVerification.BugInjection.MutantAtoms.rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtomId

abbrev bug14DropSsId : AtomId :=
  CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId

abbrev bug14DropSpeAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom

abbrev bug14DropSpeId : AtomId := bug14DropSpeAtom.id

abbrev bug14DropSpeJtAtom : ObjDataAtom :=
  CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_handshake_858b7acd910a81fd_libsignal_cli_handshake_fa6610a61f9b0302_cgu_0_rcgu_rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom

abbrev bug14DropPpiAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNCNvNtCsaH01afIOROt_18libsignal_protocol7session19process_prekey_impl0ECsluRIhIFoUaA_23libsignal_cli_handshakeAtom

abbrev bug14DropPpiId : AtomId := bug14DropPpiAtom.id

abbrev bug14Cst16Off20Atom : ObjDataAtom :=
  CryptoVerification.BugInjection.MutantAtoms.cst16_off20Atom

abbrev bug14Cst16Off30Atom : ObjDataAtom :=
  CryptoVerification.BugInjection.MutantAtoms.cst16_off30Atom

abbrev bug14Lanon88Atom : ObjDataAtom :=
  CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_88Atom

abbrev cleanHsDropSsId : AtomId :=
  LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId

abbrev cleanHsWakerVtId : AtomId :=
  LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_1AtomId

@[expose] def bug14OuterRemap : PlRemap :=
  { atoms := [
      (handshakeDecryptPrekeyAtom.id, .atom bug14OuterAtom.id 0),
      (cleanHsWakerVtId, .atom bug14WakerVtId 0),
      (messageDecryptPrekeyClosureAtom.id, .atom bug14MdpAtom.id 0),
      (cleanHsDropSsId, .atom bug14DropSsId 0),
      (dropGlueProcessPrekeyImplAtom.id, .atom bug14DropPpiId 0)
    ] }

theorem bug14OuterAtom_twin_ok :
    checkTwinCodeAtom bug14OuterRemap bug14OuterAtom handshakeDecryptPrekeyAtom = true := by
  rfl_kernel

@[expose] def b14Win0000Atom : CodeAtom :=
  carveSubAtom bug14MdpAtom "__prekey_reject_b14" 0x0000 0x158
theorem b14Win0000Atom_ok :
    checkSubCodeAtom bug14MdpAtom b14Win0000Atom 0x0000 = true := by rfl_kernel

@[expose] def b14Win0160Atom : CodeAtom :=
  carveSubAtom bug14MdpAtom "__prekey_reject_b14" 0x0160 0x1c
theorem b14Win0160Atom_ok :
    checkSubCodeAtom bug14MdpAtom b14Win0160Atom 0x0160 = true := by rfl_kernel

@[expose] def b14Win01e4Atom : CodeAtom :=
  carveSubAtom bug14MdpAtom "__prekey_reject_b14" 0x01e4 0x60
theorem b14Win01e4Atom_ok :
    checkSubCodeAtom bug14MdpAtom b14Win01e4Atom 0x01e4 = true := by rfl_kernel

@[expose] def b14Win02acAtom : CodeAtom :=
  carveSubAtom bug14MdpAtom "__prekey_reject_b14" 0x02ac 0xa0
theorem b14Win02acAtom_ok :
    checkSubCodeAtom bug14MdpAtom b14Win02acAtom 0x02ac = true := by rfl_kernel

@[expose] def b14Win034cAtom : CodeAtom :=
  carveSubAtom bug14MdpAtom "__prekey_reject_b14" 0x034c 0x138
theorem b14Win034cAtom_ok :
    checkSubCodeAtom bug14MdpAtom b14Win034cAtom 0x034c = true := by rfl_kernel

@[expose] def b14Win04b0Atom : CodeAtom :=
  carveSubAtom bug14MdpAtom "__prekey_reject_b14" 0x04b0 0xc
theorem b14Win04b0Atom_ok :
    checkSubCodeAtom bug14MdpAtom b14Win04b0Atom 0x04b0 = true := by rfl_kernel

@[expose] def b14Win04f4Atom : CodeAtom :=
  carveSubAtom bug14MdpAtom "__prekey_reject_b14" 0x04f4 0x8
theorem b14Win04f4Atom_ok :
    checkSubCodeAtom bug14MdpAtom b14Win04f4Atom 0x04f4 = true := by rfl_kernel

@[expose] def b14Win0568Atom : CodeAtom :=
  carveSubAtom bug14MdpAtom "__prekey_reject_b14" 0x0568 0x1b0
theorem b14Win0568Atom_ok :
    checkSubCodeAtom bug14MdpAtom b14Win0568Atom 0x0568 = true := by rfl_kernel

@[expose] def b14Win0748Atom : CodeAtom :=
  carveSubAtom bug14MdpAtom "__prekey_reject_b14" 0x0748 0x2c
theorem b14Win0748Atom_ok :
    checkSubCodeAtom bug14MdpAtom b14Win0748Atom 0x0748 = true := by rfl_kernel

@[expose] def b14Win0800Atom : CodeAtom :=
  carveSubAtom bug14MdpAtom "__prekey_reject_b14" 0x0800 0x60
theorem b14Win0800Atom_ok :
    checkSubCodeAtom bug14MdpAtom b14Win0800Atom 0x0800 = true := by rfl_kernel

@[expose] def b14Win08a8Atom : CodeAtom :=
  carveSubAtom bug14MdpAtom "__prekey_reject_b14" 0x08a8 0xc
theorem b14Win08a8Atom_ok :
    checkSubCodeAtom bug14MdpAtom b14Win08a8Atom 0x08a8 = true := by rfl_kernel

@[expose] def b14Win0928Atom : CodeAtom :=
  carveSubAtom bug14MdpAtom "__prekey_reject_b14" 0x0928 0x1c
theorem b14Win0928Atom_ok :
    checkSubCodeAtom bug14MdpAtom b14Win0928Atom 0x0928 = true := by rfl_kernel

@[expose] def b14Win0984Atom : CodeAtom :=
  carveSubAtom bug14MdpAtom "__prekey_reject_b14" 0x0984 0x1c
theorem b14Win0984Atom_ok :
    checkSubCodeAtom bug14MdpAtom b14Win0984Atom 0x0984 = true := by rfl_kernel

@[expose] def b14Win09a8Atom : CodeAtom :=
  carveSubAtom bug14MdpAtom "__prekey_reject_b14" 0x09a8 0xe8
theorem b14Win09a8Atom_ok :
    checkSubCodeAtom bug14MdpAtom b14Win09a8Atom 0x09a8 = true := by rfl_kernel

@[expose] def b14Win0b04Atom : CodeAtom :=
  carveSubAtom bug14MdpAtom "__prekey_reject_b14" 0x0b04 0x74
theorem b14Win0b04Atom_ok :
    checkSubCodeAtom bug14MdpAtom b14Win0b04Atom 0x0b04 = true := by rfl_kernel

@[expose] def b14Win0ba4Atom : CodeAtom :=
  carveSubAtom bug14MdpAtom "__prekey_reject_b14" 0x0ba4 0xf0
theorem b14Win0ba4Atom_ok :
    checkSubCodeAtom bug14MdpAtom b14Win0ba4Atom 0x0ba4 = true := by rfl_kernel

@[expose] def b14Win0c94Atom : CodeAtom :=
  carveSubAtom bug14MdpAtom "__prekey_reject_b14" 0x0c94 0x174
theorem b14Win0c94Atom_ok :
    checkSubCodeAtom bug14MdpAtom b14Win0c94Atom 0x0c94 = true := by rfl_kernel

@[expose] def b14Win1028Atom : CodeAtom :=
  carveSubAtom bug14MdpAtom "__prekey_reject_b14" 0x1028 0x234
theorem b14Win1028Atom_ok :
    checkSubCodeAtom bug14MdpAtom b14Win1028Atom 0x1028 = true := by rfl_kernel

@[expose] def b14Win1268Atom : CodeAtom :=
  carveSubAtom bug14MdpAtom "__prekey_reject_b14" 0x1268 0xdc
theorem b14Win1268Atom_ok :
    checkSubCodeAtom bug14MdpAtom b14Win1268Atom 0x1268 = true := by rfl_kernel

@[expose] def b14Win156cAtom : CodeAtom :=
  carveSubAtom bug14MdpAtom "__prekey_reject_b14" 0x156c 0x184
theorem b14Win156cAtom_ok :
    checkSubCodeAtom bug14MdpAtom b14Win156cAtom 0x156c = true := by rfl_kernel

@[expose] def b14Win1820Atom : CodeAtom :=
  carveSubAtom bug14MdpAtom "__prekey_reject_b14" 0x1820 0x2c0
theorem b14Win1820Atom_ok :
    checkSubCodeAtom bug14MdpAtom b14Win1820Atom 0x1820 = true := by rfl_kernel

@[expose] def b14Win1ae0Atom : CodeAtom :=
  carveSubAtom bug14MdpAtom "__prekey_reject_b14" 0x1ae0 0x148
theorem b14Win1ae0Atom_ok :
    checkSubCodeAtom bug14MdpAtom b14Win1ae0Atom 0x1ae0 = true := by rfl_kernel

@[expose] def b14Win1d0cAtom : CodeAtom :=
  carveSubAtom bug14MdpAtom "__prekey_reject_b14" 0x1d0c 0x24
theorem b14Win1d0cAtom_ok :
    checkSubCodeAtom bug14MdpAtom b14Win1d0cAtom 0x1d0c = true := by rfl_kernel

@[expose] def b14Win3444Atom : CodeAtom :=
  carveSubAtom bug14MdpAtom "__prekey_reject_b14" 0x3444 0x94
theorem b14Win3444Atom_ok :
    checkSubCodeAtom bug14MdpAtom b14Win3444Atom 0x3444 = true := by rfl_kernel

@[expose] def b14Win3554Atom : CodeAtom :=
  carveSubAtom bug14MdpAtom "__prekey_reject_b14" 0x3554 0x48
theorem b14Win3554Atom_ok :
    checkSubCodeAtom bug14MdpAtom b14Win3554Atom 0x3554 = true := by rfl_kernel

@[expose] def b14Win359cAtom : CodeAtom :=
  carveSubAtom bug14MdpAtom "__prekey_reject_b14" 0x359c 0x8
theorem b14Win359cAtom_ok :
    checkSubCodeAtom bug14MdpAtom b14Win359cAtom 0x359c = true := by rfl_kernel

@[expose] def b14Win35f8Atom : CodeAtom :=
  carveSubAtom bug14MdpAtom "__prekey_reject_b14" 0x35f8 0x20
theorem b14Win35f8Atom_ok :
    checkSubCodeAtom bug14MdpAtom b14Win35f8Atom 0x35f8 = true := by rfl_kernel

end BugInjection.Proofs.Computational.PrekeyReject.Bug14Atoms
