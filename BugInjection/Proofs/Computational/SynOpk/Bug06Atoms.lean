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
# Literal Sub-Atom Windows & Outer Twin Remap for `Synthetic/Bug06` (`SynOpk.Bug06Atoms`)

Exports `bug06OuterAtom`, `bug06MdpAtom`, the 5-entry `PlRemap` (`bug06OuterRemap`) proving
`bug06OuterAtom` is a byte-identical twin of clean `handshakeDecryptPrekeyAtom`, and the 13
explicit literal sub-atom windows (`b06Win*Atom`) with `rfl_kernel` `checkSubCodeAtom` proofs
covering `Synthetic/Bug06`'s promoted-session trust-skipping path.
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.SynOpk.Bug06Atoms

open scoped LibsignalBinary.Proofs.Common.RflKernel
open AtomSep.ObjLink (AtomId CodeAtom)
open LibsignalBinary.Proofs.Cli.AutoCliTransfer (PlRemap checkTwinCodeAtom)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (carveSubAtom checkSubCodeAtom)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  handshakeDecryptPrekeyAtom messageDecryptPrekeyClosureAtom dropGlueProcessPrekeyImplAtom
)

abbrev bug06OuterAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rNvCsluRIhIFoUaA_23libsignal_cli_handshake14decrypt_prekeyAtom

abbrev bug06MdpAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management22message_decrypt_prekeyNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1oAtom

abbrev bug06WakerVtId : AtomId :=
  CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_1AtomId

abbrev bug06TryDecryptId : AtomId :=
  CryptoVerification.BugInjection.MutantAtoms.rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtomId

abbrev bug06ChainCloneId : AtomId :=
  CryptoVerification.BugInjection.MutantAtoms.rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtomId

abbrev bug06DropSsId : AtomId :=
  CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId

abbrev bug06DropSpeId : AtomId :=
  CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId

abbrev bug06DropPpiId : AtomId :=
  CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNCNvNtCsaH01afIOROt_18libsignal_protocol7session19process_prekey_impl0ECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId

abbrev cleanHsDropSsId : AtomId :=
  LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage16SessionStructureECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId

abbrev cleanHsWakerVtId : AtomId :=
  LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_1AtomId

@[expose] def bug06OuterRemap : PlRemap :=
  { atoms := [
      (handshakeDecryptPrekeyAtom.id, .atom bug06OuterAtom.id 0),
      (cleanHsWakerVtId, .atom bug06WakerVtId 0),
      (messageDecryptPrekeyClosureAtom.id, .atom bug06MdpAtom.id 0),
      (cleanHsDropSsId, .atom bug06DropSsId 0),
      (dropGlueProcessPrekeyImplAtom.id, .atom bug06DropPpiId 0)
    ] }

theorem bug06OuterAtom_twin_ok :
    checkTwinCodeAtom bug06OuterRemap bug06OuterAtom handshakeDecryptPrekeyAtom = true := by
  rfl_kernel

@[expose] def b06Win0000Atom : CodeAtom :=
  carveSubAtom bug06MdpAtom "__syn_opk_b06" 0x0000 0x158
theorem b06Win0000Atom_ok :
    checkSubCodeAtom bug06MdpAtom b06Win0000Atom 0x0000 = true := by rfl_kernel

@[expose] def b06Win0204Atom : CodeAtom :=
  carveSubAtom bug06MdpAtom "__syn_opk_b06" 0x0204 0x60
theorem b06Win0204Atom_ok :
    checkSubCodeAtom bug06MdpAtom b06Win0204Atom 0x0204 = true := by rfl_kernel

@[expose] def b06Win0278Atom : CodeAtom :=
  carveSubAtom bug06MdpAtom "__syn_opk_b06" 0x0278 0x58
theorem b06Win0278Atom_ok :
    checkSubCodeAtom bug06MdpAtom b06Win0278Atom 0x0278 = true := by rfl_kernel

@[expose] def b06Win03f4Atom : CodeAtom :=
  carveSubAtom bug06MdpAtom "__syn_opk_b06" 0x03f4 0x174
theorem b06Win03f4Atom_ok :
    checkSubCodeAtom bug06MdpAtom b06Win03f4Atom 0x03f4 = true := by rfl_kernel

@[expose] def b06Win05ecAtom : CodeAtom :=
  carveSubAtom bug06MdpAtom "__syn_opk_b06" 0x05ec 0x12c
theorem b06Win05ecAtom_ok :
    checkSubCodeAtom bug06MdpAtom b06Win05ecAtom 0x05ec = true := by rfl_kernel

@[expose] def b06Win08d4Atom : CodeAtom :=
  carveSubAtom bug06MdpAtom "__syn_opk_b06" 0x08d4 0xc
theorem b06Win08d4Atom_ok :
    checkSubCodeAtom bug06MdpAtom b06Win08d4Atom 0x08d4 = true := by rfl_kernel

@[expose] def b06Win1874Atom : CodeAtom :=
  carveSubAtom bug06MdpAtom "__syn_opk_b06" 0x1874 0x150
theorem b06Win1874Atom_ok :
    checkSubCodeAtom bug06MdpAtom b06Win1874Atom 0x1874 = true := by rfl_kernel

@[expose] def b06Win19c4Atom : CodeAtom :=
  carveSubAtom bug06MdpAtom "__syn_opk_b06" 0x19c4 0x150
theorem b06Win19c4Atom_ok :
    checkSubCodeAtom bug06MdpAtom b06Win19c4Atom 0x19c4 = true := by rfl_kernel

@[expose] def b06Win1ca8Atom : CodeAtom :=
  carveSubAtom bug06MdpAtom "__syn_opk_b06" 0x1ca8 0x100
theorem b06Win1ca8Atom_ok :
    checkSubCodeAtom bug06MdpAtom b06Win1ca8Atom 0x1ca8 = true := by rfl_kernel

@[expose] def b06Win1d98Atom : CodeAtom :=
  carveSubAtom bug06MdpAtom "__syn_opk_b06" 0x1d98 0x150
theorem b06Win1d98Atom_ok :
    checkSubCodeAtom bug06MdpAtom b06Win1d98Atom 0x1d98 = true := by rfl_kernel

@[expose] def b06Win1fc4Atom : CodeAtom :=
  carveSubAtom bug06MdpAtom "__syn_opk_b06" 0x1fc4 0x24
theorem b06Win1fc4Atom_ok :
    checkSubCodeAtom bug06MdpAtom b06Win1fc4Atom 0x1fc4 = true := by rfl_kernel

@[expose] def b06Win36acAtom : CodeAtom :=
  carveSubAtom bug06MdpAtom "__syn_opk_b06" 0x36ac 0x90
theorem b06Win36acAtom_ok :
    checkSubCodeAtom bug06MdpAtom b06Win36acAtom 0x36ac = true := by rfl_kernel

@[expose] def b06Win37b8Atom : CodeAtom :=
  carveSubAtom bug06MdpAtom "__syn_opk_b06" 0x37b8 0x48
theorem b06Win37b8Atom_ok :
    checkSubCodeAtom bug06MdpAtom b06Win37b8Atom 0x37b8 = true := by rfl_kernel

end BugInjection.Proofs.Computational.SynOpk.Bug06Atoms
