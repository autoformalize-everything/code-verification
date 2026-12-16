/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib -- proof-setup: allow-public-import
public import GeneratedLean.BugInjectionMutantAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Common.RflKernel

/-!
# Literal Sub-Atom Windows for `Natural/Bug05` (`PrekeyReject.Bug05Atoms`)

Exports `bug05PqxdhAcceptAtom` (`<Pqxdh as Handshake>::accept`) and the 7
literal sub-atom windows (`b05Win*Atom`) with `rfl_kernel` `checkSubCodeAtom`
proofs covering `Natural/Bug05`'s straight-line happy path when `ourOpkKp = none`
and `ctBs.length = 1570 ≥ 1569`.
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.PrekeyReject.Bug05Atoms

open scoped LibsignalBinary.Proofs.Common.RflKernel
open AtomSep.ObjLink (AtomId CodeAtom)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (carveSubAtom checkSubCodeAtom)

abbrev bug05PqxdhAcceptAtom : CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom

abbrev bug05HkdfExtractId : AtomId :=
  CryptoVerification.BugInjection.MutantAtoms.rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE7extractCsaH01afIOROt_18libsignal_protocolAtomId

abbrev bug05HkdfExpandId : AtomId :=
  CryptoVerification.BugInjection.MutantAtoms.rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE17expand_multi_infoCsaH01afIOROt_18libsignal_protocolAtomId

abbrev bug05PqxdhInfoId : AtomId :=
  CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_362AtomId

@[expose] def b05Win0000Atom : CodeAtom :=
  carveSubAtom bug05PqxdhAcceptAtom "__pk_rej_b05" 0x0000 0xc4
theorem b05Win0000_sub :
    checkSubCodeAtom bug05PqxdhAcceptAtom b05Win0000Atom 0x0000 = true := by rfl_kernel

@[expose] def b05Win011cAtom : CodeAtom :=
  carveSubAtom bug05PqxdhAcceptAtom "__pk_rej_b05" 0x011c 0x84
theorem b05Win011c_sub :
    checkSubCodeAtom bug05PqxdhAcceptAtom b05Win011cAtom 0x011c = true := by rfl_kernel

@[expose] def b05Win0260Atom : CodeAtom :=
  carveSubAtom bug05PqxdhAcceptAtom "__pk_rej_b05" 0x0260 0x4c
theorem b05Win0260_sub :
    checkSubCodeAtom bug05PqxdhAcceptAtom b05Win0260Atom 0x0260 = true := by rfl_kernel

@[expose] def b05Win031cAtom : CodeAtom :=
  carveSubAtom bug05PqxdhAcceptAtom "__pk_rej_b05" 0x031c 0x2c
theorem b05Win031c_sub :
    checkSubCodeAtom bug05PqxdhAcceptAtom b05Win031cAtom 0x031c = true := by rfl_kernel

@[expose] def b05Win039cAtom : CodeAtom :=
  carveSubAtom bug05PqxdhAcceptAtom "__pk_rej_b05" 0x039c 0xd8
theorem b05Win039c_sub :
    checkSubCodeAtom bug05PqxdhAcceptAtom b05Win039cAtom 0x039c = true := by rfl_kernel

@[expose] def b05Win0474Atom : CodeAtom :=
  carveSubAtom bug05PqxdhAcceptAtom "__pk_rej_b05" 0x0474 0x120
theorem b05Win0474_sub :
    checkSubCodeAtom bug05PqxdhAcceptAtom b05Win0474Atom 0x0474 = true := by rfl_kernel

@[expose] def b05Win05dcAtom : CodeAtom :=
  carveSubAtom bug05PqxdhAcceptAtom "__pk_rej_b05" 0x05dc 0x28
theorem b05Win05dc_sub :
    checkSubCodeAtom bug05PqxdhAcceptAtom b05Win05dcAtom 0x05dc = true := by rfl_kernel

end BugInjection.Proofs.Computational.PrekeyReject.Bug05Atoms
