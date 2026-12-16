/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.ComputationalDisproof
public import GeneratedLean.BugInjectionMutant
import GeneratedLean.BugInjectionMutantAtoms
import GeneratedLean.BugInjectionMutantPlacement
import GeneratedLean.RuntimeAtoms
import GeneratedLean.CryptoAtoms
import GeneratedLean.ProtocolAtoms
import GeneratedLean.SpqrAtoms
import GeneratedLean.CliAtoms
import ProofLib.Process.StaticCarve
import LibsignalBinary.Proofs.LinkBase
import LibsignalBinary.Proofs.Runtime.Top
import LibsignalBinary.Proofs.Wire.Top
import LibsignalBinary.Proofs.Protocol.BundleLoadedCtx
import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
import LibsignalBinary.Proofs.Protocol.DoubleRatchet2i
import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx
import LibsignalBinary.Proofs.Protocol.Placement2
import LibsignalBinary.Proofs.Spqr.BundleLoadedCtx
import LibsignalBinary.Proofs.Cli.Base
import LibsignalBinary.Proofs.Cli.ExtDepsPlacement
import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout
import LibsignalBinary.Proofs.Cli.HandshakeBase
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1
import LibsignalBinary.Proofs.Cli.LinkExtProtocol
import LibsignalBinary.Proofs.Cli.LinkExtProtocol1
import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv
import LibsignalBinary.Proofs.Cli.ParseDefs
import LibsignalBinary.Proofs.Cli.SpqrSendPlacement
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.StoresSpecs
import BugInjection.Proofs.Computational.Tier1b.MutantStartup
import BugInjection.Proofs.Computational.Tier1a.MutantCarveHelpers
import BugInjection.Proofs.Computational.Tier1a.SubAtomTransfer
import BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekey
import BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekeyAtoms
import BugInjection.Proofs.Computational.Tier1a.WeakStateLeaf
import BugInjection.Proofs.Computational.Tier1a.Witnesses

/-!
# Computational Disproof Carrier for `Historical/WeakState` (Old-Session Fallback)

Proves `BinaryRefinementRefuted mutantCliElfBytes` (`¬ CliPqxdhBinaryCorrect`)
directly against the real compiled `Historical/WeakState` `libsignal-cli` AArch64 ELF:
1. Static ELF64 carving & `wsPl` placement rebinding over `mutantCliElfBytes`,
   transferring the 45 executed sub-atom windows of mutated
   `message_decrypt_prekey<Coins>` via `SubAtomTransfer`.
2. Direct-ELF PreKey `recv` execution of `bobStSkipped + splicedMsgWeak` via
   `WeakStateLeaf.cli_ws_recv_prekey_runsTo` and `WeakStateLeaf.ws_prekey_bridge`.
3. Certified exit-code divergence (`exit 0` via old-session fallback vs clean
   `exit 1`) and refutation (`Witnesses.refute_splicedMsgWeak_accept`).
-/

set_option autoImplicit false
set_option maxRecDepth 4000000
set_option linter.unusedTactic false

namespace BugInjection.Proofs.Computational.Historical.WeakState

open Arm64
open Arm64.Process (ElfImage ProcessInputs STACK_BASE_MIN)
open AtomSep (SepProp SepPersistent Entails memPool CodeAtomLoaded RODataAtomLoaded)
open AtomSep.ObjLink (AtomId LinkPlacement)
open AtomSep.Process (AllSlicesMatch checkSliceTree checkSliceTree_sound)
open VerifiedLibraries.MuslRust (
  MuslRustTlsPhdrLayout blockAppSigsCodeCtx
)
open CryptoVerification.BugInjection (
  mutantCliElfBytes mutantCliBinPl mutantCliBinPhdrBytes
  mutantCliBinPtTlsInitBytes mutantCliBinEmptyConfig mutantCliBinCarveConfig
  mutantCliBinTlsVaddr mutantCliBinTlsIdx
)
open LibsignalBinary.Proofs.LinkBase (
  CliAllLoadedCtx CliStoresTraitSymPlacement LibsignalCliCoreLoaded
  LibsignalCliExtraLoaded LibsignalCliFullPlacement LibsignalCliRustStdWritable
  LibsignalCliStaticWritable MuslRustWritableInit
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Runtime.PanicHookSpec (
  PanicHookLoadedCtx PanicHookWritableInit
)
open LibsignalBinary.Proofs.Wire.Spec (WireLoadedCtx WireSatisfiesModule)
open LibsignalBinary.Proofs.Crypto.Spec (CryptoLoadedCtx CryptoWritableInit)
open LibsignalBinary.Proofs.Crypto.BundleSpec (CryptoFullLoadedCtx)
open LibsignalBinary.Proofs.Protocol.BundleLoadedCtx (
  ProtocolExtRoCtx protocolExtRoCtx_of_siblings
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Edwards (EdwardsTorsionFreeCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolCodecsCtx ProtocolPqxdhCanonCtx ProtocolRatchetPqxdhCtx
)
open LibsignalBinary.Proofs.Protocol.Placement2 (ProtocolPrimaryMergedRoCtx)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  ProtocolFindRecvChainCtx ProtocolSessionSerializeCtx
  ProtocolSetSessionStateCtx
)
open LibsignalBinary.Proofs.Spqr.Spec (SpqrWritableInit)
open LibsignalBinary.Proofs.Spqr.BundleLoadedCtx (
  SpqrFullLoadedCtx SpqrExtRoCtx
)
open LibsignalBinary.Proofs.Cli.Base (CliLoadedCtx CliWritableInit)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  dropGlueProcessPrekeyImplAtom handshakeBytesMergeAtom handshakeChainCloneAtom
  handshakeDecodeVarintAtom handshakeDecryptPrekeyAtom handshakeDoReserveAtom
  handshakeDropGlueChainAtom handshakeDropGlueSessionStructureAtom
  handshakeDropGlueSpeAtom handshakeDropGlueSpeJtAtom handshakeFinishGrowAtom
  handshakeMessageMergeChainAtom messageDecryptPrekeyClosureAtom
  messageDecryptPrekeyJtAtom tryDecryptFromRecordClosureAtom
  tryDecryptWithStateAtom
)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1 (TryDecryptLoadedCtx)
open LibsignalBinary.Proofs.Cli.ParseDefs (CliParseLoadedCtx)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol (ProtocolCoreSubCtxs)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (
  CliRuntimeFmtCtx CliRuntimeFmtPlacement
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (CliNonProtocolLoaded)
open BugInjection.Proofs.Computational.Tier1b.MutantStartup (
  codeAtomLoaded_transfer
)
open BugInjection.Proofs.Computational.Tier1a.MutantCarveHelpers (
  MutantLoadedPlus aliasWithExtra bssData_eq_of_merged cliAllLoaded_of_parts
  cliExtraLoaded_of_primary cliParseLoaded_of_primary codeAtomLoaded_transfer_fast
  dup_entails mutantLoaded_to_plus rebindPlWith roData_of_merged_pl
)
open BugInjection.Proofs.Computational.Tier1a.SubAtomTransfer (
  codeAtomLoaded_subAtoms_transfer subAtomsLoaded
)
open BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekeyAtoms (
  WeakStateCst8Off18Ctx WeakStateDecryptPrekeyCtx wsMdpWins
)
open BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekey (
  WeakStateDecryptLoadedCtx
)
open BugInjection.Proofs.Computational.Tier1a.WeakStateLeaf (
  cli_ws_recv_prekey_runsTo ws_prekey_bridge
)
open BugInjection.Proofs.Computational.Tier1a.Witnesses (
  bobStSkipped bobStSkipped_inSpecDomain recvCoinsWeak
  refute_splicedMsgWeak_accept splicedMsgWeak
)

set_option linter.style.nameCheck false in
elab_static_carve wsHdr from CryptoVerification.BugInjection.mutantCliElfBytes using CryptoVerification.BugInjection.mutantCliBinEmptyConfig

set_option linter.style.nameCheck false in
private theorem __wsHdr_slice_tree_0_ok :
    checkSliceTree mutantCliElfBytes
      (__static_carve_slice_tree% 0 mutantCliBinCarveConfig) = true := by
  exact_refl_true

set_option linter.style.nameCheck false in
private theorem __wsHdr_slice_tree_0_match :
    AllSlicesMatch mutantCliElfBytes
      (__static_carve_slice_tree% 0 mutantCliBinCarveConfig) :=
  checkSliceTree_sound __wsHdr_slice_tree_0_ok

private def wsRawLoadedCtx : SepProp :=
  __static_carve_prop% 0 mutantCliBinCarveConfig

private instance instSepPersistentWsRawLoadedCtx :
    SepPersistent wsRawLoadedCtx :=
  __static_carve_prop% 1 mutantCliBinCarveConfig

private def wsRawWritableInit : SepProp :=
  __static_carve_prop% 2 mutantCliBinCarveConfig

private theorem ws_carve_static {img : ElfImage} {inputs : ProcessInputs}
    {s0 : State}
    (hparse : ElfImage.parse mutantCliElfBytes = Except.ok img)
    (hload : ElfImage.loadState img inputs = Except.ok s0) :
    memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
      |==> (wsRawLoadedCtx ∗ wsRawWritableInit) :=
  __static_carve_proof% wsHdr mutantCliBinCarveConfig
    mutantCliElfBytes wsHdr_hdr_eq img inputs s0 s0.mem hparse hload

private def wsExtraAliases : List (AtomId × AtomId) :=
  [ (LibsignalBinary.Generated.Cli.rNvCsluRIhIFoUaA_23libsignal_cli_handshake14decrypt_prekeyAtomId,
     CryptoVerification.BugInjection.MutantAtoms.rNvCsluRIhIFoUaA_23libsignal_cli_handshake14decrypt_prekeyAtomId),
    (LibsignalBinary.Generated.Cli.rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management22message_decrypt_prekeyNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1oAtomId,
     CryptoVerification.BugInjection.MutantAtoms.rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management22message_decrypt_prekeyNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1oAtomId),
    (LibsignalBinary.Generated.Cli.rNvCsc0EQJte0mPO_21libsignal_cli_ratchet14decrypt_signalAtomId,
     CryptoVerification.BugInjection.MutantAtoms.rNvCsc0EQJte0mPO_21libsignal_cli_ratchet14decrypt_signalAtomId),
    (LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNCNvNtCsaH01afIOROt_18libsignal_protocol7session19process_prekey_impl0ECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId,
     CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNCNvNtCsaH01afIOROt_18libsignal_protocol7session19process_prekey_impl0ECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId),
    (LibsignalBinary.Generated.Cli.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId,
     CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId),
    (LibsignalBinary.Generated.Cli.rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtomId,
     CryptoVerification.BugInjection.MutantAtoms.rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtomId),
    (LibsignalBinary.Generated.Cli.rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtomId,
     CryptoVerification.BugInjection.MutantAtoms.rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtomId),
    (LibsignalBinary.Generated.Cli.rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1pAtomId,
     CryptoVerification.BugInjection.MutantAtoms.rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1pAtomId),
    (LibsignalBinary.Generated.Cli.rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainQRShECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId,
     CryptoVerification.BugInjection.MutantAtoms.rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainQRShECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId),
    (LibsignalBinary.Generated.Cli.rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtomId,
     CryptoVerification.BugInjection.MutantAtoms.rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtomId),
    (LibsignalBinary.Generated.Cli.rINvNtCsgkHwHkA7nyL_3log13_private_api8log_implNtB2_12GlobalLoggerECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId,
     CryptoVerification.BugInjection.MutantAtoms.rINvNtCsgkHwHkA7nyL_3log13_private_api8log_implNtB2_12GlobalLoggerECsluRIhIFoUaA_23libsignal_cli_handshakeAtomId),
    (LibsignalBinary.Generated.Cli.rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtNtCsaH01afIOROt_18libsignal_protocol5state7session19InvalidSessionErrorNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtomId,
     CryptoVerification.BugInjection.MutantAtoms.rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtNtCsaH01afIOROt_18libsignal_protocol5state7session19InvalidSessionErrorNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtomId),
    (LibsignalBinary.Generated.Cli.libsignal_cli_handshake_rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management22message_decrypt_prekeyNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1oAtomId,
     CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_handshake_858b7acd910a81fd_libsignal_cli_handshake_fa6610a61f9b0302_cgu_0_rcgu_rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management22message_decrypt_prekeyNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1oAtomId),
    (LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_4AtomId,
     CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_4AtomId),
    (LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_8AtomId,
     CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_8AtomId),
    (LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_17AtomId,
     CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_17AtomId),
    (LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_89AtomId,
     CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_86AtomId),
    (LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20AtomId,
     CryptoVerification.BugInjection.MutantAtoms.cst16_off20AtomId),
    (LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off30AtomId,
     CryptoVerification.BugInjection.MutantAtoms.cst16_off30AtomId),
    (LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off50AtomId,
     CryptoVerification.BugInjection.MutantAtoms.cst16_off40AtomId),
    (LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off70AtomId,
     CryptoVerification.BugInjection.MutantAtoms.cst16_off60AtomId),
    (LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off80AtomId,
     CryptoVerification.BugInjection.MutantAtoms.cst16_off70AtomId),
    (LibsignalBinary.Generated.Cli.cst16_off100AtomId,
     CryptoVerification.BugInjection.MutantAtoms.cst16_offf0AtomId),
    (LibsignalBinary.Generated.Cli.cst16_offc0AtomId,
     CryptoVerification.BugInjection.MutantAtoms.cst16_offc0AtomId),
    (LibsignalBinary.Generated.Cli.cst16_offd0AtomId,
     CryptoVerification.BugInjection.MutantAtoms.cst16_offd0AtomId),
    (LibsignalBinary.Generated.Cli.cst16_offe0AtomId,
     CryptoVerification.BugInjection.MutantAtoms.cst16_offe0AtomId),
    (LibsignalBinary.Generated.Cli.cst16_offf0AtomId,
     CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst16_offe0AtomId),
    (LibsignalBinary.Generated.Cli.cst16_off140AtomId,
     CryptoVerification.BugInjection.MutantAtoms.cst16_off140AtomId),
    (LibsignalBinary.Generated.Cli.cst16_off150AtomId,
     CryptoVerification.BugInjection.MutantAtoms.cst16_off150AtomId),
    (LibsignalBinary.Generated.Cli.cst16_off160AtomId,
     CryptoVerification.BugInjection.MutantAtoms.cst16_off160AtomId),
    (LibsignalBinary.Generated.Cli.cst8_off0AtomId,
     CryptoVerification.BugInjection.MutantAtoms.cst8_off0AtomId),
    (LibsignalBinary.Generated.Cli.cst8_off8AtomId,
     CryptoVerification.BugInjection.MutantAtoms.cst8_off8AtomId),
    (LibsignalBinary.Generated.Cli.cst8_off10AtomId,
     CryptoVerification.BugInjection.MutantAtoms.cst8_off10AtomId),
    (LibsignalBinary.Generated.Cli.cst8_off18AtomId,
     CryptoVerification.BugInjection.MutantAtoms.cst8_off18AtomId),
    (LibsignalBinary.Generated.Cli.cst8_off20AtomId,
     CryptoVerification.BugInjection.MutantAtoms.cst8_off20AtomId),
    (LibsignalBinary.Generated.Cli.cst8_off28AtomId,
     CryptoVerification.BugInjection.MutantAtoms.cst8_off28AtomId),
    (LibsignalBinary.Generated.Cli.cst8_off30AtomId,
     CryptoVerification.BugInjection.MutantAtoms.cst8_off30AtomId),
    (LibsignalBinary.Generated.Cli.cst8_off38AtomId,
     CryptoVerification.BugInjection.MutantAtoms.cst8_off38AtomId),
    (LibsignalBinary.Generated.Cli.cst8_off50AtomId,
     CryptoVerification.BugInjection.MutantAtoms.cst8_off50AtomId),
    (LibsignalBinary.Generated.Cli.cst8_off60AtomId,
     CryptoVerification.BugInjection.MutantAtoms.cst8_off60AtomId),
    (LibsignalBinary.Generated.Cli.cst8_off68AtomId,
     CryptoVerification.BugInjection.MutantAtoms.cst8_off68AtomId),
    (LibsignalBinary.Generated.Cli.cst8_off78AtomId,
     CryptoVerification.BugInjection.MutantAtoms.cst8_off78AtomId),
    (LibsignalBinary.Generated.Cli.cst8_off80AtomId,
     CryptoVerification.BugInjection.MutantAtoms.cst8_off80AtomId),
    (LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst16_offc0AtomId,
     CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst16_offb0AtomId),
    (LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst16_offe0AtomId,
     CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst16_offd0AtomId),
    (LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst8_off18AtomId,
     CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst8_off18AtomId),
    (LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst8_off28AtomId,
     CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst8_off28AtomId),
    (LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst8_off30AtomId,
     CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst8_off30AtomId),
    (LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst8_off38AtomId,
     CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst8_off38AtomId),
    (LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst8_off40AtomId,
     CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst8_off40AtomId),
    (LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst8_off48AtomId,
     CryptoVerification.BugInjection.MutantAtoms.cst8_off48AtomId),
    (LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst8_off50AtomId,
     CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst8_off50AtomId),
    (LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst8_off58AtomId,
     CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst8_off58AtomId),
    (LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst8_off68AtomId,
     CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst8_off68AtomId),
    (LibsignalBinary.Generated.Cli.str1_1_off226AtomId,
     CryptoVerification.BugInjection.MutantAtoms.str1_1_off226AtomId),
    (LibsignalBinary.Generated.Cli.str1_1_off445AtomId,
     CryptoVerification.BugInjection.MutantAtoms.str1_1_off445AtomId) ]

private def wsAlias : AtomId → Option AtomId :=
  aliasWithExtra wsExtraAliases

private def wsPl : LinkPlacement :=
  rebindPlWith wsAlias mutantCliBinPl

private def wsReboundLoadedCtx : SepProp :=
  rebind_sep_prop% wsAlias wsPl wsRawLoadedCtx

private theorem wsRawLoadedCtx_eq :
    wsRawLoadedCtx = wsReboundLoadedCtx :=
  rebind_sep_eq% wsAlias wsPl wsRawLoadedCtx

private instance instSepPersistentWsReboundLoadedCtx :
    SepPersistent wsReboundLoadedCtx :=
  wsRawLoadedCtx_eq ▸ instSepPersistentWsRawLoadedCtx

private def wsReboundWritableInit : SepProp :=
  rebind_sep_prop% wsAlias wsPl wsRawWritableInit

private theorem wsRawWritableInit_eq :
    wsRawWritableInit = wsReboundWritableInit :=
  rebind_sep_eq% wsAlias wsPl wsRawWritableInit

private def wsLoadedPlus : SepProp :=
  MutantLoadedPlus wsPl wsReboundLoadedCtx ∗
  CodeAtomLoaded
    LibsignalBinary.Generated.Cli.rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtom
    wsPl ∗
  CodeAtomLoaded handshakeDecryptPrekeyAtom wsPl ∗
  CodeAtomLoaded dropGlueProcessPrekeyImplAtom wsPl ∗
  CodeAtomLoaded handshakeChainCloneAtom wsPl ∗
  CodeAtomLoaded handshakeDropGlueSpeAtom wsPl ∗
  CodeAtomLoaded tryDecryptWithStateAtom wsPl ∗
  CodeAtomLoaded tryDecryptFromRecordClosureAtom wsPl ∗
  CodeAtomLoaded handshakeMessageMergeChainAtom wsPl ∗
  RODataAtomLoaded messageDecryptPrekeyJtAtom wsPl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_17Atom wsPl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_89Atom wsPl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom wsPl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off30Atom wsPl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.cst8_off10Atom wsPl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.cst8_off68Atom wsPl

private instance instSepPersistentWsLoadedPlus :
    SepPersistent wsLoadedPlus := by
  unfold wsLoadedPlus; infer_instance

private theorem wsRebound_to_plus :
    wsReboundLoadedCtx ⊢ wsLoadedPlus :=
  dup_entails
    (mutantLoaded_to_plus
      (by extract_loaded_ctx) (by extract_loaded_ctx) (by extract_loaded_ctx)
      (by extract_loaded_ctx) (by extract_loaded_ctx) (by extract_loaded_ctx))
    (dup_entails
      (Entails.trans
        (by extract_loaded_ctx :
          wsReboundLoadedCtx ⊢
            CodeAtomLoaded
              CryptoVerification.BugInjection.MutantAtoms.rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtom
              wsPl)
        (codeAtomLoaded_transfer (by decide)))
    (dup_entails
      (Entails.trans
        (by extract_loaded_ctx :
          wsReboundLoadedCtx ⊢
            CodeAtomLoaded
              CryptoVerification.BugInjection.MutantAtoms.rNvCsluRIhIFoUaA_23libsignal_cli_handshake14decrypt_prekeyAtom
              wsPl)
        (codeAtomLoaded_transfer (by decide)))
    (dup_entails
      (Entails.trans
        (by extract_loaded_ctx :
          wsReboundLoadedCtx ⊢
            CodeAtomLoaded
              CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNCNvNtCsaH01afIOROt_18libsignal_protocol7session19process_prekey_impl0ECsluRIhIFoUaA_23libsignal_cli_handshakeAtom
              wsPl)
        (codeAtomLoaded_transfer (by decide)))
    (dup_entails
      (Entails.trans
        (by extract_loaded_ctx :
          wsReboundLoadedCtx ⊢
            CodeAtomLoaded
              CryptoVerification.BugInjection.MutantAtoms.rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom
              wsPl)
        (codeAtomLoaded_transfer (by decide)))
    (dup_entails
      (Entails.trans
        (by extract_loaded_ctx :
          wsReboundLoadedCtx ⊢
            CodeAtomLoaded
              CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom
              wsPl)
        (codeAtomLoaded_transfer_fast (Eq.refl true)))
    (dup_entails
      (Entails.trans
        (by extract_loaded_ctx :
          wsReboundLoadedCtx ⊢
            CodeAtomLoaded
              CryptoVerification.BugInjection.MutantAtoms.rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom
              wsPl)
        (codeAtomLoaded_transfer_fast (Eq.refl true)))
    (dup_entails
      (Entails.trans
        (by extract_loaded_ctx :
          wsReboundLoadedCtx ⊢
            CodeAtomLoaded
              CryptoVerification.BugInjection.MutantAtoms.rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management23try_decrypt_from_recordNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1pAtom
              wsPl)
        (codeAtomLoaded_transfer_fast (Eq.refl true)))
    (dup_entails
      (Entails.trans
        (by extract_loaded_ctx :
          wsReboundLoadedCtx ⊢
            CodeAtomLoaded
              CryptoVerification.BugInjection.MutantAtoms.rINvNtNtCslxaXlBbp2xk_5prost8encoding7message5mergeNtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5ChainQRShECsluRIhIFoUaA_23libsignal_cli_handshakeAtom
              wsPl)
        (codeAtomLoaded_transfer_fast (Eq.refl true)))
    (dup_entails
      (roData_of_merged_pl wsPl
        CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_handshake_858b7acd910a81fd_libsignal_cli_handshake_fa6610a61f9b0302_cgu_0_rcgu_rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management22message_decrypt_prekeyNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1oAtom
        _ (by extract_loaded_ctx))
    (dup_entails
      (roData_of_merged_pl wsPl
        CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_17Atom
        _ (by extract_loaded_ctx))
    (dup_entails
      (roData_of_merged_pl wsPl
        CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_86Atom
        _ (by extract_loaded_ctx))
    (dup_entails
      (roData_of_merged_pl wsPl
        CryptoVerification.BugInjection.MutantAtoms.cst16_off20Atom
        _ (by extract_loaded_ctx))
    (dup_entails
      (roData_of_merged_pl wsPl
        CryptoVerification.BugInjection.MutantAtoms.cst16_off30Atom
        _ (by extract_loaded_ctx))
    (dup_entails
      (roData_of_merged_pl wsPl
        CryptoVerification.BugInjection.MutantAtoms.cst8_off10Atom
        _ (by extract_loaded_ctx))
      (roData_of_merged_pl wsPl
        CryptoVerification.BugInjection.MutantAtoms.cst8_off68Atom
        _ (by extract_loaded_ctx))))))))))))))))

set_option maxHeartbeats 2000000 in
private theorem wsFullPlacement :
    LibsignalCliFullPlacement wsPl
      CryptoVerification.BugInjection.mutantCliBinStaticConfig.entryVaddr :=
  { mallocng := by constructor <;> decide }

private theorem wsFmtPlacement : CliRuntimeFmtPlacement wsPl := {}

private theorem wsSymsPlacement : CliStoresTraitSymPlacement wsPl := {}

private theorem wsTlsLayout :
    MuslRustTlsPhdrLayout 0x200040#64 9 mutantCliBinTlsVaddr mutantCliBinTlsIdx
      mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := {}

private theorem ws_nonProtocol_ok :
    wsLoadedPlus ⊢
      CliNonProtocolLoaded wsPl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := by
  have hcore : wsLoadedPlus ⊢
      LibsignalCliCoreLoaded wsPl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := by
    dsimp only [LibsignalCliCoreLoaded, RuntimeLoadedCtx, blockAppSigsCodeCtx,
      CliLoadedCtx, CryptoLoadedCtx]
    extract_loaded_ctx
  have hph : wsLoadedPlus ⊢ PanicHookLoadedCtx wsPl := by extract_loaded_ctx
  have hcr : wsLoadedPlus ⊢ CryptoFullLoadedCtx wsPl := by extract_loaded_ctx
  have hpro : wsLoadedPlus ⊢ ProtocolExtRoCtx wsPl :=
    protocolExtRoCtx_of_siblings wsFullPlacement.protocolFull.ext
      (by extract_loaded_ctx)
      (by dsimp only [ProtocolPrimaryMergedRoCtx]; extract_loaded_ctx)
  have hsp : wsLoadedPlus ⊢ SpqrFullLoadedCtx wsPl := by extract_loaded_ctx
  have hsro : wsLoadedPlus ⊢ SpqrExtRoCtx wsPl := by
    unfold SpqrExtRoCtx
    exact dup_entails
        (roData_of_merged_pl wsPl LibsignalBinary.Generated.Cli.cst32_off0Atom _ (by extract_loaded_ctx))
      (dup_entails
        (roData_of_merged_pl wsPl LibsignalBinary.Generated.Protocol.cst32_off100Atom _ (by extract_loaded_ctx))
      (dup_entails
        (roData_of_merged_pl wsPl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails
        (roData_of_merged_pl wsPl LibsignalBinary.Generated.Protocol.cst16_off170Atom _ (by extract_loaded_ctx))
      (dup_entails
        (roData_of_merged_pl wsPl LibsignalBinary.Generated.Cli.cst8_off10Atom _ (by extract_loaded_ctx))
      (dup_entails
        (roData_of_merged_pl wsPl LibsignalBinary.Generated.Cli.cst8_off68Atom _ (by extract_loaded_ctx))
      (dup_entails
        (roData_of_merged_pl wsPl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails
        (roData_of_merged_pl wsPl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails
        (roData_of_merged_pl wsPl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails
        (roData_of_merged_pl wsPl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails
        (roData_of_merged_pl wsPl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails
        (roData_of_merged_pl wsPl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails
        (roData_of_merged_pl wsPl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
        (roData_of_merged_pl wsPl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))))))))))))))
  have hw : wsLoadedPlus ⊢ WireLoadedCtx wsPl := by extract_loaded_ctx
  have hparse : wsLoadedPlus ⊢ CliParseLoadedCtx wsPl :=
    cliParseLoaded_of_primary (by extract_loaded_ctx)
      (roData_of_merged_pl wsPl LibsignalBinary.Generated.Cli.cst16_off20Atom
        LibsignalBinary.Generated.Cli.cst16_off30Atom (by extract_loaded_ctx))
  have hall : wsLoadedPlus ⊢ CliAllLoadedCtx wsPl :=
    cliAllLoaded_of_parts (by extract_loaded_ctx) (by extract_loaded_ctx) hparse
      (by extract_loaded_ctx) (by extract_loaded_ctx) (by extract_loaded_ctx)
      (by extract_loaded_ctx)
  have hextra : wsLoadedPlus ⊢ LibsignalCliExtraLoaded wsPl :=
    cliExtraLoaded_of_primary (by extract_loaded_ctx)
      (roData_of_merged_pl wsPl
        LibsignalBinary.Generated.Cli.libsignal_cli_handshake_str1_1_off0Atom
        LibsignalBinary.Generated.Protocol.str1_1_off4dAtom
        (by extract_loaded_ctx))
  unfold CliNonProtocolLoaded
  exact dup_entails hcore
    (dup_entails hph
      (dup_entails hcr
        (dup_entails hpro
          (dup_entails hsp
            (dup_entails hsro
              (dup_entails hw (dup_entails hall hextra)))))))

private theorem ws_dirPut_ok :
    wsLoadedPlus ⊢ LibsignalBinary.Proofs.Cli.StoresSpecs.CliStoresDirPutCtx wsPl := by
  extract_loaded_ctx

private theorem ws_prot_ok : ProtocolCoreSubCtxs wsPl wsLoadedPlus :=
  { core := by extract_loaded_ctx
    crypto := by extract_loaded_ctx
    codecsCore := by extract_loaded_ctx
    session := by extract_loaded_ctx
    allocDrop := by extract_loaded_ctx
    ratchetCore := by extract_loaded_ctx
    extra := by extract_loaded_ctx
    fmtPrimary := by extract_loaded_ctx }

private theorem ws_ratchet_pqxdh_ok :
    wsLoadedPlus ⊢ ProtocolRatchetPqxdhCtx wsPl := by
  extract_loaded_ctx

private theorem ws_ser_ok :
    wsLoadedPlus ⊢ ProtocolSessionSerializeCtx wsPl := by
  extract_loaded_ctx

private theorem ws_fmt_ok : wsLoadedPlus ⊢ CliRuntimeFmtCtx wsPl := by
  extract_loaded_ctx

private theorem ws_set_ok :
    wsLoadedPlus ⊢ ProtocolSetSessionStateCtx wsPl := by
  extract_loaded_ctx

private theorem ws_find_ok :
    wsLoadedPlus ⊢ ProtocolFindRecvChainCtx wsPl :=
  Entails.trans
    (by extract_loaded_ctx :
      wsLoadedPlus ⊢
        LibsignalBinary.Proofs.Protocol.RatchetCoreCtx.ProtocolFindRecvChainCleanCtx
          wsPl)
    LibsignalBinary.Proofs.Protocol.RatchetCoreCtx.protocolFindRecvChainCleanCtx_to_findRecvChain

private theorem ws_roLoc_ok :
    wsLoadedPlus ⊢
      LibsignalBinary.Proofs.Protocol.DoubleRatchet2i.ProtocolRatchetPanicLocRoCtx
        wsPl := by
  extract_loaded_ctx

private theorem ws_codecs_ok :
    wsLoadedPlus ⊢ ProtocolCodecsCtx wsPl := by
  extract_loaded_ctx

private theorem ws_canon_ok :
    wsLoadedPlus ⊢ ProtocolPqxdhCanonCtx wsPl := by
  extract_loaded_ctx

private theorem ws_tf_ok :
    wsLoadedPlus ⊢ EdwardsTorsionFreeCtx wsPl := by
  extract_loaded_ctx

private theorem ws_vt_slot (vtAtom : AtomSep.ObjLink.ObjDataAtom)
    (off : Nat) (sym : String)
    (hok : AtomSep.ObjLink.checkRODataRelocs vtAtom = true := by decide)
    (hrel : AtomSep.ObjLink.relocSiteAt vtAtom.relocs off =
      some { offset := off, kind := .abs64, target := .sym sym false, addend := 0 } := by rfl) :
    RODataAtomLoaded vtAtom wsPl ⊢
      AtomSep.ptsToU64 (wsPl.atomAddr vtAtom.id + BitVec.ofNat 64 off)
        .discarded (wsPl.symAddr sym) := by
  have h := AtomSep.ObjLink.roDataAtomLoaded_extract_abs64 vtAtom wsPl off
    (.sym sym false) 0 hok hrel
  simpa [AtomSep.ObjLink.LinkPlacement.resolveTarget,
    AtomSep.ObjLink.LinkPlacement.targetBase] using h

private theorem ws_vtables_ok :
    wsLoadedPlus ⊢
      LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.StoresTraitVtablesLoaded
        wsPl := by
  open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout in
  have h34 : wsLoadedPlus ⊢ RODataAtomLoaded sessionStoreVtAtom wsPl := by
    extract_loaded_ctx
  open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout in
  have h35 : wsLoadedPlus ⊢ RODataAtomLoaded identityStoreVtAtom wsPl := by
    extract_loaded_ctx
  open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout in
  have h36 : wsLoadedPlus ⊢ RODataAtomLoaded preKeyStoreVtAtom wsPl := by
    extract_loaded_ctx
  open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout in
  have h37 : wsLoadedPlus ⊢ RODataAtomLoaded signedPreKeyStoreVtAtom wsPl := by
    extract_loaded_ctx
  open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout in
  have h38 : wsLoadedPlus ⊢ RODataAtomLoaded kyberPreKeyStoreVtAtom wsPl := by
    extract_loaded_ctx
  open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout in
  unfold StoresTraitVtablesLoaded
  exact AtomSep.pure_sepConj_intro_left (by decide)
    (dup_entails (Entails.trans h34 (ws_vt_slot sessionStoreVtAtom 0x18 loadSessionSym))
    (dup_entails (Entails.trans h34 (ws_vt_slot sessionStoreVtAtom 0x20 storeSessionSym))
    (dup_entails (Entails.trans h35 (ws_vt_slot identityStoreVtAtom 0x18 getIdentityKeyPairSym))
    (dup_entails (Entails.trans h35 (ws_vt_slot identityStoreVtAtom 0x20 getLocalRegistrationIdSym))
    (dup_entails (Entails.trans h35 (ws_vt_slot identityStoreVtAtom 0x28 saveIdentitySym))
    (dup_entails (Entails.trans h35 (ws_vt_slot identityStoreVtAtom 0x30 isTrustedIdentitySym))
    (dup_entails (Entails.trans h35 (ws_vt_slot identityStoreVtAtom 0x38 getIdentitySym))
    (dup_entails (Entails.trans h36 (ws_vt_slot preKeyStoreVtAtom 0x18 getPreKeySym))
    (dup_entails (Entails.trans h36 (ws_vt_slot preKeyStoreVtAtom 0x28 removePreKeySym))
    (dup_entails (Entails.trans h37 (ws_vt_slot signedPreKeyStoreVtAtom 0x18 getSignedPreKeySym))
    (dup_entails (Entails.trans h38 (ws_vt_slot kyberPreKeyStoreVtAtom 0x18 getKyberPreKeySym))
      (Entails.trans h38 (ws_vt_slot kyberPreKeyStoreVtAtom 0x28 markKyberPreKeyUsedSym)))))))))))))

private abbrev wsMdpMutAtom : AtomSep.ObjLink.CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management22message_decrypt_prekeyNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1oAtom

private theorem ws_subAtoms_chunk_merge (n : Nat) (l : List (Nat × AtomSep.ObjLink.CodeAtom))
    (f : Nat × AtomSep.ObjLink.CodeAtom → Bool)
    (h1 : (l.take n).all f = true) (h2 : (l.drop n).all f = true) :
    l.all f = true := by
  rw [← List.take_append_drop n l, List.all_append, h1, h2]; rfl

private theorem ws_mdp_wins_ok_0 :
    BugInjection.Proofs.Computational.Tier1a.SubAtomTransfer.subAtomWindowChecksOk
      wsMdpMutAtom wsPl wsPl messageDecryptPrekeyClosureAtom.id (wsMdpWins.take 5) = true := by
  decide +kernel

private theorem ws_mdp_wins_ok_1 :
    BugInjection.Proofs.Computational.Tier1a.SubAtomTransfer.subAtomWindowChecksOk
      wsMdpMutAtom wsPl wsPl messageDecryptPrekeyClosureAtom.id ((wsMdpWins.drop 5).take 5) = true := by
  decide +kernel

private theorem ws_mdp_wins_ok_2 :
    BugInjection.Proofs.Computational.Tier1a.SubAtomTransfer.subAtomWindowChecksOk
      wsMdpMutAtom wsPl wsPl messageDecryptPrekeyClosureAtom.id ((wsMdpWins.drop 10).take 5) = true := by
  decide +kernel

private theorem ws_mdp_wins_ok_3 :
    BugInjection.Proofs.Computational.Tier1a.SubAtomTransfer.subAtomWindowChecksOk
      wsMdpMutAtom wsPl wsPl messageDecryptPrekeyClosureAtom.id ((wsMdpWins.drop 15).take 5) = true := by
  decide +kernel

private theorem ws_mdp_wins_ok_4 :
    BugInjection.Proofs.Computational.Tier1a.SubAtomTransfer.subAtomWindowChecksOk
      wsMdpMutAtom wsPl wsPl messageDecryptPrekeyClosureAtom.id ((wsMdpWins.drop 20).take 5) = true := by
  decide +kernel

private theorem ws_mdp_wins_ok_5 :
    BugInjection.Proofs.Computational.Tier1a.SubAtomTransfer.subAtomWindowChecksOk
      wsMdpMutAtom wsPl wsPl messageDecryptPrekeyClosureAtom.id ((wsMdpWins.drop 25).take 5) = true := by
  decide +kernel

private theorem ws_mdp_wins_ok_6 :
    BugInjection.Proofs.Computational.Tier1a.SubAtomTransfer.subAtomWindowChecksOk
      wsMdpMutAtom wsPl wsPl messageDecryptPrekeyClosureAtom.id ((wsMdpWins.drop 30).take 5) = true := by
  decide +kernel

private theorem ws_mdp_wins_ok_7 :
    BugInjection.Proofs.Computational.Tier1a.SubAtomTransfer.subAtomWindowChecksOk
      wsMdpMutAtom wsPl wsPl messageDecryptPrekeyClosureAtom.id ((wsMdpWins.drop 35).take 5) = true := by
  decide +kernel

private theorem ws_mdp_wins_ok_8 :
    BugInjection.Proofs.Computational.Tier1a.SubAtomTransfer.subAtomWindowChecksOk
      wsMdpMutAtom wsPl wsPl messageDecryptPrekeyClosureAtom.id (wsMdpWins.drop 40) = true := by
  decide +kernel

private theorem ws_mdp_wins_all_ok :
    BugInjection.Proofs.Computational.Tier1a.SubAtomTransfer.subAtomWindowChecksOk
      wsMdpMutAtom wsPl wsPl messageDecryptPrekeyClosureAtom.id wsMdpWins = true := by
  unfold BugInjection.Proofs.Computational.Tier1a.SubAtomTransfer.subAtomWindowChecksOk at *
  refine ws_subAtoms_chunk_merge 5 _ _ ws_mdp_wins_ok_0 ?_
  refine ws_subAtoms_chunk_merge 5 _ _ ws_mdp_wins_ok_1 ?_
  rw [List.drop_drop]
  refine ws_subAtoms_chunk_merge 5 _ _ ws_mdp_wins_ok_2 ?_
  rw [List.drop_drop]
  refine ws_subAtoms_chunk_merge 5 _ _ ws_mdp_wins_ok_3 ?_
  rw [List.drop_drop]
  refine ws_subAtoms_chunk_merge 5 _ _ ws_mdp_wins_ok_4 ?_
  rw [List.drop_drop]
  refine ws_subAtoms_chunk_merge 5 _ _ ws_mdp_wins_ok_5 ?_
  rw [List.drop_drop]
  refine ws_subAtoms_chunk_merge 5 _ _ ws_mdp_wins_ok_6 ?_
  rw [List.drop_drop]
  refine ws_subAtoms_chunk_merge 5 _ _ ws_mdp_wins_ok_7 ?_
  rw [List.drop_drop]
  exact ws_mdp_wins_ok_8

set_option maxHeartbeats 2000000 in
private theorem ws_dec_loaded_ok :
    (wsLoadedPlus ∗
      LibsignalBinary.Proofs.Protocol.DefsSpecsWire.MaxLogOffCtx wsPl) ⊢
      WeakStateDecryptLoadedCtx wsPl := by
  have hmdp : wsLoadedPlus ⊢
      subAtomsLoaded wsPl messageDecryptPrekeyClosureAtom.id wsMdpWins :=
    Entails.trans
      (by extract_loaded_ctx :
        wsLoadedPlus ⊢
          CodeAtomLoaded wsMdpMutAtom wsPl)
      (codeAtomLoaded_subAtoms_transfer (by decide) ws_mdp_wins_all_ok)
  have hmut18 : wsLoadedPlus ⊢
      RODataAtomLoaded CryptoVerification.BugInjection.MutantAtoms.cst8_off18Atom wsPl := by
    extract_loaded_ctx
  have hcst18 : wsLoadedPlus ⊢ WeakStateCst8Off18Ctx wsPl := by
    refine Entails.trans hmut18 ?_
    refine Entails.trans
      (AtomSep.ObjLink.roDataAtomLoaded_noRelocs rfl rfl) ?_
    have haddr :
        wsPl.atomAddr CryptoVerification.BugInjection.MutantAtoms.cst8_off18Atom.id =
        wsPl.atomAddr LibsignalBinary.Generated.Cli.cst8_off18Atom.id := by
      decide
    unfold WeakStateCst8Off18Ctx
    refine Entails.trans ?_
      (AtomSep.sepExists_intro _
        CryptoVerification.BugInjection.MutantAtoms.cst8_off18Atom.bytes)
    refine AtomSep.pure_sepConj_intro_left (by decide) ?_
    rw [haddr]
    exact Entails.rfl
  have hmid : wsLoadedPlus ⊢
      (CodeAtomLoaded handshakeDecryptPrekeyAtom wsPl ∗
       CodeAtomLoaded dropGlueProcessPrekeyImplAtom wsPl ∗
       CodeAtomLoaded handshakeDropGlueSessionStructureAtom wsPl ∗
       CodeAtomLoaded handshakeDropGlueChainAtom wsPl ∗
       CodeAtomLoaded handshakeDropGlueSpeAtom wsPl ∗
       RODataAtomLoaded handshakeDropGlueSpeJtAtom wsPl ∗
       CodeAtomLoaded handshakeChainCloneAtom wsPl ∗
       CodeAtomLoaded tryDecryptWithStateAtom wsPl ∗
       CodeAtomLoaded tryDecryptFromRecordClosureAtom wsPl ∗
       CodeAtomLoaded handshakeDecodeVarintAtom wsPl ∗
       CodeAtomLoaded handshakeBytesMergeAtom wsPl ∗
       CodeAtomLoaded handshakeDoReserveAtom wsPl ∗
       CodeAtomLoaded handshakeFinishGrowAtom wsPl ∗
       CodeAtomLoaded handshakeMessageMergeChainAtom wsPl ∗
       RODataAtomLoaded messageDecryptPrekeyJtAtom wsPl ∗
       RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_1Atom wsPl ∗
       RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_5Atom wsPl ∗
       RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_17Atom wsPl ∗
       RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_89Atom wsPl ∗
       RODataAtomLoaded LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off0Atom wsPl ∗
       RODataAtomLoaded LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off10Atom wsPl ∗
       RODataAtomLoaded LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom wsPl ∗
       RODataAtomLoaded LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off30Atom wsPl ∗
       RODataAtomLoaded LibsignalBinary.Generated.Cli.cst8_off10Atom wsPl) := by
    extract_loaded_ctx
  have hprekey : wsLoadedPlus ⊢ WeakStateDecryptPrekeyCtx wsPl := by
    unfold WeakStateDecryptPrekeyCtx
    exact Entails.trans (dup_entails hmid (dup_entails hmdp hcst18)) (by sep_perm)
  have htd : wsLoadedPlus ⊢ TryDecryptLoadedCtx wsPl := by
    unfold TryDecryptLoadedCtx; extract_loaded_ctx
  have hbase : wsLoadedPlus ⊢
      (WeakStateDecryptPrekeyCtx wsPl ∗
       TryDecryptLoadedCtx wsPl ∗
       LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.StoresTraitVtablesLoaded wsPl) :=
    dup_entails hprekey (dup_entails htd ws_vtables_ok)
  unfold WeakStateDecryptLoadedCtx
  exact Entails.trans (AtomSep.sepConj_mono_left _ hbase) (by sep_perm)

private theorem ws_writable_ok :
    wsReboundWritableInit ⊢ LibsignalCliStaticWritable wsPl := by
  dsimp only [LibsignalCliStaticWritable, MuslRustWritableInit,
    LibsignalCliRustStdWritable, PanicHookWritableInit, CryptoWritableInit,
    SpqrWritableInit, CliWritableInit]
  rw [bssData_eq_of_merged
    VerifiedLibraries.RustStd.std_fs_env_io_rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom
    LibsignalBinary.Generated.PanicHook.rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom]
  · extract_writable_init
  · decide

public section

/-- **Computational disproof for `Historical/WeakState`:** the real compiled
`libsignal-cli` mutant ELF (`message_decrypt_prekey` falls back to older
archived sessions after fresh-session decryption fails) accepts
`bobStSkipped + splicedMsgWeak` (`exit 0`), whereas clean `libsignal-cli`
rejects (`exit 1`), refuting `CliPqxdhBinaryCorrect mutantCliElfBytes`. -/
theorem disproof_proof :
    BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes := by
  obtain ⟨elf, hparse, hwf, hentry, hphdr, hphent, hphnum, hbrk⟩ :=
    wsHdr_parse_ok
  have hrt : RuntimeSatisfiesModule wsPl :=
    LibsignalBinary.Proofs.Runtime.Top.runtime_satisfies
      wsFullPlacement.runtime
  have hwire : WireSatisfiesModule wsPl :=
    LibsignalBinary.Proofs.Wire.Top.wire_satisfies wsFullPlacement.wire
  obtain ⟨hpre, out, fs, heval⟩ := ws_prekey_bridge
  have hcarve : ∀ s0 : State,
      elf.loadState (CryptoVerification.SignalSession.cliProcessInputs
        (CryptoVerification.SignalSession.pqRecvInputs
          CryptoVerification.SignalSession.realPEParams bobStSkipped
          (CryptoVerification.E2E.wirePrekey :: splicedMsgWeak.bytes)
          recvCoinsWeak)) = .ok s0 →
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
        |==> (wsLoadedPlus ∗ wsReboundWritableInit) := fun s0 hload =>
    Entails.trans (ws_carve_static hparse hload)
      (AtomSep.bupd_mono (by
        rw [wsRawLoadedCtx_eq, wsRawWritableInit_eq]
        exact AtomSep.sepConj_mono wsRebound_to_plus Entails.rfl))
  obtain ⟨_, hrun⟩ :=
    cli_ws_recv_prekey_runsTo wsFullPlacement wsFmtPlacement wsSymsPlacement
      (by decide) wsTlsLayout hrt hwire hwf hentry hphdr hphent hphnum hbrk
      bobStSkipped rfl bobStSkipped_inSpecDomain splicedMsgWeak.bytes
      recvCoinsWeak hpre hcarve ws_nonProtocol_ok ws_dirPut_ok ws_prot_ok ws_ser_ok
      ws_fmt_ok ws_ratchet_pqxdh_ok ws_set_ok ws_find_ok ws_roLoc_ok
      ws_codecs_ok ws_canon_ok ws_tf_ok ws_dec_loaded_ok ws_writable_ok
  rw [heval] at hrun
  exact refute_splicedMsgWeak_accept hparse hrun

end

end BugInjection.Proofs.Computational.Historical.WeakState
