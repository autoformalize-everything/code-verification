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
import LibsignalBinary.Proofs.Protocol.CodecsCoreCtx
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg3
import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx
import LibsignalBinary.Proofs.Protocol.Placement2
import LibsignalBinary.Proofs.Protocol.PlacementExtra
import LibsignalBinary.Proofs.Spqr.BundleLoadedCtx
import LibsignalBinary.Proofs.Cli.Base
import LibsignalBinary.Proofs.Cli.ExtDepsPlacement
import LibsignalBinary.Proofs.Cli.LinkExtProtocol
import LibsignalBinary.Proofs.Cli.LinkExtProtocol1
import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv
import LibsignalBinary.Proofs.Cli.MainExecStartup2
import LibsignalBinary.Proofs.Cli.ParseDefs
import LibsignalBinary.Proofs.Cli.SpqrSendPlacement
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.StoresSpecs
import BugInjection.Proofs.Computational.Tier1b.MutantStartup
import BugInjection.Proofs.Computational.Tier1a.MutantCarveHelpers
import BugInjection.Proofs.Computational.Tier1a.OtrMutSendDriver
import BugInjection.Proofs.Computational.Tier1a.SendMutPure
import BugInjection.Proofs.Computational.Tier1a.Witnesses
import BugInjection.Proofs.Computational.Tier1a.WrongSenderNewDecomp

/-!
# Computational Disproof Carrier for `Historical/WrongSenderUks`

Proves `BinaryRefinementRefuted mutantCliElfBytes` (`¬ CliPqxdhBinaryCorrect`)
directly against the real compiled `Historical/WrongSenderUks` `libsignal-cli`
AArch64 ELF:
1. Static ELF64 carving & `wsPl` placement rebinding over `mutantCliElfBytes`.
2. Direct-ELF `send` execution of `aliceSt0` (`helloBobBytes`, `sendCoins0`) via
   `OtrMutSendDriver.cli_mutant_send_otrMut_aliceSt0_runsTo`,
   `OtrMutSendDriver.cli_wrongSender_mut_ext_deps`, and
   `OtrMutSendDriver.otrMut_panic_of_sendPre`.
3. Certified wire divergence (`SendMutPure.wrongSender_aliceSt0_send_ne_clean`)
   and refutation (`Witnesses.refute_aliceSt0_send_ne_wire`).
-/

set_option autoImplicit false
set_option maxRecDepth 4000000
set_option linter.unusedTactic false

namespace BugInjection.Proofs.Computational.Historical.WrongSenderUks

open Arm64
open Arm64.Process (ElfImage ProcessInputs STACK_BASE_MIN)
open AtomSep (SepProp SepPersistent Entails memPool CodeAtomLoaded)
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
  LibsignalCliStaticWritable MuslRustWritableInit cliAllLoadedCtx_to_spqrSend
)
open LibsignalBinary.Proofs.Runtime.Spec (
  RuntimeLoadedCtx RuntimeSatisfiesModule
)
open LibsignalBinary.Proofs.Runtime.PanicHookSpec (
  PanicHookLoadedCtx PanicHookWritableInit
)
open LibsignalBinary.Proofs.Wire.Spec (WireLoadedCtx WireSatisfiesModule)
open LibsignalBinary.Proofs.Crypto.Spec (CryptoLoadedCtx CryptoWritableInit)
open LibsignalBinary.Proofs.Crypto.BundleSpec (CryptoFullLoadedCtx)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg3 (computeMacAtom)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  ProtocolChainKeyMsgKeysCtx ProtocolChainKeyNextCtx ProtocolFindRecvChainCleanCtx
  ProtocolFindRecvChainCtx ProtocolHandshakeKeysDeriveCtx
  ProtocolInitBobSessionCtx ProtocolMkgGenCtx ProtocolPqxdhAcceptCtx
  ProtocolRootKeyCreateChainCtx ProtocolSessionSerializeCtx
  protocolFindRecvChainCleanCtx_to_findRecvChain
)
open LibsignalBinary.Proofs.Protocol.BundleLoadedCtx (
  ProtocolExtRoCtx protocolExtRoCtx_of_siblings
)
open LibsignalBinary.Proofs.Protocol.Placement2 (ProtocolPrimaryMergedRoCtx)
open LibsignalBinary.Proofs.Spqr.Spec (SpqrWritableInit)
open LibsignalBinary.Proofs.Spqr.BundleLoadedCtx (
  SpqrFullLoadedCtx SpqrExtRoCtx
)
open LibsignalBinary.Proofs.Cli.Base (CliLoadedCtx CliWritableInit)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.ParseDefs (CliParseLoadedCtx)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (CliSpqrSendLoadedCtx)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol (ProtocolCoreSubCtxs)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (
  CliRuntimeFmtCtx CliRuntimeFmtPlacement
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (
  CliNonProtocolLoaded cliPanicLocContracts_of_nonProtocol
)
open LibsignalBinary.Proofs.Cli.MainExecStartup2 (CliMainStartupCtx)
open BugInjection.Proofs.Computational.Tier1b.MutantStartup (
  codeAtomLoaded_transfer
)
open BugInjection.Proofs.Computational.Tier1a.MutantCarveHelpers (
  MutantLoadedPlus aliasWithExtra bssData_eq_of_merged cliAllLoaded_of_parts
  cliExtraLoaded_of_primary cliParseLoaded_of_primary codeAtomLoaded_transfer_fast
  dup_entails mutantLoaded_to_plus rebindPlWith roData_of_merged_pl
)
open BugInjection.Proofs.Computational.Tier1a.OtrMutSendDriver (
  cli_mutant_send_otrMut_aliceSt0_runsTo cli_wrongSender_mut_ext_deps
  ctext_length_ne_zero otrMut_panic_of_sendPre wrongSender_smNew_len_le
)
open BugInjection.Proofs.Computational.Tier1a.SendMutPure (
  aliceOtr0_spqr_msg_ne_nil aliceSendAddrs0_isSome wrongSenderOtrOps
  wrongSender_aliceSt0_send_ne_clean
)
open BugInjection.Proofs.Computational.Tier1a.Witnesses (
  refute_aliceSt0_send_ne_wire
)
open BugInjection.Proofs.Computational.Tier1a.WrongSenderNewDecomp (
  wrongSenderNewAtom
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
  [ (LibsignalBinary.Generated.Protocol.rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage3newAtomId,
     CryptoVerification.BugInjection.MutantAtoms.rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage3newAtomId),
    (wrongSenderNewAtom.id,
     CryptoVerification.BugInjection.MutantAtoms.rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage3newAtomId),
    (LibsignalBinary.Generated.Protocol.rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage11compute_macAtomId,
     CryptoVerification.BugInjection.MutantAtoms.rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage11compute_macAtomId),
    (LibsignalBinary.Generated.Protocol.rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage25verify_mac_with_addressesAtomId,
     CryptoVerification.BugInjection.MutantAtoms.rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage25verify_mac_with_addressesAtomId),
    (LibsignalBinary.Generated.Protocol.rNvXs3_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_13SignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtomId,
     CryptoVerification.BugInjection.MutantAtoms.rNvXs3_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_13SignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtomId),
    (LibsignalBinary.Generated.Protocol.rNvMs3_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB5_19PreKeySignalMessage3newAtomId,
     CryptoVerification.BugInjection.MutantAtoms.rNvMs3_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB5_19PreKeySignalMessage3newAtomId),
    (LibsignalBinary.Generated.Protocol.rNvXsc_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_19PreKeySignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtomId,
     CryptoVerification.BugInjection.MutantAtoms.rNvXsc_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_19PreKeySignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtomId),
    (LibsignalBinary.Generated.Protocol.rINvNtCsgkHwHkA7nyL_3log13_private_api8log_implNtB2_12GlobalLoggerECsaH01afIOROt_18libsignal_protocolAtomId,
     CryptoVerification.BugInjection.MutantAtoms.rINvNtCsgkHwHkA7nyL_3log13_private_api8log_implNtB2_12GlobalLoggerECsaH01afIOROt_18libsignal_protocolAtomId),
    (LibsignalBinary.Generated.Protocol.rNvXs1g_NtCs2kXltWtc1W_4core3fmtRjNtB6_5Debug3fmtCsaH01afIOROt_18libsignal_protocolAtomId,
     CryptoVerification.BugInjection.MutantAtoms.rNvXs1g_NtCs2kXltWtc1W_4core3fmtRjNtB6_5Debug3fmtCsaH01afIOROt_18libsignal_protocolAtomId),
    (LibsignalBinary.Generated.Protocol.rNvXsr_NtCslxaXlBbp2xk_5prost5errorNtB5_11EncodeErrorNtNtCs2kXltWtc1W_4core3fmt5Debug3fmtAtomId,
     CryptoVerification.BugInjection.MutantAtoms.rNvXsr_NtCslxaXlBbp2xk_5prost5errorNtB5_11EncodeErrorNtNtCs2kXltWtc1W_4core3fmt5Debug3fmtAtomId),
    (LibsignalBinary.Generated.Protocol.cst16_off3c0AtomId,
     CryptoVerification.BugInjection.MutantAtoms.cst16_off3c0AtomId),
    (LibsignalBinary.Generated.Protocol.cst16_off3d0AtomId,
     CryptoVerification.BugInjection.MutantAtoms.cst16_off3d0AtomId),
    (LibsignalBinary.Generated.Protocol.cst8_off148AtomId,
     CryptoVerification.BugInjection.MutantAtoms.cst8_off148AtomId),
    (LibsignalBinary.Generated.Protocol.cst8_off90AtomId,
     CryptoVerification.BugInjection.MutantAtoms.cst8_off90AtomId),
    (LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_250AtomId,
     CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_250AtomId),
    (LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_326AtomId,
     CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_326AtomId),
    (LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_327AtomId,
     CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_327AtomId),
    (LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_328AtomId,
     CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_328AtomId),
    (LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_350AtomId,
     CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_350AtomId),
    (LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_363AtomId,
     CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_363AtomId),
    (LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_364AtomId,
     CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_364AtomId),
    (LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_366AtomId,
     CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_366AtomId),
    (LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_368AtomId,
     CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_368AtomId),
    (LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_369AtomId,
     CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_369AtomId),
    (LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_371AtomId,
     CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_371AtomId),
    (LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_372AtomId,
     CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_372AtomId),
    (LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_510AtomId,
     CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_510AtomId),
    (LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_559AtomId,
     CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_559AtomId),
    (LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_649AtomId,
     CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_649AtomId),
    (LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_715AtomId,
     CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_715AtomId),
    (LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_716AtomId,
     CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_716AtomId),
    (LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_718AtomId,
     CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_718AtomId),
    (LibsignalBinary.Generated.Protocol.str1_1_off122eAtomId,
     CryptoVerification.BugInjection.MutantAtoms.str1_1_off122eAtomId),
    (LibsignalBinary.Generated.Protocol.str1_1_off8b5AtomId,
     CryptoVerification.BugInjection.MutantAtoms.str1_1_off8b5AtomId),
    (LibsignalBinary.Generated.Protocol.str1_1_off962AtomId,
     CryptoVerification.BugInjection.MutantAtoms.str1_1_off962AtomId),
    (LibsignalBinary.Generated.Protocol.str1_1_off98cAtomId,
     CryptoVerification.BugInjection.MutantAtoms.str1_1_off98cAtomId) ]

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
    LibsignalBinary.Generated.Protocol.rNvXs3_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_13SignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom
    wsPl ∗
  CodeAtomLoaded
    LibsignalBinary.Generated.Protocol.rNvMs3_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB5_19PreKeySignalMessage3newAtom
    wsPl ∗
  CodeAtomLoaded
    LibsignalBinary.Generated.Protocol.rNvXsc_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_19PreKeySignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom
    wsPl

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
              CryptoVerification.BugInjection.MutantAtoms.rNvXs3_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_13SignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom
              wsPl)
        (codeAtomLoaded_transfer_fast (Eq.refl true)))
    (dup_entails
      (Entails.trans
        (by extract_loaded_ctx :
          wsReboundLoadedCtx ⊢
            CodeAtomLoaded
              CryptoVerification.BugInjection.MutantAtoms.rNvMs3_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB5_19PreKeySignalMessage3newAtom
              wsPl)
        (codeAtomLoaded_transfer_fast (Eq.refl true)))
      (Entails.trans
        (by extract_loaded_ctx :
          wsReboundLoadedCtx ⊢
            CodeAtomLoaded
              CryptoVerification.BugInjection.MutantAtoms.rNvXsc_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_19PreKeySignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom
              wsPl)
        (codeAtomLoaded_transfer_fast (Eq.refl true)))))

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
    exact dup_entails (roData_of_merged_pl wsPl LibsignalBinary.Generated.Cli.cst32_off0Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl wsPl LibsignalBinary.Generated.Protocol.cst32_off100Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl wsPl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl wsPl LibsignalBinary.Generated.Protocol.cst16_off170Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl wsPl LibsignalBinary.Generated.Cli.cst8_off10Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl wsPl LibsignalBinary.Generated.Cli.cst8_off68Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl wsPl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl wsPl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl wsPl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl wsPl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl wsPl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl wsPl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl wsPl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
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

private theorem ws_hrm_ok : wsLoadedPlus ⊢ CliHrmLoadedCtx wsPl := by
  extract_loaded_ctx

private theorem ws_ser_ok : wsLoadedPlus ⊢ ProtocolSessionSerializeCtx wsPl := by
  extract_loaded_ctx

private theorem ws_fmt_ok : wsLoadedPlus ⊢ CliRuntimeFmtCtx wsPl := by
  extract_loaded_ctx

private theorem ws_derive_ok :
    wsLoadedPlus ⊢ ProtocolHandshakeKeysDeriveCtx wsPl := by
  extract_loaded_ctx

private theorem ws_pqxdh_ok : wsLoadedPlus ⊢ ProtocolPqxdhAcceptCtx wsPl := by
  extract_loaded_ctx

private theorem ws_bob_ok : wsLoadedPlus ⊢ ProtocolInitBobSessionCtx wsPl := by
  extract_loaded_ctx

private theorem ws_rc_ok : wsLoadedPlus ⊢ ProtocolRootKeyCreateChainCtx wsPl := by
  extract_loaded_ctx

private theorem ws_find_ok : wsLoadedPlus ⊢ ProtocolFindRecvChainCtx wsPl :=
  Entails.trans
    (by extract_loaded_ctx :
      wsLoadedPlus ⊢ ProtocolFindRecvChainCleanCtx wsPl)
    protocolFindRecvChainCleanCtx_to_findRecvChain

private theorem ws_ck_mk_ok : wsLoadedPlus ⊢ ProtocolChainKeyMsgKeysCtx wsPl := by
  extract_loaded_ctx

private theorem ws_mkg_ok : wsLoadedPlus ⊢ ProtocolMkgGenCtx wsPl := by
  extract_loaded_ctx

private theorem ws_ck_nx_ok : wsLoadedPlus ⊢ ProtocolChainKeyNextCtx wsPl := by
  extract_loaded_ctx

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

private theorem ws_smNew_loaded :
    wsLoadedPlus ⊢ CodeAtomLoaded wrongSenderNewAtom wsPl :=
  Entails.trans
    (by extract_loaded_ctx :
      wsLoadedPlus ⊢
        CodeAtomLoaded
          CryptoVerification.BugInjection.MutantAtoms.rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage3newAtom
          wsPl)
    (codeAtomLoaded_transfer_fast (Eq.refl true))

private theorem ws_mac_loaded :
    wsLoadedPlus ⊢ CodeAtomLoaded computeMacAtom wsPl :=
  Entails.trans
    (by extract_loaded_ctx :
      wsLoadedPlus ⊢
        CodeAtomLoaded
          CryptoVerification.BugInjection.MutantAtoms.rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage11compute_macAtom
          wsPl)
    (codeAtomLoaded_transfer_fast (Eq.refl true))

public section

/-- **Computational disproof for `Historical/WrongSenderUks`:** the real
compiled `libsignal-cli` mutant ELF (`SignalMessage::new` omits the sender
address from field 6 / MAC input) refutes byte-exact Lemma-4 refinement
`CliPqxdhBinaryCorrect mutantCliElfBytes`. -/
theorem disproof_proof :
    BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes := by
  obtain ⟨elf, hparse, hwf, hentry, hphdr, hphent, hphnum, hbrk⟩ :=
    wsHdr_parse_ok
  have hrt : RuntimeSatisfiesModule wsPl :=
    LibsignalBinary.Proofs.Runtime.Top.runtime_satisfies
      wsFullPlacement.runtime
  have hwire : WireSatisfiesModule wsPl :=
    LibsignalBinary.Proofs.Wire.Top.wire_satisfies wsFullPlacement.wire
  have hcarve : ∀ s0 : State,
      elf.loadState (CryptoVerification.SignalSession.cliProcessInputs
        (CryptoVerification.SignalSession.pqSendInputs
          CryptoVerification.SignalSession.realPEParams
          BugInjection.Proofs.Computational.Tier1a.Witnesses.aliceSt0
          BugInjection.Proofs.Computational.Tier1a.Witnesses.helloBobBytes
          BugInjection.Proofs.Computational.Tier1a.Witnesses.sendCoins0)) =
        .ok s0 →
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
        |==> (wsLoadedPlus ∗ wsReboundWritableInit) := fun s0 hload =>
    Entails.trans (ws_carve_static hparse hload)
      (AtomSep.bupd_mono (by
        rw [wsRawLoadedCtx_eq, wsRawWritableInit_eq]
        exact AtomSep.sepConj_mono wsRebound_to_plus Entails.rfl))
  obtain ⟨smMut, _, _, _, heval, _, hrun⟩ :=
    cli_mutant_send_otrMut_aliceSt0_runsTo
      wsFullPlacement wsFmtPlacement wsSymsPlacement (by decide)
      wsTlsLayout hrt hwire hwf hentry hphdr hphent hphnum hbrk
      (wrongSenderOtrOps CryptoVerification.SignalSession.realCrypto.F)
      (fun _ _ _ _ _ _ _ _ _ _ => rfl)
      wrongSender_smNew_len_le
      (fun _ _ hsp =>
        ⟨ctext_length_ne_zero _ _ _, aliceOtr0_spqr_msg_ne_nil hsp,
          aliceSendAddrs0_isSome⟩)
      hcarve ws_nonProtocol_ok ws_dirPut_ok ws_hrm_ok ws_prot_ok ws_ser_ok ws_fmt_ok
      ws_derive_ok ws_pqxdh_ok ws_bob_ok ws_rc_ok ws_find_ok ws_writable_ok
      (fun s0 _ γ lseFlag featWord _ => by
        dsimp only
        let inp := CryptoVerification.SignalSession.pqSendInputs
          CryptoVerification.SignalSession.realPEParams
          BugInjection.Proofs.Computational.Tier1a.Witnesses.aliceSt0
          BugInjection.Proofs.Computational.Tier1a.Witnesses.helloBobBytes
          BugInjection.Proofs.Computational.Tier1a.Witnesses.sendCoins0
        let pops := BugInjection.Proofs.Computational.Tier1a.OtrMutSendDriver.otrMutProtocolOps
        let sops := BugInjection.Proofs.Computational.Tier1a.OtrMutSendDriver.otrMutStoresSpqrOps
          (wrongSenderOtrOps CryptoVerification.SignalSession.realCrypto.F)
        let hops := BugInjection.Proofs.Computational.Tier1a.SingleCallExec.sendOnlyHrmOps
          pops sops (LibsignalBinary.Proofs.Cli.MainDeps.hrmStackMax pops sops)
        let o := LibsignalBinary.Proofs.Cli.MainBridge8.cliExecEval
          (LibsignalBinary.Proofs.Cli.MainRunDefs.cliRunEval hops)
          (.send (CryptoVerification.SignalSession.partyAddress .B))
          (Arm64.Process.initFsState (CryptoVerification.SignalSession.cliProcessInputs inp))
          BugInjection.Proofs.Computational.Tier1a.Witnesses.sendCoins0.toList
          BugInjection.Proofs.Computational.Tier1a.Witnesses.helloBobBytes
        let tp := VerifiedLibraries.MuslRust.Pure.copyTlsTp8
          (wsPl.atomAddr VerifiedLibraries.MuslRust.builtin_tlsAtom.id)
        let m := LibsignalBinary.Proofs.Cli.MainExecStartup.cliMkMallocngGib2
          (LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv.cliStartupPlacement_of_full
            wsFullPlacement) s0.sp inp (· = o) 0x200040#64 9 γ
        let mainCtx := CliMainStartupCtx m (wsLoadedPlus ∗ AtomSep.emp) s0.sp inp
          0x200040#64 CryptoVerification.BugInjection.mutantCliBinStaticConfig.entryVaddr
          tp 9 lseFlag featWord
        have hproj : ∀ {P : SepProp}, wsLoadedPlus ⊢ P → mainCtx ⊢ P := fun h =>
          Entails.trans (by dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel) h
        have hnp := hproj ws_nonProtocol_ok
        have hpanic := cliPanicLocContracts_of_nonProtocol wsFullPlacement
          wsTlsLayout inp (· = o) s0.sp γ lseFlag featWord
          (Entails.trans (by sep_cancel : (wsLoadedPlus ∗ AtomSep.emp) ⊢ wsLoadedPlus)
            ws_nonProtocol_ok)
        obtain ⟨hextMut, hckp⟩ := cli_wrongSender_mut_ext_deps
          wsFullPlacement hrt hwire inp (· = o) s0.sp γ lseFlag hnp
          { core := hproj ws_prot_ok.core
            crypto := hproj ws_prot_ok.crypto
            codecsCore := hproj ws_prot_ok.codecsCore
            session := hproj ws_prot_ok.session
            allocDrop := hproj ws_prot_ok.allocDrop
            ratchetCore := hproj ws_prot_ok.ratchetCore
            extra := hproj ws_prot_ok.extra
            fmtPrimary := hproj ws_prot_ok.fmtPrimary }
          (hproj ws_ck_mk_ok) (hproj ws_mkg_ok) (hproj ws_ck_nx_ok)
          (hproj ws_smNew_loaded) (hproj ws_mac_loaded)
          (by dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel)
          (by dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel)
          (by dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel)
          hpanic (by decide) (fun _ => rfl)
        have hspqr_ctx : mainCtx ⊢ CliSpqrSendLoadedCtx wsPl :=
          cliAllLoadedCtx_to_spqrSend
            (Entails.trans hnp (by unfold CliNonProtocolLoaded; sep_cancel))
        exact ⟨hextMut, fun rb sr sfp ptp lap rap np dqp dqt otr pt ao sa_opt
            tape pa sa cap haddr hsp hcap hx0 hx1 hx2 hx3 hx4 hx5 _ _ hsf1
            hsf2 hpt1 hpt2 hpqr_len hval hterm hpan hsendPre hpa hsa hsend_ok
            hsend_p =>
          otrMut_panic_of_sendPre wsFullPlacement.cliAll.spqrSend hspqr_ctx
            hextMut hckp rb sr sfp ptp lap rap np dqp dqt otr pt ao sa_opt tape
            pa sa cap haddr hsp hcap hx0 hx1 hx2 hx3 hx4 hx5 hsf1 hsf2 hpt1
            hpt2 hpqr_len hval hterm hpan hsendPre hpa hsa hsend_ok hsend_p⟩)
  exact refute_aliceSt0_send_ne_wire hparse hrun
    (wrongSender_aliceSt0_send_ne_clean heval)

end

end BugInjection.Proofs.Computational.Historical.WrongSenderUks
