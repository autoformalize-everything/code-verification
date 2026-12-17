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
import BugInjection.Proofs.Computational.Tier1a.WrongReceiverNewDecomp

/-!
# Computational Disproof Carrier for `Historical/WrongReceiverUks`

Proves `BinaryRefinementRefuted mutantCliElfBytes` (`¬ CliPqxdhBinaryCorrect mutantCliElfBytes`)
directly against the real compiled `Historical/WrongReceiverUks` `libsignal-cli` AArch64 ELF:
1. Static ELF64 carving & `wrPl` placement rebinding over `mutantCliElfBytes`.
2. Direct-ELF `send` execution of `aliceSt0` (`helloBobBytes`, `sendCoins0`) via
   `OtrMutSendDriver.cli_mutant_send_otrMut_aliceSt0_runsTo` and
   `OtrMutSendDriver.cli_wrongReceiver_mut_ext_deps`.
3. Certified wire divergence (`SendMutPure.wrongReceiver_aliceSt0_send_ne_clean`)
   and refutation (`Witnesses.refute_aliceSt0_send_ne_wire`).
-/

set_option autoImplicit false
set_option maxRecDepth 4000000
set_option linter.unusedTactic false

namespace BugInjection.Proofs.Computational.Historical.WrongReceiverUks

open Arm64
open Arm64.Process (ElfImage ProcessInputs STACK_BASE_MIN)
open AtomSep (SepProp SepPersistent Entails memPool CodeAtomLoaded)
open AtomSep.ObjLink (AtomId LinkPlacement)
open AtomSep.Process (AllSlicesMatch checkSliceTree checkSliceTree_sound)
open VerifiedLibraries.MuslRust (
  MuslRustTlsPhdrLayout MuslAllocDepsCtx blockAppSigsCodeCtx memsetAtom
)
open VerifiedLibraries.Mallocng (MallocngExtCodeCtx)
open VerifiedLibraries.RustStd (
  rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom
  init_have_lse_atomicsAtom init_cpu_featuresAtom
  init_cpu_features_constructor_isra_0Atom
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
  cliAllLoadedCtx_to_spqrSend
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Runtime.PanicHookSpec (
  PanicHookLoadedCtx PanicHookWritableInit
)
open LibsignalBinary.Proofs.Wire.Spec (WireLoadedCtx WireSatisfiesModule)
open LibsignalBinary.Proofs.Crypto.Spec (CryptoLoadedCtx CryptoWritableInit)
open LibsignalBinary.Proofs.Crypto.BundleSpec (CryptoFullLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolAllocDropCtx ProtocolCoreCtx ProtocolCryptoCtx ProtocolSessionCtx
)
open LibsignalBinary.Proofs.Protocol.PlacementExtra (ProtocolExtraCtx)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (ProtocolCodecsCoreCtx)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg3 (computeMacAtom)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  ProtocolChainKeyMsgKeysCtx ProtocolChainKeyNextCtx ProtocolFindRecvChainCtx
  ProtocolHandshakeKeysDeriveCtx ProtocolInitBobSessionCtx ProtocolMkgGenCtx
  ProtocolPqxdhAcceptCtx ProtocolRootKeyCreateChainCtx
  ProtocolSessionSerializeCtx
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
open LibsignalBinary.Proofs.Cli.StoresDrop1 (CliStoresDropLoadedCtx)
open LibsignalBinary.Proofs.Cli.StoresSpecs (CliStoresLoadedCtx)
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
  CliParsePrimaryCtx LibsignalCliExtraPrimaryCtx MutantLoadedPlus
  aliasWithExtra bssData_eq_of_merged cliAllLoaded_of_parts cliExtraLoaded_of_primary
  cliParseLoaded_of_primary dup_entails mutantLoaded_to_plus rebindPlWith
  roData_of_merged_pl
)
open BugInjection.Proofs.Computational.Tier1a.OtrMutSendDriver (
  cli_mutant_send_otrMut_aliceSt0_runsTo cli_wrongReceiver_mut_ext_deps
  ctext_length_ne_zero otrMut_panic_of_nzDom wrongReceiver_smNew_len_le
)
open BugInjection.Proofs.Computational.Tier1a.SendMutPure (
  aliceOtr0_spqr_msg_ne_nil wrongReceiverOtrOps
  wrongReceiver_aliceSt0_send_ne_clean
)
open BugInjection.Proofs.Computational.Tier1a.Witnesses (
  refute_aliceSt0_send_ne_wire
)
open BugInjection.Proofs.Computational.Tier1a.WrongReceiverNewDecomp (
  wrongReceiverNewAtom wrongReceiverNew_ro_10300Id wrongReceiverNew_ro_10301Id
)

set_option linter.style.nameCheck false in
elab_static_carve wrHdr from CryptoVerification.BugInjection.mutantCliElfBytes using CryptoVerification.BugInjection.mutantCliBinEmptyConfig

set_option linter.style.nameCheck false in
private theorem __wrHdr_slice_tree_0_ok :
    checkSliceTree mutantCliElfBytes
      (__static_carve_slice_tree% 0 mutantCliBinCarveConfig) = true := by
  exact_refl_true

set_option linter.style.nameCheck false in
private theorem __wrHdr_slice_tree_0_match :
    AllSlicesMatch mutantCliElfBytes
      (__static_carve_slice_tree% 0 mutantCliBinCarveConfig) :=
  checkSliceTree_sound __wrHdr_slice_tree_0_ok

private def wrRawLoadedCtx : SepProp :=
  __static_carve_prop% 0 mutantCliBinCarveConfig

private instance instSepPersistentWrRawLoadedCtx :
    SepPersistent wrRawLoadedCtx :=
  __static_carve_prop% 1 mutantCliBinCarveConfig

private def wrRawWritableInit : SepProp :=
  __static_carve_prop% 2 mutantCliBinCarveConfig

private theorem wr_carve_static {img : ElfImage} {inputs : ProcessInputs}
    {s0 : State}
    (hparse : ElfImage.parse mutantCliElfBytes = Except.ok img)
    (hload : ElfImage.loadState img inputs = Except.ok s0) :
    memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
      |==> (wrRawLoadedCtx ∗ wrRawWritableInit) :=
  __static_carve_proof% wrHdr mutantCliBinCarveConfig
    mutantCliElfBytes wrHdr_hdr_eq img inputs s0 s0.mem hparse hload

private def wrExtraAliases : List (AtomId × AtomId) :=
  [ (LibsignalBinary.Generated.Protocol.rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage3newAtomId,
     CryptoVerification.BugInjection.MutantAtoms.rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage3newAtomId),
    (wrongReceiverNewAtom.id,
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
    (LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_366AtomId,
     CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_366AtomId),
    (wrongReceiverNew_ro_10300Id,
     CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_367AtomId),
    (wrongReceiverNew_ro_10301Id,
     CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_368AtomId),
    (LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_559AtomId,
     CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_555AtomId),
    (LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_649AtomId,
     CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_645AtomId) ]

private def wrAlias : AtomId → Option AtomId :=
  aliasWithExtra wrExtraAliases

private def wrPl : LinkPlacement :=
  rebindPlWith wrAlias mutantCliBinPl

private def wrReboundLoadedCtx : SepProp :=
  rebind_sep_prop% wrAlias wrPl wrRawLoadedCtx

private theorem wrRawLoadedCtx_eq :
    wrRawLoadedCtx = wrReboundLoadedCtx :=
  rebind_sep_eq% wrAlias wrPl wrRawLoadedCtx

private instance instSepPersistentWrReboundLoadedCtx :
    SepPersistent wrReboundLoadedCtx :=
  wrRawLoadedCtx_eq ▸ instSepPersistentWrRawLoadedCtx

private def wrReboundWritableInit : SepProp :=
  rebind_sep_prop% wrAlias wrPl wrRawWritableInit

private theorem wrRawWritableInit_eq :
    wrRawWritableInit = wrReboundWritableInit :=
  rebind_sep_eq% wrAlias wrPl wrRawWritableInit

private def wrLoadedPlus : SepProp :=
  MutantLoadedPlus wrPl wrReboundLoadedCtx ∗
  CodeAtomLoaded
    LibsignalBinary.Generated.Protocol.rNvXs3_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_13SignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom
    wrPl ∗
  CodeAtomLoaded
    LibsignalBinary.Generated.Protocol.rNvMs3_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB5_19PreKeySignalMessage3newAtom
    wrPl ∗
  CodeAtomLoaded
    LibsignalBinary.Generated.Protocol.rNvXsc_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_19PreKeySignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom
    wrPl

private instance instSepPersistentWrLoadedPlus :
    SepPersistent wrLoadedPlus := by
  unfold wrLoadedPlus; infer_instance

private theorem wrRebound_to_plus :
    wrReboundLoadedCtx ⊢ wrLoadedPlus :=
  dup_entails
    (mutantLoaded_to_plus
      (by extract_loaded_ctx) (by extract_loaded_ctx) (by extract_loaded_ctx)
      (by extract_loaded_ctx) (by extract_loaded_ctx) (by extract_loaded_ctx))
    (dup_entails
      (Entails.trans
        (by extract_loaded_ctx :
          wrReboundLoadedCtx ⊢
            CodeAtomLoaded
              CryptoVerification.BugInjection.MutantAtoms.rNvXs3_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_13SignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom
              wrPl)
        (codeAtomLoaded_transfer (by decide)))
    (dup_entails
      (Entails.trans
        (by extract_loaded_ctx :
          wrReboundLoadedCtx ⊢
            CodeAtomLoaded
              CryptoVerification.BugInjection.MutantAtoms.rNvMs3_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB5_19PreKeySignalMessage3newAtom
              wrPl)
        (codeAtomLoaded_transfer (by decide)))
      (Entails.trans
        (by extract_loaded_ctx :
          wrReboundLoadedCtx ⊢
            CodeAtomLoaded
              CryptoVerification.BugInjection.MutantAtoms.rNvXsc_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_19PreKeySignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom
              wrPl)
        (codeAtomLoaded_transfer (by decide)))))

set_option maxHeartbeats 2000000 in
private theorem wrFullPlacement :
    LibsignalCliFullPlacement wrPl
      CryptoVerification.BugInjection.mutantCliBinStaticConfig.entryVaddr :=
  { mallocng := by constructor <;> decide }

private theorem wrFmtPlacement : CliRuntimeFmtPlacement wrPl := {}

private theorem wrSymsPlacement : CliStoresTraitSymPlacement wrPl := {}

private theorem wrTlsLayout :
    MuslRustTlsPhdrLayout 0x200040#64 9 mutantCliBinTlsVaddr mutantCliBinTlsIdx
      mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := {}

private theorem wr_nonProtocol_ok :
    wrLoadedPlus ⊢
      CliNonProtocolLoaded wrPl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := by
  have hcore : wrLoadedPlus ⊢
      LibsignalCliCoreLoaded wrPl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := by
    dsimp only [LibsignalCliCoreLoaded, RuntimeLoadedCtx, blockAppSigsCodeCtx,
      CliLoadedCtx, CryptoLoadedCtx]
    extract_loaded_ctx
  have hph : wrLoadedPlus ⊢ PanicHookLoadedCtx wrPl := by
    extract_loaded_ctx
  have hcr : wrLoadedPlus ⊢ CryptoFullLoadedCtx wrPl := by
    extract_loaded_ctx
  have hpro : wrLoadedPlus ⊢ ProtocolExtRoCtx wrPl :=
    protocolExtRoCtx_of_siblings wrFullPlacement.protocolFull.ext
      (by extract_loaded_ctx)
      (by dsimp only [ProtocolPrimaryMergedRoCtx]; extract_loaded_ctx)
  have hsp : wrLoadedPlus ⊢ SpqrFullLoadedCtx wrPl := by
    extract_loaded_ctx
  have hsro : wrLoadedPlus ⊢ SpqrExtRoCtx wrPl := by
    unfold SpqrExtRoCtx
    exact dup_entails (roData_of_merged_pl wrPl LibsignalBinary.Generated.Cli.cst32_off0Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl wrPl LibsignalBinary.Generated.Protocol.cst32_off100Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl wrPl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl wrPl LibsignalBinary.Generated.Protocol.cst16_off170Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl wrPl LibsignalBinary.Generated.Cli.cst8_off10Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl wrPl LibsignalBinary.Generated.Cli.cst8_off68Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl wrPl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl wrPl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl wrPl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl wrPl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl wrPl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl wrPl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl wrPl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
        (roData_of_merged_pl wrPl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))))))))))))))
  have hw : wrLoadedPlus ⊢ WireLoadedCtx wrPl := by extract_loaded_ctx
  have hparse : wrLoadedPlus ⊢ CliParseLoadedCtx wrPl :=
    cliParseLoaded_of_primary (by extract_loaded_ctx)
      (roData_of_merged_pl wrPl LibsignalBinary.Generated.Cli.cst16_off20Atom
        LibsignalBinary.Generated.Cli.cst16_off30Atom (by extract_loaded_ctx))
  have hall : wrLoadedPlus ⊢ CliAllLoadedCtx wrPl :=
    cliAllLoaded_of_parts (by extract_loaded_ctx) (by extract_loaded_ctx) hparse
      (by extract_loaded_ctx) (by extract_loaded_ctx) (by extract_loaded_ctx)
      (by extract_loaded_ctx)
  have hextra : wrLoadedPlus ⊢ LibsignalCliExtraLoaded wrPl :=
    cliExtraLoaded_of_primary (by extract_loaded_ctx)
      (roData_of_merged_pl wrPl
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

private theorem wr_dirPut_ok :
    wrLoadedPlus ⊢ LibsignalBinary.Proofs.Cli.StoresSpecs.CliStoresDirPutCtx wrPl := by
  extract_loaded_ctx

private theorem wr_prot_ok :
    ProtocolCoreSubCtxs wrPl wrLoadedPlus :=
  { core := by extract_loaded_ctx
    crypto := by extract_loaded_ctx
    codecsCore := by extract_loaded_ctx
    session := by extract_loaded_ctx
    allocDrop := by extract_loaded_ctx
    ratchetCore := by extract_loaded_ctx
    extra := by extract_loaded_ctx
    fmtPrimary := by extract_loaded_ctx }

private theorem wr_hrm_ok : wrLoadedPlus ⊢ CliHrmLoadedCtx wrPl := by
  extract_loaded_ctx

private theorem wr_ser_ok : wrLoadedPlus ⊢ ProtocolSessionSerializeCtx wrPl := by
  extract_loaded_ctx

private theorem wr_fmt_ok : wrLoadedPlus ⊢ CliRuntimeFmtCtx wrPl := by
  extract_loaded_ctx

private theorem wr_derive_ok :
    wrLoadedPlus ⊢ ProtocolHandshakeKeysDeriveCtx wrPl := by
  extract_loaded_ctx

private theorem wr_pqxdh_ok : wrLoadedPlus ⊢ ProtocolPqxdhAcceptCtx wrPl := by
  extract_loaded_ctx

private theorem wr_bob_ok : wrLoadedPlus ⊢ ProtocolInitBobSessionCtx wrPl := by
  extract_loaded_ctx

private theorem wr_rc_ok : wrLoadedPlus ⊢ ProtocolRootKeyCreateChainCtx wrPl := by
  extract_loaded_ctx

private theorem wr_find_ok : wrLoadedPlus ⊢ ProtocolFindRecvChainCtx wrPl :=
  Entails.trans
    (by extract_loaded_ctx :
      wrLoadedPlus ⊢
        LibsignalBinary.Proofs.Protocol.RatchetCoreCtx.ProtocolFindRecvChainCleanCtx
          wrPl)
    LibsignalBinary.Proofs.Protocol.RatchetCoreCtx.protocolFindRecvChainCleanCtx_to_findRecvChain

private theorem wr_ck_mk_ok : wrLoadedPlus ⊢ ProtocolChainKeyMsgKeysCtx wrPl := by
  extract_loaded_ctx

private theorem wr_mkg_ok : wrLoadedPlus ⊢ ProtocolMkgGenCtx wrPl := by
  extract_loaded_ctx

private theorem wr_ck_nx_ok : wrLoadedPlus ⊢ ProtocolChainKeyNextCtx wrPl := by
  extract_loaded_ctx

private theorem wr_writable_ok :
    wrReboundWritableInit ⊢ LibsignalCliStaticWritable wrPl := by
  dsimp only [LibsignalCliStaticWritable, MuslRustWritableInit,
    LibsignalCliRustStdWritable, PanicHookWritableInit, CryptoWritableInit,
    SpqrWritableInit, CliWritableInit]
  rw [bssData_eq_of_merged
    VerifiedLibraries.RustStd.std_fs_env_io_rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom
    LibsignalBinary.Generated.PanicHook.rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom]
  · extract_writable_init
  · decide

private theorem wr_smNew_loaded :
    wrLoadedPlus ⊢ CodeAtomLoaded wrongReceiverNewAtom wrPl :=
  Entails.trans
    (by extract_loaded_ctx :
      wrLoadedPlus ⊢
        CodeAtomLoaded
          CryptoVerification.BugInjection.MutantAtoms.rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage3newAtom
          wrPl)
    (codeAtomLoaded_transfer (by decide))

private theorem wr_mac_loaded :
    wrLoadedPlus ⊢ CodeAtomLoaded computeMacAtom wrPl :=
  Entails.trans
    (by extract_loaded_ctx :
      wrLoadedPlus ⊢
        CodeAtomLoaded
          CryptoVerification.BugInjection.MutantAtoms.rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage11compute_macAtom
          wrPl)
    (codeAtomLoaded_transfer (by decide))

public section

/-- **Computational disproof for `Historical/WrongReceiverUks`:** the real
compiled `libsignal-cli` mutant ELF (`SignalMessage::new` passes `None` for
serialized addresses) refutes byte-exact Lemma-4 refinement
`CliPqxdhBinaryCorrect mutantCliElfBytes`. -/
theorem disproof_proof :
    BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes := by
  obtain ⟨elf, hparse, hwf, hentry, hphdr, hphent, hphnum, hbrk⟩ :=
    wrHdr_parse_ok
  have hrt : RuntimeSatisfiesModule wrPl :=
    LibsignalBinary.Proofs.Runtime.Top.runtime_satisfies
      wrFullPlacement.runtime
  have hwire : WireSatisfiesModule wrPl :=
    LibsignalBinary.Proofs.Wire.Top.wire_satisfies wrFullPlacement.wire
  have hcarve : ∀ s0 : State,
      elf.loadState (CryptoVerification.SignalSession.cliProcessInputs
        (CryptoVerification.SignalSession.pqSendInputs
          CryptoVerification.SignalSession.realPEParams
          BugInjection.Proofs.Computational.Tier1a.Witnesses.aliceSt0
          BugInjection.Proofs.Computational.Tier1a.Witnesses.helloBobBytes
          BugInjection.Proofs.Computational.Tier1a.Witnesses.sendCoins0)) =
        .ok s0 →
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
        |==> (wrLoadedPlus ∗ wrReboundWritableInit) := fun s0 hload =>
    Entails.trans (wr_carve_static hparse hload)
      (AtomSep.bupd_mono (by
        rw [wrRawLoadedCtx_eq, wrRawWritableInit_eq]
        exact AtomSep.sepConj_mono wrRebound_to_plus Entails.rfl))
  obtain ⟨smMut, _, _, _, heval, _, hrun⟩ :=
    cli_mutant_send_otrMut_aliceSt0_runsTo
      wrFullPlacement wrFmtPlacement wrSymsPlacement (by decide)
      wrTlsLayout hrt hwire hwf hentry hphdr hphent hphnum hbrk
      (wrongReceiverOtrOps CryptoVerification.SignalSession.realCrypto.F)
      (fun _ _ _ _ _ _ _ _ _ _ => rfl)
      wrongReceiver_smNew_len_le
      (fun _ _ hsp => ⟨ctext_length_ne_zero _ _ _, aliceOtr0_spqr_msg_ne_nil hsp⟩)
      hcarve wr_nonProtocol_ok wr_dirPut_ok wr_hrm_ok wr_prot_ok wr_ser_ok wr_fmt_ok
      wr_derive_ok wr_pqxdh_ok wr_bob_ok wr_rc_ok wr_find_ok wr_writable_ok
      (fun s0 _ γ lseFlag featWord _ => by
        dsimp only
        let inp := CryptoVerification.SignalSession.pqSendInputs
          CryptoVerification.SignalSession.realPEParams
          BugInjection.Proofs.Computational.Tier1a.Witnesses.aliceSt0
          BugInjection.Proofs.Computational.Tier1a.Witnesses.helloBobBytes
          BugInjection.Proofs.Computational.Tier1a.Witnesses.sendCoins0
        let pops := BugInjection.Proofs.Computational.Tier1a.OtrMutSendDriver.otrMutProtocolOps
        let sops := BugInjection.Proofs.Computational.Tier1a.OtrMutSendDriver.otrMutStoresSpqrOps
          (wrongReceiverOtrOps CryptoVerification.SignalSession.realCrypto.F)
        let hops := BugInjection.Proofs.Computational.Tier1a.SingleCallExec.sendOnlyHrmOps
          pops sops (LibsignalBinary.Proofs.Cli.MainDeps.hrmStackMax pops sops)
        let o := LibsignalBinary.Proofs.Cli.MainBridge8.cliExecEval
          (LibsignalBinary.Proofs.Cli.MainRunDefs.cliRunEval hops)
          (.send (CryptoVerification.SignalSession.partyAddress .B))
          (Arm64.Process.initFsState (CryptoVerification.SignalSession.cliProcessInputs inp))
          BugInjection.Proofs.Computational.Tier1a.Witnesses.sendCoins0.toList
          BugInjection.Proofs.Computational.Tier1a.Witnesses.helloBobBytes
        let tp := VerifiedLibraries.MuslRust.Pure.copyTlsTp8
          (wrPl.atomAddr VerifiedLibraries.MuslRust.builtin_tlsAtom.id)
        let m := LibsignalBinary.Proofs.Cli.MainExecStartup.cliMkMallocngGib2
          (LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv.cliStartupPlacement_of_full
            wrFullPlacement) s0.sp inp (· = o)
          0x200040#64 9 γ
        let mainCtx := CliMainStartupCtx m (wrLoadedPlus ∗ AtomSep.emp) s0.sp inp
          0x200040#64 CryptoVerification.BugInjection.mutantCliBinStaticConfig.entryVaddr
          tp 9 lseFlag featWord
        have hproj : ∀ {P : SepProp}, wrLoadedPlus ⊢ P → mainCtx ⊢ P := fun h =>
          Entails.trans (by dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel) h
        have hnp := hproj wr_nonProtocol_ok
        have hpanic := cliPanicLocContracts_of_nonProtocol wrFullPlacement
          wrTlsLayout inp (· = o) s0.sp γ lseFlag featWord
          (Entails.trans (by sep_cancel : (wrLoadedPlus ∗ AtomSep.emp) ⊢ wrLoadedPlus)
            wr_nonProtocol_ok)
        obtain ⟨hextMut, hckp⟩ := cli_wrongReceiver_mut_ext_deps
          wrFullPlacement hrt inp (· = o) s0.sp γ lseFlag hnp
          { core := hproj wr_prot_ok.core
            crypto := hproj wr_prot_ok.crypto
            codecsCore := hproj wr_prot_ok.codecsCore
            session := hproj wr_prot_ok.session
            allocDrop := hproj wr_prot_ok.allocDrop
            ratchetCore := hproj wr_prot_ok.ratchetCore
            extra := hproj wr_prot_ok.extra
            fmtPrimary := hproj wr_prot_ok.fmtPrimary }
          (hproj wr_ck_mk_ok) (hproj wr_mkg_ok) (hproj wr_ck_nx_ok)
          (hproj wr_smNew_loaded) (hproj wr_mac_loaded)
          (by dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel)
          (by dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel)
          (by dsimp only [mainCtx, CliMainStartupCtx]; sep_cancel)
          hpanic (by decide) (fun _ => rfl)
        have hspqr_ctx : mainCtx ⊢ CliSpqrSendLoadedCtx wrPl :=
          cliAllLoadedCtx_to_spqrSend
            (Entails.trans hnp (by unfold CliNonProtocolLoaded; sep_cancel))
        exact ⟨hextMut, fun rb sr sfp ptp lap rap np dqp dqt otr pt ao sa_opt
            tape pa sa cap haddr hsp hcap hx0 hx1 hx2 hx3 hx4 hx5 _ _ hsf1
            hsf2 hpt1 hpt2 hpqr_len hval hterm hpan _ hpa hsa hsend_ok hsend_p =>
          otrMut_panic_of_nzDom wrFullPlacement.cliAll.spqrSend hspqr_ctx
            hextMut hckp (fun _ _ _ _ _ _ _ _ _ _ h1 h2 => ⟨h1, h2⟩)
            rb sr sfp ptp lap rap np dqp dqt otr pt ao sa_opt tape pa sa cap
            haddr hsp hcap hx0 hx1 hx2 hx3 hx4 hx5 hsf1 hsf2 hpt1 hpt2
            hpqr_len hval hterm hpan hpa hsa hsend_ok hsend_p⟩)
  exact refute_aliceSt0_send_ne_wire hparse hrun
    (wrongReceiver_aliceSt0_send_ne_clean heval)

end

end BugInjection.Proofs.Computational.Historical.WrongReceiverUks
