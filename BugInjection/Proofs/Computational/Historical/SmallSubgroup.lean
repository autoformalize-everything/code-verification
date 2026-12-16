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
import LibsignalBinary.Proofs.Protocol.DoubleRatchet2i
import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx
import LibsignalBinary.Proofs.Protocol.Placement2
import LibsignalBinary.Proofs.Spqr.BundleLoadedCtx
import LibsignalBinary.Proofs.Cli.Base
import LibsignalBinary.Proofs.Cli.ExtDepsPlacement
import LibsignalBinary.Proofs.Cli.LinkExtProtocol
import LibsignalBinary.Proofs.Cli.LinkExtProtocol1
import LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv
import LibsignalBinary.Proofs.Cli.ParseDefs
import LibsignalBinary.Proofs.Cli.SpqrSendPlacement
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.StoresSpecs
import BugInjection.Proofs.Computational.Tier1b.MutantStartup
import BugInjection.Proofs.Computational.Tier1a.SmallSubgroupAccept
import BugInjection.Proofs.Computational.Tier1a.MutantCarveHelpers
import BugInjection.Proofs.Computational.Tier1a.PrekeyRecvExec
import BugInjection.Proofs.Computational.Tier1a.PrekeyRecvLeaf
import BugInjection.Proofs.Computational.Tier1a.Witnesses

/-!
# Computational Disproof Carrier for `Historical/SmallSubgroup` (Missing `is_canonical`)

Proves `BinaryRefinementRefuted mutantCliElfBytes` (`¬ CliPqxdhBinaryCorrect`)
directly against the real compiled `cheval26-small-subgroup` `libsignal-cli`
AArch64 ELF:
1. Static ELF64 carving & `ssPl` placement rebinding over `mutantCliElfBytes`.
2. Direct-ELF PreKey `recv` execution of `bobSt0 + highBitMsg0` via
   `PrekeyRecvExec.cli_mutant_recv_prekey_cleanHrm_runsTo`,
   `PrekeyRecvLeaf.cliExtProtocol_recv_smallSubgroup`, and
   `SmallSubgroupAccept.small_subgroup_accept_ok`.
3. Certified exit-code divergence (`exit 0` vs clean `exit 1`) and refutation
   (`Witnesses.refute_highBit_accept`).
-/

set_option autoImplicit false
set_option maxRecDepth 4000000
set_option linter.unusedTactic false

namespace BugInjection.Proofs.Computational.Historical.SmallSubgroup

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
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2i (
  ProtocolRatchetPanicLocRoCtx
)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolCodecsCtx)
open LibsignalBinary.Proofs.Protocol.Placement2 (ProtocolPrimaryMergedRoCtx)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  ProtocolConsumeMkCtx ProtocolFindRecvChainCleanCtx ProtocolFindRecvChainCtx
  ProtocolHandshakeKeysDeriveCtx ProtocolInitBobSessionCtx ProtocolMkgGenCtx
  ProtocolRootKeyCreateChainCtx ProtocolSessionSerializeCtx
  ProtocolSetSessionStateCtx protocolFindRecvChainCleanCtx_to_findRecvChain
)
open LibsignalBinary.Proofs.Spqr.Spec (SpqrWritableInit)
open LibsignalBinary.Proofs.Spqr.BundleLoadedCtx (
  SpqrFullLoadedCtx SpqrExtRoCtx
)
open LibsignalBinary.Proofs.Cli.Base (CliLoadedCtx CliWritableInit)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (
  CliHrmLoadedCtx CliTryDecryptCodeCtx
)
open LibsignalBinary.Proofs.Cli.ParseDefs (CliParseLoadedCtx)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol (ProtocolCoreSubCtxs)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (
  CliRuntimeFmtCtx CliRuntimeFmtPlacement
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (CliNonProtocolLoaded)
open BugInjection.Proofs.Computational.Tier1a.SmallSubgroupAcceptDecomp (
  smallSubgroupAcceptAtom
)
open BugInjection.Proofs.Computational.Tier1a.MutantCarveHelpers (
  MutantLoadedPlus aliasWithExtra bssData_eq_of_merged cliAllLoaded_of_parts
  cliExtraLoaded_of_primary cliParseLoaded_of_primary codeAtomLoaded_transfer_fast
  dup_entails mutantLoaded_to_plus rebindPlWith roData_of_merged_pl
)
open BugInjection.Proofs.Computational.Tier1a.PrekeyRecvExec (
  cli_mutant_recv_prekey_cleanHrm_runsTo
)
open BugInjection.Proofs.Computational.Tier1a.PrekeyRecvLeaf (
  cliExtProtocol_recv_smallSubgroup recvSmallSubgroupOps
  smallSubgroup_prekey_bridge
)
open BugInjection.Proofs.Computational.Tier1a.Witnesses (
  bobSt0 bobSt0_inSpecDomain highBitMsg0 recvCoins0 refute_highBit_accept
)

set_option linter.style.nameCheck false in
elab_static_carve ssHdr from CryptoVerification.BugInjection.mutantCliElfBytes using CryptoVerification.BugInjection.mutantCliBinEmptyConfig

set_option linter.style.nameCheck false in
private theorem __ssHdr_slice_tree_0_ok :
    checkSliceTree mutantCliElfBytes
      (__static_carve_slice_tree% 0 mutantCliBinCarveConfig) = true := by
  exact_refl_true

set_option linter.style.nameCheck false in
private theorem __ssHdr_slice_tree_0_match :
    AllSlicesMatch mutantCliElfBytes
      (__static_carve_slice_tree% 0 mutantCliBinCarveConfig) :=
  checkSliceTree_sound __ssHdr_slice_tree_0_ok

private def ssRawLoadedCtx : SepProp :=
  __static_carve_prop% 0 mutantCliBinCarveConfig

private instance instSepPersistentSsRawLoadedCtx :
    SepPersistent ssRawLoadedCtx :=
  __static_carve_prop% 1 mutantCliBinCarveConfig

private def ssRawWritableInit : SepProp :=
  __static_carve_prop% 2 mutantCliBinCarveConfig

private theorem ss_carve_static {img : ElfImage} {inputs : ProcessInputs}
    {s0 : State}
    (hparse : ElfImage.parse mutantCliElfBytes = Except.ok img)
    (hload : ElfImage.loadState img inputs = Except.ok s0) :
    memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
      |==> (ssRawLoadedCtx ∗ ssRawWritableInit) :=
  __static_carve_proof% ssHdr mutantCliBinCarveConfig
    mutantCliElfBytes ssHdr_hdr_eq img inputs s0 s0.mem hparse hload

private def ssExtraAliases : List (AtomId × AtomId) :=
  [ (LibsignalBinary.Generated.Protocol.rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtomId,
     CryptoVerification.BugInjection.MutantAtoms.rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtomId),
    (smallSubgroupAcceptAtom.id,
     CryptoVerification.BugInjection.MutantAtoms.rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtomId),
    (LibsignalBinary.Generated.Protocol.rNvNtCsaH01afIOROt_18libsignal_protocol7ratchet22initialize_bob_sessionAtomId,
     CryptoVerification.BugInjection.MutantAtoms.rNvNtCsaH01afIOROt_18libsignal_protocol7ratchet22initialize_bob_sessionAtomId),
    (LibsignalBinary.Generated.Protocol.cst16_off470AtomId,
     CryptoVerification.BugInjection.MutantAtoms.cst16_off470AtomId),
    (LibsignalBinary.Generated.Protocol.cst16_off480AtomId,
     CryptoVerification.BugInjection.MutantAtoms.cst16_off480AtomId),
    (LibsignalBinary.Generated.Protocol.cst16_off490AtomId,
     CryptoVerification.BugInjection.MutantAtoms.cst16_off490AtomId),
    (LibsignalBinary.Generated.Protocol.cst16_off4a0AtomId,
     CryptoVerification.BugInjection.MutantAtoms.cst16_off4a0AtomId),
    (LibsignalBinary.Generated.Protocol.str1_1_off62aAtomId,
     CryptoVerification.BugInjection.MutantAtoms.str1_1_off62aAtomId) ]

private def ssAlias : AtomId → Option AtomId :=
  aliasWithExtra ssExtraAliases

private def ssPl : LinkPlacement :=
  rebindPlWith ssAlias mutantCliBinPl

private def ssReboundLoadedCtx : SepProp :=
  rebind_sep_prop% ssAlias ssPl ssRawLoadedCtx

private theorem ssRawLoadedCtx_eq :
    ssRawLoadedCtx = ssReboundLoadedCtx :=
  rebind_sep_eq% ssAlias ssPl ssRawLoadedCtx

private instance instSepPersistentSsReboundLoadedCtx :
    SepPersistent ssReboundLoadedCtx :=
  ssRawLoadedCtx_eq ▸ instSepPersistentSsRawLoadedCtx

private def ssReboundWritableInit : SepProp :=
  rebind_sep_prop% ssAlias ssPl ssRawWritableInit

private theorem ssRawWritableInit_eq :
    ssRawWritableInit = ssReboundWritableInit :=
  rebind_sep_eq% ssAlias ssPl ssRawWritableInit

private def ssLoadedPlus : SepProp :=
  MutantLoadedPlus ssPl ssReboundLoadedCtx ∗
  CodeAtomLoaded
    LibsignalBinary.Generated.Protocol.rNvNtCsaH01afIOROt_18libsignal_protocol7ratchet22initialize_bob_sessionAtom
    ssPl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst16_off470Atom ssPl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst16_off480Atom ssPl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst16_off490Atom ssPl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.cst16_off4a0Atom ssPl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Protocol.str1_1_off62aAtom ssPl

private instance instSepPersistentSsLoadedPlus :
    SepPersistent ssLoadedPlus := by
  unfold ssLoadedPlus; infer_instance

private theorem ssRebound_to_plus :
    ssReboundLoadedCtx ⊢ ssLoadedPlus :=
  dup_entails
    (mutantLoaded_to_plus
      (by extract_loaded_ctx) (by extract_loaded_ctx) (by extract_loaded_ctx)
      (by extract_loaded_ctx) (by extract_loaded_ctx) (by extract_loaded_ctx))
    (dup_entails
      (Entails.trans
        (by extract_loaded_ctx :
          ssReboundLoadedCtx ⊢
            CodeAtomLoaded
              CryptoVerification.BugInjection.MutantAtoms.rNvNtCsaH01afIOROt_18libsignal_protocol7ratchet22initialize_bob_sessionAtom
              ssPl)
        (codeAtomLoaded_transfer_fast (Eq.refl true)))
    (dup_entails (roData_of_merged_pl ssPl CryptoVerification.BugInjection.MutantAtoms.cst16_off470Atom _ (by extract_loaded_ctx))
    (dup_entails (roData_of_merged_pl ssPl LibsignalBinary.Generated.Protocol.cst16_off200Atom _ (by extract_loaded_ctx))
    (dup_entails (roData_of_merged_pl ssPl CryptoVerification.BugInjection.MutantAtoms.cst16_off490Atom _ (by extract_loaded_ctx))
    (dup_entails (roData_of_merged_pl ssPl CryptoVerification.BugInjection.MutantAtoms.cst16_off4a0Atom _ (by extract_loaded_ctx))
      (roData_of_merged_pl ssPl CryptoVerification.BugInjection.MutantAtoms.str1_1_off62aAtom _ (by extract_loaded_ctx)))))))

set_option maxHeartbeats 2000000 in
private theorem ssFullPlacement :
    LibsignalCliFullPlacement ssPl
      CryptoVerification.BugInjection.mutantCliBinStaticConfig.entryVaddr :=
  { mallocng := by constructor <;> decide }

private theorem ssFmtPlacement : CliRuntimeFmtPlacement ssPl := {}

private theorem ssSymsPlacement : CliStoresTraitSymPlacement ssPl := {}

private theorem ssTlsLayout :
    MuslRustTlsPhdrLayout 0x200040#64 9 mutantCliBinTlsVaddr mutantCliBinTlsIdx
      mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := {}

private theorem ss_nonProtocol_ok :
    ssLoadedPlus ⊢
      CliNonProtocolLoaded ssPl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := by
  have hcore : ssLoadedPlus ⊢
      LibsignalCliCoreLoaded ssPl 0x200040#64 mutantCliBinTlsVaddr
        mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := by
    dsimp only [LibsignalCliCoreLoaded, RuntimeLoadedCtx, blockAppSigsCodeCtx,
      CliLoadedCtx, CryptoLoadedCtx]
    extract_loaded_ctx
  have hph : ssLoadedPlus ⊢ PanicHookLoadedCtx ssPl := by extract_loaded_ctx
  have hcr : ssLoadedPlus ⊢ CryptoFullLoadedCtx ssPl := by extract_loaded_ctx
  have hpro : ssLoadedPlus ⊢ ProtocolExtRoCtx ssPl :=
    protocolExtRoCtx_of_siblings ssFullPlacement.protocolFull.ext
      (by extract_loaded_ctx)
      (by dsimp only [ProtocolPrimaryMergedRoCtx]; extract_loaded_ctx)
  have hsp : ssLoadedPlus ⊢ SpqrFullLoadedCtx ssPl := by extract_loaded_ctx
  have hsro : ssLoadedPlus ⊢ SpqrExtRoCtx ssPl := by
    unfold SpqrExtRoCtx
    exact dup_entails (roData_of_merged_pl ssPl LibsignalBinary.Generated.Cli.cst32_off0Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl ssPl LibsignalBinary.Generated.Protocol.cst32_off100Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl ssPl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl ssPl LibsignalBinary.Generated.Protocol.cst16_off170Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl ssPl LibsignalBinary.Generated.Cli.cst8_off10Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl ssPl LibsignalBinary.Generated.Cli.cst8_off68Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl ssPl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl ssPl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl ssPl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl ssPl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl ssPl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl ssPl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
      (dup_entails (roData_of_merged_pl ssPl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))
        (roData_of_merged_pl ssPl LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20Atom _ (by extract_loaded_ctx))))))))))))))
  have hw : ssLoadedPlus ⊢ WireLoadedCtx ssPl := by extract_loaded_ctx
  have hparse : ssLoadedPlus ⊢ CliParseLoadedCtx ssPl :=
    cliParseLoaded_of_primary (by extract_loaded_ctx)
      (roData_of_merged_pl ssPl LibsignalBinary.Generated.Cli.cst16_off20Atom
        LibsignalBinary.Generated.Cli.cst16_off30Atom (by extract_loaded_ctx))
  have hall : ssLoadedPlus ⊢ CliAllLoadedCtx ssPl :=
    cliAllLoaded_of_parts (by extract_loaded_ctx) (by extract_loaded_ctx) hparse
      (by extract_loaded_ctx) (by extract_loaded_ctx) (by extract_loaded_ctx)
      (by extract_loaded_ctx)
  have hextra : ssLoadedPlus ⊢ LibsignalCliExtraLoaded ssPl :=
    cliExtraLoaded_of_primary (by extract_loaded_ctx)
      (roData_of_merged_pl ssPl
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

private theorem ss_dirPut_ok :
    ssLoadedPlus ⊢ LibsignalBinary.Proofs.Cli.StoresSpecs.CliStoresDirPutCtx ssPl := by
  extract_loaded_ctx

private theorem ss_prot_ok : ProtocolCoreSubCtxs ssPl ssLoadedPlus :=
  { core := by extract_loaded_ctx
    crypto := by extract_loaded_ctx
    codecsCore := by extract_loaded_ctx
    session := by extract_loaded_ctx
    allocDrop := by extract_loaded_ctx
    ratchetCore := by extract_loaded_ctx
    extra := by extract_loaded_ctx
    fmtPrimary := by extract_loaded_ctx }

private theorem ss_hrm_ok : ssLoadedPlus ⊢ CliHrmLoadedCtx ssPl := by
  extract_loaded_ctx

private theorem ss_try_ok : ssLoadedPlus ⊢ CliTryDecryptCodeCtx ssPl := by
  extract_loaded_ctx

private theorem ss_ser_ok : ssLoadedPlus ⊢ ProtocolSessionSerializeCtx ssPl := by
  extract_loaded_ctx

private theorem ss_fmt_ok : ssLoadedPlus ⊢ CliRuntimeFmtCtx ssPl := by
  extract_loaded_ctx

private theorem ss_set_ok : ssLoadedPlus ⊢ ProtocolSetSessionStateCtx ssPl := by
  extract_loaded_ctx

private theorem ss_find_ok : ssLoadedPlus ⊢ ProtocolFindRecvChainCtx ssPl :=
  Entails.trans
    (by extract_loaded_ctx :
      ssLoadedPlus ⊢ ProtocolFindRecvChainCleanCtx ssPl)
    protocolFindRecvChainCleanCtx_to_findRecvChain

private theorem ss_codecs_ok : ssLoadedPlus ⊢ ProtocolCodecsCtx ssPl := by
  extract_loaded_ctx

private theorem ss_derive_ok :
    ssLoadedPlus ⊢ ProtocolHandshakeKeysDeriveCtx ssPl := by
  extract_loaded_ctx

private theorem ss_bob_ok : ssLoadedPlus ⊢ ProtocolInitBobSessionCtx ssPl := by
  extract_loaded_ctx

private theorem ss_rc_ok :
    ssLoadedPlus ⊢ ProtocolRootKeyCreateChainCtx ssPl := by
  extract_loaded_ctx

private theorem ss_mkg_ok : ssLoadedPlus ⊢ ProtocolMkgGenCtx ssPl := by
  extract_loaded_ctx

private theorem ss_cmk_ok : ssLoadedPlus ⊢ ProtocolConsumeMkCtx ssPl := by
  extract_loaded_ctx

private theorem ss_roLoc_ok :
    ssLoadedPlus ⊢ ProtocolRatchetPanicLocRoCtx ssPl := by
  extract_loaded_ctx

private theorem ss_ro362_ok :
    ssLoadedPlus ⊢ RODataAtomLoaded
      LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom
      ssPl := by
  extract_loaded_ctx

private theorem ss_acc_loaded :
    ssLoadedPlus ⊢ CodeAtomLoaded smallSubgroupAcceptAtom ssPl :=
  Entails.trans
    (by extract_loaded_ctx :
      ssLoadedPlus ⊢
        CodeAtomLoaded
          CryptoVerification.BugInjection.MutantAtoms.rNvXNtCsaH01afIOROt_18libsignal_protocol5pqxdhNtB2_5PqxdhNtNtB4_9handshake9Handshake6acceptAtom
          ssPl)
    (codeAtomLoaded_transfer_fast (Eq.refl true))

private theorem ss_writable_ok :
    ssReboundWritableInit ⊢ LibsignalCliStaticWritable ssPl := by
  dsimp only [LibsignalCliStaticWritable, MuslRustWritableInit,
    LibsignalCliRustStdWritable, PanicHookWritableInit, CryptoWritableInit,
    SpqrWritableInit, CliWritableInit]
  rw [bssData_eq_of_merged
    VerifiedLibraries.RustStd.std_fs_env_io_rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom
    LibsignalBinary.Generated.PanicHook.rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0Atom]
  · extract_writable_init
  · decide

public section

/-- **Computational disproof for `Historical/SmallSubgroup`:** the real
compiled `libsignal-cli` mutant ELF (missing `is_canonical` check in
`Pqxdh::accept`) accepts `bobSt0 + highBitMsg0` (`exit 0`) whereas the clean
binary rejects (`exit 1`), refuting `CliPqxdhBinaryCorrect mutantCliElfBytes`. -/
theorem disproof_proof :
    BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes := by
  obtain ⟨elf, hparse, hwf, hentry, hphdr, hphent, hphnum, hbrk⟩ :=
    ssHdr_parse_ok
  have hrt : RuntimeSatisfiesModule ssPl :=
    LibsignalBinary.Proofs.Runtime.Top.runtime_satisfies
      ssFullPlacement.runtime
  have hwire : WireSatisfiesModule ssPl :=
    LibsignalBinary.Proofs.Wire.Top.wire_satisfies ssFullPlacement.wire
  obtain ⟨hpre, out, fs, heval⟩ := smallSubgroup_prekey_bridge
  have hcarve : ∀ s0 : State,
      elf.loadState (CryptoVerification.SignalSession.cliProcessInputs
        (CryptoVerification.SignalSession.pqRecvInputs
          CryptoVerification.SignalSession.realPEParams bobSt0
          (CryptoVerification.E2E.wirePrekey :: highBitMsg0.bytes)
          recvCoins0)) = .ok s0 →
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
        |==> (ssLoadedPlus ∗ ssReboundWritableInit) := fun s0 hload =>
    Entails.trans (ss_carve_static hparse hload)
      (AtomSep.bupd_mono (by
        rw [ssRawLoadedCtx_eq, ssRawWritableInit_eq]
        exact AtomSep.sepConj_mono ssRebound_to_plus Entails.rfl))
  obtain ⟨_, hrun⟩ :=
    cli_mutant_recv_prekey_cleanHrm_runsTo ssFullPlacement ssFmtPlacement
      ssSymsPlacement (by decide) ssTlsLayout hrt hwire hwf hentry hphdr hphent
      hphnum hbrk bobSt0 rfl bobSt0_inSpecDomain highBitMsg0.bytes recvCoins0
      (by decide +kernel) recvSmallSubgroupOps (fun h => h) rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl hpre hcarve ss_nonProtocol_ok ss_dirPut_ok ss_hrm_ok ss_try_ok
      ss_prot_ok ss_ser_ok ss_fmt_ok ss_writable_ok
      (fun s0 _ γ lseFlag featWord _ =>
        cliExtProtocol_recv_smallSubgroup ssFullPlacement ssFmtPlacement hrt
          hwire ssTlsLayout ss_nonProtocol_ok ss_prot_ok ss_set_ok ss_find_ok
          ss_codecs_ok ss_derive_ok ss_bob_ok ss_rc_ok ss_mkg_ok ss_cmk_ok
          ss_roLoc_ok ss_fmt_ok (by decide) ss_acc_loaded (fun _ => rfl)
          ss_ro362_ok)
  rw [heval] at hrun
  exact refute_highBit_accept hparse hrun

end

end BugInjection.Proofs.Computational.Historical.SmallSubgroup
