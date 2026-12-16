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
import LibsignalBinary.Proofs.Runtime.Top
import LibsignalBinary.Proofs.Wire.Top
import LibsignalBinary.Proofs.Cli.HandshakeBase
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1
import LibsignalBinary.Proofs.Cli.LinkExtProtocol1
import LibsignalBinary.Proofs.Cli.MainDeps
import LibsignalBinary.Proofs.Cli.MainExecStartup2
import BugInjection.Proofs.Computational.Common.CarveKit
import BugInjection.Proofs.Computational.Tier1a.AtomTransfer
import BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekey
import BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekey4
import BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekeyAtoms
import BugInjection.Proofs.Computational.Tier1a.PrekeyRecvDom
import BugInjection.Proofs.Computational.Tier1a.PrekeyRecvExec
import BugInjection.Proofs.Computational.Tier1a.PrekeyRecvLeaf2
import BugInjection.Proofs.Computational.Tier1a.SubAtomTransfer
import BugInjection.Proofs.Computational.Tier1a.Witnesses
import BugInjection.Proofs.Computational.NatTail.InitiateHelpers

/-!
# Computational Disproof Carrier for `Natural/Bug33` (Pre-Key Receiver Omits OTPK Removal)

Proves `BinaryRefinementRefuted mutantCliElfBytes` (`¬ CliPqxdhBinaryCorrect`)
directly against the real compiled `Natural/Bug33` `libsignal-cli` AArch64 ELF.
-/

set_option autoImplicit false
set_option maxRecDepth 4000000

namespace BugInjection.Proofs.Computational.Natural.Bug33

open Arm64
open Arm64.Process (STACK_BASE_MIN)
open AtomSep (SepProp SepPersistent Entails memPool CodeAtomLoaded RODataAtomLoaded)
open AtomSep.ObjLink (AtomId)
open CryptoVerification.BugInjection (
  mutantCliElfBytes mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes mutantCliBinTlsVaddr
)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  ProtocolFindRecvChainCleanCtx protocolFindRecvChainCleanCtx_to_findRecvChain
)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  dropGlueProcessPrekeyImplAtom handshakeChainCloneAtom handshakeDecryptPrekeyAtom
  handshakeDropGlueSpeAtom messageDecryptPrekeyClosureAtom tryDecryptWithStateAtom
)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1 (TryDecryptLoadedCtx)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol (ProtocolCoreSubCtxs)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (CliRuntimeFmtPlacement)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (CliNonProtocolLoaded nonProtocol_to_runtime)
open LibsignalBinary.Proofs.Cli.MainDeps (hrmStack_bounds)
open LibsignalBinary.Proofs.Cli.MainExecStartup2 (CliAbortRunEnv CliMainStartupCtx)
open BugInjection.Proofs.Computational.Tier1a.AtomTransfer (
  codeAtomLoaded_transfer_relocs roDataAtomLoaded_transfer_relocs
)
open BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekeyAtoms (
  Bug33DecryptPrekeyCtx bug33MdpWins bug33OuterWins
)
open BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekey4 (bug33MdpWin_0420)
open BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekey (
  Bug33DecryptLoadedCtx bug33DecPrekeyDom bug33DecPrekeyEval
)
open BugInjection.Proofs.Computational.Tier1a.MutantCarveHelpers (
  MutantLoadedPlus aliasWithExtra dup_entails
)
open BugInjection.Proofs.Computational.Tier1a.PrekeyRecvDom (
  cliExtProtocol_recv_clean recvCleanOps
)
open BugInjection.Proofs.Computational.Tier1a.PrekeyRecvExec (
  cli_mutant_recv_prekey_runsTo recvMutStoresSpqrOps
)
open BugInjection.Proofs.Computational.Tier1a.PrekeyRecvLeaf2 (
  bug33_prekey_bridge bug33_handshake_chain_clone_ok bug33_decrypt_prekey_runEnv_ok
)
open BugInjection.Proofs.Computational.Tier1a.SubAtomTransfer (
  codeAtomLoaded_subAtom_transfer codeAtomLoaded_subAtoms_transfer subAtomsLoaded
  subAtomWindowChecksOk
)
open BugInjection.Proofs.Computational.Tier1a.Witnesses (
  bobSt0Opk bobSt0Opk_inSpecDomain cleanMsgOpk0 recvCoins0 refute_cleanMsgOpk0_keeps_opk
)
open BugInjection.Proofs.Computational.NatTail.InitiateHelpers (
  storesTraitVtablesLoaded_of_ctx
)

private def bug33ExtraAliases : List (AtomId × AtomId) :=
  (alias_same% LibsignalBinary.Generated.Cli CryptoVerification.BugInjection.MutantAtoms
    [ rNvCsluRIhIFoUaA_23libsignal_cli_handshake8initiateAtom,
      rNvCsluRIhIFoUaA_23libsignal_cli_handshake14decrypt_prekeyAtom,
      rNvCsc0EQJte0mPO_21libsignal_cli_ratchet14decrypt_signalAtom,
      rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management22message_decrypt_prekeyNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1oAtom,
      rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom,
      rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNCNvNtCsaH01afIOROt_18libsignal_protocol7session19process_prekey_impl0ECsluRIhIFoUaA_23libsignal_cli_handshakeAtom,
      rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom,
      rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom,
      rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtom,
      rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtom,
      rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCsluRIhIFoUaA_23libsignal_cli_handshakeAtom,
      rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtom,
      lanon_f338034f43cf1bed19add95adef97012_1Atom,
      lanon_f338034f43cf1bed19add95adef97012_4Atom,
      lanon_f338034f43cf1bed19add95adef97012_8Atom,
      rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtNtCsaH01afIOROt_18libsignal_protocol5state7session19InvalidSessionErrorNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtom,
      rNvXs1i_NtCs2kXltWtc1W_4core3fmtRNtNtCsam87zzszM7h_14libsignal_core7address15ProtocolAddressNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtom,
      rINvNtCsgkHwHkA7nyL_3log13_private_api8log_implNtB2_12GlobalLoggerECsluRIhIFoUaA_23libsignal_cli_handshakeAtom,
      lanon_f338034f43cf1bed19add95adef97012_89Atom,
      cst16_offc0Atom, cst16_offd0Atom, cst16_offe0Atom,
      cst8_off0Atom, cst8_off8Atom, cst8_off10Atom, cst8_off18Atom, cst8_off20Atom,
      cst8_off28Atom, cst8_off30Atom, cst8_off38Atom, cst8_off40Atom, cst8_off50Atom,
      cst8_off60Atom, cst8_off68Atom, str1_1_off226Atom ]) ++
  [ (LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off20AtomId, CryptoVerification.BugInjection.MutantAtoms.cst16_off20AtomId),
    (LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off30AtomId, CryptoVerification.BugInjection.MutantAtoms.cst16_off30AtomId),
    (LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off40AtomId, CryptoVerification.BugInjection.MutantAtoms.cst16_off40AtomId),
    (LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off50AtomId, CryptoVerification.BugInjection.MutantAtoms.cst16_off50AtomId),
    (LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off60AtomId, CryptoVerification.BugInjection.MutantAtoms.cst16_off60AtomId),
    (LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off70AtomId, CryptoVerification.BugInjection.MutantAtoms.cst16_off70AtomId),
    (LibsignalBinary.Generated.Cli.libsignal_cli_handshake_cst16_off80AtomId, CryptoVerification.BugInjection.MutantAtoms.cst16_off80AtomId),
    (LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst8_off18AtomId, CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst8_off18AtomId),
    (LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst8_off20AtomId, CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst8_off20AtomId),
    (LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst8_off28AtomId, CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst8_off28AtomId),
    (LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst8_off38AtomId, CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst8_off38AtomId),
    (LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst8_off40AtomId, CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst8_off40AtomId),
    (LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst8_off48AtomId, CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst8_off48AtomId),
    (LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst8_off50AtomId, CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst8_off50AtomId),
    (LibsignalBinary.Generated.Cli.libsignal_cli_ratchet_cst8_off58AtomId, CryptoVerification.BugInjection.MutantAtoms.libsignal_cli_ratchet_156b49b083b101cd_libsignal_cli_ratchet_8be52bfbcb6cc166_cgu_0_rcgu_cst8_off58AtomId) ]

private def bug33Alias : AtomId → Option AtomId := aliasWithExtra bug33ExtraAliases

declare_mutant_carve private bug33 bug33Alias
  CryptoVerification.BugInjection.mutantCliBinStaticConfig.entryVaddr

declare_xfer_bundle bug33FastXfers bug33FastXfers_ok bug33ReboundLoadedCtx bug33Pl where
  code_same LibsignalBinary.Generated.Cli CryptoVerification.BugInjection.MutantAtoms
    [ rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsc0EQJte0mPO_21libsignal_cli_ratchetAtom,
      rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtom,
      rNvMsa_NtCsaH01afIOROt_18libsignal_protocol3kemINtB5_3KeyNtB5_6PublicE9serializeCsluRIhIFoUaA_23libsignal_cli_handshakeAtom,
      rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtom,
      rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNCNvNtCsaH01afIOROt_18libsignal_protocol7session19process_prekey_impl0ECsluRIhIFoUaA_23libsignal_cli_handshakeAtom,
      rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom ]
  ro_same LibsignalBinary.Generated.Cli CryptoVerification.BugInjection.MutantAtoms
    [ lanon_f338034f43cf1bed19add95adef97012_89Atom, cst8_off10Atom, cst8_off68Atom ]
  ro_pairs LibsignalBinary.Generated.Cli CryptoVerification.BugInjection.MutantAtoms
    [ (libsignal_cli_handshake_cst16_off20Atom, cst16_off20Atom),
      (libsignal_cli_handshake_cst16_off30Atom, cst16_off30Atom) ]

private def bug33LoadedPlus : SepProp :=
  MutantLoadedPlus bug33Pl bug33ReboundLoadedCtx ∗ bug33FastXfers ∗
  CodeAtomLoaded handshakeDropGlueSpeAtom bug33Pl ∗
  CodeAtomLoaded tryDecryptWithStateAtom bug33Pl ∗
  RODataAtomLoaded LibsignalBinary.Generated.Cli.lanon_f338034f43cf1bed19add95adef97012_1Atom bug33Pl

private instance instSepPersistentBug33LoadedPlus : SepPersistent bug33LoadedPlus := by
  unfold bug33LoadedPlus; infer_instance

private theorem bug33Rebound_to_plus : bug33ReboundLoadedCtx ⊢ bug33LoadedPlus :=
  dup_entails (by prove_mutant_loaded_plus)
    (dup_entails bug33FastXfers_ok
      (dup_entails
        (Entails.trans (by extract_loaded_ctx : bug33ReboundLoadedCtx ⊢ CodeAtomLoaded
            CryptoVerification.BugInjection.MutantAtoms.rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol5error19SignalProtocolErrorECsluRIhIFoUaA_23libsignal_cli_handshakeAtom
            bug33Pl)
          (codeAtomLoaded_transfer_relocs (by decide) (by decide +kernel) (by decide) (by decide)))
      (dup_entails
        (Entails.trans (by extract_loaded_ctx : bug33ReboundLoadedCtx ⊢ CodeAtomLoaded
            CryptoVerification.BugInjection.MutantAtoms.rINvNtCsaH01afIOROt_18libsignal_protocol18session_management22try_decrypt_with_stateNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsEB1mAtom
            bug33Pl)
          (codeAtomLoaded_transfer_relocs (by decide) (by decide +kernel) (by decide) (by decide)))
        (Entails.trans (by extract_loaded_ctx : bug33ReboundLoadedCtx ⊢ RODataAtomLoaded
            CryptoVerification.BugInjection.MutantAtoms.lanon_f338034f43cf1bed19add95adef97012_1Atom
            bug33Pl)
          (roDataAtomLoaded_transfer_relocs (by decide) (by decide) (by decide) (by decide) (by decide))))))

private theorem bug33FmtPlacement : CliRuntimeFmtPlacement bug33Pl := {}

private theorem bug33_nonProtocol_ok :
    bug33LoadedPlus ⊢ CliNonProtocolLoaded bug33Pl 0x200040#64 mutantCliBinTlsVaddr
      mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := by
  prove_cli_nonProtocol_loaded bug33FullPlacement

private theorem bug33_prot_ok : ProtocolCoreSubCtxs bug33Pl bug33LoadedPlus := by
  prove_protocol_core_sub_ctxs_direct

private abbrev bug33MdpMutAtom : AtomSep.ObjLink.CodeAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rNCINvNtCsaH01afIOROt_18libsignal_protocol18session_management22message_decrypt_prekeyNtCsluRIhIFoUaA_23libsignal_cli_handshake5CoinsE0B1oAtom

private theorem bug33_subAtoms_chunk_merge (n : Nat) (l : List (Nat × AtomSep.ObjLink.CodeAtom))
    (f : Nat × AtomSep.ObjLink.CodeAtom → Bool)
    (h1 : (l.take n).all f = true) (h2 : (l.drop n).all f = true) : l.all f = true := by
  rw [← List.take_append_drop n l, List.all_append, h1, h2]; rfl

private theorem bug33_mdp_wins_ok_0 :
    subAtomWindowChecksOk bug33MdpMutAtom bug33Pl bug33Pl messageDecryptPrekeyClosureAtom.id
      (bug33MdpWins.take 5) = true := by decide +kernel
private theorem bug33_mdp_wins_ok_1 :
    subAtomWindowChecksOk bug33MdpMutAtom bug33Pl bug33Pl messageDecryptPrekeyClosureAtom.id
      ((bug33MdpWins.drop 5).take 5) = true := by decide +kernel
private theorem bug33_mdp_wins_ok_2 :
    subAtomWindowChecksOk bug33MdpMutAtom bug33Pl bug33Pl messageDecryptPrekeyClosureAtom.id
      ((bug33MdpWins.drop 10).take 5) = true := by decide +kernel
private theorem bug33_mdp_wins_ok_3 :
    subAtomWindowChecksOk bug33MdpMutAtom bug33Pl bug33Pl messageDecryptPrekeyClosureAtom.id
      ((bug33MdpWins.drop 15).take 5) = true := by decide +kernel
private theorem bug33_mdp_wins_ok_4 :
    subAtomWindowChecksOk bug33MdpMutAtom bug33Pl bug33Pl messageDecryptPrekeyClosureAtom.id
      ((bug33MdpWins.drop 20).take 5) = true := by decide +kernel
private theorem bug33_mdp_wins_ok_5 :
    subAtomWindowChecksOk bug33MdpMutAtom bug33Pl bug33Pl messageDecryptPrekeyClosureAtom.id
      ((bug33MdpWins.drop 25).take 5) = true := by decide +kernel
private theorem bug33_mdp_wins_ok_6 :
    subAtomWindowChecksOk bug33MdpMutAtom bug33Pl bug33Pl messageDecryptPrekeyClosureAtom.id
      (bug33MdpWins.drop 30) = true := by decide +kernel

private theorem bug33_mdp_wins_all_ok :
    subAtomWindowChecksOk bug33MdpMutAtom bug33Pl bug33Pl messageDecryptPrekeyClosureAtom.id
      bug33MdpWins = true := by
  unfold subAtomWindowChecksOk at *
  refine bug33_subAtoms_chunk_merge 5 _ _ bug33_mdp_wins_ok_0 ?_
  refine bug33_subAtoms_chunk_merge 5 _ _ bug33_mdp_wins_ok_1 ?_
  rw [List.drop_drop]; refine bug33_subAtoms_chunk_merge 5 _ _ bug33_mdp_wins_ok_2 ?_
  rw [List.drop_drop]; refine bug33_subAtoms_chunk_merge 5 _ _ bug33_mdp_wins_ok_3 ?_
  rw [List.drop_drop]; refine bug33_subAtoms_chunk_merge 5 _ _ bug33_mdp_wins_ok_4 ?_
  rw [List.drop_drop]; refine bug33_subAtoms_chunk_merge 5 _ _ bug33_mdp_wins_ok_5 ?_
  rw [List.drop_drop]; exact bug33_mdp_wins_ok_6

private theorem bug33_dec_loaded_ok :
    (bug33LoadedPlus ∗ LibsignalBinary.Proofs.Protocol.DefsSpecsWire.MaxLogOffCtx bug33Pl) ⊢
      Bug33DecryptLoadedCtx bug33Pl := by
  have houter : bug33LoadedPlus ⊢ subAtomsLoaded bug33Pl handshakeDecryptPrekeyAtom.id bug33OuterWins :=
    Entails.trans (by extract_loaded_ctx : bug33LoadedPlus ⊢ CodeAtomLoaded
        CryptoVerification.BugInjection.MutantAtoms.rNvCsluRIhIFoUaA_23libsignal_cli_handshake14decrypt_prekeyAtom
        bug33Pl)
      (codeAtomLoaded_subAtoms_transfer (by decide) (by decide +kernel))
  have hmdp : bug33LoadedPlus ⊢ subAtomsLoaded bug33Pl messageDecryptPrekeyClosureAtom.id bug33MdpWins :=
    Entails.trans (by extract_loaded_ctx : bug33LoadedPlus ⊢ CodeAtomLoaded bug33MdpMutAtom bug33Pl)
      (codeAtomLoaded_subAtoms_transfer (by decide) bug33_mdp_wins_all_ok)
  have h420 : bug33LoadedPlus ⊢ CodeAtomLoaded bug33MdpWin_0420
      (LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom.shiftAtomPl
        bug33Pl messageDecryptPrekeyClosureAtom.id bug33MdpWin_0420.id 0x420) :=
    Entails.trans (by extract_loaded_ctx : bug33LoadedPlus ⊢ CodeAtomLoaded bug33MdpMutAtom bug33Pl)
      (codeAtomLoaded_subAtom_transfer (by decide) (by decide +kernel)
        (by decide +kernel) rfl (by decide))
  have hprekey : bug33LoadedPlus ⊢ Bug33DecryptPrekeyCtx bug33Pl := by
    unfold Bug33DecryptPrekeyCtx
    exact dup_entails houter (dup_entails hmdp
      (dup_entails (by extract_loaded_ctx) (dup_entails (by extract_loaded_ctx)
      (dup_entails (by extract_loaded_ctx) (dup_entails (by extract_loaded_ctx)
      (dup_entails (by extract_loaded_ctx) (dup_entails (by extract_loaded_ctx)
      (dup_entails (by extract_loaded_ctx) (dup_entails (by extract_loaded_ctx)
        (by extract_loaded_ctx))))))))))
  have htd : bug33LoadedPlus ⊢ TryDecryptLoadedCtx bug33Pl := by
    unfold TryDecryptLoadedCtx; extract_loaded_ctx
  have hvt := storesTraitVtablesLoaded_of_ctx (pl := bug33Pl) (ctx := bug33LoadedPlus)
    (by extract_loaded_ctx) (by extract_loaded_ctx) (by extract_loaded_ctx)
    (by extract_loaded_ctx) (by extract_loaded_ctx)
  unfold Bug33DecryptLoadedCtx
  exact Entails.trans
    (AtomSep.sepConj_mono_left _ (dup_entails hprekey (dup_entails h420 (dup_entails htd hvt))))
    (by sep_perm)

public section

/-- **Computational disproof for `Natural/Bug33`:** the real compiled
`libsignal-cli` mutant ELF (`process_prekey_impl` / `message_decrypt_prekey`
omits one-time pre-key removal) accepts `bobSt0Opk + cleanMsgOpk0` (`exit 0`)
while leaving `oneTimePreKeyFile 3#32` non-empty, refuting
`CliPqxdhBinaryCorrect mutantCliElfBytes`. -/
theorem disproof_proof :
    BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes := by
  obtain ⟨elf, hparse, hwf, hentry, hphdr, hphent, hphnum, hbrk⟩ := bug33_parse_ok
  have hrt := LibsignalBinary.Proofs.Runtime.Top.runtime_satisfies bug33FullPlacement.runtime
  have hwire := LibsignalBinary.Proofs.Wire.Top.wire_satisfies bug33FullPlacement.wire
  obtain ⟨hpre, out, fs, heval, hkeep⟩ := bug33_prekey_bridge
  have hcarve : ∀ s0 : State,
      elf.loadState (CryptoVerification.SignalSession.cliProcessInputs
        (CryptoVerification.SignalSession.pqRecvInputs
          CryptoVerification.SignalSession.realPEParams bobSt0Opk
          (CryptoVerification.E2E.wirePrekey :: cleanMsgOpk0.bytes) recvCoins0)) = .ok s0 →
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
        |==> (bug33LoadedPlus ∗ bug33WritableInit) := fun s0 hload =>
    Entails.trans (bug33_carve_static hparse hload)
      (AtomSep.bupd_mono (AtomSep.sepConj_mono (bug33LoadedCtx_eq ▸ bug33Rebound_to_plus) Entails.rfl))
  obtain ⟨_, hrun⟩ :=
    cli_mutant_recv_prekey_runsTo bug33FullPlacement bug33FmtPlacement
      bug33FullPlacement.cliStoresSyms (by decide) bug33TlsLayout hrt hwire hwf hentry hphdr
      hphent hphnum hbrk bobSt0Opk rfl bobSt0Opk_inSpecDomain cleanMsgOpk0.bytes
      recvCoins0 (by decide +kernel) recvCleanOps (fun h => h) rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl
      (bug33DecPrekeyDom CryptoVerification.SignalSession.realCrypto.F
        CryptoVerification.SignalSession.realPqxdhPrims.K recvCleanOps recvMutStoresSpqrOps)
      (bug33DecPrekeyEval CryptoVerification.SignalSession.realCrypto.F
        CryptoVerification.SignalSession.realPqxdhPrims.K recvCleanOps recvMutStoresSpqrOps)
      hpre hcarve bug33_nonProtocol_ok (by extract_loaded_ctx) bug33_prot_ok
      (by extract_loaded_ctx) (by extract_loaded_ctx) bug33_writable_ok
      (fun _ _ _ _ _ _ =>
        cliExtProtocol_recv_clean bug33FullPlacement bug33FmtPlacement hrt hwire
          bug33TlsLayout bug33_nonProtocol_ok bug33_prot_ok (by extract_loaded_ctx)
          (by extract_loaded_ctx)
          (Entails.trans (by extract_loaded_ctx : bug33LoadedPlus ⊢ ProtocolFindRecvChainCleanCtx bug33Pl)
            protocolFindRecvChainCleanCtx_to_findRecvChain)
          (by extract_loaded_ctx) (by extract_loaded_ctx) (by extract_loaded_ctx)
          (by extract_loaded_ctx) (by extract_loaded_ctx))
      (fun _ _ _ _ _ _ hproto hs sr ct r l s id opk spk kpk nx dqC dqR dqL dqSk
        dqF dqT dqSp ent pm iA rn rd ln ld c1 c2 c3 c4 c5 c6 c7 tp_ pa sa =>
        bug33_decrypt_prekey_runEnv_ok _
          CryptoVerification.SignalSession.realCrypto.F
          CryptoVerification.SignalSession.realPqxdhPrims.K recvCleanOps
          recvMutStoresSpqrOps _ _ (CliAbortRunEnv _) sr ct r l s id opk spk
          kpk nx dqC dqR dqL dqSk dqF dqT dqSp ent pm iA rn rd ln ld c1 c2 c3
          c4 c5 c6 c7 tp_ pa sa bug33FullPlacement.cliAll.hrm (by decide)
          (Entails.trans
            (by dsimp only [CliMainStartupCtx]; sep_cancel :
              _ ⊢ bug33LoadedPlus ∗
                LibsignalBinary.Proofs.Protocol.DefsSpecsWire.MaxLogOffCtx bug33Pl)
            bug33_dec_loaded_ok)
          (nonProtocol_to_runtime
            (Entails.trans (by dsimp only [CliMainStartupCtx]; sep_cancel) bug33_nonProtocol_ok))
          (by dsimp only [CliMainStartupCtx]; sep_cancel) hrt
          (fun srcBlock sr' src' dq' ch' pa' sa' =>
            bug33_handshake_chain_clone_ok bug33FullPlacement
              (Entails.trans (by dsimp only [CliMainStartupCtx]; sep_cancel : _ ⊢ bug33LoadedPlus)
                (by extract_loaded_ctx))
              (nonProtocol_to_runtime
                (Entails.trans (by dsimp only [CliMainStartupCtx]; sep_cancel) bug33_nonProtocol_ok))
              (by dsimp only [CliMainStartupCtx]; sep_cancel)
              srcBlock sr' src' dq' ch' pa' sa')
          hproto hs rfl rfl (Nat.le_max_left _ _) (Nat.le_max_left _ _)
          (hrmStack_bounds _ recvCleanOps recvMutStoresSpqrOps).2.1)
  rw [heval] at hrun
  exact refute_cleanMsgOpk0_keeps_opk hparse hrun hkeep

end

end BugInjection.Proofs.Computational.Natural.Bug33
