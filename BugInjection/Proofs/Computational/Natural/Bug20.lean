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
import LibsignalBinary.Proofs.Cli.LinkExtProtocol1
import BugInjection.Proofs.Computational.Common.CarveKit
import BugInjection.Proofs.Computational.Tier1a.Bug20MkCloneDecomp
import BugInjection.Proofs.Computational.Tier1a.Bug20ChainCloneDecomp
import BugInjection.Proofs.Computational.Tier1a.Bug20ConsumeMkDecomp
import BugInjection.Proofs.Computational.Tier1a.WhisperRecvExec
import BugInjection.Proofs.Computational.Tier1a.Witnesses

/-!
# Computational Disproof Carrier for `Natural/Bug20` (`skipped-message-key-find-without-remove`)

Proves `BinaryRefinementRefuted mutantCliElfBytes` (`¬ CliPqxdhBinaryCorrect`)
directly against the real compiled `Natural/Bug20` `libsignal-cli` AArch64 ELF.
-/

set_option autoImplicit false
set_option maxRecDepth 4000000

namespace BugInjection.Proofs.Computational.Natural.Bug20

open Arm64
open Arm64.Process (STACK_BASE_MIN)
open AtomSep (SepProp SepPersistent Entails memPool RODataAtomLoaded)
open AtomSep.ObjLink (AtomId)
open CryptoVerification.BugInjection (
  mutantCliElfBytes mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes mutantCliBinTlsVaddr
)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  ProtocolFindRecvChainCtx roDataAtomLoaded_to_findRecvChainCst8
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol (ProtocolCoreSubCtxs)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (CliRuntimeFmtPlacement)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (CliNonProtocolLoaded)
open BugInjection.Proofs.Computational.Tier1a.MutantCarveHelpers (
  MutantLoadedPlus aliasCanonId dup_entails
)
open BugInjection.Proofs.Computational.Common.CarveKit (codeAtom_xfer)
open BugInjection.Proofs.Computational.Tier1a.WhisperRecvExec (
  bug20_chain_clone_amortized_ok bug20_whisper_bridge cliExtProtocol_recv_bug20
  cli_mutant_recv_whisper_runsTo recvBug20Ops
)
open BugInjection.Proofs.Computational.Tier1a.Witnesses (
  bobStSkipped bobStSkipped_inSpecDomain cleanMsg20_0 recvCoins1b
  refute_bobStSkipped_session_ne
)

private def bug20ProtAlias : Nat → Option AtomId
  | 139 => some CryptoVerification.BugInjection.MutantAtoms.rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_keyAtomId
  | 140 => some CryptoVerification.BugInjection.MutantAtoms.rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState23find_receiver_chain_keyAtomId
  | 141 => some CryptoVerification.BugInjection.MutantAtoms.rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState25find_receiver_chain_indexAtomId
  | 198 => some CryptoVerification.BugInjection.MutantAtoms.rNvMs5_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_13SessionRecord9serializeAtomId
  | 263 => some CryptoVerification.BugInjection.MutantAtoms.rNvXNtNtCsaH01afIOROt_18libsignal_protocol5proto7storageNtB2_16SessionStructureNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtomId
  | 266 => some CryptoVerification.BugInjection.MutantAtoms.rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtomId
  | 424 => some CryptoVerification.BugInjection.MutantAtoms.rNvXsa_NtCshlmZ2E5RoO1_5alloc3vecINtB5_3VecIBw_hEENtNtCs2kXltWtc1W_4core5clone5Clone5cloneCsaH01afIOROt_18libsignal_protocolAtomId
  | 544 => some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_42AtomId
  | 654 => some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_178AtomId
  | 655 => some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_179AtomId
  | 748 => some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_285AtomId
  | 750 => some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_286AtomId
  | 751 => some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_288AtomId
  | 753 => some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_291AtomId
  | 754 => some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_292AtomId
  | 755 => some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_294AtomId
  | 757 => some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_295AtomId
  | 758 => some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_296AtomId
  | 998 => some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_606AtomId
  | 1129 => some CryptoVerification.BugInjection.MutantAtoms.cst8_off20AtomId
  | 1130 => some CryptoVerification.BugInjection.MutantAtoms.cst8_off28AtomId
  | 1131 => some CryptoVerification.BugInjection.MutantAtoms.cst8_off30AtomId
  | 1132 => some CryptoVerification.BugInjection.MutantAtoms.cst8_off38AtomId
  | 1188 => some CryptoVerification.BugInjection.MutantAtoms.cst16_off150AtomId
  | 1189 => some CryptoVerification.BugInjection.MutantAtoms.cst16_off160AtomId
  | 1190 => some CryptoVerification.BugInjection.MutantAtoms.cst16_off170AtomId
  | 1191 => some CryptoVerification.BugInjection.MutantAtoms.cst16_off180AtomId
  | 1192 => some CryptoVerification.BugInjection.MutantAtoms.cst16_off190AtomId
  | 1193 => some CryptoVerification.BugInjection.MutantAtoms.cst16_off1a0AtomId
  | 1194 => some CryptoVerification.BugInjection.MutantAtoms.cst16_off1b0AtomId
  | 1284 => some CryptoVerification.BugInjection.MutantAtoms.str1_1_off4dAtomId
  | 1304 => some CryptoVerification.BugInjection.MutantAtoms.str1_1_off5d4AtomId
  | 1311 => some CryptoVerification.BugInjection.MutantAtoms.str1_1_off742AtomId
  | 1312 => some CryptoVerification.BugInjection.MutantAtoms.str1_1_off778AtomId
  | _ => none

private def bug20Alias (id : AtomId) : Option AtomId :=
  match aliasCanonId id with
  | some c => some c
  | none =>
    if id.unit == "libsignal_protocol" then bug20ProtAlias id.idx
    else if id.unit == "tier1a_canon" then
      match id.idx with
      | 20 => some CryptoVerification.BugInjection.MutantAtoms.rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_keyAtomId
      | 201 => some CryptoVerification.BugInjection.MutantAtoms.rNvXs6_NtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5chainNtB5_10MessageKeyNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtomId
      | 202 => some CryptoVerification.BugInjection.MutantAtoms.rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtomId
      | _ => none
    else if id.unit == "tier1a_ro" then
      match id.idx with
      | 2000 => some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_285AtomId
      | 2001 => some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_286AtomId
      | 2002 => some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_288AtomId
      | 2003 => some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_291AtomId
      | 2004 => some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_294AtomId
      | 2005 => some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_376AtomId
      | 2006 => some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_375AtomId
      | 2007 => some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_374AtomId
      | 2008 => some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_287AtomId
      | 2009 => some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_292AtomId
      | 2010 => some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_293AtomId
      | 2011 => some CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_320AtomId
      | _ => none
    else none

declare_mutant_carve private bug20 bug20Alias
  CryptoVerification.BugInjection.mutantCliBinStaticConfig.entryVaddr

declare_xfer_bundle bug20ExtraXfers bug20ExtraXfers_ok bug20ReboundLoadedCtx bug20Pl where
  code_same LibsignalBinary.Generated.Protocol CryptoVerification.BugInjection.MutantAtoms
    [ rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState23find_receiver_chain_keyAtom,
      rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState25find_receiver_chain_indexAtom,
      rNvMs5_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_13SessionRecord9serializeAtom,
      rNvXNtNtCsaH01afIOROt_18libsignal_protocol5proto7storageNtB2_16SessionStructureNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom,
      rNvXsa_NtCshlmZ2E5RoO1_5alloc3vecINtB5_3VecIBw_hEENtNtCs2kXltWtc1W_4core5clone5Clone5cloneCsaH01afIOROt_18libsignal_protocolAtom ]
  ro_pairs LibsignalBinary.Generated.Protocol LibsignalBinary.Generated.Protocol
    [ (cst16_off170Atom, cst16_off1c0Atom) ]
  ro_same LibsignalBinary.Generated.Protocol CryptoVerification.BugInjection.MutantAtoms
    [ cst16_off1b0Atom ]
  ro_pairs LibsignalBinary.Generated.Protocol CryptoVerification.BugInjection.MutantAtoms
    [ (lanon_c518ed943afc4d1f65a73b0e5cb56628_287Atom, lanon_c518ed943afc4d1f65a73b0e5cb56628_286Atom),
      (lanon_c518ed943afc4d1f65a73b0e5cb56628_293Atom, lanon_c518ed943afc4d1f65a73b0e5cb56628_292Atom),
      (lanon_c518ed943afc4d1f65a73b0e5cb56628_297Atom, lanon_c518ed943afc4d1f65a73b0e5cb56628_296Atom) ]

private def bug20LoadedPlus : SepProp :=
  MutantLoadedPlus bug20Pl bug20ReboundLoadedCtx ∗ bug20ExtraXfers

private instance instSepPersistentBug20LoadedPlus : SepPersistent bug20LoadedPlus := by
  unfold bug20LoadedPlus; infer_instance

private theorem bug20Rebound_to_plus : bug20ReboundLoadedCtx ⊢ bug20LoadedPlus :=
  dup_entails (by prove_mutant_loaded_plus) bug20ExtraXfers_ok

private theorem bug20FmtPlacement : CliRuntimeFmtPlacement bug20Pl := {}

private theorem bug20_nonProtocol_ok :
    bug20LoadedPlus ⊢ CliNonProtocolLoaded bug20Pl 0x200040#64 mutantCliBinTlsVaddr
      mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := by
  prove_cli_nonProtocol_loaded bug20FullPlacement

private theorem bug20_prot_ok : ProtocolCoreSubCtxs bug20Pl bug20LoadedPlus := by
  prove_protocol_core_sub_ctxs_direct

private theorem bug20_find_ok : bug20LoadedPlus ⊢ ProtocolFindRecvChainCtx bug20Pl := by
  unfold ProtocolFindRecvChainCtx
  exact dup_entails (by extract_loaded_ctx)
    (dup_entails (by extract_loaded_ctx)
      (dup_entails (by extract_loaded_ctx)
        (Entails.trans (by extract_loaded_ctx : bug20LoadedPlus ⊢
            RODataAtomLoaded CryptoVerification.BugInjection.MutantAtoms.cst8_off38Atom bug20Pl)
          (roDataAtomLoaded_to_findRecvChainCst8 (by decide) (by decide) (by decide) (by decide)))))

public section

/-- **Computational disproof for `Natural/Bug20`:** the real compiled
`libsignal-cli` mutant ELF (`skipped-message-key-find-without-remove`) accepts
`bobStSkipped + cleanMsg20_0.inner` while leaving the consumed skipped message
key in Bob's persisted session file, refuting
`CliPqxdhBinaryCorrect mutantCliElfBytes`. -/
theorem disproof_proof :
    BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes := by
  obtain ⟨elf, hparse, hwf, hentry, hphdr, hphent, hphnum, hbrk⟩ := bug20_parse_ok
  have hrt := LibsignalBinary.Proofs.Runtime.Top.runtime_satisfies bug20FullPlacement.runtime
  have hwire := LibsignalBinary.Proofs.Wire.Top.wire_satisfies bug20FullPlacement.wire
  obtain ⟨hpre, out, fs, heval, hne⟩ := bug20_whisper_bridge
  have hcarve : ∀ s0 : State,
      elf.loadState (CryptoVerification.SignalSession.cliProcessInputs
        (CryptoVerification.SignalSession.pqRecvInputs
          CryptoVerification.SignalSession.realPEParams bobStSkipped
          (CryptoVerification.E2E.wireWhisper :: cleanMsg20_0.inner) recvCoins1b)) = .ok s0 →
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
        |==> (bug20LoadedPlus ∗ bug20WritableInit) := fun s0 hload =>
    Entails.trans (bug20_carve_static hparse hload)
      (AtomSep.bupd_mono (AtomSep.sepConj_mono (bug20LoadedCtx_eq ▸ bug20Rebound_to_plus) Entails.rfl))
  obtain ⟨_, hrun⟩ :=
    cli_mutant_recv_whisper_runsTo bug20FullPlacement bug20FmtPlacement
      bug20FullPlacement.cliStoresSyms (by decide) bug20TlsLayout hrt hwire hwf hentry hphdr
      hphent hphnum hbrk bobStSkipped rfl bobStSkipped_inSpecDomain
      cleanMsg20_0.inner recvCoins1b (by decide +kernel) recvBug20Ops
      (fun h => h) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hpre hcarve
      bug20_nonProtocol_ok (by extract_loaded_ctx) (by extract_loaded_ctx) (by extract_loaded_ctx)
      bug20_prot_ok (by extract_loaded_ctx) (by extract_loaded_ctx) bug20_writable_ok
      (fun _ _ γ lseFlag featWord _ dq pa5 sa5 sret src ch paC saC =>
        bug20_chain_clone_amortized_ok bug20FullPlacement hrt _ _ γ lseFlag featWord
          bug20_nonProtocol_ok
          (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNvXNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB2_5ChainNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom)
          (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNvXs6_NtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5chainNtB5_10MessageKeyNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom)
          (by decide) (by decide) (fun _ => rfl) (fun _ => rfl)
          dq pa5 sa5 sret src ch paC saC)
      (fun _ _ _ _ _ _ =>
        cliExtProtocol_recv_bug20 bug20FullPlacement bug20FmtPlacement hrt hwire
          bug20_nonProtocol_ok bug20_prot_ok (by extract_loaded_ctx) bug20_find_ok
          (by extract_loaded_ctx) (by extract_loaded_ctx) (by extract_loaded_ctx)
          (by extract_loaded_ctx) (by extract_loaded_ctx)
          (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_keyAtom)
          (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNvXs6_NtNtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structure5chainNtB5_10MessageKeyNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom)
          (by decide) (by decide) (fun _ => rfl) (fun _ => rfl))
  rw [heval] at hrun
  exact refute_bobStSkipped_session_ne hparse hrun hne

end

end BugInjection.Proofs.Computational.Natural.Bug20
