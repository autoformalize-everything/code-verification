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
import LibsignalBinary.Proofs.Cli.MainExecStartup2
import BugInjection.Proofs.Computational.Common.CarveKit
import BugInjection.Proofs.Computational.Tier1a.Bug25ComputeMacDecomp
import BugInjection.Proofs.Computational.Tier1a.SignalMsgNewWiring
import BugInjection.Proofs.Computational.Tier1a.SingleCallExec
import BugInjection.Proofs.Computational.Tier1a.Witnesses

/-!
# Computational Disproof Carrier for `Natural/Bug25` (`compute_mac` Omits Version Byte)

Proves `BinaryRefinementRefuted mutantCliElfBytes` (`¬ CliPqxdhBinaryCorrect`)
directly against the real compiled `Natural/Bug25` `libsignal-cli` AArch64 ELF.
-/

set_option autoImplicit false
set_option maxRecDepth 4000000

namespace BugInjection.Proofs.Computational.Natural.Bug25

open Arm64
open Arm64.Process (STACK_BASE_MIN)
open AtomSep (SepProp SepPersistent Entails memPool)
open AtomSep.ObjLink (AtomId)
open CryptoVerification.BugInjection (
  mutantCliElfBytes mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes mutantCliBinTlsVaddr
)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  ProtocolFindRecvChainCleanCtx protocolFindRecvChainCleanCtx_to_findRecvChain
)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol (ProtocolCoreSubCtxs)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol1 (CliRuntimeFmtPlacement)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrEnv (CliNonProtocolLoaded)
open LibsignalBinary.Proofs.Cli.MainExecStartup2 (CliMainStartupCtx)
open BugInjection.Proofs.Computational.Tier1a.Bug25ComputeMacDecomp (
  bug25ComputeMacAtom bug25ComputeMac_ro_2500Id
)
open BugInjection.Proofs.Computational.Tier1a.MutantCarveHelpers (
  MutantLoadedPlus aliasWithExtra dup_entails
)
open BugInjection.Proofs.Computational.Common.CarveKit (codeAtom_xfer)
open BugInjection.Proofs.Computational.Tier1a.SignalMsgNewWiring (
  bug25SmBuild bug25SmBuild_len_le bug25_aliceSt0_send_ne_clean
  bug25_signal_message_new_sym_ok
)
open BugInjection.Proofs.Computational.Tier1a.SingleCallExec (
  cli_mutant_send_smBuild_aliceSt0_runsTo
)
open BugInjection.Proofs.Computational.Tier1a.Witnesses (refute_aliceSt0_send_ne_wire)

private def bug25ExtraAliases : List (AtomId × AtomId) :=
  (alias_same% LibsignalBinary.Generated.Protocol CryptoVerification.BugInjection.MutantAtoms
    [ rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage3newAtom,
      rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage19serialize_addressesAtom,
      rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage25verify_mac_with_addressesAtom,
      rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage11compute_macAtom,
      rNvXs3_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_13SignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom,
      lanon_c518ed943afc4d1f65a73b0e5cb56628_350Atom,
      lanon_c518ed943afc4d1f65a73b0e5cb56628_366Atom,
      cst16_off3c0Atom, cst16_off3d0Atom ]) ++
  [ (bug25ComputeMacAtom.id,
     CryptoVerification.BugInjection.MutantAtoms.rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage11compute_macAtomId),
    (bug25ComputeMac_ro_2500Id,
     CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_367AtomId),
    (LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_371AtomId,
     CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_372AtomId),
    (LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_372AtomId,
     CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_373AtomId),
    (LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_559AtomId,
     CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_560AtomId) ]

private def bug25Alias : AtomId → Option AtomId := aliasWithExtra bug25ExtraAliases

declare_mutant_carve private bug25 bug25Alias
  CryptoVerification.BugInjection.mutantCliBinStaticConfig.entryVaddr

declare_xfer_bundle bug25ExtraXfers bug25ExtraXfers_ok bug25ReboundLoadedCtx bug25Pl where
  code_same LibsignalBinary.Generated.Protocol CryptoVerification.BugInjection.MutantAtoms
    [ rNvXs3_NtNtCsaH01afIOROt_18libsignal_protocol5proto4wireNtB5_13SignalMessageNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom ]
  ro_same LibsignalBinary.Generated.Protocol CryptoVerification.BugInjection.MutantAtoms
    [ cst16_off3c0Atom, cst16_off3d0Atom ]

private def bug25LoadedPlus : SepProp :=
  MutantLoadedPlus bug25Pl bug25ReboundLoadedCtx ∗ bug25ExtraXfers

private instance instSepPersistentBug25LoadedPlus : SepPersistent bug25LoadedPlus := by
  unfold bug25LoadedPlus; infer_instance

private theorem bug25Rebound_to_plus : bug25ReboundLoadedCtx ⊢ bug25LoadedPlus :=
  dup_entails (by prove_mutant_loaded_plus) bug25ExtraXfers_ok

private theorem bug25FmtPlacement : CliRuntimeFmtPlacement bug25Pl := {}

private theorem bug25_nonProtocol_ok :
    bug25LoadedPlus ⊢ CliNonProtocolLoaded bug25Pl 0x200040#64 mutantCliBinTlsVaddr
      mutantCliBinPhdrBytes mutantCliBinPtTlsInitBytes := by
  prove_cli_nonProtocol_loaded bug25FullPlacement

private theorem bug25_prot_ok : ProtocolCoreSubCtxs bug25Pl bug25LoadedPlus := by
  prove_protocol_core_sub_ctxs_direct

public section

/-- **Computational disproof for `Natural/Bug25`:** the real compiled
`libsignal-cli` mutant ELF (`SignalMessage::compute_mac` omits the leading
version byte from MAC input) refutes byte-exact Lemma-4 refinement
`CliPqxdhBinaryCorrect mutantCliElfBytes`. -/
theorem disproof_proof :
    BugInjection.Computational.BinaryRefinementRefuted mutantCliElfBytes := by
  obtain ⟨elf, hparse, hwf, hentry, hphdr, hphent, hphnum, hbrk⟩ := bug25_parse_ok
  have hrt := LibsignalBinary.Proofs.Runtime.Top.runtime_satisfies bug25FullPlacement.runtime
  have hwire := LibsignalBinary.Proofs.Wire.Top.wire_satisfies bug25FullPlacement.wire
  have hcarve : ∀ s0 : State,
      elf.loadState (CryptoVerification.SignalSession.cliProcessInputs
        (CryptoVerification.SignalSession.pqSendInputs
          CryptoVerification.SignalSession.realPEParams
          BugInjection.Proofs.Computational.Tier1a.Witnesses.aliceSt0
          BugInjection.Proofs.Computational.Tier1a.Witnesses.helloBobBytes
          BugInjection.Proofs.Computational.Tier1a.Witnesses.sendCoins0)) = .ok s0 →
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
        |==> (bug25LoadedPlus ∗ bug25WritableInit) := fun s0 hload =>
    Entails.trans (bug25_carve_static hparse hload)
      (AtomSep.bupd_mono (AtomSep.sepConj_mono (bug25LoadedCtx_eq ▸ bug25Rebound_to_plus) Entails.rfl))
  obtain ⟨smMut, otrMut, _serBs, heval, _, hrun⟩ :=
    cli_mutant_send_smBuild_aliceSt0_runsTo
      bug25FullPlacement bug25FmtPlacement bug25FullPlacement.cliStoresSyms (by decide)
      bug25TlsLayout hrt hwire hwf hentry hphdr hphent hphnum hbrk
      bug25SmBuild bug25SmBuild_len_le hcarve bug25_nonProtocol_ok
      (by extract_loaded_ctx) (by extract_loaded_ctx) bug25_prot_ok
      (by extract_loaded_ctx) (by extract_loaded_ctx)
      (Entails.trans (by extract_loaded_ctx : bug25LoadedPlus ⊢ ProtocolFindRecvChainCleanCtx bug25Pl)
        protocolFindRecvChainCleanCtx_to_findRecvChain)
      (by extract_loaded_ctx) (by extract_loaded_ctx) bug25_writable_ok
      (fun s0 _ γ _ _ _ => by
        dsimp only
        refine bug25_signal_message_new_sym_ok bug25FullPlacement hrt hwire _ _ s0.sp γ
          (Entails.trans (by unfold CliMainStartupCtx; sep_cancel) bug25_nonProtocol_ok)
          { core := Entails.trans (by unfold CliMainStartupCtx; sep_cancel) bug25_prot_ok.core
            crypto := Entails.trans (by unfold CliMainStartupCtx; sep_cancel) bug25_prot_ok.crypto
            codecsCore := Entails.trans (by unfold CliMainStartupCtx; sep_cancel) bug25_prot_ok.codecsCore
            session := Entails.trans (by unfold CliMainStartupCtx; sep_cancel) bug25_prot_ok.session
            allocDrop := Entails.trans (by unfold CliMainStartupCtx; sep_cancel) bug25_prot_ok.allocDrop
            ratchetCore := Entails.trans (by unfold CliMainStartupCtx; sep_cancel) bug25_prot_ok.ratchetCore
            extra := Entails.trans (by unfold CliMainStartupCtx; sep_cancel) bug25_prot_ok.extra
            fmtPrimary := Entails.trans (by unfold CliMainStartupCtx; sep_cancel) bug25_prot_ok.fmtPrimary }
          (Entails.trans (by unfold CliMainStartupCtx; sep_cancel : _ ⊢ bug25LoadedPlus)
            (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage3newAtom))
          (Entails.trans (by unfold CliMainStartupCtx; sep_cancel : _ ⊢ bug25LoadedPlus)
            (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage19serialize_addressesAtom))
          (Entails.trans (by unfold CliMainStartupCtx; sep_cancel : _ ⊢ bug25LoadedPlus)
            (codeAtom_xfer CryptoVerification.BugInjection.MutantAtoms.rNvMs_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB4_13SignalMessage11compute_macAtom))
          (by unfold CliMainStartupCtx; sep_cancel)
          (by decide) (by decide) (fun _ => rfl) (fun _ => rfl))
  exact refute_aliceSt0_send_ne_wire hparse hrun (bug25_aliceSt0_send_ne_clean heval)

end

end BugInjection.Proofs.Computational.Natural.Bug25
